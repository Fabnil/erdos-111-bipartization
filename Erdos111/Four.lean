module

public import Erdos111.Cuts
public import Erdos111.Profiles
public import Erdos111.FourCore

/-!
# Four-chromatic witnesses to superlinear bipartization cost

In "Problems and results on chromatic numbers in finite and infinite graphs"
(1985), p. 210, Erdős asks whether the finite witnesses can have chromatic
number four. We obtain such a witness at every sufficiently large order.

Reserve a fixed finite four-chromatic subgraph. Its complement still has no
countable coloring, so Plasma AI's divergence theorem applies there. Two
cuts reduce the chromatic number of a large witness to at most four while
preserving at least half its cost. The union with the reserved subgraph
then requires exactly four colors.
-/

@[expose] public section

open SimpleGraph Set Function Filter Cardinal

namespace Erdos111

variable {V W : Type} {G : SimpleGraph V}

local notation "b" => Erdos111.bipartiteDistance

namespace Four

/-- Transfer a finite graph with a prescribed number of colors into the
host graph along an injective adjacency-preserving map. Extra host edges
do not belong to the resulting subgraph. -/
private theorem transfer [Finite W] (H : SimpleGraph W) (i : W → V) (hi : Injective i)
    (hadj : ∀ ⦃x y⦄, H.Adj x y → G.Adj (i x) (i y))
    {k n : ℕ} (hn : Nat.card W = n) (hcol : H.Colorable k) (hlow : ¬ H.Colorable (k - 1))
    {C : ℝ} (hcost : C * n < (b H : ℝ)) :
    ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = n ∧
      A.coe.Colorable k ∧ ¬ A.coe.Colorable (k - 1) ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
        (A.deleteEdges E).coe.IsBipartite → C * n < (E.ncard : ℝ) := by
  let A : G.Subgraph := {
    verts := range i
    Adj := fun x y => ∃ a z, i a = x ∧ i z = y ∧ H.Adj a z
    adj_sub := by
      rintro _ _ ⟨a, z, rfl, rfl, h⟩
      exact hadj h
    edge_vert := by
      rintro _ _ ⟨a, _, rfl, _⟩
      exact ⟨a, rfl⟩
    symm := ⟨by
      rintro _ _ ⟨a, z, ha, hb, h⟩
      exact ⟨z, a, hb, ha, h.symm⟩⟩ }
  have hf : A.verts.Finite := finite_range i
  let : Finite A.verts := hf.to_subtype
  let e : W ≃ A.verts := Equiv.ofInjective i hi
  have he (x y : W) : H.Adj x y ↔ A.coe.Adj (e x) (e y) := by
    refine ⟨fun h => ⟨x, y, rfl, rfl, h⟩, ?_⟩
    rintro ⟨u, v, hu, hv, h⟩
    have hux : u = x := hi hu
    have hvy : v = y := hi hv
    exact hux ▸ hvy ▸ h
  refine ⟨A, hf, (ncard_range_of_injective hi).trans hn, ?_, ?_, ?_⟩
  · obtain ⟨c⟩ := hcol
    refine ⟨Coloring.mk (c ∘ e.symm) ?_⟩
    intro x y hxy
    exact c.valid ((he _ _).mpr (by simpa using hxy))
  · rintro ⟨c⟩
    exact hlow ⟨Coloring.mk (c ∘ e) (fun h => c.valid ((he _ _).mp h))⟩
  · intro E hE _ hbi
    have hle : minEdgeDistToBipartite A ≤ E.ncard :=
      Nat.sInf_le (s := edgeDistancesToBipartite A) ⟨E, hE, hbi, rfl⟩
    rw [distance_eq_coe A hf, ← Profile.cost_congr e he] at hle
    exact hcost.trans_le (Nat.cast_le.mpr hle)

/-- Apply a finite cost-preserving reduction to a maximizing witness. -/
private theorem dense (hc : IsEmpty (G.Coloring ℕ)) (C : ℝ) {k a : ℕ} (ha : 0 < a)
    (reduce : ∀ {X : Type} [Finite X] (K : SimpleGraph X),
      ∃ H ≤ K, H.Colorable k ∧ b K ≤ a * b H) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∃ i : Fin m → V, Injective i ∧
      ∃ H ≤ G.comap i, H.Colorable k ∧ C * m < (b H : ℝ) := by
  have : Infinite V := by
    apply not_finite_iff_infinite.mp
    intro h
    obtain ⟨i, hi⟩ := Countable.exists_injective_nat V
    exact hc.false (Coloring.mk i (fun hxy => hi.ne hxy.ne))
  have ht := tendsto_of_uncountable G hc
  filter_upwards [ht.eventually (eventually_gt_atTop ((a : ℝ) * C)),
    eventually_gt_atTop (0 : ℕ)] with m h hm
  obtain ⟨i, hi, he⟩ := Profile.attained G m
  obtain ⟨H, hH, hk, hb⟩ := reduce (G.comap i)
  refine ⟨hm, i, hi, H, hH, hk, ?_⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hl := (lt_div_iff₀ hm').mp h
  rw [← he, mul_assoc] at hl
  apply (mul_lt_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr ha)).mp
  exact hl.trans_le (by exact_mod_cast hb)

end Four

/-- Erdős's 1985 four-chromatic variant at every sufficiently large order.
The witness is an ordinary subgraph and need not be induced. -/
theorem erdos_1985_four (hG : ℵ_ 1 ≤ G.chromaticCardinal) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = n ∧
        A.coe.Colorable 4 ∧ ¬ A.coe.Colorable 3 ∧
        ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
          (A.deleteEdges E).coe.IsBipartite → C * n < (E.ncard : ℝ) := by
  have hc := aleph_one_le_iff_no_coloring.mp hG
  obtain ⟨S, hf, h3, h4⟩ := exists_induced_four_of_uncountable G hc
  let : Finite S := hf.to_subtype
  have hR : IsEmpty ((G.induce Sᶜ).Coloring ℕ) := by
    refine ⟨fun c => ?_⟩
    obtain ⟨d⟩ := Plasma.nonempty_coloring_of_countable_compl hf.countable ⟨c⟩
    exact hc.false d
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Four.dense hR (2 * max C 0)
    (k := 4) (a := 2) (by decide) exists_four_colorable_half)
  filter_upwards [eventually_ge_atTop (N + 2 * S.ncard)] with n hn
  let m := n - S.ncard
  have hm : N ≤ m := by dsimp [m]; omega
  obtain ⟨hp, j, hj, H, hH, hcol, hcost⟩ := hN m hm
  let i : S ⊕ Fin m → V := Sum.elim Subtype.val (Subtype.val ∘ j)
  have hi : Injective i := by
    apply Subtype.val_injective.sumElim (Subtype.val_injective.comp hj)
    intro x y hxy
    change x.val = (j y).val at hxy
    exact (j y).property (hxy ▸ x.property)
  have hadj : ∀ ⦃x y⦄, (G.induce S ⊕g H).Adj x y → G.Adj (i x) (i y) := by
    intro x y h
    cases x <;> cases y <;> simp at h
    · exact h
    · exact hH h
  have hcard : Nat.card (S ⊕ Fin m) = n := by
    rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_fin]
    dsimp [m]
    omega
  refine ⟨by dsimp [m] at hp; omega, Four.transfer (G.induce S ⊕g H) i hi hadj hcard
    (colorable_sum.mpr ⟨h4, hcol⟩) (fun h => h3 h.of_sum_left) ?_⟩
  have hn' : (n : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 2 * m from by dsimp [m]; omega)
  rw [Profile.cost_sum, Nat.cast_add]
  calc
    C * n ≤ max C 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
    _ ≤ max C 0 * (2 * m) := mul_le_mul_of_nonneg_left hn' (le_max_right _ _)
    _ = 2 * max C 0 * m := by ring
    _ < (b H : ℝ) := hcost
    _ ≤ _ := le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- A three-chromatic witness is also available at every sufficiently
large order. A positive deletion cost rules out a two-coloring. -/
theorem erdos_1985_three (hG : ℵ_ 1 ≤ G.chromaticCardinal) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = n ∧
        A.coe.Colorable 3 ∧ ¬ A.coe.Colorable 2 ∧
        ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
          (A.deleteEdges E).coe.IsBipartite → C * n < (E.ncard : ℝ) := by
  have hc := aleph_one_le_iff_no_coloring.mp hG
  filter_upwards [Four.dense hc (max C 0) (k := 3) (a := 4) (by decide)
    exists_three_colorable_quarter] with n hn
  obtain ⟨hp, i, hi, H, hH, hcol, hcost⟩ := hn
  refine ⟨hp, Four.transfer H i hi (fun {_ _} he => hH he) (Nat.card_fin n) hcol ?_ ?_⟩
  · intro hb
    have hz := Profile.cost_at_most (le_refl H) hb
    simp only [sdiff_self, ncard_empty, Nat.le_zero] at hz
    rw [hz, Nat.cast_zero] at hcost
    exact hcost.not_ge (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans_lt hcost

end Erdos111
