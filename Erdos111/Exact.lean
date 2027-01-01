module

public import Erdos111.Compact
public import Erdos111.Growth

/-!
# Exact realization of bipartization profiles

A function is the full profile of a graph of uncountable chromatic number
if and only if every finite prefix can be realized on a bounded finite
graph and the minimum increments grow superlinearly. In that case one can
realize the same function at chromatic number exactly ℵ₁.
-/

@[expose] public section

open SimpleGraph Set Function Filter Cardinal

namespace Erdos111.Profile

variable {V W : Type}

local notation "b" => Erdos111.bipartiteDistance

/-- Split an arbitrary tuple according to which summand contains each vertex. -/
theorem sum_profile_le (G : SimpleGraph V) (K : SimpleGraph W) (f : ℕ → ℕ)
    (h : ∀ m n, G.maxSubgraphEdgeDistToBipartite m +
      K.maxSubgraphEdgeDistToBipartite n ≤ f (m + n)) (r : ℕ) :
    (G ⊕g K).maxSubgraphEdgeDistToBipartite r ≤ f r := by
  classical
  apply profile_le
  intro i hi
  let p : Fin r → Prop := fun x => (i x).isLeft
  let A := {x // p x}
  let B := {x // ¬p x}
  have left (x : A) : ∃ a, i x.val = Sum.inl a := by
    have hx : (i x.val).isLeft := x.property
    cases he : i x.val with
    | inl a => exact ⟨a, rfl⟩
    | inr _ => simp [he] at hx
  have right (x : B) : ∃ a, i x.val = Sum.inr a := by
    have hx : ¬(i x.val).isLeft := x.property
    cases he : i x.val with
    | inr a => exact ⟨a, rfl⟩
    | inl _ => simp [he] at hx
  choose u hu using left
  choose v hv using right
  have hu' : Injective u := fun x y e => Subtype.ext (hi
    ((hu x).trans ((congrArg Sum.inl e).trans (hu y).symm)))
  have hv' : Injective v := fun x y e => Subtype.ext (hi
    ((hv x).trans ((congrArg Sum.inr e).trans (hv y).symm)))
  have hr : Nat.card A + Nat.card B = r := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl p), Nat.card_fin]
  have heq : (G ⊕g K).comap (i ∘ (Equiv.sumCompl p)) = (G.comap u) ⊕g (K.comap v) := by
    ext x y
    cases x <;> cases y <;> simp [hu, hv]
  rw [← cost_reindex _ _ (Equiv.sumCompl p), heq, cost_sum]
  apply le_trans (Nat.add_le_add (cost_le_profile G _ hu') (cost_le_profile K _ hv'))
  exact (h _ _).trans_eq (congrArg f hr)

/-- Adding a countable component does not change the uncountable chromatic number. -/
theorem sum_chromatic [Countable V] (G : SimpleGraph V) (K : SimpleGraph W)
    (hk : ℵ_ 1 ≤ K.chromaticCardinal) :
    (G ⊕g K).chromaticCardinal = K.chromaticCardinal := by
  have nonempty (T : Type) (H : SimpleGraph T) :
      {κ : Cardinal | ∃ C : Type, ∃ _ : #C = κ, Nonempty (H.Coloring C)}.Nonempty :=
    ⟨_, T, rfl, ⟨Coloring.mk id (fun h => h.ne)⟩⟩
  apply le_antisymm
  · refine le_csInf (nonempty W K) ?_
    rintro _ ⟨B, rfl, ⟨c⟩⟩
    have hB : ℵ_ 1 ≤ #B := hk.trans (csInf_le' ⟨B, rfl, ⟨c⟩⟩)
    have : Infinite B := by
      rw [← not_finite_iff_infinite]
      intro hf
      exact (aleph_one_le_iff.mp hB).not_ge (mk_le_aleph0_iff.mpr inferInstance)
    obtain ⟨i, hi⟩ := Countable.exists_injective_nat V
    let d : G.Coloring B := Coloring.mk (Infinite.natEmbedding B ∘ i)
      (fun h e => h.ne (((Infinite.natEmbedding B).injective.comp hi) e))
    exact csInf_le' ⟨B, rfl, ⟨d.sum c⟩⟩
  · refine le_csInf (nonempty (V ⊕ W) (G ⊕g K)) ?_
    rintro _ ⟨B, rfl, ⟨c⟩⟩
    exact csInf_le' ⟨B, rfl, ⟨c.sumRight⟩⟩

/-- An exact countable model can absorb any graph below the minimum increments. -/
theorem absorb [Infinite V] (G : SimpleGraph V) (K : SimpleGraph W)
    (hK : AllowsBudget K (increment G.maxSubgraphEdgeDistToBipartite)) (r : ℕ) :
    (G ⊕g K).maxSubgraphEdgeDistToBipartite r = G.maxSubgraphEdgeDistToBipartite r := by
  apply le_antisymm
  · refine sum_profile_le G K _ (fun m n => ?_) r
    exact (Nat.add_le_add_left ((allowsBudget_iff _ _).mp hK n) _).trans
      (add_increment_le (monotone_profile G) m n)
  · obtain ⟨i, hi, he⟩ := attained G r
    have hu := cost_le_profile (G ⊕g K) _ (Sum.inl_injective.comp hi)
    rw [Nat.card_fin] at hu
    rw [← he]
    apply le_trans _ hu
    apply cost_le id injective_id
    intro x y ha
    simpa using ha

/-- A finite test and an asymptotic test together suffice for exact realization. -/
theorem realize (f : ℕ → ℕ) (hf : FinitePrefixes f) (hu : UniformGrowth f) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n, G.maxSubgraphEdgeDistToBipartite n = f n := by
  obtain ⟨V, _, _, G, he⟩ := countable_model f hf
  obtain ⟨W, K, hk, hb⟩ := realize_budget (increment f) hu
  rw [← funext he] at hb
  exact ⟨V ⊕ W, G ⊕g K, (sum_chromatic G K hk.ge).trans hk,
    fun n => (absorb G K hb n).trans (he n)⟩

theorem necessary (f : ℕ → ℕ) (G : SimpleGraph V) (hg : ℵ_ 1 ≤ G.chromaticCardinal)
    (he : ∀ n, G.maxSubgraphEdgeDistToBipartite n = f n) :
    FinitePrefixes f ∧ UniformGrowth f := by
  have hc := aleph_one_le_iff_no_coloring.mp hg
  have : Infinite V := infinite_of_no_coloring hc
  rw [← funext he]
  exact ⟨finite_prefixes G, uniform_growth G hc⟩

/-- Which functions occur as profiles of some uncountably chromatic graph? -/
theorem exact_profile (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), ℵ_ 1 ≤ G.chromaticCardinal ∧
      ∀ n, G.maxSubgraphEdgeDistToBipartite n = f n) ↔
    FinitePrefixes f ∧ UniformGrowth f := by
  constructor
  · rintro ⟨_, G, hg, he⟩
    exact necessary f G hg he
  · rintro ⟨hf, hu⟩
    obtain ⟨V, G, hg, he⟩ := realize f hf hu
    exact ⟨V, G, hg.ge, he⟩

/-- The list of attainable profiles is unchanged if χ is required to be exactly ℵ₁. -/
theorem exact_profile_aleph_one (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n, G.maxSubgraphEdgeDistToBipartite n = f n) ↔
    FinitePrefixes f ∧ UniformGrowth f := by
  constructor
  · rintro ⟨_, G, hg, he⟩
    exact necessary f G hg.ge he
  · exact fun h => realize f h.1 h.2

end Erdos111.Profile
