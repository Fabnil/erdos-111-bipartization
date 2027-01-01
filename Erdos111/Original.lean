module

public import Erdos111.Characterization

/-!
# The two assertions in Erdős (1981), §VII, archive page 16

The lower bound applies to every graph of chromatic number at least ℵ₁.
The strict upper bound calls for a graph of chromatic number exactly ℵ₁.
The first implication uses Plasma AI's divergence theorem.
-/

@[expose] public section

open Filter Cardinal SimpleGraph Set

namespace Erdos111

variable {V : Type} {G : SimpleGraph V}

/-- Cardinal form of the hypothesis, including chromatic numbers above ℵ₁. -/
theorem aleph_one_le_iff_no_coloring :
    ℵ_ 1 ≤ G.chromaticCardinal ↔ IsEmpty (G.Coloring ℕ) := by
  constructor
  · intro h
    refine ⟨fun c => ?_⟩
    have hle : G.chromaticCardinal ≤ ℵ₀ :=
      csInf_le' ⟨ℕ, by simp, ⟨c⟩⟩
    exact (not_le_of_gt aleph0_lt_aleph_one) (h.trans hle)
  · intro h
    have idc : G.Coloring V :=
      SimpleGraph.Coloring.mk id (fun ha => ha.ne)
    unfold chromaticCardinal
    refine le_csInf ⟨_, V, rfl, ⟨idc⟩⟩ ?_
    rintro _ ⟨B, rfl, ⟨c⟩⟩
    apply aleph_one_le_iff.mpr
    by_contra! hB
    let : Countable B := mk_le_aleph0_iff.mp hB
    obtain ⟨i, hi⟩ := Countable.exists_injective_nat B
    exact h.false (SimpleGraph.Coloring.mk (i ∘ c) (fun ha he => c.valid ha (hi he)))

/-- For every fixed C, all sufficiently large orders have an explicit obstruction. -/
theorem large_subgraph (hG : ℵ_ 1 ≤ G.chromaticCardinal) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = n ∧
        ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
          (A.deleteEdges E).coe.IsBipartite → C * n < (E.ncard : ℝ) := by
  have h := tendsto_of_uncountable G (aleph_one_le_iff_no_coloring.mp hG)
  filter_upwards [h.eventually (eventually_gt_atTop (max C 0)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  refine ⟨hn', ?_⟩
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  have hl := (lt_div_iff₀ hp).mp hn
  by_contra! hbad
  have hu : G.maxSubgraphEdgeDistToBipartite n ≤ ⌊max C 0 * (n : ℝ)⌋₊ := by
    apply csSup_le'
    rintro _ ⟨A, hA, hf, rfl⟩
    obtain ⟨E, he, _, hb, hc⟩ := hbad A hf hA
    exact (Nat.sInf_le (s := edgeDistancesToBipartite A) ⟨E, he, hb, rfl⟩).trans
      (Nat.le_floor (hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)))
  exact hl.not_ge ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity)))

/-- The original pair of questions, with the edge sets visible in both clauses. -/
theorem erdos_1981_VII :
    (∀ (V : Type) (G : SimpleGraph V), ℵ_ 1 ≤ G.chromaticCardinal →
      ∀ c : ℝ, ∃ m : ℕ, 0 < m ∧
        ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = m ∧
          ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
            (A.deleteEdges E).coe.IsBipartite → c * m < (E.ncard : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      ∀ A : G.Subgraph, A.verts.Finite → 0 < A.verts.ncard →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
          (E.ncard : ℝ) < (A.verts.ncard : ℝ) ^ (1 + ε) ∧
          (A.deleteEdges E).coe.IsBipartite) :=
  ⟨fun _ _ h c => (large_subgraph h c).exists, strict_edge_deletion⟩

end Erdos111
