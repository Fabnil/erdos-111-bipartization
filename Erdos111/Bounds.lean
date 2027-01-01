module

public import Erdos111.Specker

/-!
# Edge deletion on an arbitrary finite subgraph

An edge with label m is paid for by a single vertex and its m-th predecessor.
All surviving edges have a common interleaving representation in the k-th block.
-/

@[expose] public section

open SimpleGraph Set

namespace Erdos111

private theorem bound_of_sources {V α : Type} [LinearOrder α] (G : SimpleGraph V)
    (F : ℕ → ℕ) (t : V → ℕ → ℕ → α) (p : V → ℕ → V)
    (k n d : ℕ) (hn : n ≤ F k)
    (h : ∀ S : Set V, S.ncard = n → S.Finite → ∃ T : Set V, T.Finite ∧ T.ncard = d ∧
      ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y →
        ∃ m : ℕ, ((p x m = y ∧ x ∈ T) ∨ (p y m = x ∧ y ∈ T)) ∧
        ∀ j ≤ m, Specker (F j) (t x j) (t y j) ∨ Specker (F j) (t y j) (t x j)) :
    G.maxSubgraphEdgeDistToBipartite n ≤ k * d := by
  unfold maxSubgraphEdgeDistToBipartite
  apply csSup_le'
  rintro _ ⟨A, hA, hfin, rfl⟩
  obtain ⟨T, hT, hsize, hit⟩ := h _ hA hfin
  let D := (↑(Finset.range k) : Set ℕ) ×ˢ T
  let edge : ℕ × V → Sym2 V := fun e ↦ s(e.2, p e.2 e.1)
  let E := A.edgeSet ∩ edge '' D
  have hD : D.Finite := (Finset.finite_toSet _).prod hT
  have hE : E.ncard ≤ k * d := calc
    E.ncard ≤ (edge '' D).ncard := ncard_le_ncard inter_subset_right (hD.image edge)
    _ ≤ D.ncard := ncard_image_le hD
    _ = k * d := by simp only [D, ncard_prod, Set.ncard_coe_finset, Finset.card_range, hsize]
  have hb : (A.deleteEdges E).coe.IsBipartite := by
    let : Finite (A.deleteEdges E).verts := hfin.to_subtype
    have hc : Nat.card (A.deleteEdges E).verts ≤ F k := by
      rw [Nat.card_coe_set_eq, Subgraph.deleteEdges_verts, hA]
      exact hn
    apply specker_bipartite _ (F k) hc (fun x ↦ t x.val k)
    intro x y hxy
    rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hxy
    obtain ⟨m, hm, ht⟩ := hit x.property y.property (A.adj_sub hxy.1)
    apply ht
    by_contra! hmk
    apply hxy.2
    refine ⟨Subgraph.mem_edgeSet.mpr hxy.1, ?_⟩
    rcases hm with ⟨hm, hx⟩ | ⟨hm, hy⟩
    · refine ⟨(m, x.val), ⟨Finset.mem_range.mpr hmk, hx⟩, ?_⟩
      change s(x.val, p x.val m) = _
      rw [hm]
    · refine ⟨(m, y.val), ⟨Finset.mem_range.mpr hmk, hy⟩, ?_⟩
      change s(y.val, p y.val m) = _
      rw [hm, Sym2.eq_swap]
  exact le_trans (Nat.sInf_le (s := edgeDistancesToBipartite A)
    ⟨E, inter_subset_left, hb, rfl⟩) hE

/-- The least vertex in the well-founded relation has no predecessors in the
subgraph, saving a full set of k deletions when the subgraph is nonempty. -/
theorem distance_bound_pred {V α : Type} [LinearOrder α] (G : SimpleGraph V) (F : ℕ → ℕ)
    (t : V → ℕ → ℕ → α) (p : V → ℕ → V)
    (q : V → V → Prop) (hq : WellFounded q)
    (h : ∀ ⦃x y⦄, G.Adj x y → ∃ m : ℕ, ((p x m = y ∧ q y x) ∨ (p y m = x ∧ q x y)) ∧
      ∀ j ≤ m, Specker (F j) (t x j) (t y j) ∨ Specker (F j) (t y j) (t x j))
    (k n : ℕ) (hn : n ≤ F k) :
    G.maxSubgraphEdgeDistToBipartite n ≤ k * (n - 1) := by
  apply bound_of_sources G F t p k n (n - 1) hn
  intro S hS hf
  rcases S.eq_empty_or_nonempty with h0 | hne
  · subst S
    simp at hS
    exact ⟨∅, finite_empty, by simp [← hS], by simp⟩
  obtain ⟨z, hz, hmin⟩ := hq.has_min S hne
  refine ⟨S \ {z}, hf.sdiff, (ncard_sdiff_singleton_of_mem hz).trans (by rw [hS]), ?_⟩
  intro x y hx hy hxy
  obtain ⟨m, e, hl⟩ := h hxy
  refine ⟨m, ?_, hl⟩
  rcases e with ⟨e, hlt⟩ | ⟨e, hlt⟩
  · exact Or.inl ⟨e, hx, fun h ↦ hmin y hy ((mem_singleton_iff.mp h) ▸ hlt)⟩
  · exact Or.inr ⟨e, hy, fun h ↦ hmin x hx ((mem_singleton_iff.mp h) ▸ hlt)⟩

end Erdos111
