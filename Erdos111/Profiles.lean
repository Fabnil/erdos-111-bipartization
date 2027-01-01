module

public import Erdos111.Original
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Finite witnesses for an exact bipartization profile

At order zero we use actual finite subgraphs. Tests on ordered lists of distinct
vertices are equivalent to taking a maximum over all subgraphs.
-/

@[expose] public section

open SimpleGraph Set Function Filter Cardinal

namespace Erdos111.Profile

variable {V W U : Type}

local notation "b" => Erdos111.bipartiteDistance

theorem optimum (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeSet \ H.edgeSet).ncard = b G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    (G.edgeSet \ H.edgeSet).ncard = k}) ⟨_, ⊥, bot_le, IsBipartite.bot V, rfl⟩

theorem cost_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (i : V → W)
    (hi : Injective i) (hadj : ∀ ⦃x y⦄, G.Adj x y → H.Adj (i x) (i y)) :
    b G ≤ b H := by
  obtain ⟨B, _, ⟨c⟩, h⟩ := optimum H
  let D := G ⊓ B.comap i
  have hD : D.IsBipartite := ⟨Coloring.mk (fun v => c (i v)) (fun he => c.valid he.2)⟩
  rw [← h]
  apply le_trans (Nat.sInf_le (s := {k | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsBipartite ∧
    (G.edgeSet \ T.edgeSet).ncard = k}) ⟨D, inf_le_left, hD, rfl⟩)
  apply ncard_le_ncard_of_injOn (Sym2.map i) _ (Sym2.map.injective hi).injOn
  rintro ⟨x,y⟩ ⟨he, hn⟩
  exact ⟨hadj he, fun hB => hn ⟨he, hB⟩⟩

theorem cost_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (i : V ≃ W) (hadj : ∀ x y, G.Adj x y ↔ H.Adj (i x) (i y)) : b G = b H := by
  apply le_antisymm (cost_le i i.injective fun {x y} => (hadj x y).mp)
  apply cost_le i.symm i.symm.injective
  intro x y he
  exact (hadj _ _).mpr (by simpa using he)

theorem cost_reindex [Finite U] [Finite V] (G : SimpleGraph W) (a : V → W)
    (i : U ≃ V) : b (G.comap (a ∘ i)) = b (G.comap a) :=
  cost_congr i (fun _ _ => Iff.rfl)

theorem profile_bound (G : SimpleGraph V) (n : ℕ) :
    BddAbove (subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n * n, ?_⟩
  rintro _ ⟨A, ha, hf, rfl⟩
  let : Finite A.verts := hf.to_subtype
  obtain ⟨B, _, _, hB⟩ := optimum A.coe
  rw [distance_eq_coe A hf, ← hB]
  have hu := Nat.card_le_card_of_surjective _ (Sym2.mk_surjective (α := A.verts))
  rw [Nat.card_prod, Nat.card_coe_set_eq, ha] at hu
  exact (ncard_le_card _).trans hu

/-- Test the maximum on any injective list, with arbitrary finite index type. -/
theorem cost_le_profile [Finite U] (G : SimpleGraph V) (i : U → V) (hi : Injective i) :
    b (G.comap i) ≤ G.maxSubgraphEdgeDistToBipartite (Nat.card U) := by
  let S := Set.range i
  have hS : S.Finite := finite_range i
  let A : G.Subgraph := (⊤ : G.Subgraph).induce S
  let : Finite S := hS.to_subtype
  have he : b (G.comap i) ≤ b (G.induce S) :=
    cost_le (rangeFactorization i) (rangeFactorization_injective.mpr hi) (fun {_ _} h => h)
  rw [induce_eq_coe_induce_top] at he
  change b (G.comap i) ≤ b A.coe at he
  rw [← distance_eq_coe A (show A.verts.Finite from hS)] at he
  exact he.trans (le_csSup (profile_bound G _) ⟨A, ncard_range_of_injective hi, hS, rfl⟩)

theorem profile_le (G : SimpleGraph V) (n k : ℕ)
    (h : ∀ i : Fin n → V, Injective i → b (G.comap i) ≤ k) :
    G.maxSubgraphEdgeDistToBipartite n ≤ k := by
  apply csSup_le'
  rintro _ ⟨A, ha, hf, rfl⟩
  let : Finite A.verts := hf.to_subtype
  let e : Fin n ≃ A.verts := (Finite.equivFinOfCardEq
    ((Nat.card_coe_set_eq A.verts).trans ha)).symm
  have he := h (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
  rw [cost_reindex] at he
  rw [distance_eq_coe A hf]
  exact (cost_le (G := A.coe) (H := G.comap (Subtype.val : A.verts → V)) id injective_id
    (fun {_ _} hadj => A.adj_sub hadj)).trans he

theorem attain (G : SimpleGraph V) (n : ℕ) (i : Fin n → V) (hi : Injective i) :
    ∃ j : Fin n → V, Injective j ∧
      b (G.comap j) = G.maxSubgraphEdgeDistToBipartite n := by
  have hn : (subgraphEdgeDistsToBipartite G n).Nonempty :=
    ⟨_, (⊤ : G.Subgraph).induce (range i),
      (ncard_range_of_injective hi).trans (Nat.card_fin n), finite_range i, rfl⟩
  obtain ⟨A, ha, hf, he⟩ := Nat.sSup_mem hn (profile_bound G n)
  let : Finite A.verts := hf.to_subtype
  let e : Fin n ≃ A.verts := (Finite.equivFinOfCardEq
    ((Nat.card_coe_set_eq A.verts).trans ha)).symm
  have hj := Subtype.val_injective.comp e.injective
  refine ⟨Subtype.val ∘ e, hj, le_antisymm ?_ ?_⟩
  · simpa only [Nat.card_fin] using cost_le_profile G _ hj
  · change minEdgeDistToBipartite A = G.maxSubgraphEdgeDistToBipartite n at he
    rw [← he, distance_eq_coe A hf, cost_reindex]
    exact cost_le id injective_id (fun {_ _} h => A.adj_sub h)

theorem attained [Infinite V] (G : SimpleGraph V) (n : ℕ) :
    ∃ j : Fin n → V, Injective j ∧
      b (G.comap j) = G.maxSubgraphEdgeDistToBipartite n :=
  attain G n (Infinite.natEmbedding V ∘ Fin.val)
    ((Infinite.natEmbedding V).injective.comp Fin.val_injective)

/-- A bounded finite test for each initial segment, including the empty one. -/
def FinitePrefixes (f : ℕ → ℕ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ k ≤ ∑ m ∈ Finset.range (N + 1), m ∧
    ∃ G : SimpleGraph (Fin k), ∀ m : ℕ, m ≤ N → G.maxSubgraphEdgeDistToBipartite m = f m

theorem cost_at_most {G B : SimpleGraph V} (hle : B ≤ G) (hc : B.IsBipartite) :
    b G ≤ (G.edgeSet \ B.edgeSet).ncard :=
  Nat.sInf_le (s := {k | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsBipartite ∧
    (G.edgeSet \ T.edgeSet).ncard = k}) ⟨B, hle, hc, rfl⟩

theorem erased_sum [Finite V] [Finite W] (G B : SimpleGraph V) (H D : SimpleGraph W) :
    ((G ⊕g H).edgeSet \ (B ⊕g D).edgeSet).ncard =
      (G.edgeSet \ B.edgeSet).ncard + (H.edgeSet \ D.edgeSet).ncard := by
  have hh : (G ⊕g H) \ (B ⊕g D) = (G \ B) ⊕g (H \ D) := by
    ext x y
    cases x <;> cases y <;> simp
  rw [← edgeSet_sdiff, ← edgeSet_sdiff, ← edgeSet_sdiff, hh,
    ← Nat.card_coe_set_eq, Nat.card_congr (edgeSetSumEquiv (G := G \ B) (H := H \ D)),
    Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq]

theorem cost_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    b (G ⊕g H) = b G + b H := by
  apply le_antisymm
  · obtain ⟨B, hB, ⟨c⟩, h⟩ := optimum G
    obtain ⟨D, hD, ⟨d⟩, k⟩ := optimum H
    rw [← h, ← k, ← erased_sum]
    apply cost_at_most _ ⟨c.sum d⟩
    intro x y he
    cases x <;> cases y <;> simp at he ⊢
    · exact hB he
    · exact hD he
  · obtain ⟨Q, hQ, hc, h⟩ := optimum (G ⊕g H)
    let B := Q.comap (Sum.inl : V → V ⊕ W)
    let D := Q.comap (Sum.inr : W → V ⊕ W)
    have hB : B ≤ G := fun {_ _} he => sum_adj_inl.mp (hQ he)
    have hD : D ≤ H := fun {_ _} he => sum_adj_inr.mp (hQ he)
    have heq : Q = B ⊕g D := by
      ext x y
      cases x <;> cases y <;> simp [B, D]
      · exact fun he => not_adj_sum_inl_inr _ _ (hQ he)
      · exact fun he => not_adj_sum_inl_inr _ _ (hQ he.symm)
    rw [heq] at h hc
    rw [← h, erased_sum]
    exact Nat.add_le_add (cost_at_most hB hc.of_sum_left) (cost_at_most hD hc.of_sum_right)

end Erdos111.Profile
