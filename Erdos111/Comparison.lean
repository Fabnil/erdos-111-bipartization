/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Definitions

/-!
# Comparison of the two edge-deletion conventions

The two definitions below are from FormalConjectures/ErdosProblems/111.lean,
commit 374e25f372e307c1ba4b994f8cceec6167619b39. We compare spanning
bipartite subgraphs on a subtype with edge deletions in the ambient graph.
-/

@[expose] public section

open SimpleGraph Set

namespace Erdos111

/-- The **bipartite distance** of a finite simple graph `G`: the minimum number of edges
that must be deleted from `G` to make it bipartite.

Formally, this is the infimum of `Set.ncard (G.edgeSet \ H.edgeSet)` over all spanning
subgraphs `H ≤ G` (as relations on the same vertex set) such that `H` is bipartite. -/
noncomputable def bipartiteDistance {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    Set.ncard (G.edgeSet \ H.edgeSet) = k}

/-- The function $h_G(n)$: for a graph $G$ on vertex type $V$, `hG G n` is the supremum over
all sets $S \subseteq V$ with $|S| = n$ of the bipartite distance of the induced subgraph on $S$.

This captures the problem's notion: "any subgraph of $G$ on $n$ vertices can be made bipartite
after deleting at most $h_G(n)$ edges." -/
noncomputable def hG {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}

variable {V : Type} {G : SimpleGraph V}

/-- Every finite subgraph has a bipartite spanning subgraph attaining the distance. -/
private theorem optimum (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeSet \ H.edgeSet).ncard = bipartiteDistance G := by
  unfold bipartiteDistance
  exact Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    (G.edgeSet \ H.edgeSet).ncard = k}) ⟨_, ⊥, bot_le, IsBipartite.bot V, rfl⟩

private theorem distance_mono [Finite V] {H : SimpleGraph V} (h : G ≤ H) :
    bipartiteDistance G ≤ bipartiteDistance H := by
  obtain ⟨B, _, hb, he⟩ := optimum H
  have hs : G.edgeSet \ (G ⊓ B).edgeSet ⊆ H.edgeSet \ B.edgeSet := by
    rintro ⟨x, y⟩ ⟨e, ne⟩
    exact ⟨h e, fun eb ↦ ne ⟨e, eb⟩⟩
  rw [← he]
  refine le_trans ?_ (ncard_le_ncard hs)
  unfold bipartiteDistance
  exact Nat.sInf_le ⟨G ⊓ B, inf_le_left, Colorable.mono_left inf_le_right hb, rfl⟩

private theorem distance_le_square [Finite V] (G : SimpleGraph V) :
    bipartiteDistance G ≤ Nat.card V * Nat.card V := by
  obtain ⟨B, _, _, he⟩ := optimum G
  rw [← he, ← Nat.card_prod]
  exact (ncard_le_card _).trans (Nat.card_le_card_of_surjective _ Sym2.mk_surjective)

/-- The costs agree when a subgraph is viewed as a graph on its own vertices. -/
theorem distance_eq_coe (A : G.Subgraph) (ha : A.verts.Finite) :
    minEdgeDistToBipartite A = bipartiteDistance A.coe := by
  let : Finite A.verts := ha.to_subtype
  let f : Sym2 A.verts → Sym2 V := Sym2.map Subtype.val
  have hf : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have hfinite : A.edgeSet.Finite := by
    rw [← A.image_coe_edgeSet_coe]
    exact (Set.toFinite _).image _
  have hex : ∃ k ∈ edgeDistancesToBipartite A, k ≤ bipartiteDistance A.coe := by
    obtain ⟨B, _, hb, he⟩ := optimum A.coe
    let E := f '' (A.coe.edgeSet \ B.edgeSet)
    have hE : E ⊆ A.edgeSet := by
      rw [← A.image_coe_edgeSet_coe]
      exact Set.image_mono sdiff_subset
    have hle : (A.deleteEdges E).coe ≤ B := by
      intro x y hxy
      rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hxy
      by_contra hn
      exact hxy.2 ⟨s(x, y), ⟨hxy.1, hn⟩, rfl⟩
    refine ⟨E.ncard, ⟨E, hE, Colorable.mono_left hle hb, rfl⟩, ?_⟩
    rw [← he]
    exact ncard_image_le
  obtain ⟨k, hk, hle⟩ := hex
  apply le_antisymm ((Nat.sInf_le hk).trans hle)
  obtain ⟨E, hE, hb, he⟩ := Nat.sInf_mem (s := edgeDistancesToBipartite A) ⟨k, hk⟩
  let B : SimpleGraph A.verts := (A.deleteEdges E).coe
  have hle' : B ≤ A.coe := fun _ _ e ↦ e.1
  have hm : ∀ e ∈ A.coe.edgeSet \ B.edgeSet, f e ∈ E := by
    rintro ⟨x, y⟩ ⟨hxy, hn⟩
    by_contra h
    exact hn ⟨hxy, h⟩
  have hcard := ncard_le_ncard_of_injOn f hm hf.injOn (hfinite.subset hE)
  rw [← he]
  refine le_trans ?_ hcard
  unfold bipartiteDistance
  exact Nat.sInf_le ⟨B, hle', hb, rfl⟩

private theorem costs_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n * n, ?_⟩
  rintro _ ⟨A, hA, ha, rfl⟩
  let : Finite A.verts := ha.to_subtype
  rw [distance_eq_coe A ha]
  simpa only [Nat.card_coe_set_eq, hA] using distance_le_square A.coe

/-- Realize the profile bound by an actual finite edge set of the given subgraph. -/
theorem exists_deletion (A : G.Subgraph) (ha : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
      E.ncard ≤ G.maxSubgraphEdgeDistToBipartite A.verts.ncard ∧
      (A.deleteEdges E).coe.IsBipartite := by
  let : Finite A.verts := ha.to_subtype
  have he : A.edgeSet.Finite := by
    rw [← A.image_coe_edgeSet_coe]
    exact (Set.toFinite _).image _
  have ht : (edgeDistancesToBipartite A).Nonempty := by
    refine ⟨_, A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    intro x y hxy
    rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hxy
    exact (hxy.2 (Subgraph.mem_edgeSet.mpr hxy.1)).elim
  obtain ⟨E, hE, hb, hcard⟩ := Nat.sInf_mem ht
  refine ⟨E, hE, he.subset hE, ?_, hb⟩
  rw [hcard]
  exact le_csSup (costs_bounded G _) ⟨A, rfl, ha, rfl⟩

/-- For positive n the supremum over arbitrary n-vertex subgraphs is already
attained among induced subgraphs whenever the vertex sets exist. Positivity
excludes infinite sets, whose natural cardinality in Lean is zero. -/
theorem hG_eq_maxSubgraphEdgeDistToBipartite (G : SimpleGraph V) (n : ℕ) (hn : 0 < n) :
    hG G n = G.maxSubgraphEdgeDistToBipartite n := by
  have b₁ : BddAbove {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k} := by
    refine ⟨n * n, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    let : Finite S := (finite_of_ncard_ne_zero (hS.symm ▸ hn.ne')).to_subtype
    simpa only [Nat.card_coe_set_eq, hS] using distance_le_square (G.induce S)
  unfold hG maxSubgraphEdgeDistToBipartite
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨S, hS, rfl⟩
    have hf : S.Finite := finite_of_ncard_ne_zero (by omega)
    rw [induce_eq_coe_induce_top]
    apply (distance_eq_coe ((⊤ : G.Subgraph).induce S) hf).symm.le.trans
    exact le_csSup (costs_bounded G n) ⟨(⊤ : G.Subgraph).induce S, hS, hf, rfl⟩
  · apply csSup_le'
    rintro _ ⟨A, hA, ha, rfl⟩
    let : Finite A.verts := ha.to_subtype
    rw [distance_eq_coe A ha]
    have hle : A.coe ≤ G.induce A.verts := fun _ _ e ↦ A.adj_sub e
    exact (distance_mono hle).trans (le_csSup b₁ ⟨A.verts, hA, rfl⟩)

end Erdos111
