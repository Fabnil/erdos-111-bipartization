module

public import Erdos111.Characterization

/-!
# Preserving bipartization cost with few colors

For the variant in P. Erdős, "Problems and results on chromatic numbers
in finite and infinite graphs" (1985), p. 210. Start with a maximum cut.
A second binary partition separates at least half of the remaining edges.
Splitting just one side of the first cut gives the three-color variant.
-/

@[expose] public section

open SimpleGraph Set

namespace Erdos111

variable {V : Type*}

namespace Cuts

/-- Keep precisely those edges which are separated by the vertex labels. -/
private def separated {α : Type*} (G : SimpleGraph V) (c : V → α) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem separated_colorable {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) :
    (separated G c).Colorable k :=
  ⟨Coloring.mk c (fun h => h.2)⟩

private theorem separated_le {α : Type*} (G : SimpleGraph V) (c : V → α) :
    separated G c ≤ G := fun _ _ h => h.1

private theorem attained (G : SimpleGraph V) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧
      (G.edgeSet \ B.edgeSet).ncard = bipartiteDistance G := by
  exact Nat.sInf_mem (s := {k : ℕ | ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧
    (G.edgeSet \ B.edgeSet).ncard = k}) ⟨_, ⊥, bot_le, IsBipartite.bot V, rfl⟩

private noncomputable def missed (H : SimpleGraph V) (e : Sym2 V) : ℕ := by
  classical
  exact if e ∉ H.edgeSet then 1 else 0

private theorem missed_pair {α : Type*} [DecidableEq α] {G : SimpleGraph V} {x y : V}
    (h : G.Adj x y) (c : V → α) :
    missed (separated G c) s(x, y) = if c x = c y then 1 else 0 := by
  classical
  simp [missed, separated, h]

private def four (i : Fin 2) (b : Bool) : Fin 4 :=
  finProdFinEquiv (n := 2) (i, if b then 1 else 0)

private def three (side i : Fin 2) (b : Bool) : Fin 3 :=
  if i = side then 2 else if b then 1 else 0

private theorem four_count (i j : Fin 2) (a b : Bool) :
    (if four i a = four j b then 1 else 0) +
      (if four i (!a) = four j b then 1 else 0) = if i = j then 1 else 0 := by
  revert i j a b
  decide

private theorem three_count (i j : Fin 2) (a b : Bool) :
    (if three 0 i a = three 0 j b then 1 else 0) +
      (if three 1 i a = three 1 j b then 1 else 0) =
    (if i = j then 1 else 0) + (if four i a = four j b then 1 else 0) := by
  revert i j a b
  decide

private def flip [DecidableEq V] (x : V) : Equiv.Perm (V → Bool) :=
  let f := fun (d : V → Bool) (v : V) => if v = x then !(d v) else d v
  have hf : Function.Involutive f := by
    intro d
    funext v
    by_cases h : v = x <;> simp [f, h]
  ⟨f, f, hf, hf⟩

/-- Flipping the second bit at exactly one endpoint interchanges agreement
and disagreement on an edge that survived the first partition. -/
private theorem flip_count [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : V → Fin 2) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (∑ d : V → Bool, 2 * missed (separated G (fun v => four (c v) (d v))) e) =
      ∑ _d : V → Bool, missed (separated G c) e := by
  obtain ⟨x, y⟩ := e
  have h : G.Adj x y := he
  let f (d : V → Bool) := missed (separated G (fun v => four (c v) (d v))) s(x, y)
  have hf : (∑ d, f (flip x d)) = ∑ d, f d := Equiv.sum_comp (flip x) f
  calc
    _ = (∑ d, f d) + ∑ d, f (flip x d) := by
      rw [hf, ← Finset.sum_add_distrib]
      simp only [two_mul, f]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      simp only [f, missed_pair h]
      simpa [flip, h.ne.symm] using four_count (c x) (c y) (d x) (d y)

variable [Finite V]

private theorem cost_sum (G H : SimpleGraph V) :
    (G.edgeSet \ H.edgeSet).ncard =
      ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, missed H e := by
  classical
  let s := (Set.toFinite G.edgeSet).toFinset
  have h : (Set.toFinite (G.edgeSet \ H.edgeSet)).toFinset =
      s.filter (fun e => e ∉ H.edgeSet) := by
    ext e
    simp [s]
  rw [ncard_eq_toFinset_card _ (Set.toFinite _), h, Finset.card_filter]
  rfl

private theorem maximum_cut (G : SimpleGraph V) :
    ∃ c : V → Fin 2, (G.edgeSet \ (separated G c).edgeSet).ncard ≤ bipartiteDistance G := by
  obtain ⟨B, hB, ⟨c⟩, h⟩ := attained G
  refine ⟨c, ?_⟩
  rw [← h]
  refine ncard_le_ncard ?_
  rintro ⟨x, y⟩ ⟨he, hn⟩
  exact ⟨he, fun hb => hn ⟨hB hb, c.valid hb⟩⟩

private theorem refine_cut (G : SimpleGraph V) (c : V → Fin 2) :
    ∃ d : V → Bool,
      2 * (G.edgeSet \ (separated G (fun v => four (c v) (d v))).edgeSet).ncard ≤
        (G.edgeSet \ (separated G c).edgeSet).ncard := by
  classical
  let := Fintype.ofFinite V
  let f (d : V → Bool) :=
    2 * (G.edgeSet \ (separated G (fun v => four (c v) (d v))).edgeSet).ncard
  let g (_ : V → Bool) := (G.edgeSet \ (separated G c).edgeSet).ncard
  have h : ∑ d, f d ≤ ∑ d, g d := by
    simp only [f, g, cost_sum, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    apply le_of_eq
    exact Finset.sum_congr rfl fun e he => flip_count c e (Set.Finite.mem_toFinset _ |>.mp he)
  obtain ⟨d, _, hd⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨d, hd⟩

private theorem distance_le (G H : SimpleGraph V) (h : H ≤ G) :
    bipartiteDistance G ≤ (G.edgeSet \ H.edgeSet).ncard + bipartiteDistance H := by
  obtain ⟨B, hB, hb, hcost⟩ := attained H
  have hs : G.edgeSet \ B.edgeSet ⊆ (G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ B.edgeSet) := by
    rintro e ⟨he, hn⟩
    by_cases hm : e ∈ H.edgeSet
    · exact Or.inr ⟨hm, hn⟩
    · exact Or.inl ⟨he, hm⟩
  rw [← hcost]
  apply le_trans _ ((ncard_le_ncard hs).trans (ncard_union_le _ _))
  unfold bipartiteDistance
  exact Nat.sInf_le ⟨B, hB.trans h, hb, rfl⟩


/-- Adding up the losses when we split one side of a maximum cut at a
time counts the initial loss once and the remaining one once. -/
private theorem merge_count (G : SimpleGraph V) (c : V → Fin 2) (d : V → Bool) :
    (G.edgeSet \ (separated G (fun v => three 0 (c v) (d v))).edgeSet).ncard +
      (G.edgeSet \ (separated G (fun v => three 1 (c v) (d v))).edgeSet).ncard =
    (G.edgeSet \ (separated G c).edgeSet).ncard +
      (G.edgeSet \ (separated G (fun v => four (c v) (d v))).edgeSet).ncard := by
  simp only [cost_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e he => ?_)
  obtain ⟨x, y⟩ := e
  have h : G.Adj x y := (Set.Finite.mem_toFinset _).mp he
  simp only [missed_pair h]
  exact three_count (c x) (c y) (d x) (d y)

end Cuts

open Cuts

/-- A spanning four-colorable subgraph retains at least half the
edge-deletion distance to bipartiteness. -/
theorem exists_four_colorable_half [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable 4 ∧
      bipartiteDistance G ≤ 2 * bipartiteDistance H := by
  obtain ⟨c, hc⟩ := maximum_cut G
  obtain ⟨d, hd⟩ := refine_cut G c
  let a v := four (c v) (d v)
  refine ⟨separated G a, separated_le G a, separated_colorable G a, ?_⟩
  have h := Cuts.distance_le G (separated G a) (separated_le G a)
  dsimp only [a] at h ⊢
  omega

/-- One of the two ways to split just one side of a maximum cut
retains at least a quarter of the edge-deletion distance. -/
theorem exists_three_colorable_quarter [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable 3 ∧
      bipartiteDistance G ≤ 4 * bipartiteDistance H := by
  obtain ⟨c, hc⟩ := maximum_cut G
  obtain ⟨d, hd⟩ := refine_cut G c
  let a i v := three i (c v) (d v)
  have hm := merge_count G c d
  have hl (i) := Cuts.distance_le G (separated G (a i)) (separated_le G (a i))
  have h0 := hl 0
  have h1 := hl 1
  by_cases h : bipartiteDistance G ≤ 4 * bipartiteDistance (separated G (a 0))
  · exact ⟨_, separated_le G (a 0), separated_colorable G (a 0), h⟩
  · refine ⟨_, separated_le G (a 1), separated_colorable G (a 1), ?_⟩
    dsimp only [a] at h0 h1 h ⊢
    omega

end Erdos111
