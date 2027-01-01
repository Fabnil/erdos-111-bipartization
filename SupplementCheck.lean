module

import Solution

/-!
# Independent statement checks for the supplement

The two profile checks expand both conditions. The historical statements
quantify over actual subgraphs and deletion sets.
-/

open SimpleGraph Set Cardinal Filter

example :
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
  Erdos111.erdos_1981_VII

example (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), ℵ_ 1 ≤ G.chromaticCardinal ∧
      ∀ n, G.maxSubgraphEdgeDistToBipartite n = f n) ↔
    (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ k ≤ ∑ m ∈ Finset.range (N + 1), m ∧
      ∃ H : SimpleGraph (Fin k), ∀ r : ℕ, r ≤ N → H.maxSubgraphEdgeDistToBipartite r = f r) ∧
    Tendsto (fun n : ℕ =>
      ((sInf (Set.range (fun m : ℕ => f (m + n) - f m)) : ℕ) : ℝ) / n) atTop atTop :=
  Erdos111.Profile.exact_profile f

example (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n, G.maxSubgraphEdgeDistToBipartite n = f n) ↔
    (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ k ≤ ∑ m ∈ Finset.range (N + 1), m ∧
      ∃ H : SimpleGraph (Fin k), ∀ r : ℕ, r ≤ N → H.maxSubgraphEdgeDistToBipartite r = f r) ∧
    Tendsto (fun n : ℕ =>
      ((sInf (Set.range (fun m : ℕ => f (m + n) - f m)) : ℕ) : ℝ) / n) atTop atTop :=
  Erdos111.Profile.exact_profile_aleph_one f

example (V : Type) (G : SimpleGraph V) (hg : ℵ_ 1 ≤ G.chromaticCardinal) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = n ∧
        A.coe.Colorable 4 ∧ ¬ A.coe.Colorable 3 ∧
        ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
          (A.deleteEdges E).coe.IsBipartite → C * n < (E.ncard : ℝ) :=
  Erdos111.erdos_1985_four hg C

example (V : Type) (G : SimpleGraph V) (hg : ℵ_ 1 ≤ G.chromaticCardinal) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = n ∧
        A.coe.Colorable 3 ∧ ¬ A.coe.Colorable 2 ∧
        ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
          (A.deleteEdges E).coe.IsBipartite → C * n < (E.ncard : ℝ) :=
  Erdos111.erdos_1985_three hg C

#print axioms Erdos111.aleph_one_le_iff_no_coloring
#print axioms Erdos111.large_subgraph
#print axioms Erdos111.erdos_1981_VII
#print axioms Erdos111.Profile.cost_sum
#print axioms Erdos111.Profile.attained
#print axioms Erdos111.Profile.finite_prefixes
#print axioms Erdos111.Profile.countable_model
#print axioms Erdos111.Profile.lower_model
#print axioms Erdos111.Profile.uniform_growth
#print axioms Erdos111.Profile.sum_profile_le
#print axioms Erdos111.Profile.realize
#print axioms Erdos111.Profile.exact_profile
#print axioms Erdos111.Profile.exact_profile_aleph_one
#print axioms Erdos111.exists_induced_four_of_uncountable
#print axioms Erdos111.exists_four_colorable_half
#print axioms Erdos111.exists_three_colorable_quarter
#print axioms Erdos111.erdos_1985_four
#print axioms Erdos111.erdos_1985_three

-- Every subset of the edges of a finite subgraph is finite.
private theorem finite_omissions {V : Type} {G : SimpleGraph V} (A : G.Subgraph)
    (hf : A.verts.Finite) {E : Set (Sym2 V)} (he : E ⊆ A.edgeSet) : E.Finite := by
  apply hf.sym2.subset
  rintro ⟨x, y⟩ hxy
  have ha : A.Adj x y := he hxy
  exact ⟨A.edge_vert ha, A.edge_vert ha.symm⟩

-- Read "cannot be made bipartite by omitting c m edges" as failure of every
-- deletion of at most c m edges, without any integrality assumption on c m.
example (V : Type) (G : SimpleGraph V) (hg : ℵ_ 1 ≤ G.chromaticCardinal) (c : ℝ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < m ∧
      ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = m ∧
        ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → (E.ncard : ℝ) ≤ c * m →
          ¬ (A.deleteEdges E).coe.IsBipartite := by
  apply eventually_atTop.mp
  filter_upwards [Erdos111.large_subgraph hg c] with m hm
  obtain ⟨hp, A, hf, hs, hbad⟩ := hm
  exact ⟨hp, A, hf, hs, fun E hE hb hc =>
    (hbad E hE (finite_omissions A hf hE) hc).not_ge hb⟩

-- In the upper bound, choose G before m, and E after the subgraph.
example (ε : ℝ) (he : 0 < ε) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ m : ℕ, 0 < m → ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard = m →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
          (E.ncard : ℝ) < (m : ℝ) ^ (1 + ε) ∧ (A.deleteEdges E).coe.IsBipartite := by
  obtain ⟨V, G, hG, h⟩ := Erdos111.strict_edge_deletion ε he
  refine ⟨V, G, hG, ?_⟩
  rintro _ hp A hf rfl
  exact h A hf hp

-- No graph can satisfy the strict inequality at the empty order.
example (V : Type) (ε : ℝ) (he : 0 < ε) (E : Set (Sym2 V)) :
    ¬ (E.ncard : ℝ) < (0 : ℝ) ^ (1 + ε) := by
  rw [Real.zero_rpow (by positivity : (1 : ℝ) + ε ≠ 0)]
  exact not_lt.mpr (Nat.cast_nonneg _)

example :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard = n →
          ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
            (E.ncard : ℝ) < (n : ℝ) ^ (1 + ε) ∧ (A.deleteEdges E).coe.IsBipartite :=
  Erdos111.common_graph_eventually

example (V : Type) (G : SimpleGraph V) (hG : ℵ_ 1 ≤ G.chromaticCardinal) :
    ¬ ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard = n →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
          (E.ncard : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧ (A.deleteEdges E).coe.IsBipartite := by
  rintro ⟨N, h⟩
  obtain ⟨n, hn, hp, ε, he, A, hf, ha, hbad⟩ := Erdos111.no_common_threshold hG N
  obtain ⟨E, hE, hfin, hb, hc⟩ := h ε he n hn hp A hf ha
  exact (hbad E hE hfin hc).not_ge hb

-- The color conditions specify the exact finite chromatic numbers.
example {V : Type} (G : SimpleGraph V) :
    G.chromaticNumber = 4 ↔ G.Colorable 4 ∧ ¬ G.Colorable 3 := by
  have h := (chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := 3))
  norm_num at h
  exact h

example {V : Type} (G : SimpleGraph V) :
    G.chromaticNumber = 3 ↔ G.Colorable 3 ∧ ¬ G.Colorable 2 := by
  have h := (chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := 2))
  norm_num at h
  exact h

#print axioms Erdos111.common_graph_eventually
#print axioms Erdos111.no_common_threshold

-- The threshold in the lower bound really can depend on the graph.
example (N : ℕ) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, n ≤ N → G.maxSubgraphEdgeDistToBipartite n = 0 := by
  obtain ⟨V, G, hc, h⟩ := Erdos111.slow_profile (fun _ => N)
  refine ⟨V, G, hc, fun n hn => ?_⟩
  simpa using h 0 n hn
