module

import Solution

open Filter Asymptotics Cardinal SimpleGraph Set

example :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ => (G.maxSubgraphEdgeDistToBipartite n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := Erdos111.erdos_111.variants.one_add_eps

example (F : ℕ → ℕ) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ k n : ℕ, n ≤ F k → G.maxSubgraphEdgeDistToBipartite n ≤ k * (n - 1) :=
  Erdos111.slow_profile F

example (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, G.maxSubgraphEdgeDistToBipartite n ≤ (n - 1) * g n :=
  Erdos111.arbitrarily_slow g hg

#print axioms Erdos111.slow_profile
#print axioms Erdos111.arbitrarily_slow
#print axioms Erdos111.erdos_111.variants.one_add_eps

example (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, 0 < n → Erdos111.hG G n ≤ (n - 1) * g n :=
  Erdos111.arbitrarily_slow_induced g hg

#print axioms Erdos111.hG_eq_maxSubgraphEdgeDistToBipartite
#print axioms Erdos111.arbitrarily_slow_induced

example (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, 0 < n →
        (G.maxSubgraphEdgeDistToBipartite n : ℝ) < (n : ℝ) ^ (1 + ε) ∧
        (Erdos111.hG G n : ℝ) < (n : ℝ) ^ (1 + ε) :=
  Erdos111.strict_power_bound ε hε

#print axioms Erdos111.strict_power_bound

example (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ A : G.Subgraph, A.verts.Finite → 0 < A.verts.ncard →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
          (E.ncard : ℝ) < (A.verts.ncard : ℝ) ^ (1 + ε) ∧
          (A.deleteEdges E).coe.IsBipartite := Erdos111.strict_edge_deletion ε hε

#print axioms Erdos111.strict_edge_deletion

-- The other four statements of Formal Conjectures at 374e25f.
open Erdos111

example :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      Filter.Tendsto (fun n : ℕ => (hG G n : ℝ) / n) Filter.atTop Filter.atTop :=
  Erdos111.erdos_111

#print axioms Erdos111.erdos_111

example :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop, c * n ≤ hG G n :=
  Erdos111.erdos_111.variants.lower_bound

#print axioms Erdos111.erdos_111.variants.lower_bound

example :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  Erdos111.erdos_111.variants.upper_bound_existence

#print axioms Erdos111.erdos_111.variants.upper_bound_existence

example :
    ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
        (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) :=
  Erdos111.erdos_111.variants.erdos_conjecture

#print axioms Erdos111.erdos_111.variants.erdos_conjecture

-- All finite subgraphs, with the deletion set exposed in the type.
example (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), IsEmpty (G.Coloring ℕ) ∧
      ∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
          E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.IsBipartite) ↔
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop := Erdos111.exact_budget f

example (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
          E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.IsBipartite) ↔
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop := Erdos111.exact_budget_aleph_one f

example (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, 0 < n → hG G n ≤ f n) ↔
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop := Erdos111.exact_budget_induced f

#print axioms Erdos111.plasma_chromatic
#print axioms Erdos111.plasma_cost
#print axioms Erdos111.plasma_max
#print axioms Erdos111.no_countable_coloring
#print axioms Erdos111.tendsto_of_uncountable
#print axioms Erdos111.allowsBudget_iff
#print axioms Erdos111.realize_budget
#print axioms Erdos111.exact_budget
#print axioms Erdos111.exact_budget_aleph_one
#print axioms Erdos111.exact_budget_induced
