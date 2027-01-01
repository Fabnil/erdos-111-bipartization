module

public import Erdos111.Asymptotics
public import Erdos111.Blocks
public import Erdos111.Bounds
public import Erdos111.Comparison
public import Erdos111.Histories
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Arbitrarily slow superlinear bipartization cost

Combine the block selection principle with the graph of histories and the
edge count for the early levels. This uses the idea of Claim 4.1 of
C. Lambie-Hanson, "On the growth rate of chromatic numbers of finite
subgraphs", arXiv:1902.08177. The consequence for edge deletion was noted
in the Plasma AI research notes on Erdős Problem 111.
-/

@[expose] public section

open Filter Cardinal SimpleGraph

namespace Erdos111

/-- The graph can meet any prescribed sequence of finite size thresholds. -/
theorem slow_profile (F : ℕ → ℕ) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ k n : ℕ, n ≤ F k → G.maxSubgraphEdgeDistToBipartite n ≤ k * (n - 1) := by
  let B (k : ℕ) := (Finset.range (k + 1)).sup F
  have hB : Monotone B := fun _ _ h =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  have hFB (k : ℕ) : F k ≤ B k := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k))
  obtain ⟨V, G, hG, t, p, q, hq, h⟩ :=
    histories_sparse B (Diagonal.readBlock B) (Diagonal.monochromatic B hB)
  exact ⟨V, G, hG, fun k n hn => distance_bound_pred G B t p q hq h k n (hn.trans (hFB k))⟩

/-- Every function tending to infinity can be used, even if not monotone. -/
theorem arbitrarily_slow (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, G.maxSubgraphEdgeDistToBipartite n ≤ (n - 1) * g n := by
  choose F hF using fun k : ℕ => eventually_atTop.1 (hg.eventually (eventually_gt_atTop k))
  obtain ⟨V, G, hG, h⟩ := slow_profile F
  refine ⟨V, G, hG, fun n => ?_⟩
  rw [Nat.mul_comm]
  exact h (g n) n (le_of_not_gt (fun hn => (lt_irrefl (g n)) (hF (g n) n hn.le)))

/-- The same bound for the induced-subgraph convention of the main problem.
Positive size excludes infinite sets of `Set.ncard` zero in the definition of `hG`. -/
theorem arbitrarily_slow_induced (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, 0 < n → hG G n ≤ (n - 1) * g n := by
  obtain ⟨V, G, hG', h⟩ := arbitrarily_slow g hg
  refine ⟨V, G, hG', fun n hn => ?_⟩
  rw [hG_eq_maxSubgraphEdgeDistToBipartite G n hn]
  exact h n

/-- Erdős's original strict bound with leading constant one, at every positive
order, for each fixed positive exponent. Both definitions hold for the same graph. -/
theorem strict_power_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, 0 < n →
        (G.maxSubgraphEdgeDistToBipartite n : ℝ) < (n : ℝ) ^ (1 + ε) ∧
        (hG G n : ℝ) < (n : ℝ) ^ (1 + ε) := by
  let g (n : ℕ) := ⌊(n : ℝ) ^ ε⌋₊
  have hg : Tendsto g atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
  obtain ⟨V, G, hG', h⟩ := arbitrarily_slow g hg
  refine ⟨V, G, hG', fun n hn => ?_⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hG_eq_maxSubgraphEdgeDistToBipartite G n hn, and_self]
  calc
    _ ≤ ((n - 1 : ℕ) : ℝ) * (g n : ℝ) := by exact_mod_cast h n
    _ ≤ ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hpos.le ε)) (by positivity)
    _ < (n : ℝ) * (n : ℝ) ^ ε :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (show n - 1 < n by omega))
        (Real.rpow_pos_of_pos hpos ε)
    _ = (n : ℝ) ^ (1 + ε) := by rw [Real.rpow_add hpos, Real.rpow_one]

/-- The strict assertion in §VII of Erdős (1981), with explicit edge deletions. -/
theorem strict_edge_deletion (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ A : G.Subgraph, A.verts.Finite → 0 < A.verts.ncard →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
          (E.ncard : ℝ) < (A.verts.ncard : ℝ) ^ (1 + ε) ∧
          (A.deleteEdges E).coe.IsBipartite := by
  obtain ⟨V, G, hc, h⟩ := strict_power_bound ε hε
  refine ⟨V, G, hc, fun A ha hn => ?_⟩
  obtain ⟨E, he, hf, hsize, hb⟩ := exists_deletion A ha
  exact ⟨E, he, hf, (Nat.cast_le.mpr hsize).trans_lt (h _ hn).1, hb⟩

end Erdos111
