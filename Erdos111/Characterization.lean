module

public import Erdos111.Upper
public import Erdos111.Plasma.FinalAssembly
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The exact threshold for deletion budgets

The lower direction uses the published proof by Plasma AI. The upper
direction uses the graph of histories from Erdos111/Upper.lean. Both directions
use the same finite subgraphs and actual finite sets of deleted edges.

The statement of erdos_111 is from Formal Conjectures, commit
374e25f372e307c1ba4b994f8cceec6167619b39, file
FormalConjectures/ErdosProblems/111.lean, copyright 2026
The Formal Conjectures Authors, Apache 2.0.
-/

@[expose] public section

open SimpleGraph Cardinal Filter

namespace Erdos111

variable {V : Type} {G : SimpleGraph V}

theorem plasma_chromatic (G : SimpleGraph V) :
    Plasma.chromaticCardinal G = G.chromaticCardinal := by
  apply congrArg sInf
  ext κ
  exact ⟨fun ⟨α, ha, hc⟩ => ⟨α, ha, hc⟩, fun ⟨α, ha, hc⟩ => ⟨α, ha, hc⟩⟩

theorem plasma_cost (A : G.Subgraph) :
    Plasma.bipartizationNumber A = minEdgeDistToBipartite A := by
  apply congrArg sInf
  ext k
  exact ⟨fun ⟨D, hd, hk, hb⟩ => ⟨D, hd, hb, hk⟩, fun ⟨D, hd, hb, hk⟩ => ⟨D, hd, hk, hb⟩⟩

theorem plasma_max (G : SimpleGraph V) (n : ℕ) :
    Plasma.h G n = G.maxSubgraphEdgeDistToBipartite n := by
  apply congrArg sSup
  ext k
  exact ⟨fun ⟨A, ha, hn, hk⟩ => ⟨A, hn, ha, (plasma_cost A).symm.trans hk⟩,
    fun ⟨A, hn, ha, hk⟩ => ⟨A, ha, hn, (plasma_cost A).trans hk⟩⟩

theorem no_countable_coloring (hc : G.chromaticCardinal = ℵ_ 1) : IsEmpty (G.Coloring ℕ) :=
  Plasma.isEmpty_coloring_of_chromaticCardinal ((plasma_chromatic G).trans hc)

/-- The lower bound in the all-subgraph convention, for arbitrary uncountable
chromatic number. -/
theorem tendsto_of_uncountable (G : SimpleGraph V) (hc : IsEmpty (G.Coloring ℕ)) :
    Tendsto (fun n : ℕ => (G.maxSubgraphEdgeDistToBipartite n : ℝ) / n) atTop atTop := by
  simpa only [plasma_max] using Plasma.tendsto_of_not_countably_colorable_proved G hc

/-- The main statement in Formal Conjectures, including its induced-subgraph convention. -/
theorem erdos_111 :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      Filter.Tendsto (fun n : ℕ => (hG G n : ℝ) / n) Filter.atTop Filter.atTop := by
  intro V G hc
  apply (tendsto_of_uncountable G (no_countable_coloring hc)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [hG_eq_maxSubgraphEdgeDistToBipartite G n hn]

/-- All finite subgraphs admit the prescribed deletion budget, including
the empty subgraph. No regularity assumption is imposed on the budget. -/
def AllowsBudget (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ A : G.Subgraph, A.verts.Finite →
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
      E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.IsBipartite

theorem allowsBudget_iff (G : SimpleGraph V) (f : ℕ → ℕ) :
    AllowsBudget G f ↔ ∀ n : ℕ, G.maxSubgraphEdgeDistToBipartite n ≤ f n := by
  constructor
  · intro h n
    apply csSup_le'
    rintro _ ⟨A, hn, ha, rfl⟩
    obtain ⟨E, he, _, hs, hb⟩ := h A ha
    rw [← hn]
    exact (Nat.sInf_le (s := edgeDistancesToBipartite A) ⟨E, he, hb, rfl⟩).trans hs
  · intro h A ha
    obtain ⟨E, he, hf, hs, hb⟩ := exists_deletion A ha
    exact ⟨E, he, hf, hs.trans (h _), hb⟩

/-- A budget suffices for a graph of chromatic number exactly ℵ₁. -/
theorem realize_budget (f : ℕ → ℕ) (h : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧ AllowsBudget G f := by
  let g (n : ℕ) := ⌊(f n : ℝ) / n⌋₊
  have hg : Tendsto g atTop atTop := tendsto_nat_floor_atTop.comp h
  obtain ⟨V, G, hc, hb⟩ := arbitrarily_slow g hg
  refine ⟨V, G, hc, (allowsBudget_iff G f).2 (fun n => (hb n).trans ?_)⟩
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : (g n : ℝ) ≤ (f n : ℝ) / n := Nat.floor_le (by positivity)
  apply (Nat.mul_le_mul_right (g n) (Nat.sub_le n 1)).trans
  rw [Nat.mul_comm]
  exact_mod_cast (le_div_iff₀ hn').mp hs

/-- Exact characterization for all graphs of uncountable chromatic number.
The left side asserts existence of such a graph meeting every finite budget. -/
theorem exact_budget (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), IsEmpty (G.Coloring ℕ) ∧ AllowsBudget G f) ↔
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop := by
  constructor
  · rintro ⟨V, G, hc, hb⟩
    have h := (allowsBudget_iff G f).mp hb
    exact tendsto_atTop_mono
      (fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr (h n)) (Nat.cast_nonneg n))
      (tendsto_of_uncountable G hc)
  · intro h
    obtain ⟨V, G, hc, hb⟩ := realize_budget f h
    exact ⟨V, G, no_countable_coloring hc, hb⟩

theorem exact_budget_aleph_one (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧ AllowsBudget G f) ↔
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop := by
  refine ⟨?_, realize_budget f⟩
  rintro ⟨V, G, hc, hb⟩
  exact (exact_budget f).mp ⟨V, G, no_countable_coloring hc, hb⟩

theorem exact_budget_induced (f : ℕ → ℕ) :
    (∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ n : ℕ, 0 < n → hG G n ≤ f n) ↔
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop atTop := by
  constructor
  · rintro ⟨V, G, hc, hb⟩
    apply tendsto_atTop_mono' atTop _ (erdos_111 V G hc)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb n hn)) (Nat.cast_nonneg n)
  · intro h
    obtain ⟨V, G, hc, hb⟩ := realize_budget f h
    refine ⟨V, G, hc, fun n hn => ?_⟩
    rw [hG_eq_maxSubgraphEdgeDistToBipartite G n hn]
    exact (allowsBudget_iff G f).mp hb n

end Erdos111
