module

public import Erdos111

/-!
# The uniform variant of Erdős Problem 111

The statement is from Formal Conjectures, commit
374e25f372e307c1ba4b994f8cceec6167619b39,
FormalConjectures/ErdosProblems/111.lean, lines 152–156.
Copyright 2026 The Formal Conjectures Authors, Apache 2.0.
-/

@[expose] public section

open Filter Asymptotics Cardinal SimpleGraph Set

namespace Erdos111

/-- A single graph works for all positive exponents. -/
theorem erdos_111.variants.one_add_eps :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ => (G.maxSubgraphEdgeDistToBipartite n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  obtain ⟨V, G, hG, h⟩ := slow_profile (fun k => 2 ^ k)
  refine ⟨V, G, hG, uniform_bound G ?_⟩
  exact fun k n hn => (h k n hn).trans (Nat.mul_le_mul_left k (Nat.sub_le n 1))

-- The three remaining variants are from the same source, lines 111–145.
theorem erdos_111.variants.lower_bound :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop, c * n ≤ hG G n := by
  intro V G hc
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [(erdos_111 V G hc).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  exact (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h

theorem erdos_111.variants.erdos_conjecture :
    ∀ ε : ℝ, 0 < ε → ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
        (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨V, G, hc, hb⟩ := erdos_111.variants.one_add_eps
  refine ⟨V, G, hc, (hb ε hε).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [hG_eq_maxSubgraphEdgeDistToBipartite G n hn]

theorem erdos_111.variants.upper_bound_existence :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      (fun n : ℕ => (hG G n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  exact erdos_111.variants.erdos_conjecture _ (by norm_num)

end Erdos111
