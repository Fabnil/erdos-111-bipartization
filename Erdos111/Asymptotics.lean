module

public import Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# One graph for every positive exponent

For F(k) = 2^k we may take k one greater than the integer binary logarithm.
Bernoulli's inequality bounds this choice by a constant times n^ε.
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos111

/-- The constant may depend on ε. The graph stays fixed. -/
theorem uniform_bound {V : Type} (G : SimpleGraph V)
    (h : ∀ k n : ℕ, n ≤ 2 ^ k → G.maxSubgraphEdgeDistToBipartite n ≤ k * n)
    (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (G.maxSubgraphEdgeDistToBipartite n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  let d := (2 : ℝ) ^ ε - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  refine isBigO_iff.mpr ⟨1 / d + 1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let m := Nat.log 2 n
  have hpow : (2 : ℝ) ^ m ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have haux : 1 + (m : ℝ) * d ≤ (n : ℝ) ^ ε := calc
    1 + (m : ℝ) * d ≤ (1 + d) ^ m := one_add_mul_le_pow (by linarith) m
    _ = ((2 : ℝ) ^ m) ^ ε := by
      rw [show 1 + d = (2 : ℝ) ^ ε by unfold d; ring,
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm ε,
        Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hpow hε.le
  have hm : (m : ℝ) ≤ (1 / d) * (n : ℝ) ^ ε := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]
    linarith
  have hbound : (m : ℝ) + 1 ≤ (1 / d + 1) * (n : ℝ) ^ ε := by
    rw [add_mul, one_mul]
    exact add_le_add hm (Real.one_le_rpow (by exact_mod_cast hn) hε.le)
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
  calc
    _ ≤ ((m : ℝ) + 1) * n := by
      exact_mod_cast h (m + 1) n (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    _ ≤ (1 / d + 1) * (n : ℝ) ^ ε * n := mul_le_mul_of_nonneg_right hbound hn'.le
    _ = _ := by rw [Real.rpow_add hn', Real.rpow_one]; ring

end Erdos111
