import Mathlib.Analysis.SpecificLimits.Normed

namespace FlagGrowth

open Filter

-- 以 m 的二次幂控制 m+1，随后直接使用严格的指数比较。
theorem eventual (c r C : ℕ) (h : c < r) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, c^m * (m+1)^C < r^m := by
  have hc : ‖(c : ℝ)‖ < (r : ℝ) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h
  have hr : 0 < (r : ℝ) := (norm_nonneg _).trans_lt hc
  have small := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (2*C) hc
  have large := small.eventuallyLT_norm_of_eventually_pos
    (Eventually.of_forall fun m => norm_pos_iff.mpr (pow_ne_zero m hr.ne'))
  obtain ⟨N, hN⟩ := eventually_atTop.1 large
  refine ⟨max 2 N, fun m hm => ?_⟩
  obtain ⟨hm₂, hmN⟩ := max_le_iff.mp hm
  have hmn := hN m hmN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hmn
  have hn : m ^ (2*C) * c^m < r^m := by exact_mod_cast hmn
  have sq : m+1 ≤ m^2 := by
    rw [sq]
    exact (show m+1 ≤ m*2 by omega).trans (Nat.mul_le_mul_left _ hm₂)
  rw [pow_mul] at hn
  rw [mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sq C)) hn

end FlagGrowth
