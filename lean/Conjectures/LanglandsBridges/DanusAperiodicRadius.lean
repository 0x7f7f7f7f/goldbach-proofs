import Mathlib.Analysis.Complex.Basic
/- Danus Langlands_function_fields_fact_graph, facts/140c86a5a0aa893a.md L94. Related manuscript by Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/ . Original proof. -/

theorem Conjectures.LanglandsBridges.DanusAperiodicRadius : (by
  classical
  exact
    ∀ (a : ℕ → ℝ) (r : ℝ), 0 < r → (∀ n, 0 ≤ a n) →
      0 < a 2 → 0 < a 3 → HasSum (fun n => a n * r^n) 1 →
      ∀ z : ℂ, ‖z‖ ≤ r →
        HasSum (fun n => (a n : ℂ) * z^n) 1 → z = (r : ℂ)) := by
  intro a r hr ha h2 h3 hs z hz ht
  have hsum : HasSum (fun n => a n * (z ^ n).re) 1 := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] using Complex.hasSum_re ht
  have hbound (n : ℕ) : ‖z ^ n‖ ≤ r ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hz n
  have hle (n : ℕ) : a n * (z ^ n).re ≤ a n * r ^ n :=
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hbound n)) (ha n)
  have he (n : ℕ) (hp : 0 < a n) : z ^ n = (r : ℂ) ^ n := by
    have hre : (z ^ n).re = r ^ n := by
      apply le_antisymm ((Complex.re_le_norm _).trans (hbound n))
      exact le_of_not_gt fun h => (lt_irrefl (1 : ℝ)) (hasSum_lt hle
        (mul_lt_mul_of_pos_left h hp) hsum hs)
    have hi : (z ^ n).im = 0 := Complex.abs_re_eq_norm.mp
      (le_antisymm (Complex.abs_re_le_norm _) ((hbound n).trans (by rw [hre]; exact le_abs_self _)))
    rw [← Complex.ofReal_pow]
    exact Complex.ext hre hi
  have h := he 3 h3
  rw [pow_succ, pow_succ (r : ℂ), he 2 h2] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')) h
