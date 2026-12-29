import Mathlib

/-!
Integral kernel for quadratic sampling. The definitions of e and F agree
with UVGaussDec29.lean. The Riemann estimate uses the right endpoint on
each interval, matching the summation over the integers from 1 to M.
-/

noncomputable section

open Finset MeasureTheory

namespace UVKernel

def e (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)

def F (M : ℕ) (δ γ : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 M, e (δ * (n : ℝ)^2 + γ * n)

def I (x y : ℝ) : ℂ := ∫ u in (0 : ℝ)..1, e (x * u^2 + y * u)

private lemma e_angle (t : ℝ) :
    e t = Complex.exp (Complex.I * (↑(2 * Real.pi * t) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e_angle, Complex.norm_exp_I_mul_ofReal]

lemma norm_e_sub_le (a b : ℝ) : ‖e a - e b‖ ≤ 8 * |a - b| := by
  have he : e a - e b = e b * (e (a - b) - 1) := by
    rw [mul_sub, mul_one]
    unfold e
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, norm_e, one_mul, e_angle]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private lemma continuous_phase (x y : ℝ) :
    Continuous (fun u : ℝ => e (x * u^2 + y * u)) := by
  unfold e
  fun_prop

private lemma integral_sub_le (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (a b C : ℝ) (hab : a ≤ b) (h : ∀ u ∈ Set.Icc a b, ‖f u - g u‖ ≤ C) :
    ‖(∫ u in a..b, f u) - (∫ u in a..b, g u)‖ ≤ C * (b - a) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq ?_
  · rw [Set.uIoc_of_le hab]
    exact fun u hu => h u ⟨hu.1.le, hu.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]

theorem I_zero_zero : I 0 0 = 1 := by simp [I, e]

theorem norm_I_le_one (x y : ℝ) : ‖I x y‖ ≤ 1 := by
  unfold I
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := 1) (f := fun u : ℝ => e (x * u^2 + y * u))
    (fun u _ => (norm_e _).le)

theorem norm_I_sub_le (x y x' y' : ℝ) :
    ‖I x y - I x' y'‖ ≤ 8 * (|x - x'| + |y - y'|) := by
  have h := integral_sub_le _ _ (continuous_phase x y) (continuous_phase x' y')
    0 1 (8 * (|x - x'| + |y - y'|)) zero_le_one
  suffices h' : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖e (x * u^2 + y * u) - e (x' * u^2 + y' * u)‖ ≤ 8 * (|x - x'| + |y - y'|) by
    simpa [I] using h h'
  intro u hu
  refine (norm_e_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [show x * u^2 + y * u - (x' * u^2 + y' * u) =
    (x - x') * u^2 + (y - y') * u by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hu.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1 hu.2))
    (mul_le_of_le_one_right (abs_nonneg _) hu.2)

theorem lipschitz_I : LipschitzWith 16 (Function.uncurry I) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine (norm_I_sub_le p.1 p.2 q.1 q.2).trans ?_
  norm_num only [NNReal.coe_ofNat]
  linarith [le_max_left |p.1 - q.1| |p.2 - q.2|, le_max_right |p.1 - q.1| |p.2 - q.2|]

theorem continuous_I : Continuous (Function.uncurry I) := lipschitz_I.continuous

private lemma phase_sub_le (x y u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖e (x * u^2 + y * u) - e (x * v^2 + y * v)‖ ≤
      8 * (2 * |x| + |y|) * |u - v| := by
  refine (norm_e_sub_le _ _).trans ?_
  rw [show x * u^2 + y * u - (x * v^2 + y * v) =
    (x * (u + v) + y) * (u - v) by ring, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, mul_comm 2]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩) (abs_nonneg _)) le_rfl

/-- A right-endpoint sum for any Lipschitz integrand on the unit interval. -/
theorem right_sum_error (M : ℕ) (hM : 0 < M) (f : ℝ → ℂ) (hf : Continuous f)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      ‖f u - f v‖ ≤ L * |u - v|) :
    ‖(∑ n ∈ Icc 1 M, f ((n : ℝ) / M)) / (M : ℂ) - (∫ u in (0 : ℝ)..1, f u)‖ ≤
      L / M := by
  have hp : 0 < (M : ℝ) := by positivity
  let a (n : ℕ) : ℝ := (n : ℝ) / M
  have hsum : (∑ n ∈ Icc 1 M, f (a n)) = ∑ k ∈ range M, f (a (k + 1)) := by
    rw [← Nat.Ico_zero_eq_range, sum_Ico_add' (fun n => f (a n)) 0 M 1,
      zero_add, Ico_add_one_right_eq_Icc]
  have hint := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := M) (f := f) (μ := volume) (fun k _ => hf.intervalIntegrable _ _)
  rw [show a 0 = 0 by simp [a], show a M = 1 by exact div_self hp.ne'] at hint
  rw [← hint, hsum, sum_div, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range M, (L / M) * (1 / (M : ℝ)) := by
      refine sum_le_sum fun k hk => ?_
      have hw : a (k + 1) - a k = 1 / M := by
        simp only [a, Nat.cast_add, Nat.cast_one]
        ring
      have ha : 0 ≤ a k := by unfold a; positivity
      have hb : a (k + 1) ≤ 1 := by
        apply (div_le_one hp).mpr
        exact_mod_cast (show k + 1 ≤ M from mem_range.mp hk)
      have hab : a k ≤ a (k + 1) := sub_nonneg.mp (by rw [hw]; positivity)
      have hc : ∀ u ∈ Set.Icc (a k) (a (k + 1)), ‖f (a (k + 1)) - f u‖ ≤ L / M := by
        intro u hu
        refine (hlip _ _ ⟨ha.trans hab, hb⟩ ⟨ha.trans hu.1, hu.2.trans hb⟩).trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2), div_eq_mul_one_div L, ← hw]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu.1 _) hL
      have he := integral_sub_le (fun _ => f (a (k + 1))) f continuous_const hf
        (a k) (a (k + 1)) (L / M) hab hc
      have hconst : (a (k + 1) - a k) • f (a (k + 1)) = f (a (k + 1)) / (M : ℂ) := by
        rw [hw, Complex.real_smul]
        push_cast
        ring
      rw [intervalIntegral.integral_const, hconst, hw] at he
      exact he
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp

/-- The basic kernel approximation, uniform in the two real frequencies. -/
theorem norm_F_div_sub_I_le (M : ℕ) (hM : 0 < M) (x y : ℝ) :
    ‖F M (x / (M : ℝ)^2) (y / M) / (M : ℂ) - I x y‖ ≤
      8 * (2 * |x| + |y|) / M := by
  have h := right_sum_error M hM _ (continuous_phase x y)
    (8 * (2 * |x| + |y|)) (by positivity) (phase_sub_le x y)
  have he : F M (x / (M : ℝ)^2) (y / M) =
      ∑ n ∈ Icc 1 M, e (x * ((n : ℝ) / M)^2 + y * ((n : ℝ) / M)) := by
    refine sum_congr rfl fun n _ => ?_
    congr 1
    ring
  rw [he]
  exact h

/-- The additional linear frequency on an arc has size z divided by M squared.
This form keeps the limiting kernel fixed at the unperturbed coordinates. -/
theorem norm_F_div_sub_I_shift_le (M : ℕ) (hM : 0 < M) (x y z : ℝ) :
    ‖F M (x / (M : ℝ)^2) (y / M + z / (M : ℝ)^2) / (M : ℂ) - I x y‖ ≤
      8 * (2 * |x| + |y| + 2 * |z|) / M := by
  have hp : 0 < (M : ℝ) := by positivity
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hy : |y + z / M| ≤ |y| + |z| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hp]
    exact add_le_add le_rfl (div_le_self (abs_nonneg _) hm)
  rw [show y / M + z / (M : ℝ)^2 = (y + z / M) / M by ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (I x (y + z / M)) _).trans ?_
  refine (add_le_add (norm_F_div_sub_I_le M hM x (y + z / M))
    (norm_I_sub_le x (y + z / M) x y)).trans ?_
  rw [sub_self, abs_zero, zero_add, add_sub_cancel_left, abs_div, abs_of_pos hp]
  calc
    _ = 8 * (2 * |x| + |y + z / M| + |z|) / M := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hp.le

end UVKernel

end
