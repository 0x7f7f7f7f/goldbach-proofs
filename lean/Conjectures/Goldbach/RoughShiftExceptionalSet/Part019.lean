import Conjectures.Goldbach.RoughShiftExceptionalSet.Part017
import Main
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part018

/-! 在整个二进区间上一致控制模型与原函数的混合项，以及模型的自卷积。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly
noncomputable section

theorem frontier_weight_error {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, weightTotal (Q₀ X)^2 ≤ u * x X := by
  have hl := frontier_log (K := 9) (a := 1/3) (by norm_num) hu 4
  filter_upwards [hl,eventually_ge_atTop 1] with X h hx
  rw [show (1:ℝ)-1/3=2/3 by norm_num] at h
  exact (weightTotal_sq_le hx).trans h

theorem frontier_mixed {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ Y X →
      |(addCount (f X) (g X) (Y X) n).re| ≤ u * x X := by
  obtain ⟨C,hc,hb⟩ := ps_mixed_coefficient_of LFunction_eq_zero_re
  have hl := frontier_log (K := C*3) (a := 1/6) (by norm_num) (half_pos hu) 4
  filter_upwards [hl,frontier_weight_error (half_pos hu),eventually_ge_atTop 3] with X h hw hx
  intro n hn hN
  have hx₁ : 1 ≤ X := by omega
  have hx₀ := zero_lt_one.trans_le (PowerSavingShell.one_le_x hx₁)
  have h0 : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_right (weightTotal_le hx₁) h0
  have hq : (3 * x X ^ (1/3:ℝ) * L X ^ 2) * (C * Real.sqrt (x X) * L X ^ 2) =
      C*3 * x X ^ ((1:ℝ)-1/6) * L X ^ 4 := by
    rw [Real.sqrt_eq_rpow,show (1:ℝ)-1/6=1/3+1/2 by norm_num,Real.rpow_add hx₀]
    ring
  rw [hq] at hm
  refine (Complex.abs_re_le_norm _).trans ((hb X n hx hn hN).trans ?_)
  rw [W₁,mul_add]
  linarith only [hw,hm,h]

theorem frontier_series_error {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ Y X → |series n| ≤ u*x X := by
  obtain ⟨C,hc,hp⟩ := lk_arithmetic_of.2.1
  have hl := frontier_log (K := 2 * |C₂| * C) (a := 1) zero_lt_one hu 1
  filter_upwards [hl] with X h
  intro n hn hN
  simp only [sub_self,Real.rpow_zero,mul_one,pow_one] at h
  apply le_trans _ h
  apply series_abs_le hc hp hn
  rw [← PowerSavingGap.cast_Y]
  exact Nat.cast_le.mpr hN

theorem frontier_model {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ Y X → Even n →
      |(addCount (g X) (g X) (Y X) n).re - singular n*n| ≤ u*x X := by
  have he : 0 < u/4 := by positivity
  filter_upwards [frontier_weight_error he,frontier_series_error he,
    lk_arithmetic_of.2.2 _ he] with X hw hs htr
  intro n hn hN heven
  have h1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have h2 : (n:ℝ) ≤ 2*x X := by
    rw [← PowerSavingGap.cast_Y]
    exact Nat.cast_le.mpr hN
  have ha := GeneralTargets.model_count_approx_sub_one (R := Q₀ X) hn hN
  have ht := htr n hn hN heven
  have hm : |((n:ℝ)-1)*(singularTrunc (Q₀ X) n - series n)| ≤ 2*x X*(u/4) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h1)]
    exact mul_le_mul (by linarith only [h2]) ht (abs_nonneg _) (by linarith only [h1,h2])
  rw [← frontier_series hn heven,g]
  obtain ⟨a,b⟩ := abs_le.mp (ha.trans hw)
  obtain ⟨c,d⟩ := abs_le.mp (hs n hn hN)
  obtain ⟨e₁,e₂⟩ := abs_le.mp hm
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c,d,e₁,e₂]

end
end ExceptionalSetResearch.RoughShift

/-! 在三分之二以下的筛层控制模型求和中的两种误差。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.ModelCount RoughShiftExceptionalLibrary.Goldbach.Linnik
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

open RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly

def broadExponent : ℝ := 666666/1000000
def broadD (X : ℕ) := ⌊x X ^ broadExponent⌋₊

theorem broadExponent_pos : 0 < broadExponent := by norm_num [broadExponent]

theorem broad_level {X : ℕ} (hx : 1 ≤ X) : 1 ≤ broadD X ∧ broadD X ≤ X := by
  have hx₁ := PowerSavingShell.one_le_x hx
  refine ⟨Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hx₁ broadExponent_pos.le),?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Nat.floor_le (by unfold x; positivity : 0 ≤ x X ^ broadExponent)).trans
  have h := Real.rpow_le_rpow_of_exponent_le hx₁ (show broadExponent ≤ 1 by norm_num [broadExponent])
  rwa [Real.rpow_one] at h

theorem broad_rounding {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, L X * ((broadD X:ℝ)*weightTotal (Q₀ X)) ≤ u*x X := by
  have ha : 0 < 1-(broadExponent+1/3) := by norm_num [broadExponent]
  filter_upwards [frontier_log (K := 3) ha hu 3, eventually_ge_atTop 1] with X h hx
  have hl := zero_le_one.trans (PowerSavingShell.one_le_L hx)
  have hx₀ := zero_lt_one.trans_le (PowerSavingShell.one_le_x hx)
  have hD : (broadD X:ℝ) ≤ x X ^ broadExponent := Nat.floor_le (by positivity)
  have hw := mul_le_mul hD (weightTotal_le hx) (weightTotal_nonneg _) (by positivity)
  rw [sub_sub_cancel,Real.rpow_add hx₀] at h
  exact (mul_le_mul_of_nonneg_left hw hl).trans (le_trans (le_of_eq (by ring)) h)

theorem broad_approximation {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ Y X → ∀ U : ℕ,
      ∀ w : ℕ → ℝ, (∀ d, |w d| ≤ 1) →
      L X * ‖addCount (rowCut (broadD X) U w) (g X) (Y X) n -
        (min U (n-1):ℕ) * (rowMain (broadD X) n w:ℂ)‖ ≤ u*x X := by
  filter_upwards [broad_rounding (half_pos hu),residual_eventually (half_pos hu),
    eventually_ge_atTop 1] with X hr he hx n hn hN U w hw
  have hL := zero_le_one.trans (PowerSavingShell.one_le_L hx)
  obtain ⟨hd,hd'⟩ := broad_level hx
  have h := he n hn hN _ hd (hd'.trans (by unfold Y; omega))
  have hu' : ((min U (n-1):ℕ):ℝ) ≤ 2*x X := by
    rw [← PowerSavingGap.cast_Y]
    exact Nat.cast_le.mpr ((min_le_right ..).trans ((Nat.sub_le ..).trans hN))
  have hs := mul_le_mul_of_nonneg_left hu' hL
  have h' := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ ∑ d ∈ Icc 1 (broadD X), |residualDensity (Q₀ X) d n| from
      sum_nonneg fun _ _ => abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (row_model_norm hN (broadD X) U (Q₀ X) hw) hL).trans
  linarith only [h,h',hr]

end
end ExceptionalSetResearch.RoughShift
