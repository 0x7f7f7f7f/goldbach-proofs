import Conjectures.TriangleLogSaving.Wp02.Step
/- Adapted from WP03 by allezgavin. -/
noncomputable section
namespace WLo
open Real MeasureTheory
open scoped Classical

def weight (X : ℝ) (m : ℕ) := min (4/X^2) (X^2/(Y m)^4)
theorem weight_nn (X : ℝ) (m : ℕ) : 0 ≤ weight X m := by
  unfold weight
  positivity

private lemma weight_low {X : ℝ} (hx : 0 < X) (t : ℝ) :
    exp (-2 * |t - log X| - t) ≤ exp t / X^2 := by
  calc
    _ ≤ exp (t - 2 * log X) := exp_le_exp.mpr (by linarith [neg_le_abs (t - log X)])
    _ = _ := by rw [exp_sub, two_mul, exp_add, exp_log hx, sq]

private lemma weight_cell {X t : ℝ} {m : ℕ} (hx : 0 < X) (ha : Y m ≤ exp t)
    (hb : exp t ≤ 2 * Y m) :
    exp (-2 * |t - log X| - t) ≤ weight X m * Y m := by
  have hp := ypos m
  rw [weight, min_mul_of_nonneg _ _ hp.le]
  refine le_min ((weight_low hx t).trans ?_) ?_
  · rw [div_mul_eq_mul_div]
    gcongr
    linarith
  calc
    _ ≤ exp (2 * log X - (t + t + t)) := exp_le_exp.mpr (by linarith [le_abs_self (t - log X)])
    _ = X^2 / (exp t)^3 := by
      rw [exp_sub, two_mul, exp_add, exp_log hx, exp_add, exp_add]
      ring
    _ ≤ X^2 / (Y m)^3 := by gcongr
    _ = _ := by field_simp

private lemma tile {X : ℝ} {j k m : ℕ} (hx : 0 < X)
    (hg : Integrable (G X j)) (hk : k ∈ Finset.Ico (2^m) (2^(m+1))) :
    (∫ t in log (k:ℝ)..log ((k:ℝ)+1), G X j t) ≤ 2 * weight X m * flux j k := by
  obtain ⟨hkp,hkl⟩ := Finset.mem_Ico.mp hk
  have hlow : Y m ≤ (k:ℝ) := by unfold Y; exact_mod_cast hkp
  have hhigh : (k:ℝ)+1 ≤ 2*Y m := by
    unfold Y
    rw [mul_comm, ← pow_succ]
    exact_mod_cast hkl
  have hm := ypos m
  have kp := hm.trans_le hlow
  have hlog : log (k:ℝ) ≤ log ((k:ℝ)+1) := log_le_log kp (by linarith)
  have hlen : log ((k:ℝ)+1) - log k ≤ 1/Y m := by
    rw [← Real.log_div (by positivity) kp.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    calc
      _ = 1 / (k:ℝ) := by field_simp; ring
      _ ≤ _ := by gcongr
  rw [intervalIntegral.integral_of_le hlog, ← integral_Ico_eq_integral_Ioc]
  let c := weight X m * Y m * (2 * flux j k)
  have hw := weight_nn X m
  have hf := flux_nn j k
  calc
    _ ≤ ∫ _t in Set.Ico (log (k:ℝ)) (log ((k:ℝ)+1)), c := by
      apply setIntegral_mono_on hg.integrableOn (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) measurableSet_Ico
      intro t ht
      have h₁ := hlow.trans ((log_le_iff_le_exp kp).mp ht.1)
      have h₂ := ((lt_log_iff_exp_lt (by positivity)).mp ht.2).le.trans hhigh
      exact mul_le_mul (weight_cell hx h₁ h₂) (shift_bound ht) (sq_nonneg _)
        (mul_nonneg hw hm.le)
    _ ≤ (1/Y m)*c := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hlog)]
      exact mul_le_mul_of_nonneg_right hlen (by unfold c; positivity)
    _ = _ := by unfold c; field_simp

theorem slice {X : ℝ} (hx : 0 < X) {j : ℕ} (hg : Integrable (G X j)) (m : ℕ) :
    (∫ t in log (Y m)..log (Y (m+1)), G X j t) ≤ 2 * weight X m * band j m := by
  have e := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun n : ℕ => log (n:ℝ)) (m := 2^m) (n := 2^(m+1))
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_succ m))
    (fun _ _ => hg.intervalIntegrable)
  push_cast at e
  unfold Y
  rw [← e, band, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => tile hx hg hk

def small := ∑ n ∈ Finset.Icc 1 3, ArithmeticFunction.vonMangoldt n
def leftConst := (2*(small + 3))^2

private lemma left_aux {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) : |R x| ≤ small + 3 := by
  have he : ⌊x⌋₊ ≤ 3 := by exact_mod_cast (Nat.floor_le hx).trans hx'
  have h1 : psi x ≤ small :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right he) fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have h2 : 0 ≤ psi x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  unfold R
  rw [abs_le]
  constructor <;> linarith

theorem neg_bound {X : ℝ} (hx : 0 < X) {j : ℕ} (hg : Integrable (G X j)) :
    (∫ t in Set.Iic (0 : ℝ), G X j t) ≤ leftConst / X^2 := by
  have h := ypos1 j
  have h1 : 1/Y j ≤ 1 := div_le_self zero_le_one h
  calc
    _ ≤ ∫ t in Set.Iic (0 : ℝ), (leftConst / X^2) * exp t := by
      apply setIntegral_mono_on hg.integrableOn
        ((integrableOn_exp_Iic 0).const_mul _) measurableSet_Iic
      intro t (ht : t ≤ 0)
      have hd (u : ℝ) (hu : u ≤ 1) : |R (exp u)| ≤ small+3 :=
        left_aux (exp_pos _).le ((exp_le_exp.mpr hu).trans (by linarith [exp_one_lt_d9]))
      have hb : (R (exp (t + 1/Y j)) - R (exp t))^2 ≤ leftConst := by
        rw [leftConst, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith [hd t (by linarith),hd (t+1/Y j) (by linarith)])) _
      exact (mul_le_mul (weight_low hx t) hb (sq_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul, integral_exp_Iic, exp_zero, mul_one]

end WLo
