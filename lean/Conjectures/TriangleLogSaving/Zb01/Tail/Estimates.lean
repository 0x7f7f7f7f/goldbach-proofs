import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Za01.Theta.Result

/- Uniform comparisons for the positive kernel on the central interval and the right ray. -/
noncomputable section
open Real
namespace ZeroWindow.Tail

lemma phi_nonneg (x : ℝ) : 0 ≤ ZetaWindow.phi x :=
  (exp_pos _).le.trans (ZetaWindow.phi_lower x)

private lemma exp_two_bound : exp 2 ≤ 9 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  nlinarith [exp_pos 1, exp_one_lt_three]

private lemma exp_six_bound : 128 ≤ exp 6 := by
  have he : (5 : ℝ) / 2 ≤ exp 1 := by linarith [exp_one_gt_d9]
  calc
    (128 : ℝ) ≤ (5 / 2 : ℝ) ^ 6 := by norm_num
    _ ≤ (exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he _
    _ = exp 6 := by rw [← exp_nat_mul]; norm_num

lemma phi_core {T b : ℝ} (hT : 0 < T) (hb : 2 * b ≤ log T + 2) :
    ∀ x : ℝ, |x| ≤ b → exp (-36 * T) ≤ ZetaWindow.phi x := by
  intro x hx
  have hu : exp (2 * |x|) ≤ T * 9 := by
    calc
      _ ≤ exp (log T + 2) := exp_le_exp.mpr (by linarith)
      _ = T * exp 2 := by rw [exp_add, exp_log hT]
      _ ≤ _ := mul_le_mul_of_nonneg_left exp_two_bound hT.le
  refine le_trans (exp_le_exp.mpr ?_) (ZetaWindow.phi_lower x)
  have hp := mul_le_mul_of_nonneg_right pi_lt_four.le (exp_pos (2 * |x|)).le
  linarith only [hp, hu, abs_nonneg x]

private lemma phi_envelope : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ,
    ZetaWindow.phi x ≤ B * exp (-exp (2 * |x|) / 2) := by
  have hd : ZetaWindow.decay (9 / 2) ZetaWindow.phi := by
    simpa only [Nat.cast_zero, mul_zero, add_zero, iteratedDeriv_zero]
      using ZetaWindow.phi_decay 0
  obtain ⟨B, hB, h⟩ := hd
  refine ⟨B, hB, fun x => (le_abs_self _).trans ((h x).trans ?_)⟩
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.le
  have hp := mul_le_mul_of_nonneg_right pi_gt_three.le (exp_pos (2 * |x|)).le
  linarith only [hp, Real.add_one_le_exp (2 * |x|), abs_nonneg x]

private lemma drift {T b x : ℝ} (hT : 0 < T) (hL : 10 ≤ log T)
    (hb : 2 * b ≤ log T + 2) (hx : (log T + 6) / 2 ≤ x) :
    T / (π * log T) * (x + b) ≤ T * (1 + (x - (log T + 6) / 2)) := by
  let t := x - (log T + 6) / 2
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have hp : log T + 4 ≤ π * log T := by
    linarith [mul_le_mul_of_nonneg_right pi_gt_three.le (by linarith : 0 ≤ log T)]
  have hp' : 1 ≤ π * log T := by linarith
  have hden : 0 < π * log T := by linarith
  have hxb : x + b ≤ log T + 4 + t := by unfold t; linarith
  have h : x + b ≤ (1 + t) * (π * log T) := by
    linarith only [hxb, hp, mul_le_mul_of_nonneg_left hp' ht]
  calc
    _ ≤ T / (π * log T) * ((1 + t) * (π * log T)) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hT.le hden.le)
    _ = T * (1 + t) := by rw [mul_comm (1 + t), ← mul_assoc, div_mul_cancel₀ _ hden.ne']

private lemma outer_exp {T x : ℝ} (hT : 0 < T) (hx : (log T + 6) / 2 ≤ x) :
    128 * T * (1 + 2 * (x - (log T + 6) / 2)) ≤ exp (2 * x) := by
  let t := x - (log T + 6) / 2
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have h1 : 128 * T ≤ T * exp 6 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left exp_six_bound hT.le
  have h2 : 1 + 2 * t ≤ exp (2 * t) := by linarith only [Real.add_one_le_exp (2 * t)]
  have he : 2 * x = (log T + 6) + 2 * t := by unfold t; ring
  rw [he, exp_add, exp_add, exp_log hT]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma phi_tail : ∃ B : ℝ, 0 < B ∧ ∀ T b : ℝ, B ≤ T → 0 < T → 10 ≤ log T →
    2 * b ≤ log T + 2 → ∀ x : ℝ, (log T + 6) / 2 ≤ x →
      ZetaWindow.phi x ≤ exp (-62 * T) * exp (-(T / (π * log T)) * (x + b)) := by
  obtain ⟨B, hB, hbnd⟩ := phi_envelope
  refine ⟨B, hB, fun T b hBT hT hL hb x hx => (hbnd x).trans ?_⟩
  have hbexp : B ≤ exp T := by linarith only [hBT, Real.add_one_le_exp T]
  rw [abs_of_nonneg (by linarith : 0 ≤ x)]
  refine (mul_le_mul_of_nonneg_right hbexp (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [drift hT hL hb hx, outer_exp hT hx,
    mul_nonneg hT.le (sub_nonneg.mpr hx)]

lemma strict_gap {T : ℝ} (hT : 0 < T) (hL : 10 ≤ log T) :
    exp (-62 * T) * (exp (6 * T) + exp (6 * T)) < exp (-36 * T) := by
  have h : 2 < exp (20 * T) := by
    linarith only [log_le_sub_one_of_pos hT, hL, Real.add_one_le_exp (20 * T)]
  rw [← two_mul, mul_left_comm, ← exp_add]
  calc
    _ < exp (20 * T) * exp (-62 * T + 6 * T) := mul_lt_mul_of_pos_right h (exp_pos _)
    _ = exp (-36 * T) := by rw [← exp_add]; ring_nf

end ZeroWindow.Tail
