import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Exponents

namespace CyclePartitionProof

/-!
The fourth-power and logarithmic sampling requirements at every scale.
Only the piece order is real. Expansion, scale bound and sample reciprocal
are powers of two with integral exponents.
-/

namespace EGScale

structure PieceBounds (p H r : ℝ) : Prop where
  large : 2^60 ≤ H
  range : H ≤ r
  pos : 0 < p
  small : p ≤ 1/256
  power : 2^16 * r * Real.sqrt r ≤ p^2 * H^2 * Real.sqrt H
  room : 2^22 * Real.log (2*r)^2 ≤ p*H^2/r

private theorem log_room (m : ℕ) (hm : 37 ≤ m) :
    (2 : ℝ)^22 * (5 * (m : ℝ) - 10)^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (37 : ℝ) ≤ m := by exact_mod_cast hm
    rw [pow_succ 2 m, Nat.cast_succ]
    nlinarith only [ih, h, sq_nonneg ((m : ℝ) - 37)]

private theorem logarithm {R H P : ℕ} {r : ℝ} (hR : 97 ≤ R) (hP : 8 ≤ P)
    (hw : 3 * R + 4 * P + 32 ≤ 5 * H) (hr : 1 ≤ r) (hy : r ≤ 2^R) :
    (2 : ℝ)^22 * Real.log (2*r)^2 ≤ (2^P)⁻¹ * (2^H)^2/r := by
  let m := 2 * H - R - P
  have hrep : P + (m + R) = H * 2 := by unfold m; omega
  have hm : 37 ≤ m := by unfold m; omega
  have hlin : (R:ℝ) + 1 ≤ 5 * m - 10 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show R + 1 + 10 ≤ 5 * m by unfold m; omega)
  have hr' : 0 < r := by linarith
  have hlog : Real.log (2*r) ≤ 5 * (m : ℝ) - 10 := by
    have hu : 2*r ≤ 2^(R+1) := by rw [pow_succ, mul_comm]; gcongr
    have hl := Real.log_le_log (by positivity : 0 < 2*r) hu
    rw [Real.log_pow] at hl
    refine hl.trans ((mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (R+1))
      (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])).trans ?_)
    simpa only [Nat.cast_add, Nat.cast_one] using hlin
  have hlo : 0 ≤ Real.log (2*r) := Real.log_nonneg (by linarith)
  calc
    _ ≤ (2 : ℝ)^22 * (5 * (m : ℝ) - 10)^2 := by gcongr
    _ ≤ 2^m := log_room m hm
    _ ≤ _ := by
      rw [le_div_iff₀ hr', le_inv_mul_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2^m by positivity)
      refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2^P)).trans ?_
      rw [← pow_add, ← pow_add, hrep, pow_mul]

private theorem power {R H P : ℕ} {r : ℝ} (hw : 3 * R + 4 * P + 32 ≤ 5 * H)
    (hr : 0 ≤ r) (hy : r ≤ 2^R) :
    (2 : ℝ)^16 * r * Real.sqrt r ≤ ((2^P)⁻¹)^2 * (2^H)^2 * Real.sqrt (2^H) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hr, mul_pow _ (Real.sqrt _), Real.sq_sqrt (by positivity)]
  have hd : (0 : ℝ) < 2^P := by positivity
  calc
    _ = (2 : ℝ)^32 * r^3 := by ring
    _ ≤ (2 : ℝ)^32 * (2^R)^3 := by gcongr
    _ ≤ _ := by
      have h : R * 3 + P * 4 + 32 ≤ H * 5 := by omega
      have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
      rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul] at hp
      field_simp
      linarith only [hp]

theorem dyadic_piece {R H P : ℕ} {r : ℝ} (hR : 97 ≤ R) (hH : 60 ≤ H)
    (hP : 8 ≤ P) (hw : 3 * R + 4 * P + 32 ≤ 5 * H)
    (hr : 2^H ≤ r) (hy : r ≤ 2^R) :
    PieceBounds ((2^P)⁻¹) (2^H) r := by
  have h1 : 1 ≤ r := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hr
  refine ⟨pow_le_pow_right₀ (by norm_num) hH, hr, by positivity, ?_,
    power hw (by linarith) hy, logarithm hR hP hw h1 hy⟩
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact (show (256:ℝ) ≤ 2^8 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hP)

theorem scale_piece (i : ℕ) {r : ℝ} (hr : 2 ^ expandExp i ≤ r)
    (hy : r ≤ 2 ^ sizeExp i) : PieceBounds (sample i) (2 ^ expandExp i) r := by
  obtain ⟨hl, hy', _, _, _, hw⟩ := scale_exponents i
  exact dyadic_piece hy' (by omega) (by unfold sampleExp; omega) hw hr hy

theorem quarter_piece (j : ℕ) {r : ℝ} (hr : 2 ^ expandExp (j+7) ≤ r)
    (hy : r ≤ 2 ^ sizeExp (j+7)) :
    PieceBounds (sample (j+7)) (2 ^ expandExp (j+7) / 4) r := by
  let H := expandExp (j+7)
  have hl : 71 ≤ H := (scale_exponents _).1
  have he : (2:ℝ)^H / 4 = 2^(H-2) := by
    rw [div_eq_iff (by norm_num : (4:ℝ) ≠ 0), show (4:ℝ) = 2^2 by norm_num,
      ← pow_add, Nat.sub_add_cancel (by omega)]
  change 2^H ≤ r at hr
  change PieceBounds _ (2^H/4) r
  rw [he]
  have hp : sampleExp (j+7) ≤ 12 := min_le_right _ _
  have hw := width_gap j
  exact dyadic_piece (scale_exponents _).2.1 (by omega)
    (by unfold sampleExp; omega) (by unfold H; omega)
    (by rw [← he]; linarith [show (0:ℝ) ≤ 2^H by positivity]) hy

end EGScale

end CyclePartitionProof
