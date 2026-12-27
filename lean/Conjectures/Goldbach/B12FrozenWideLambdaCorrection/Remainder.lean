import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Transfer

open Finset MeasureTheory Filter
noncomputable section
namespace FWL

def bad (n q r : ℕ) (t : ℝ) : ℂ :=
  (X n ((r:ℝ)/q + t) - D n (U n) (B n) q * V n t) *
    Y n ((r:ℝ)/q + t) * osc n ((r:ℝ)/q + t)

theorem bad_cont (n q r : ℕ) : Continuous (bad n q r) := by
  have hs : Continuous (fun t : ℝ => (r:ℝ)/q + t) := continuous_const.add continuous_id
  exact ((((s_cont _ _).comp hs).sub (continuous_const.mul (v_cont _))).mul
    ((s_cont _ _).comp hs)).mul (fw_cont.comp (continuous_const.mul hs))

theorem split_fn (n q r : ℕ) (t : ℝ) :
    mainFn n ((r:ℝ)/q + t) = maj n q r t + bad n q r t := by
  unfold mainFn maj bad
  ring

theorem split_integral (n q r : ℕ) :
    (∫ t in -(width n q)..width n q, mainFn n ((r:ℝ)/q + t)) =
    (∫ t in -(width n q)..width n q, maj n q r t) +
    (∫ t in -(width n q)..width n q, bad n q r t) := by
  simp only [split_fn]
  exact intervalIntegral.integral_add ((maj_cont n q r).intervalIntegrable _ _)
    ((bad_cont n q r).intervalIntegrable _ _)

theorem prod_young (x y : ℝ) {u : ℝ} (hu : 0 < u) :
    x * y ≤ u * x^2 + u⁻¹ * y^2 := by
  rw [← div_eq_inv_mul,add_comm,← sub_le_iff_le_add,le_div_iff₀ hu]
  nlinarith only [sq_nonneg (u*x-y),sq_nonneg (u*x+y),sq_nonneg (u*x),sq_nonneg y]

theorem bad_qr {n : ℕ} (h : Good n) (q r : ℕ) :
    ‖∫ t in -(width n q)..width n q, bad n q r t‖ ≤
    M n * (∫ t in -(width n q)..width n q,
      ‖X n ((r:ℝ)/q + t) - D n (U n) (B n) q * V n t‖ ^ 2) +
    (M n)⁻¹ * (∫ t in -(width n q)..width n q, ‖Y n ((r:ℝ)/q + t)‖ ^ 2) := by
  have hs : Continuous (fun t : ℝ => (r:ℝ)/q + t) := continuous_const.add continuous_id
  have hx : Continuous (fun t : ℝ =>
      M n * ‖X n ((r:ℝ)/q + t) - D n (U n) (B n) q * V n t‖ ^ 2) :=
    continuous_const.mul ((((s_cont _ _).comp hs).sub (continuous_const.mul (v_cont _))).norm.pow 2)
  have hy : Continuous (fun t : ℝ => (M n)⁻¹ * ‖Y n ((r:ℝ)/q + t)‖ ^ 2) :=
    continuous_const.mul (((s_cont _ _).comp hs).norm.pow 2)
  have hw := neg_le_self (width_nonneg n q)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hx.intervalIntegrable _ _) (hy.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hw).trans ?_
  refine intervalIntegral.integral_mono_on hw ((bad_cont n q r).norm.intervalIntegrable _ _)
    ((hx.add hy).intervalIntegrable _ _) ?_
  intro t _
  dsimp only [bad,osc]
  rw [norm_mul,fw_norm,mul_one,norm_mul]
  exact prod_young _ _ h.m_pos

theorem bad_all {n : ℕ} (h : Good n) (ha : OnArcs n)
    (hAP : ∀ q ∈ Icc 1 (Q n), AP n q)
    (hy : (∫ t in (0:ℝ)..1, ‖Y n t‖ ^ 2) ≤ (n:ℝ) * L n ^ 7) :
    ‖∑ q ∈ Icc 1 (Q n), ∑ r ∈ units q, ∫ t in -(width n q)..width n q, bad n q r t‖ ≤
      L n ^ 8 * ((n:ℝ) / M n) := by
  have hM := h.m_pos
  have hT := h.nonneg
  refine (norm_sum_le _ _).trans ((sum_le_sum fun q _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun r _ => bad_qr h q r)).trans ?_)
  simp only [sum_add_distrib, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (first_err h hAP) hM.le)
    (mul_le_mul_of_nonneg_left (y_energy ha hy) (by positivity : 0 ≤ (M n)⁻¹))).trans ?_
  have h1 : M n * ((n:ℝ) / M n^4) ≤ (n:ℝ) / M n := by
    calc
      _ = (n:ℝ) / M n^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hM
        (by simpa using pow_le_pow_right₀ h.m_one (by decide : 1 ≤ 3))
  have h2 : 1 + L n ^ 7 ≤ L n ^ 8 := by
    have h3 := mul_le_mul_of_nonneg_right h.big (by positivity : 0 ≤ L n ^ 7)
    linarith only [h3,show 1 ≤ L n ^ 7 from one_le_pow₀ h.one]
  refine (add_le_add h1 le_rfl).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h2 (by positivity :
    0 ≤ (n:ℝ) / M n))

theorem wide_bound {n : ℕ} (h : Good n) (ha : OnArcs n) (hk : Transfer n)
    (hAP : ∀ q ∈ Icc 1 (Q n), AP n q)
    (hr : ∀ q ∈ Icc 1 (Q n), RamB q)
    (hd : ∀ q ∈ Icc 1 (Q n), Dens n q)
    (hy : (∫ t in (0:ℝ)..1, ‖Y n t‖ ^ 2) ≤ (n:ℝ) * L n ^ 7) :
    ‖∫ t in (0:ℝ)..1, (W n).indicator (mainFn n) t‖ ≤ L n ^ 18 * ((n:ℝ) / M n) := by
  rw [ha _ (main_cont n) (main_periodic n)]
  simp only [split_integral,sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add
    (maj_all h hAP hr hd hk) (bad_all h ha hAP hy)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) h.m_pos.le)
  have hT := h.nonneg
  have h3 := mul_le_mul_of_nonneg_right h.big (by positivity : 0 ≤ L n ^ 17)
  linarith only [h3,pow_le_pow_right₀ h.one (by decide : 8 ≤ 17),show 0 ≤ L n ^ 17 by positivity]

theorem scale_vanish {n : ℕ} (h : Good n) {e : ℝ} (he : 0 < e) (hle : e⁻¹ ≤ L n) :
    L n ^ 18 * ((n:ℝ) / M n) ≤ e * n := by
  have ht := h.nonneg
  have hm := h.m_pos
  have hc : L n ^ 18 ≤ e * M n := by
    have hh := (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ L n ^ 18)).trans
      (show L n * L n ^ 18 ≤ M n by
        rw [← pow_succ']
        exact (pow_le_pow_right₀ h.one (by decide : 19 ≤ 100)).trans h.l_m)
    exact (inv_mul_le_iff₀ he).mp hh
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ) / M n)).trans
    (le_of_eq (by field_simp))

end FWL
