import Conjectures.SampleCompression.QuadraticBound.TransferScale

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.
noncomputable section
namespace SampleCompression.TransferNumbers
open Real Finish QueryScale TransferScale TransferLaw TransferTail

variable {C d L t R m N : ℝ} {I : Type} [Fintype I]
variable (h : Scale C d L t R m N)
include h

private lemma tail_small {a V x : ℝ} (ha : 0 ≤ a) (hv : 0 < V) (hx : 0 ≤ x)
    (hx' : x ≤ 1) (hav : a ≤ V) (hl : 400*L*V ≤ x^2) :
    tail a V x ≤ 2/d^50 := by
  have hd := h.dp
  have hL := h.lp
  have hw := mul_le_of_le_one_right ha hx'
  unfold tail
  rw [div_eq_mul_inv (2:ℝ), ← exp_log (pow_pos hd 50), ← exp_neg, neg_div]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
  rw [log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_left h.log_le (by norm_num : (0:ℝ) ≤ 50)).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [hl, mul_le_mul_of_nonneg_left (hw.trans hav) hL.le]

lemma jump : 2*(12*scaleB d L) ≤ 1/d := by
  have hd := h.dp
  unfold scaleB
  field_simp
  linarith only [h.lm, h.lp, h.td, le_self_pow₀ h.d1 (show 19 ≠ 0 by decide)]

private lemma window_tail :
    tail (2*(12*scaleB d L)) (windowV t) (log 2-2*windowV t) ≤ 2/d^50 := by
  have hd := h.dp
  have ht := h.tp
  have hL := h.lp
  have hv : 0 < windowV t := by unfold windowV; positivity
  apply tail_small h (by unfold scaleB; positivity) hv (by linarith only [marks h])
  · linarith only [hv, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · apply (jump h).trans
    rw [h.root]
    exact one_div_le_one_div_of_le (pow_pos ht 8) (pow_le_pow_right₀ h.tpos (by decide))
  · refine le_trans (b := ((1:ℝ)/4)^2) ?_ (pow_le_pow_left₀ (by norm_num) (marks h) 2)
    unfold windowV
    field_simp
    have h7 : 7 ≤ t^7 := (show 7 ≤ t by linarith only [large h]).trans
      (le_self_pow₀ h.tpos (by decide))
    linarith only [h.lm, hL, mul_le_mul_of_nonneg_left h7 ht.le]

set_option maxRecDepth 16000 in
private lemma suffix_tail :
    tail (12*scaleB d L) (suffixV t) (tol t) ≤ 2/d^50 := by
  have hd := h.dp
  have ht := h.tp
  have hL := h.lp
  have ha : 0 ≤ 12*scaleB d L := by unfold scaleB; positivity
  apply tail_small h ha (by unfold suffixV; positivity) (by unfold tol; positivity)
  · unfold tol; rw [div_le_iff₀ (by positivity), one_mul]; exact one_le_pow₀ h.tpos
  · apply (show 12*scaleB d L ≤ 1/d by linarith only [jump h, ha]).trans
    rw [h.root]
    exact one_div_le_one_div_of_le (pow_pos ht 878) (pow_le_pow_right₀ h.tpos (by decide))
  · unfold suffixV tol
    field_simp
    linarith only [h.lm, hL, le_self_pow₀ h.tpos (show 98 ≠ 0 by decide)]

set_option maxRecDepth 16000 in
private lemma segment_price :
    (exp (4*segmentV t) + exp (4*segmentV t)) / exp (t^150) ≤ 2/d^50 := by
  have hd := h.dp
  have ht := h.tp
  rw [← two_mul, mul_div_assoc, div_eq_mul_inv (2:ℝ), ← exp_sub,
    ← exp_log (pow_pos hd 50), ← exp_neg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp, log_pow]
  push_cast
  have h5 : 5 ≤ t^25 := (show 5 ≤ t by linarith only [large h]).trans
    (le_self_pow₀ h.tpos (by decide))
  unfold segmentV
  linarith only [mul_le_mul_of_nonneg_right h5 (pow_pos ht 125).le,
    h.log_le, h.lm, h.lp, le_self_pow₀ h.tpos (show 125 ≠ 0 by decide)]

private lemma window_price :
    exp (4*windowV t) ≤ 2 := by
  have ht := h.tp
  have hv : windowV t ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    ((show 8 ≤ t by linarith only [large h]).trans (le_self_pow₀ h.tpos (by decide)))
  rw [← log_le_log_iff (exp_pos _) (by norm_num : (0:ℝ) < 2), log_exp]
  linarith only [marks h, hv]

set_option maxRecDepth 16000 in
private lemma cost_small (hk : (Fintype.card I : ℝ) ≤ 3*t^133) :
    cost (budget h hk) (tail (2*(12*scaleB d L)) (windowV t) (log 2 - 2*windowV t))
      (exp (4*windowV t)) (exp (4*segmentV t)) ≤ 6/d^23 := by
  have hd := h.dp
  have ht := h.tp
  let a := tail (2*(12*scaleB d L)) (windowV t) (log 2 - 2*windowV t)
  have ha : 0 ≤ a := by unfold a tail; positivity
  have hs : √(a*exp (4*windowV t)) ≤ 2/d^25 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (mul_le_mul (window_tail h) (window_price h)
      (exp_pos _).le (by positivity)).trans_eq ?_⟩
    ring
  have hb : a ≤ 2/d^25 := (window_tail h).trans (by gcongr; exact h.d1; decide)
  have hu : t^390 ≤ d := by rw [h.root]; exact pow_le_pow_right₀ h.tpos (by decide)
  unfold cost
  refine (add_le_add (segment_price h) (show (Fintype.card I:ℝ) *
      (a + √(a*exp (4*windowV t))) / tol t ≤ d*(2/d^25 + 2/d^25)*d from ?_)).trans ?_
  · unfold tol
    rw [one_div, div_inv_eq_mul]
    exact mul_le_mul (mul_le_mul (count h hk) (add_le_add hb hs) (by positivity)
      hd.le) hu (by positivity) (by positivity)
  · apply le_trans (b := 2/d^23 + d*(2/d^25 + 2/d^25)*d)
    · gcongr; exact h.d1; decide
    · field_simp
      norm_num

set_option maxRecDepth 16000 in
theorem small (hk : (Fintype.card I : ℝ) ≤ 3*t^133) :
    allowance (budget h hk) (2*(12*scaleB d L)) (12*scaleB d L)
      (windowV t) (segmentV t) (suffixV t) ≤ 1/d^8 := by
  have hd := h.dp
  have hc := cost_small h hk
  have hj := count h hk
  have hf : tail (12*scaleB d L) (suffixV t) (tol t) ≤ 2/d^24 :=
    (suffix_tail h).trans (by gcongr; exact h.d1; decide)
  unfold allowance loss
  rw [mul_comm (2:ℝ), ← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hs : (Fintype.card I:ℝ) * (5 * (tail (12*scaleB d L) (suffixV t) (tol t) +
      tail (12*scaleB d L) (suffixV t) (tol t))) ≤ d * (5*(2/d^24 + 2/d^24)) :=
    mul_le_mul hj (mul_le_mul_of_nonneg_left (add_le_add hf hf) (by norm_num))
      (by unfold tail; positivity) hd.le
  apply le_trans (b := d*(6/d^23+6/d^23+d*(5*(2/d^24+2/d^24))))
  · exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc hc) hs)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hj (by positivity))
  · field_simp
    have hx : 128 ≤ d^6 := (show 128 ≤ d by linarith only [h.td, large h]).trans
      (le_self_pow₀ h.d1 (by decide))
    linarith only [hx]

set_option maxRecDepth 16000 in
theorem premises (hk : (Fintype.card I : ℝ) ≤ 3*t^133) (hm : m ≤ 2*d^2) :
    0 < theta d L m ∧
    2 * (BinaryTrace.lengthBound (budget h hk) (theta d L m) : ℝ) ≤ (budget h hk).N ∧
    0 < (budget h hk).η ∧ 0 < (budget h hk).δ ∧ 0 < scaleB d L ∧
    2*(12*scaleB d L) ≤ 1/2 ∧ 0 ≤ windowV t ∧
    0 < log 2 - 2*windowV t ∧ 0 ≤ suffixV t := by
  have ht := h.tp
  have hl := h.lp
  have hd := h.dp
  have hp := h.mp
  have he : 0 < tol t := by unfold tol; positivity
  exact ⟨by unfold theta; positivity, list_bound h hk hm, he, he,
    by unfold scaleB; positivity,
    (jump h).trans (one_div_le_one_div_of_le (by norm_num)
      (by linarith only [large h,h.td])), by unfold windowV; positivity,
    by linarith only [marks h], by unfold suffixV; positivity⟩

end SampleCompression.TransferNumbers
end
