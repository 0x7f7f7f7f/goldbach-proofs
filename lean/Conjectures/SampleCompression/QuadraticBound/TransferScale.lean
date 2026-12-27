import Conjectures.SampleCompression.QuadraticBound.UniformDriving

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.TransferScale

open Real Finset SampleCompression.Finish SampleCompression.QueryScale
open SampleCompression.Permanent SampleCompression.TransferLaw
open SampleCompression.BinaryTrace SampleCompression.TransferTail

variable {C d L t R m N : ℝ} {n : ℕ} {I : Type} [Fintype I]

def windowV (t : ℝ) := 1 / t^8
def segmentV (t : ℝ) := t^125
def suffixV (t : ℝ) := 1 / t^878
def tol (t : ℝ) := 1 / t^390

private theorem log2_low : (1:ℝ)/2 ≤ log 2 := by
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at a
  linarith

private theorem log2_up : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

variable (h : Scale C d L t R m N)
include h

theorem large : 4000000 ≤ t := by linarith only [h.constant, h.cm]

theorem marks : 1/4 ≤ log 2 - 2 * windowV t := by
  have he : 8 ≤ t^8 := (show 8 ≤ t by linarith only [large h]).trans
    (le_self_pow₀ h.tpos (by decide))
  have hw : windowV t ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) he
  linarith only [hw, log2_low]

set_option maxRecDepth 16000 in
theorem count (hk : (Fintype.card I : ℝ) ≤ 3*t^133) :
    (Fintype.card I : ℝ) ≤ d := by
  have ht := h.tp
  rw [h.root]
  exact hk.trans ((mul_le_mul_of_nonneg_right (show 3 ≤ t by linarith only [h.t6])
    (pow_pos ht 133).le).trans (by
      rw [← pow_succ']; exact pow_le_pow_right₀ h.tpos (by decide)))

theorem log_bound : log (1 + d^4) ≤ 5*L := by
  have hd := h.dp
  have hr : 1 + d^4 ≤ 2*d^4 := by linarith only [one_le_pow₀ (n := 4) h.d1]
  apply (log_le_log (by positivity) hr).trans
  rw [log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith only [log2_up, h.log_le, h.l1]

set_option maxRecDepth 16000 in
theorem fits (hk : (Fintype.card I : ℝ) ≤ 3*t^133) :
    t^510 * ((Fintype.card I : ℝ) * (36*tol t + 18*tol t) + 34*tol t) +
    2*log (1+d^4) + 102*t^150 ≤ t^290 := by
  have ht := h.tp
  have main : t^510 * ((Fintype.card I : ℝ) * (36*tol t + 18*tol t) + 34*tol t) ≤
      196*t^253 := by
    apply le_trans (b := t^510 * ((3*t^133) * (36*tol t + 18*tol t) + 34*tol t))
    · have hx : 0 < tol t := by unfold tol; positivity
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_right hk (by positivity)) _)
        (by positivity)
    · have e : t^510 * (3*t^133 * (36*tol t + 18*tol t) + 34*tol t) =
          162*t^253 + 34*t^120 := by
        unfold tol
        field_simp
        ring
      rw [e]
      linarith only [pow_le_pow_right₀ h.tpos (show 120 ≤ 253 by decide)]
  have h150 : t^150 ≤ t^253 := pow_le_pow_right₀ h.tpos (by decide)
  have h1 : L ≤ t^253 := (show L ≤ t by linarith only [h.lm,h.lp]).trans
    (le_self_pow₀ h.tpos (by decide))
  have hmax : 308*t^253 ≤ t^290 := by
    apply le_trans (mul_le_mul_of_nonneg_right (show 308 ≤ t by linarith only [large h])
      (pow_pos ht 253).le)
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.tpos (by decide)
  linarith only [main, h150, h1, hmax, log_bound h]

def budget (hk : (Fintype.card I : ℝ) ≤ 3*t^133) : Budget I where
  a := t^290
  b := t^510
  N := d^4
  η := tol t
  e := tol t
  δ := tol t
  κ := t^150
  a_nonneg := (pow_pos h.tp _).le
  b_nonneg := (pow_pos h.tp _).le
  N_nonneg := (pow_pos h.dp _).le
  fits := fits h hk

theorem list_bound (hk : (Fintype.card I : ℝ) ≤ 3*t^133) (hm : m ≤ 2*d^2) :
    2 * (lengthBound (budget h hk) (theta d L m) : ℝ) ≤ (budget h hk).N := by
  let l := lengthBound (budget h hk) (theta d L m)
  have hd := h.dp
  have ht := h.tp
  have hl : (l:ℝ) * (d*L) ≤ 2*t^290*m := h.list_width (j := l) le_rfl
  have hw : (l:ℝ) * d ≤ 4*d^3 := by
    calc
      _ ≤ (l:ℝ) * (d*L) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hd.le h.l1) (Nat.cast_nonneg _)
      _ ≤ 2*t^290*m := hl
      _ ≤ 2*d*(2*d^2) := by
        have e : t^290 ≤ d := by rw [h.root]; exact pow_le_pow_right₀ h.tpos (by decide)
        exact mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num)) hm h.mp.le (by positivity)
      _ = _ := by ring
  have h8 : 8 ≤ d^2 := (show 8 ≤ d by linarith only [h.td, large h]).trans
    (le_self_pow₀ h.d1 (by decide))
  change 2*(l:ℝ) ≤ d^4
  apply le_of_mul_le_mul_right _ hd
  linarith only [hw, mul_le_mul_of_nonneg_right h8 (pow_pos hd 3).le]

end SampleCompression.TransferScale
end
