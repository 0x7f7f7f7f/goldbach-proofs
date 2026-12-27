import Conjectures.TriangleLogSaving.Ig04.Core

/-! Uniform spectral separation for the tent on the logarithmic axis. -/

noncomputable section
namespace Ig04Core

open Filter Set
open scoped Topology Real ComplexConjugate

def decay (x : ℝ) : ℝ := Real.exp (-x / 4)
def tilt (x : ℝ) : ℝ := (1 - decay x)^2 / (x^2 * Quarter.normal)
def loss (x t : ℝ) : ℝ :=
  1 - x^2 * decay x / (16 * (1 - decay x)^2) * Real.sinc (t / 8)^2
def gap (x t : ℝ) : ℝ := loss x t / (x^2 + t^2)
def v : ℝ := gap β 0
def κ : ℝ := v * π^2

lemma decay_pos (x : ℝ) : 0 < decay x := Real.exp_pos _
lemma decay_lt {x : ℝ} (hx : 0 < x) : decay x < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

lemma tilt_pos {x : ℝ} (hx : 0 < x) : 0 < tilt x :=
  div_pos (sq_pos_of_pos (sub_pos.mpr (decay_lt hx))) (mul_pos (sq_pos_of_pos hx) Quarter.normal_pos)

lemma tilt_beta : tilt β = normT := by
  unfold tilt normT decay
  rw [sub_sq_comm]

lemma tilt_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : tilt y ≤ tilt x := by
  have hy := hx.trans_le h
  have he : decay x * (1 + x / 4) ≤ 1 := by
    have hf := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / 4)) (decay_pos x).le
    rwa [add_comm (x/4) 1, show decay x * Real.exp (x / 4) = 1 by
      rw [decay, ← Real.exp_add, show -x / 4 + x / 4 = 0 by ring, Real.exp_zero]] at hf
  have hf : decay x * (1 - (y - x) / 4) ≤ decay y := by
    convert mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(y - x) / 4)) (decay_pos x).le using 1
    · ring
    rw [decay, decay, ← Real.exp_add]
    congr 1; ring
  have hr : (1 - decay y) * x ≤ (1 - decay x) * y := by
    nlinarith only [mul_le_mul_of_nonneg_left hf hx.le,
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)]
  have hs := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (decay_lt hy).le) hx.le) hr 2
  rw [mul_pow, mul_pow] at hs
  unfold tilt
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hy) Quarter.normal_pos)
    (mul_pos (sq_pos_of_pos hx) Quarter.normal_pos), ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs Quarter.normal_pos.le

lemma loss_zero_pos {x : ℝ} (hx : 0 < x) : 0 < loss x 0 := by
  have hu := Real.self_lt_sinh_iff.mpr (show 0 < x / 8 by positivity)
  rw [Real.sinh_eq] at hu
  have he := mul_lt_mul_of_pos_right hu (Real.exp_pos (-(x/8)))
  have h₁ : Real.exp (x/8) * Real.exp (-(x/8)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₂ : Real.exp (-(x/8)) * Real.exp (-(x/8)) = decay x := by
    rw [← Real.exp_add,decay,show -(x/8) + -(x/8) = -x/4 by ring]
  have h₃ : x * Real.exp (-(x/8)) < 4 * (1 - decay x) := by
    linarith only [h₁,h₂,he]
  have hs := pow_lt_pow_left₀ h₃ (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, mul_pow, show Real.exp (-(x/8))^2 = decay x by rw [sq,h₂]] at hs
  simp only [loss,zero_div,Real.sinc_zero,one_pow,mul_one]
  rw [sub_pos, div_lt_iff₀ (by have := decay_lt hx; positivity), one_mul]
  linarith only [hs]

lemma loss_ge (x t : ℝ) : loss x 0 ≤ loss x t := by
  have hh := Real.abs_sinc_le_one (t/8)
  have h₁ : (Real.sinc (t/8))^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  simp only [loss, zero_div, Real.sinc_zero, one_pow, mul_one]
  exact sub_le_sub_left (mul_le_of_le_one_right (by have := decay_pos x; positivity) h₁) _

lemma gap_pos {x : ℝ} (hx : 0 < x) (t : ℝ) : 0 < gap x t :=
  div_pos ((loss_zero_pos hx).trans_le (loss_ge x t)) (by positivity)

lemma v_pos : 0 < v := gap_pos beta_pos 0
lemma kappa_pos : 0 < κ := mul_pos v_pos (sq_pos_of_pos Real.pi_pos)

lemma gap_cont : ContinuousAt (fun z : ℂ => gap z.re z.im) (β : ℂ) := by
  unfold gap loss decay
  have hd : 0 < 1 - Real.exp (-β / 4) := sub_pos.mpr (decay_lt beta_pos)
  have hs := beta_pos
  have h₁ : Continuous (fun z : ℂ => Real.sinc (z.im / 8)) := Real.continuous_sinc.comp (by fun_prop)
  fun_prop (disch := simp only [Complex.ofReal_re, Complex.ofReal_im]; positivity)

lemma loss_cont : ContinuousAt (fun x : ℝ => loss x 0) β := by
  unfold loss decay
  have hd : 0 < 1 - Real.exp (-β / 4) := sub_pos.mpr (decay_lt beta_pos)
  fun_prop (disch := positivity)

lemma sinc_cos (t : ℝ) : 1 - Real.cos (t / 4) = t^2 * Real.sinc (t/8)^2 / 32 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [show t / 4 = 2 * (t / 8) by ring, Real.cos_two_mul_eq_one_sub,
    Real.sinc_of_ne_zero (by positivity : t / 8 ≠ 0)]
  field_simp
  ring

lemma num_norm (s : ℂ) :
    ‖Complex.exp (-s / 4) - 1‖^2 =
    (1 - decay s.re)^2 + decay s.re * s.im^2 * Real.sinc (s.im/8)^2 / 16 := by
  have hsub (w : ℂ) : ‖w - 1‖^2 = ‖w‖^2 + 1 - 2 * w.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im]
    ring
  have he : (-s / 4).re = -s.re / 4 := by simp
  have hi : (-s / 4).im = -(s.im / 4) := by simp [neg_div]
  rw [hsub, Complex.norm_exp, Complex.exp_re, he, hi, Real.cos_neg]
  unfold decay
  linarith only [congrArg (fun u => Real.exp (-s.re/4) * u) (sinc_cos s.im)]

lemma W_norm {s : ℂ} (hs : 0 < s.re) :
    ‖Quarter.W (-s)‖ = tilt s.re * (1 - gap s.re s.im * s.im ^ 2) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hp := sub_pos.mpr (decay_lt hs)
  have hn := Quarter.normal_pos
  have hm : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by linarith [Complex.sq_norm_sub_sq_re s]
  rw [Quarter.W_formula (neg_ne_zero.mpr hs0), norm_div, norm_mul, norm_pow, norm_pow,
    Complex.norm_of_nonneg hn.le, norm_neg, hm, num_norm]
  unfold tilt gap loss
  field_simp
  ring

lemma W_real {x : ℝ} (hx : 0 < x) : Quarter.W (-(x:ℂ)) = (tilt x : ℂ) := by
  rw [Quarter.W_formula (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx.ne'))]
  unfold tilt decay
  push_cast
  rw [sub_sq_comm (1 : ℂ), neg_sq]

lemma seedM_norm {s : ℂ} (hs : 0 < s.re) (T : ℝ) :
    ‖seedM T s‖ = Real.exp ((β - s.re) * T) * (tilt s.re / normT) *
      (1 - gap s.re s.im * s.im^2) := by
  rw [seedM, norm_mul, norm_mul, Complex.norm_of_nonneg (scaled_pos T).le, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    W_norm hs, scaled, sub_mul, Real.exp_sub, neg_mul, Real.exp_neg]
  ring

lemma seedM_small {s : ℂ} {T : ℝ} (hT : 0 < T) (ha : β < s.re) : ‖seedM T s‖ < 1 := by
  have hs := beta_pos.trans ha
  rw [seedM_norm hs]
  have h₁ : Real.exp ((β - s.re) * T) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr ha) hT)
  have h₂ : tilt s.re / normT ≤ 1 := (div_le_one normT_pos).mpr (tilt_beta ▸ tilt_mono beta_pos ha.le)
  have h₃ : 1 - gap s.re s.im * s.im^2 ≤ 1 :=
    sub_le_self _ (mul_nonneg (gap_pos hs _).le (sq_nonneg _))
  have h₄ := div_pos (tilt_pos hs) normT_pos
  exact lt_of_le_of_lt (mul_le_of_le_one_right (mul_pos (Real.exp_pos _) h₄).le h₃)
    ((mul_le_of_le_one_right (Real.exp_pos _).le h₂).trans_lt h₁)

lemma seedM_conj {s : ℂ} (hs : 0 < s.re) (T : ℝ) :
    seedM T (conj s) = conj (seedM T s) := by
  have h : s ≠ 0 := by intro e; simp [e] at hs
  have hc : conj s ≠ 0 := by simpa using h
  rw [seedM,seedM,Quarter.W_formula (neg_ne_zero.mpr hc),Quarter.W_formula (neg_ne_zero.mpr h)]
  simp [← Complex.exp_conj, map_ofNat]

end Ig04Core
