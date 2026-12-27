import Mathlib

namespace TLS01

private theorem im_sign_bounds (z : ℂ) (hz : ‖z‖ = 1)
    (hr : |z.re - 1 / 2| < 1 / 100) :
    2 / 5 ≤ z.re ∧ (0 < z.im → 4 / 5 ≤ z.im) ∧ (¬ 0 < z.im → 4 / 5 ≤ -z.im) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  have h : 2 / 5 ≤ z.re := by linarith
  have h' : z.re ≤ 3 / 5 := by linarith
  have he := Complex.sq_norm_sub_sq_re z
  rw [hz] at he
  have hs : (4 / 5 : ℝ)^2 ≤ z.im^2 := by nlinarith only [he,h,h']
  refine ⟨h, ?_, ?_⟩
  · intro hi
    nlinarith only [hs,hi]
  · intro hi
    nlinarith only [hs,not_lt.mp hi]

private theorem im_prod_bound (z c : ℂ) (hz : ‖z‖ = 1) (hc : ‖c‖ = 1)
    (hrc : |c.re| < 1/100) (hrt : |(z*c).re| < 1/100) : |z.im| < 1/10 := by
  have hrz := Complex.abs_re_le_norm z
  rw [hz] at hrz
  have hsmall : |z.re * c.re| ≤ 1/100 := by
    rw [abs_mul]
    simpa using mul_le_mul hrz hrc.le (abs_nonneg _) zero_le_one
  have him : 9 / 10 ≤ |c.im| := by
    have hc' := Complex.sq_norm_sub_sq_re c
    rw [hc] at hc'
    nlinarith only [hrc, abs_nonneg c.re, abs_nonneg c.im, hc',sq_abs c.re,sq_abs c.im]
  have hprod : |z.im| * |c.im| < 1 / 50 := by
    rw [← abs_mul, show z.im*c.im = z.re*c.re - (z*c).re by rw [Complex.mul_re]; ring]
    linarith only [abs_sub (z.re*c.re) (z*c).re, hsmall,hrt]
  nlinarith only [him,hprod,abs_nonneg z.im]

theorem opposite (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hra : |a.re - 1/2| < 1/100) (hrb : |b.re - 1/2| < 1/100)
    (hrc : |c.re| < 1/100) (hrt : |(a*b*c).re| < 1/100) :
    (0 < a.im ↔ ¬ 0 < b.im) := by
  obtain ⟨ar,ap,an⟩ := im_sign_bounds a ha hra
  obtain ⟨br,bp,bn⟩ := im_sign_bounds b hb hrb
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (im_prod_bound (a*b) c (by rw [norm_mul,ha,hb,one_mul]) hc hrc hrt)
  rw [Complex.mul_im] at h₁ h₂
  constructor
  · intro h k
    nlinarith only [ar,br,ap h,bp k,h₂]
  · intro k
    by_contra h
    nlinarith only [ar,br,an h,bn k,h₁]

end TLS01
