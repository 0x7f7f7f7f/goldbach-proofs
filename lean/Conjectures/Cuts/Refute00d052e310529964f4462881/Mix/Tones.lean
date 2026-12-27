import Conjectures.Cuts.Refute00d052e310529964f4462881.Wave

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh

open scoped FourierTransform ContDiff SchwartzMap

namespace SelfDual

variable {f g : ℝ → ℂ}

def schwartz (h : SelfDual f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h.smooth
  decay' k n := by
    obtain ⟨C,_,hc⟩ := h.decay n k
    refine ⟨C, fun x => ?_⟩
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_comm]
    exact hc x

theorem fromSchwartz (F : 𝓢(ℝ, ℂ)) (he : ∀ x : ℝ, F (-x) = F x)
    (hf : 𝓕 F = F) : SelfDual F := by
  refine ⟨F.smooth', fun j k => ?_, he, congrArg (fun f : 𝓢(ℝ, ℂ) => (f : ℝ → ℂ)) hf⟩
  obtain ⟨C,hC,hb⟩ := F.decay k j
  refine ⟨C,hC,fun x => ?_⟩
  simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    mul_comm] using hb x

theorem fixed (h : SelfDual f) : 𝓕 h.schwartz = h.schwartz :=
  DFunLike.ext _ _ (fun x => congrFun h.fourier x)

theorem add (h : SelfDual f) (k : SelfDual g) : SelfDual (fun x => f x + g x) := by
  apply fromSchwartz (h.schwartz + k.schwartz)
  · intro x
    change f (-x) + g (-x) = f x + g x
    rw [h.even, k.even]
  have he := (SchwartzMap.fourierTransformCLM ℂ (V:=ℝ) (E:=ℂ)).map_add h.schwartz k.schwartz
  exact he.trans (congrArg₂ (·+·) h.fixed k.fixed)

theorem scale (c : ℂ) (h : SelfDual f) : SelfDual (fun x => c * f x) := by
  apply fromSchwartz (c • h.schwartz)
  · intro x
    change c * f (-x) = c * f x
    rw [h.even]
  have he := (SchwartzMap.fourierTransformCLM ℂ (V:=ℝ) (E:=ℂ)).map_smul c h.schwartz
  exact he.trans (congrArg (c • ·) h.fixed)

end SelfDual

end Mesh

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Mix

def sn (freq x : ℝ) := Real.sin (2*π*freq*x)
def cs (freq x : ℝ) := Real.cos (2*π*freq*x)
def train (κ x : ℝ) := a * sn a x + κ * b * sn b x
def shift (κ x : ℝ) := 2*(a/κ * sn a x * cs b x + κ*b * cs a x * sn b x)

theorem slope_train (κ x : ℝ) : slopeH κ x = -2*π*train κ x := by
  unfold slopeH train sn
  ring

theorem sum_tones (r s x : ℝ) : sn r x * cs s x =
    (sn (r+s) x + sn (r-s) x)/2 := by
  unfold sn cs
  rw [show 2*π*(r+s)*x = 2*π*r*x + 2*π*s*x by ring,
    show 2*π*(r-s)*x = 2*π*r*x - 2*π*s*x by ring, Real.sin_add, Real.sin_sub]
  ring

private theorem double_sn (r x : ℝ) : sn (2*r) x = 2 * sn r x * cs r x := by
  unfold sn cs
  rw [show 2*π*(2*r)*x = 2*(2*π*r*x) by ring, Real.sin_two_mul]

private theorem double_cs (r x : ℝ) : cs (2*r) x = 2 * cs r x^2 - 1 := by
  unfold cs
  rw [show 2*π*(2*r)*x = 2*(2*π*r*x) by ring, Real.cos_two_mul]

theorem split_tones (κ x : ℝ) (hk : κ ≠ 0) :
    carrier κ x * shift κ x - train κ x =
    a/κ * (sn (2*a) x * cs b x) + κ*b * (sn b x * cs (2*a) x) +
      a * (sn a x * cs (2*b) x) + κ^2*b * (sn (2*b) x * cs a x) := by
  change (cs a x + κ*cs b x)*_ - _ = _
  rw [double_sn, double_cs, double_cs, double_sn, shift, train]
  field_simp
  ring

theorem square_a : a^2 = 5/4 := by
  rw [a, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem square_b : b^2 = 13/4 := by
  rw [b, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem angle_a : angle a = π/2 := by rw [angle, square_a]; ring
theorem angle_b : angle b = π+π/2 := by rw [angle, square_b]; ring

private theorem ab : 4*a*b = Real.sqrt 65 := by
  rw [show (65:ℝ)=5*13 by norm_num, Real.sqrt_mul (by norm_num), a, b]
  ring

private theorem off_tone {freq : ℝ} {u v : ℚ} (hv : v ≠ 0)
    (he : freq^2 = (u:ℝ) + v * Real.sqrt 65) :
    Real.cos (angle freq) ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp hz
  rw [angle, he] at hk
  have ht : Irrational (Real.sqrt 65) := by
    rw [irrational_sqrt_ofNat_iff]
    decide +kernel
  apply ht.ne_rat ((2*(k:ℚ) + 1 + 1/4-u)/v)
  push_cast
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  rw [eq_div_iff hv']
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith

theorem mixed_ab :
    Real.cos (angle (2*a+b)) ≠ 0 ∧ Real.cos (angle (2*a-b)) ≠ 0 ∧
    Real.cos (angle (b+2*a)) ≠ 0 ∧ Real.cos (angle (b-2*a)) ≠ 0 := by
  have h1 : Real.cos (angle (2*a+b)) ≠ 0 := by
    apply off_tone (u:=33/4) (v:=1) (by norm_num)
    push_cast
    linarith [square_a, square_b, ab]
  have h2 : Real.cos (angle (2*a-b)) ≠ 0 := by
    apply off_tone (u:=33/4) (v:=-1) (by norm_num)
    push_cast
    linarith [square_a, square_b, ab]
  refine ⟨h1,h2, ?_, ?_⟩
  · rw [add_comm b (2*a)]
    exact h1
  · rw [show b-2*a = -(2*a-b) by ring, angle, neg_sq]
    exact h2

theorem mixed_ba :
    Real.cos (angle (2*b+a)) ≠ 0 ∧ Real.cos (angle (2*b-a)) ≠ 0 ∧
    Real.cos (angle (a+2*b)) ≠ 0 ∧ Real.cos (angle (a-2*b)) ≠ 0 := by
  have h1 : Real.cos (angle (2*b+a)) ≠ 0 := by
    apply off_tone (u:=57/4) (v:=1) (by norm_num)
    push_cast
    linarith [square_a, square_b, ab]
  have h2 : Real.cos (angle (2*b-a)) ≠ 0 := by
    apply off_tone (u:=57/4) (v:=-1) (by norm_num)
    push_cast
    linarith [square_a, square_b, ab]
  refine ⟨h1,h2, ?_, ?_⟩
  · rw [add_comm a (2*b)]
    exact h1
  · rw [show a-2*b = -(2*b-a) by ring, angle, neg_sq]
    exact h2

end Mesh.Mix

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Mix

def Tame (F : ℝ → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  (∀ x : ℝ, |F x| ≤ C) ∧ ∀ x y : ℝ, |F x-F y| ≤ C*|x-y|

variable {F G : ℝ → ℝ}

theorem Tame.smul (c : ℝ) (h : Tame F) : Tame (fun x => c * F x) := by
  obtain ⟨C,hC,hb,hl⟩ := h
  refine ⟨(|c|+1)*C, by positivity, fun x => ?_, fun x y => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (by linarith) (hb x) (abs_nonneg _) (by positivity)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul (by linarith) (hl x y) (abs_nonneg _) (by positivity)

theorem Tame.add (h : Tame F) (g : Tame G) : Tame (fun x => F x+G x) := by
  obtain ⟨C,hC,hb,hl⟩ := h
  obtain ⟨D,hD,hd,hm⟩ := g
  refine ⟨C+D, by positivity, fun x => (abs_add_le _ _).trans (add_le_add (hb x) (hd x)),
    fun x y => ?_⟩
  rw [show F x + G x - (F y + G y) = (F x-F y)+(G x-G y) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hl _ _) (hm _ _))

theorem Tame.mul (h : Tame F) (g : Tame G) : Tame (fun x => F x * G x) := by
  obtain ⟨C,hC,hb,hl⟩ := h
  obtain ⟨D,hD,hd,hm⟩ := g
  refine ⟨2*C*D, by positivity, fun x => ?_, fun x y => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul ((hb x).trans (by linarith)) (hd x) (abs_nonneg _) (by positivity)
  rw [show F x * G x - F y * G y = (F x-F y)*G x + F y*(G x-G y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hl x y) (hd x) (abs_nonneg _) (by positivity))
    (mul_le_mul (hb y) (hm x y) (abs_nonneg _) hC.le)).trans ?_
  exact le_of_eq (by ring)

theorem tame_sn (freq : ℝ) : Tame (sn freq) := by
  refine ⟨1+|2*π*freq|, by positivity, fun x =>
    (Real.abs_sin_le_one _).trans (le_add_of_nonneg_right (abs_nonneg _)), fun x y => ?_⟩
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

theorem tame_cs (freq : ℝ) : Tame (cs freq) := by
  refine ⟨1+|2*π*freq|, by positivity, fun x =>
    (Real.abs_cos_le_one _).trans (le_add_of_nonneg_right (abs_nonneg _)), fun x y => ?_⟩
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

theorem tame_H (κ : ℝ) : Tame (carrier κ) :=
  (tame_cs a).add ((tame_cs b).smul κ)
theorem tame_J (κ : ℝ) : Tame (slopeH κ) := by
  simp_rw [show slopeH κ = fun x => -2*π*train κ x from funext (slope_train κ)]
  exact (((tame_sn a).smul a).add ((tame_sn b).smul (κ*b))).smul _
theorem tame_V (κ : ℝ) : Tame (shift κ) :=
  ((((tame_sn a).smul (a/κ)).mul (tame_cs b)).add
    (((tame_cs a).smul (κ*b)).mul (tame_sn b))).smul 2

theorem deriv_H (κ x : ℝ) : HasDerivAt (carrier κ) (slopeH κ x) x := by
  have h (r : ℝ) : HasDerivAt (cs r) (-Real.sin (2*π*r*x)*(2*π*r)) x := by
    simpa [cs] using! ((hasDerivAt_id' x).const_mul (2*π*r)).cos
  convert (h a).add ((h b).const_mul κ) using 1
  · rfl
  unfold slopeH
  ring

theorem taylor_H (κ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
    |carrier κ y - (carrier κ x + slopeH κ x*(y-x))| ≤ C*|y-x|^2 := by
  obtain ⟨C,hC,_,hl⟩ := tame_J κ
  refine ⟨C,hC,fun x y => ?_⟩
  let f := fun t => carrier κ t - (carrier κ x + slopeH κ x * (t-x))
  have hf (t : ℝ) : HasDerivAt f (slopeH κ t - slopeH κ x) t := by
    simpa [f] using! (deriv_H κ t).sub ((((hasDerivAt_id' t).sub_const x).const_mul
      (slopeH κ x)).const_add (carrier κ x))
  have he : ∀ t ∈ uIcc x y, ‖deriv f t‖ ≤ C * |y-x| := by
    intro t ht
    rw [(hf t).deriv, Real.norm_eq_abs]
    refine (hl t x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rcases mem_uIcc.mp ht with ⟨hx,hy⟩|⟨hy,hx⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr (hy.trans hx))]
      linarith
  have hm := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (fun t _ => (hf t).differentiableAt) he left_mem_uIcc right_mem_uIcc
  have hz : f x = 0 := by simp [f]
  rw [hz, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans (le_of_eq (by ring))

end Mesh.Mix

end
