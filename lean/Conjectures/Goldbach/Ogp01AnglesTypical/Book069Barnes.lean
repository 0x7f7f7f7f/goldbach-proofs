import Conjectures.Goldbach.Ogp01AnglesTypical.Book065OffDiagonal
import Conjectures.Goldbach.Ogp01AnglesTypical.Book068Descent
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Barnes.PNShift
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
theorem move_weight {F : ℂ → ℂ} {a b C y : ℝ} (hy : 0 < y)
    (ha : 1/4 ≤ |a|) (hb : 1/4 ≤ |b|)
    (hd : ∀ z : ℂ, z.re ∈ Set.uIcc a b → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re ∈ Set.uIcc a b → 1/4 ≤ ‖z‖ → ‖F z‖ * size z.im ^ 2 ≤ C) :
    readout F a y = readout F b y := by
  have h (t : ℝ) (ht : t ∈ Set.uIcc a b) (hp : 1/4 ≤ |t|) : Slice F t C :=
    ⟨fun z hz => hd z (hz.symm ▸ ht),fun z hz => hg z (hz.symm ▸ ht)
      (hp.trans (by rw [← hz];exact abs_re_le_norm _))⟩
  obtain ⟨B,hb'⟩ := (isCompact_uIcc (a:=a) (b:=b)).exists_bound_of_continuousOn
    (show ContinuousOn (fun x : ℝ => y^(-x)) _ by fun_prop (disch:=exact Or.inl hy.ne'))
  apply move (C:=C*B) (fun z hz => weight_diff (hd z hz) hy) _
    ((h _ Set.left_mem_uIcc ha).int_weight hy) ((h _ Set.right_mem_uIcc hb).int_weight hy)
  intro z hz ht
  rw [weight_norm _ hy,mul_right_comm]
  have hp := hg z hz (by linarith [abs_im_le_norm z])
  have h₁ : ‖F z‖ * size z.im ≤ C :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (size_ge z.im) (by decide : (2:ℕ) ≠ 0))
      (norm_nonneg _)).trans hp
  have h₂ := hb' z.re hz
  rw [Real.norm_of_nonneg (by positivity)] at h₂
  exact mul_le_mul h₁ h₂ (by positivity) ((mul_nonneg (norm_nonneg _) (size_pos _).le).trans h₁)
variable {C s : ℝ} (hc : Cost C) (hs : Initial s)
include hc hs
theorem Cost.sine_slice {a : ℝ} (ha : -(3/4) ≤ a) (hb : a ≤ 1/4) (hn : 1/4 ≤ |a|) :
    Slice (sine s) a (envelope C) := by
  refine ⟨fun z hz => sine_diff hs (by linarith) (by linarith),fun z hz => ?_⟩
  exact hc.sine_bound hs (by linarith) (by linarith)
    (hn.trans (by rw [← hz];exact abs_re_le_norm _))
theorem Cost.cosine_slice : Slice (cosine s) (1/4) (envelope C) :=
  ⟨fun _ h => cosine_diff hs h,fun _ h => hc.cosine_bound hs h⟩
theorem Cost.wave_slice (y : ℝ) {a : ℝ} (ha : 1/4 ≤ a) (hb : a ≤ 3/2) :
    Slice (wave s y) a (envelope C) :=
  ⟨fun _ h => wave_diff hs y (by linarith) (by linarith),
    fun _ h => hc.wave_bound hs y (by linarith) (by linarith)⟩
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNParts
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
variable {s y : ℝ} (hs : Initial s) (hy : 0 < y)
include hs hy
theorem H_wave : coreH s y = readout (wave s y) (1/4) y := by
  obtain ⟨C,hc⟩ := exists_cost
  rw [H_eq]
  apply move_weight (C:=envelope C) hy (by norm_num) (by norm_num)
  · intro z hz
    rw [Set.uIcc_of_ge (by norm_num : (1:ℝ)/4 ≤ 3/2)] at hz
    exact wave_diff hs y hz.1 hz.2
  intro z hz _
  rw [Set.uIcc_of_ge (by norm_num : (1:ℝ)/4 ≤ 3/2)] at hz
  exact hc.wave_bound hs y hz.1 hz.2
theorem sine_move : readout (sine s) (1/4) y = readout (sine s) (-(3/4)) y := by
  obtain ⟨C,hc⟩ := exists_cost
  apply move_weight (C:=envelope C) hy (by norm_num) (by norm_num)
  · intro z hz
    rw [Set.uIcc_of_ge (by norm_num : -((3:ℝ)/4) ≤ 1/4)] at hz
    exact sine_diff hs hz.1 hz.2
  intro z hz hn
  rw [Set.uIcc_of_ge (by norm_num : -((3:ℝ)/4) ≤ 1/4)] at hz
  exact hc.sine_bound hs hz.1 hz.2 hn
theorem H_parts : coreH s y = readout (sine s) (-(3/4)) y * Complex.cos (ε₀*y-δ₀:ℝ) -
    readout (cosine s) (1/4) y * Complex.sin (ε₀*y-δ₀:ℝ) := by
  obtain ⟨C,hc⟩ := exists_cost
  have ht := hc.sine_slice hs (a:=1/4) (by norm_num) le_rfl (by norm_num)
  have hv := hc.cosine_slice hs
  rw [H_wave hs hy,← sine_move hs hy]
  unfold readout verticalInt
  rw [← integral_mul_const,← integral_mul_const,← integral_sub
    ((ht.int_weight hy).mul_const _) ((hv.int_weight hy).mul_const _)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have hn : line (1/4) t ≠ 0 := by intro h;have := congrArg re h;norm_num at this
  dsimp only [weight]
  rw [wave_eq _ _ hn]
  ring
theorem H_cont : ContinuousAt (coreH s) y := by
  obtain ⟨C,hc⟩ := exists_cost
  have ht := hc.sine_slice hs (a:= -(3/4)) le_rfl (by norm_num) (by norm_num)
  have hv := hc.cosine_slice hs
  refine ContinuousAt.congr (((ht.cont hy).mul (by fun_prop :
    ContinuousAt (fun x : ℝ => Complex.cos (ε₀*x-δ₀:ℝ)) y)).sub ((hv.cont hy).mul
    (by fun_prop : ContinuousAt (fun x : ℝ => Complex.sin (ε₀*x-δ₀:ℝ)) y))) ?_
  filter_upwards [lt_mem_nhds hy] with x hx
  exact (H_parts hs hx).symm
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNMellin
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
open Asymptotics
def wall : ℝ := if δ₀ = 0 then -(3/4) else 1/4
theorem wall_le : wall ≤ 1/4 := by unfold wall;split <;> norm_num
def Window (w : ℂ) := wall < w.re ∧ w.re < 3/2
variable {s : ℝ} (hs : Initial s)
include hs
theorem H_top : coreH s =O[atTop] (fun y : ℝ => y ^ (-(3/2:ℝ))) := by
  obtain ⟨C,hc⟩ := exists_cost
  refine Asymptotics.isBigO_iff.mpr ⟨mass (envelope C),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [Real.norm_of_nonneg (by positivity),H_eq]
  exact (hc.wave_slice hs y (by norm_num) (le_refl (3/2))).bound hy
theorem H_zero_even (hδ : δ₀ = 0) : coreH s =O[𝓝[>] 0] (fun y : ℝ => y ^ (-(-(3/4:ℝ)))) := by
  obtain ⟨C,hc⟩ := exists_cost
  let L := mass (envelope C)
  refine Asymptotics.isBigO_iff.mpr ⟨L+L,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  have ht := hc.sine_slice hs (a:= -(3/4)) le_rfl (by norm_num) (by norm_num)
  have hv := hc.cosine_slice hs
  have h₁ : ‖Complex.cos (ε₀*y:ℝ)‖ ≤ 1 := by
    rw [← ofReal_cos,norm_real,Real.norm_eq_abs];exact Real.abs_cos_le_one _
  have h₂ : ‖Complex.sin (ε₀*y:ℝ)‖ ≤ y := by
    rw [← ofReal_sin,norm_real,Real.norm_eq_abs]
    exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul,ε_abs,one_mul,abs_of_pos hy])
  have h₃ : 0 ≤ L := by
    unfold L mass
    exact integral_nonneg (fun t => mul_nonneg hc.envelope_nn (inv_nonneg.mpr (sq_nonneg _)))
  rw [H_parts hs hy,hδ,sub_zero,Real.norm_of_nonneg (by positivity),add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  apply add_le_add
  · exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans (ht.bound hy)
  apply (mul_le_mul (hv.bound hy) h₂ (norm_nonneg _) (by change 0 ≤ L * _;positivity)).trans_eq
  rw [mul_assoc,← Real.rpow_add_one hy.ne']
  norm_num [L]
theorem H_zero : coreH s =O[𝓝[>] 0] (fun y : ℝ => y ^ (-wall)) := by
  unfold wall
  split
  · exact H_zero_even hs ‹_›
  obtain ⟨C,hc⟩ := exists_cost
  refine Asymptotics.isBigO_iff.mpr ⟨mass (envelope C),?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  rw [Real.norm_of_nonneg (by positivity),H_wave hs hy]
  exact (hc.wave_slice hs y le_rfl (by norm_num)).bound hy
theorem H_local : LocallyIntegrableOn (coreH s) (Set.Ioi 0) := by
  have hc : ContinuousOn (coreH s) (Set.Ioi 0) :=
    fun _ hy => (H_cont hs hy).continuousWithinAt
  exact hc.locallyIntegrableOn measurableSet_Ioi
theorem H_convergent {w : ℂ} (hw : Window w) : MellinConvergent (coreH s) w :=
  mellinConvergent_of_isBigO_rpow (H_local hs) (H_top hs) hw.2 (H_zero hs) hw.1
theorem H_mellin_diff {w : ℂ} (hw : Window w) : DifferentiableAt ℂ (mellin (coreH s)) w :=
  mellin_differentiableAt_of_isBigO_rpow (H_local hs) (H_top hs) hw.2 (H_zero hs) hw.1
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PORates
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
open Hankel (euler laplace laplace_eq euler_int decay decay_int euler_norm)
def phase (r : ℝ) (u a : ℂ) :=
  (cexp (-((π*u/2+δ₀))*I) * ((r:ℂ )-ε₀*I)^(-a) -
    cexp ((π*u/2+δ₀)*I) * ((r:ℂ )+ε₀*I)^(-a)) * I / 2
theorem phase_cont (u a : ℂ) : ContinuousAt (fun r => phase r u a) 0 := by
  have hm : ((0:ℝ):ℂ )-ε₀*I ∈ slitPlane := by rcases ε_or with h|h <;> simp [mem_slitPlane_iff,h]
  have hp : ((0:ℝ):ℂ )+ε₀*I ∈ slitPlane := by rcases ε_or with h|h <;> simp [mem_slitPlane_iff,h]
  unfold phase
  fun_prop
theorem phase_zero (u w : ℂ) : phase 0 u (w-u) = Complex.sin (π*(u/2-ε₀*(w-u)/2)+δ₀) := by
  rw [phase,ofReal_zero,zero_sub,zero_add]
  rcases ε_or with he|he
  · rw [he,ofReal_one,one_mul,one_mul,cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),
      cpow_def_of_ne_zero I_ne_zero,log_neg_I,log_I,← exp_add,← exp_add,Complex.sin]
    ring_nf
  rw [he,ofReal_neg,ofReal_one,neg_one_mul I,neg_neg,cpow_def_of_ne_zero I_ne_zero,
    cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),log_I,log_neg_I,← exp_add,← exp_add,Complex.sin]
  ring_nf
theorem rate_bound {b a : ℂ} (hb : 0 ≤ b.re) (hn : 1 ≤ ‖b‖) (ha : 0 ≤ a.re) :
    ‖b^(-a)‖ ≤ heat a.im := by
  have hn' : b ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [norm_cpow_of_ne_zero hn',neg_re,neg_im,mul_neg,Real.exp_neg,div_inv_eq_mul]
  apply (mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr ha))).trans
  apply Real.exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_arg_le_pi_div_two_iff.mpr hb) (abs_nonneg _)
theorem phase_bound {r : ℝ} {a : ℂ} (hr : 0 ≤ r) (ha : 0 ≤ a.re) (u : ℂ) :
    ‖phase r u a‖ ≤ heat u.im * heat a.im := by
  have h₁ : ‖cexp (-((π*u/2+δ₀))*I)‖ ≤ heat u.im := by
    rw [norm_exp,heat,Real.exp_le_exp]
    simp
    nlinarith [le_abs_self u.im,Real.pi_pos]
  have h₂ : ‖cexp ((π*u/2+δ₀)*I)‖ ≤ heat u.im := by
    rw [norm_exp,heat,Real.exp_le_exp]
    simp
    nlinarith [neg_le_abs u.im,Real.pi_pos]
  have hm := rate_bound (b:=r-ε₀*I) (by simpa) (by simpa [ε_abs] using abs_im_le_norm ((r:ℂ )-ε₀*I)) ha
  have hp := rate_bound (b:=r+ε₀*I) (by simpa) (by simpa [ε_abs] using abs_im_le_norm ((r:ℂ )+ε₀*I)) ha
  rw [phase,norm_div,norm_mul,norm_I,mul_one,norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,mul_two]
  exact add_le_add (mul_le_mul h₁ hm (norm_nonneg _) (heat_pos _).le)
    (mul_le_mul h₂ hp (norm_nonneg _) (heat_pos _).le)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.POEuler
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
open Hankel (euler laplace laplace_eq euler_int decay decay_int euler_norm)
def raw (s u : ℂ) := Gamma u * coreAmp s u
def symbol (s w : ℂ) (r : ℝ) (u : ℂ) :=
  raw s u * Gamma (w-u) * phase r u (w-u)
def pole (t : ℝ) := line (1/4) t
def joint (s w : ℂ) (r t y : ℝ) := wave s y (pole t) * euler (w-pole t) r y
def damped (s w : ℂ) (r y : ℝ) := cexp (-(r*y:ℂ)) * ((y:ℂ)^(w-1) • coreH s y)
@[simp] theorem pole_re (t : ℝ) : (pole t).re = 1/4 := line_re _ _
@[simp] theorem pole_im (t : ℝ) : (pole t).im = t := line_im _ _
theorem joint_eq (s w : ℂ) (r t y : ℝ) :
    joint s w r t y = raw s (pole t) *
      ((cexp (-((π*pole t/2+δ₀))*I) * euler (w-pole t) (r-ε₀*I) y -
      cexp ((π*pole t/2+δ₀)*I) * euler (w-pole t) (r+ε₀*I) y) * I / 2) := by
  simp only [joint,wave,raw,euler,Complex.sin,ofReal_sub,ofReal_mul]
  rw [show π*pole t/2 - ((ε₀:ℂ)*y-δ₀) = π*pole t/2+δ₀-(ε₀:ℂ)*y by ring]
  rw [mul_left_comm (cexp (-((π*pole t/2+δ₀))*I)),mul_left_comm (cexp ((π*pole t/2+δ₀)*I)),
    ← exp_add,← exp_add]
  rw [show -((π*pole t/2+δ₀))*I + -(((r:ℂ)-ε₀*I)*y) = -((π*pole t/2+δ₀)-(ε₀:ℂ)*y)*I + -(r*y:ℂ) by ring,
    show (π*pole t/2+δ₀)*I + -(((r:ℂ)+ε₀*I)*y) = ((π*pole t/2+δ₀)-(ε₀:ℂ)*y)*I + -(r*y:ℂ) by ring,
    exp_add,exp_add]
  ring
theorem joint_eval (s : ℂ) {w : ℂ} (hw : w.re = 1/2) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ y in Set.Ioi (0:ℝ), joint s w r t y) = symbol s w r (pole t) := by
  have ha : 0 < (w-pole t).re := by rw [sub_re,hw,pole_re];norm_num
  have hm : 0 < ((r:ℂ)-ε₀*I).re := by simpa
  have hp : 0 < ((r:ℂ)+ε₀*I).re := by simpa
  simp_rw [joint_eq]
  rw [integral_const_mul,integral_div,integral_mul_const,integral_sub
    ((euler_int ha hm).const_mul _) ((euler_int ha hp).const_mul _),
    integral_const_mul,integral_const_mul,← laplace,← laplace,laplace_eq ha hm,
    laplace_eq ha hp,symbol,phase]
  ring
theorem joint_sum {s : ℝ} (hs : Initial s) (w : ℂ) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    damped s w r y = ∫ t, joint s w r t y := by
  rw [damped,H_wave hs hy,smul_eq_mul,readout,verticalInt,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have he : (y:ℂ)^(w-pole t-1) = (y:ℂ)^(w-1) * (y:ℂ)^(-pole t) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hy.ne')]
    ring_nf
  dsimp only [joint,euler,weight]
  rw [he,pole];ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.POJoint
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
open Hankel (euler laplace laplace_eq euler_int decay decay_int euler_norm)
theorem pole_cont : Continuous pole := line_cont _
variable {s : ℝ} {w : ℂ} {r : ℝ} (hs : Initial s)
include hs
theorem raw_cont : Continuous (fun t => raw s (pole t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := (gamma_diff (z:=pole t) (by rw [pole_re];norm_num)).mul
    (core_diff (of_initial hs) (u:=pole t) (by constructor <;> rw [pole_re] <;> norm_num)).1
  exact hd.continuousAt.comp pole_cont.continuousAt
theorem joint_meas (w : ℂ) (r : ℝ) : Measurable (Function.uncurry (joint s w r)) := by
  change Measurable (fun p : ℝ × ℝ => joint s w r p.1 p.2)
  simp_rw [joint_eq]
  have hp := pole_cont.measurable
  have hh := (raw_cont hs).measurable
  apply (hh.comp (measurable_fst (β:=ℝ))).mul
  unfold euler
  fun_prop
theorem joint_int (hw : w.re = 1/2) (hr : 0 < r) :
    Integrable (Function.uncurry (joint s w r)) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  obtain ⟨C,hc⟩ := exists_cost
  have h := (size_int.const_mul (envelope C)).mul_prod (decay_int (by norm_num : (0:ℝ)<1/4) hr)
  refine h.mono' (joint_meas hs w r).aestronglyMeasurable ?_
  have he : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Set.Ioi 0)), 0 < p.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
    exact .of_forall fun _ => ae_restrict_mem measurableSet_Ioi
  filter_upwards [he] with p hp
  rw [Function.uncurry_apply_pair,joint,norm_mul,euler_norm _ _ hp,
    show (w-pole p.1).re = 1/4 by rw [sub_re,hw,pole_re];norm_num,ofReal_re]
  apply mul_le_mul_of_nonneg_right _ (by unfold Hankel.decay;positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (by have := size_pos p.1;positivity)]
  simpa using hc.wave_bound hs p.2 (u:=pole p.1) (by rw [pole_re]) (by rw [pole_re];norm_num)
theorem damped_eq (hw : w.re = 1/2) (hr : 0 < r) :
    (∫ y in Set.Ioi (0:ℝ), damped s w r y) = ∫ t, symbol s w r (pole t) := by
  have he : (∫ y in Set.Ioi (0:ℝ), damped s w r y) =
      ∫ y in Set.Ioi (0:ℝ), ∫ t, joint s w r t y :=
    setIntegral_congr_fun measurableSet_Ioi fun _ h => joint_sum hs w r h
  rw [he,← integral_integral_swap (joint_int hs hw hr)]
  simp_rw [joint_eval _ hw hr]
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.POLimits
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
open Hankel (euler laplace laplace_eq euler_int decay decay_int euler_norm)
variable {s : ℝ} {w : ℂ} (hs : Initial s) (hw : w.re = 1/2)
include hs hw
theorem damped_limit : Tendsto (fun r => ∫ y in Set.Ioi (0:ℝ), damped s w r y)
    (𝓝[>] 0) (𝓝 (mellin (coreH s) w)) := by
  let f := fun y : ℝ => (y:ℂ)^(w-1) • coreH s y
  have hi : IntegrableOn f (Set.Ioi 0) :=
    H_convergent hs (show Window w from ⟨by linarith [wall_le],by linarith⟩)
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
  · refine .of_forall fun r => ?_
    exact (show Measurable (fun y : ℝ => cexp (-(r*y:ℂ))) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < r at hr
    change 0 < y at hy
    rw [damped,norm_mul,norm_exp]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by simp;positivity))
  · exact hi.norm
  refine .of_forall fun y => ?_
  have hc : Continuous (fun r : ℝ => cexp (-(r*y:ℂ)) * f y) := by apply Continuous.mul_const; fun_prop
  simpa only [ContinuousWithinAt,damped,f,ofReal_zero,zero_mul,neg_zero,exp_zero,one_mul] using
    (hc.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0)
theorem symbol_meas (r : ℝ) : Measurable (fun t => symbol s w r (pole t)) := by
  have hg : Continuous (fun t => Gamma (w-pole t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (gamma_diff (z:=w-pole t) (by rw [sub_re,hw,pole_re];norm_num)).continuousAt.comp (f:=fun v => w-pole v)
        ((continuous_const.sub pole_cont).continuousAt)
  have hp := pole_cont.measurable
  exact ((raw_cont hs).measurable.mul hg.measurable).mul (by unfold phase;fun_prop)
theorem symbol_bound {C r : ℝ} (hc : Cost C) (hr : 0 ≤ r) (t : ℝ) :
    ‖symbol s w r (pole t)‖ * size t ^ 2 ≤ (rate C 0)^2 * price C := by
  have hu := hc.gamma (z:=pole t) 0 (by rw [pole_re];norm_num) (by rw [pole_re];norm_num) (by decide)
  have he : (w-pole t).re = 1/4 := by rw [sub_re,hw,pole_re];norm_num
  have hv := hc.gamma (z:=w-pole t) 0 (by rw [he];norm_num) (by rw [he];norm_num) (by decide)
  rw [pow_zero,mul_one] at hu hv
  have hh := hc.core_initial hs (u:=pole t) (by rw [pole_re];norm_num) (by rw [pole_re];norm_num)
  rw [pole_im] at hh
  have hf := phase_bound (a:=w-pole t) hr (by rw [he];norm_num) (pole t)
  have hn := hc.rate_pos 0
  have h₁ := mul_le_mul hu hv (mul_nonneg (norm_nonneg _) (heat_pos _).le) hn.le
  have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge t) (by decide : 2 ≤ 3))
    (norm_nonneg _)).trans hh
  have ht := size_pos t
  rw [symbol,raw,norm_mul,norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (by positivity)) (sq_nonneg (size t))).trans
  convert mul_le_mul h₁ h₂ (by positivity) (by positivity) using 1 <;> ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.POBarnes
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
open Hankel (euler laplace laplace_eq euler_int decay decay_int euler_norm)
def oscillation (w u : ℂ) := Complex.sin (π*(u/2-ε₀*(w-u)/2)+δ₀)
def core (w u : ℂ) := Gamma u * Gamma (w-u) * oscillation w u
def kernel (F : ℂ → ℂ) (w u : ℂ) := core w u * F u
def moment (F : ℂ → ℂ) (w : ℂ) (a : ℝ) := verticalInt (kernel F w) a
theorem symbol_zero (s w u : ℂ) : symbol s w 0 u = kernel (coreAmp s) w u := by
  rw [symbol,raw,phase_zero,kernel,core,oscillation]
  ring
theorem oscillation_bound (w u : ℂ) :
    ‖oscillation w u‖ ≤ heat u.im * heat (w-u).im := by
  apply (sin_bound _).trans
  rw [heat,heat,← Real.exp_add,Real.exp_le_exp]
  have he : (π*(u/2-ε₀*(w-u)/2)+δ₀).im = π/2 * (u.im - ε₀*(w-u).im) := by simp;ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < π/2),← mul_add]
  simpa only [abs_mul,ε_abs,one_mul] using mul_le_mul_of_nonneg_left (abs_sub u.im (ε₀*(w-u).im)) (by positivity : 0 ≤ π/2)
variable {s : ℝ} {w : ℂ} (hs : Initial s) (hw : w.re = 1/2)
include hs hw
theorem symbol_limit : Tendsto (fun r => ∫ t, symbol s w r (pole t))
    (𝓝[>] 0) (𝓝 (moment (coreAmp s) w (1/4))) := by
  obtain ⟨C,hc⟩ := exists_cost
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ((rate C 0)^2 * price C) * (size t ^ 2)⁻¹)
  · exact .of_forall (fun r => (symbol_meas hs hw r).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine .of_forall (fun t => ?_)
    rw [← div_eq_mul_inv,le_div_iff₀ (by have := size_pos t;positivity)]
    exact symbol_bound hs hw hc (le_of_lt hr) t
  · exact size_int.const_mul _
  refine .of_forall fun t => ?_
  change Tendsto _ _ (𝓝 (kernel (coreAmp s) w (pole t)))
  rw [← symbol_zero]
  exact ((phase_cont (pole t) (w-pole t)).const_mul _).continuousWithinAt
theorem mellin_eq : mellin (coreH s) w = moment (coreAmp s) w (1/4) := by
  apply tendsto_nhds_unique _ (symbol_limit hs hw)
  apply (damped_limit hs hw).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact damped_eq hs hw hr
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PRFace
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def face (m : ℕ) (w u : ℂ) :=
  Gamma (u+1) * Gamma (w-u+m) * oscillation w u
def block (m : ℕ) (w : ℂ) (F : ℂ → ℂ) (u : ℂ) := face m w u * F u
theorem face_diff {u w : ℂ} {m : ℕ} (h₁ : 0 < (u+1).re) (h₂ : 0 < (w-u+m).re) :
    DifferentiableAt ℂ (face m w) u := by
  unfold face oscillation
  exact (((gamma_diff h₁).comp u (by fun_prop : DifferentiableAt ℂ (fun z => z+1) u)).mul
    ((gamma_diff h₂).comp u (by fun_prop :
      DifferentiableAt ℂ (fun z => w-z+m) u))).mul (by fun_prop)
theorem gamma_pair {u w z v : ℂ} {A B : ℝ} (h₁ : ‖Gamma z‖ * heat z.im ≤ A)
    (h₂ : ‖Gamma v‖ * heat v.im ≤ B) (hz : z.im = u.im) (hv : v.im = (w-u).im) :
    ‖Gamma z * Gamma v * oscillation w u‖ ≤ A * B := by
  rw [norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (oscillation_bound _ _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  rw [← hz,← hv,mul_mul_mul_comm]
  exact mul_le_mul h₁ h₂ (mul_nonneg (norm_nonneg _) (heat_pos _).le)
    ((mul_nonneg (norm_nonneg _) (heat_pos _).le).trans h₁)
def wage (C : ℝ) := C * cap^2 * (2*π)
def costPair (C : ℝ) (w : ℂ) := wage C * (wage C * (1+‖w‖)^2)
variable {C : ℝ} (hc : Cost C)
include hc
theorem Cost.wage_pos : 0 < wage C := hc.rate_pos 2
theorem Cost.face_bound {u w : ℂ} {m : ℕ} (i j : ℕ)
    (hi : i ≤ 2) (hj : j ≤ 2) (h₁ : 1/8 ≤ (u+1).re) (h₂ : 1/8 ≤ (w-u+m).re)
    (h₃ : (u+1).re ≤ 1/2+i) (h₄ : (w-u+m).re ≤ 1/2+j) :
    ‖face m w u‖ ≤ costPair C w * size u.im ^ (i+j) := by
  have hh := gamma_pair (u:=u) (w:=w) (hc.gamma i h₁ h₃ (by omega))
    (hc.gamma j h₂ h₄ (by omega)) (by simp) (by simp)
  rw [add_im,one_im,add_zero,add_im,natCast_im,add_zero] at hh
  have he : size (w-u).im ≤ (1+‖w‖)*size u.im := by
    rw [sub_im,sub_eq_add_neg];simpa only [size_neg] using size_add (le_refl ‖w‖) (-u.im)
  have hr (k : ℕ) (hk : k ≤ 2) : rate C k ≤ wage C := by
    have hx := cap_pos
    have hy := cap_one
    unfold rate wage
    gcongr
    · exact hc.pos.le
  have hp := hc.wage_pos
  have ht := size_pos u.im
  have hf := size_pos (w-u).im
  have hl : size (w-u).im^j ≤ (1+‖w‖)^2 * size u.im^j := by
    apply (pow_le_pow_left₀ hf.le he j).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hj) (by positivity)
  apply hh.trans
  rw [costPair,pow_add,mul_mul_mul_comm (wage C)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hr i hi) (by positivity))
    (by rw [mul_assoc (wage C)];exact mul_le_mul (hr j hj) hl (by positivity) hp.le)
    (by have := hc.rate_pos j;positivity) (by positivity)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PRMove
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def Movable (m : ℕ) (w : ℂ) (F : ℂ → ℂ) :=
  IntAt (block m w F) (-(3/4)) ∧ IntAt (block m w F) (1/4) ∧
  verticalInt (block m w F) (-(3/4)) = verticalInt (block m w F) (1/4)
theorem weighted {a b r X Y : ℝ} {i j k : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (h₁ : a ≤ X*r^i) (h₂ : b*r^j ≤ Y) (he : i+k=j) :
    a*b*r^k ≤ X*Y := by
  have hx : 0 ≤ X := nonneg_of_mul_nonneg_left (ha.trans h₁) (pow_pos hr i)
  rw [← he,pow_add] at h₂
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hb)
    (pow_nonneg hr.le _)).trans
  convert mul_le_mul_of_nonneg_left h₂ hx using 1
  ring
theorem movable {m : ℕ} {w : ℂ} {F : ℂ → ℂ} {A : ℝ}
    (hw : w.re = 1/2) (hm : m ≤ 1)
    (hd : ∀ u : ℂ, -(3/4) ≤ u.re → u.re ≤ 1/4 → DifferentiableAt ℂ F u)
    (hg : ∀ u : ℂ, -(3/4) ≤ u.re → u.re ≤ 1/4 → ‖F u‖ * size u.im^(m+3) ≤ A) :
    Movable m w F := by
  obtain ⟨C,hc⟩ := exists_cost
  have hp (u : ℂ) (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 1/4) :
      1/8 ≤ (u+1).re ∧ 1/8 ≤ (w-u+m).re := by
    constructor <;> simp <;> linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hh (u : ℂ) (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 1/4) :
      DifferentiableAt ℂ (block m w F) u :=
    (face_diff (by linarith [(hp u ha hb).1]) (by linarith [(hp u ha hb).2])).mul (hd _ ha hb)
  have h₁ : IntAt (block m w F) (-(3/4)) := by
    apply fast (C:=costPair C w * A) (fun z hz => hh z hz.ge (by linarith))
    intro z hz
    obtain ⟨h,k⟩ := hp z hz.ge (by linarith)
    rw [block,norm_mul]
    apply weighted (norm_nonneg _) (norm_nonneg _) (size_pos _)
      (hc.face_bound 0 (m+1) (by decide) (by omega) h k
        (by simp;linarith) (by simp;linarith)) (hg z hz.ge (by linarith))
    omega
  have h₂ : IntAt (block m w F) (1/4) := by
    apply fast (C:=costPair C w * A) (fun z hz => hh z (by linarith) hz.le)
    intro z hz
    obtain ⟨h,k⟩ := hp z (by linarith) hz.le
    rw [block,norm_mul]
    apply weighted (norm_nonneg _) (norm_nonneg _) (size_pos _)
      (hc.face_bound 1 m (by decide) (by omega) h k
        (by simp;linarith) (by simp;linarith)) (hg z (by linarith) hz.le)
    omega
  refine ⟨h₁,h₂,move (C:=costPair C w * A) ?_ ?_ h₁ h₂⟩
  · intro z hz
    rw [Set.uIcc_of_le (by norm_num : -((3:ℝ)/4) ≤ 1/4)] at hz
    exact hh z hz.1 hz.2
  intro z hz _
  rw [Set.uIcc_of_le (by norm_num : -((3:ℝ)/4) ≤ 1/4)] at hz
  obtain ⟨h,k⟩ := hp z hz.1 hz.2
  rw [block,norm_mul,← pow_one (size z.im)]
  apply weighted (norm_nonneg _) (norm_nonneg _) (size_pos _)
    (hc.face_bound 1 (m+1) (by decide) (by omega) h k
      (by simp;linarith [hz.2]) (by simp;linarith [hz.1])) (hg z hz.1 hz.2)
  omega
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PRAdmit
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
theorem low_safe {n : ℕ} (hn : n ≤ 4) {u : ℂ} (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 1/4) :
    Safe n u :=
  ⟨ha,by linarith [show (n:ℝ) ≤ 4 by exact_mod_cast hn]⟩
variable {s : ℝ} {w : ℂ} (hs : Initial s) (hw : w.re = 1/2)
include hs hw
theorem amp_move : Movable 0 w (coreAmp s) := by
  obtain ⟨C,hc⟩ := exists_cost
  apply movable (A:=price C) hw (by decide)
  · exact fun _ h k => (core_diff (of_initial hs) ⟨h,by linarith⟩).1
  exact fun _ h k => hc.core_initial hs h (by linarith)
theorem coeff_move {n m : ℕ} (hn : n ∈ Set.Icc 1 4) (hm : m ≤ 1) :
    Movable m w (step n s) := by
  obtain ⟨C,_,hc⟩ := step_gain hs hn.1 (by have := hn.2;omega)
  apply movable (A:=C) hw hm
  · exact fun _ h k => (step_diff (of_initial hs) (low_safe hn.2 h k)).1
  intro u h k
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge _)
    (show m+3 ≤ 4 by omega)) (norm_nonneg _)).trans (hc u (low_safe hn.2 h k) k)
omit hs hw in
theorem shift_line (t : ℝ) : line (1/4) t = line (-(3/4)) t + 1 := by
  simp [line];ring
omit hs hw in
theorem osc_shift (u w : ℂ) : oscillation w (u+1) = -ε₀*oscillation w u := by
  rw [oscillation,oscillation]
  rcases ε_or with he|he
  · rw [he,ofReal_one,one_mul,one_mul,neg_mul,one_mul,
      show π*((u+1)/2-(w-(u+1))/2)+δ₀ = (π*(u/2-(w-u)/2)+δ₀)+π by ring,
      Complex.sin_add_pi]
  rw [he,ofReal_neg,ofReal_one,neg_neg,one_mul]
  congr 1
  ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PRIdentity
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
variable {s u w : ℂ} (hw : w.re = 1/2) (hu : u.re = -(3/4))
include hw hu
theorem first_point : w * kernel (coreAmp s) w (u+1) =
    block 0 w (step 1 s) u + (block 0 w (coreAmp s) (u+1) - block 0 w (coreAmp s) u) := by
  have h₁ : u+1 ≠ 0 := by intro e;have := congrArg re e;simp at this;linarith
  have h₂ : w-(u+1) ≠ 0 := by intro e;have := congrArg re e;simp at this;linarith
  have hg : Gamma (w-u) = (w-(u+1)) * Gamma (w-(u+1)) := by
    rw [← Gamma_add_one _ h₂];ring_nf
  simp only [kernel,core,block,face,Nat.cast_zero,add_zero,osc_shift,
    step,Gamma_add_one _ h₁,hg]
  ring
theorem step_point {n : ℕ} (hn : n ∈ Set.Icc 1 4) :
    (w-center n s)*block 0 w (step n s) u =
      block 0 w (step (n+1) s) u + (block 1 w (step n s) u -
        block 1 w (step n s) (u+1)) := by
  have h₁ : u+1 ≠ 0 := by intro e;have := congrArg re e;simp at this;linarith
  have h₂ : w-u ≠ 0 := by intro e;have := congrArg re e;simp at this;linarith
  simp only [block,face,osc_shift,Nat.cast_zero,Nat.cast_one,add_zero,
    step_succ hn.1,Gamma_add_one _ h₁,Gamma_add_one _ h₂,
    show w-(u+1)+1=w-u by ring]
  ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PRLadder
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def stage (n : ℕ) (s w : ℂ) := verticalInt (block 0 w (step n s)) (-(3/4))
def divisor (s w : ℂ) := w * ∏ j ∈ range 4, (w-center (j+1) s)
variable {s : ℝ} {w : ℂ} (hs : Initial s) (hw : w.re = 1/2)
include hs hw
theorem stage_one : w * mellin (coreH s) w = stage 1 s w := by
  obtain ⟨h₁,h₂,h₃⟩ := amp_move hs hw
  have ha := (coeff_move hs hw (n:=1) (by constructor <;> decide) (m:=0) (by decide)).1
  have he (t : ℝ) : w * kernel (coreAmp s) w (line (1/4) t) =
      block 0 w (step 1 s) (line (-(3/4)) t) +
        (block 0 w (coreAmp s) (line (1/4) t) - block 0 w (coreAmp s) (line (-(3/4)) t)) := by
    rw [shift_line]
    exact first_point (s:=s) hw (line_re _ _)
  rw [mellin_eq hs hw,moment,verticalInt,← integral_const_mul]
  simp_rw [he]
  unfold IntAt at h₁ h₂ ha
  rw [integral_add ha (h₂.sub' h₁),integral_sub h₂ h₁]
  unfold verticalInt at h₃
  rw [h₃,sub_self,add_zero,stage,verticalInt]
theorem stage_next {n : ℕ} (hn : n ∈ Set.Icc 1 4) :
    (w-center n s)*stage n s w = stage (n+1) s w := by
  obtain ⟨h₁,h₂,h₃⟩ := coeff_move hs hw hn (m:=1) le_rfl
  have ha := (coeff_move hs hw hn (m:=0) (by decide)).1
  have he (t : ℝ) : block 0 w (step (n+1) s) (line (-(3/4)) t) =
      (w-center n s)*block 0 w (step n s) (line (-(3/4)) t) -
        (block 1 w (step n s) (line (-(3/4)) t) - block 1 w (step n s) (line (1/4) t)) := by
    rw [shift_line,eq_sub_iff_add_eq]
    exact (step_point (s:=s) hw (line_re _ _) hn).symm
  unfold stage verticalInt
  simp_rw [he]
  unfold IntAt at h₁ h₂ ha
  rw [integral_sub (ha.const_mul _) (h₁.sub' h₂),integral_const_mul,integral_sub h₁ h₂]
  unfold verticalInt at h₃
  rw [h₃,sub_self,sub_zero]
theorem fifth : divisor s w * mellin (coreH s) w = stage 5 s w := by
  have ht (n : ℕ) (hn : n ≤ 4) :
      (w * ∏ j ∈ range n, (w-center (j+1) s)) * mellin (coreH s) w = stage (n+1) s w := by
    induction n with
    | zero => simpa using stage_one hs hw
    | succ n ih =>
      rw [prod_range_succ,← mul_assoc,mul_right_comm,mul_comm _ (w-center (n+1) s),ih (by omega)]
      exact stage_next hs hw ⟨by omega,by omega⟩
  exact ht 4 le_rfl
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PSHolomorphic
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
open Set
theorem regular_integral {F : ℂ → ℝ → ℂ} {S : Set ℂ} (ho : IsOpen S)
    (hm : ∀ z ∈ S, AEStronglyMeasurable (F z) volume)
    (hd : ∀ z ∈ S, ∀ t, DifferentiableAt ℂ (fun x => F x t) z)
    (hg : ∀ R : ℝ, ∃ C : ℝ, ∀ z ∈ S, ‖z‖ ≤ R → ∀ t, ‖F z t‖ * size t ^ 2 ≤ C)
    {s : ℂ} (hs : s ∈ S) :
    DifferentiableAt ℂ (fun z => ∫ t, F z t) s := by
  let G := fun z => if z ∈ S then F z else (0:ℝ → ℂ)
  have he (z : ℂ) (hz : z ∈ S) : G z = F z := ite_eq_left hz
  have hh (z : ℂ) : AEStronglyMeasurable (G z) volume := by
    by_cases h : z ∈ S
    · rw [he _ h];exact hm z h
    simp [G,h];exact aestronglyMeasurable_zero
  let U := S ∩ {z : ℂ | ‖z‖ < ‖s‖+1}
  have hu : IsOpen U := ho.inter (isOpen_lt continuous_norm continuous_const)
  have ht : s ∈ U := ⟨hs,by simp⟩
  obtain ⟨C,hc⟩ := hg (‖s‖+1)
  refine DifferentiableAt.congr_of_eventuallyEq
    (Arch.integral_holo hu ht hh (.of_forall fun t => ?_)
      (size_int.const_mul C) (.of_forall fun t => ?_)) ?_
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt
      ((hd z hz.1 t).congr_of_eventuallyEq ?_)
    filter_upwards [ho.mem_nhds hz.1] with x hx
    rw [he x hx]
  · intro z hz
    rw [he _ hz.1,← div_eq_mul_inv,le_div_iff₀ (by have := size_pos t;positivity)]
    exact hc z hz.1 (le_of_lt hz.2) t
  filter_upwards [ho.mem_nhds hs] with x hx
  rw [he x hx]
def zone := {s : ℂ | Region s}
def strip := {w : ℂ | -(5/8) < w.re ∧ w.re < 3/2}
theorem zone_open : IsOpen zone :=
  (show IsOpen {z : ℂ | 3/8 < z.re} from isOpen_lt continuous_const continuous_re).inter
    (show IsOpen {z : ℂ | z.re < 17/8} from isOpen_lt continuous_re continuous_const)
theorem strip_open : IsOpen strip :=
  (show IsOpen {z : ℂ | -(5/8) < z.re} from isOpen_lt continuous_const continuous_re).inter
    (show IsOpen {z : ℂ | z.re < 3/2} from isOpen_lt continuous_re continuous_const)
def band := strip ∩ {w : ℂ | wall < w.re}
theorem band_open : IsOpen band := strip_open.inter (isOpen_lt continuous_const continuous_re)
theorem band_pre : IsPreconnected band :=
  (((convex_halfSpace_re_gt (-(5/8):ℝ)).inter (convex_halfSpace_re_lt (3/2))).inter
    (convex_halfSpace_re_gt wall)).isPreconnected
theorem strip_window {w : ℂ} (h : w ∈ band) : Window w := ⟨h.2,h.1.2⟩
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PSIntegrand
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def entry (s w : ℂ) (t : ℝ) := block 0 w (step 5 s) (line (-(3/4)) t)
theorem entry_eq (s w : ℂ) : stage 5 s w = ∫ t, entry s w t := rfl
theorem entry_bound (S W : ℝ) :
    ∃ A : ℝ, ∀ {J : Family} [_T : Frame α₀ J], ∀ s w : ℂ, Region s → w ∈ strip → ‖s‖ ≤ S → ‖w‖ ≤ W →
      ∀ t : ℝ, ‖entry s w t‖ * size t ^ 2 ≤ A := by
  obtain ⟨C,hc⟩ := exists_cost
  obtain ⟨B,hb,ht⟩ := fifth_bound S
  refine ⟨wage C * (wage C * (1+W)^2) * B,fun {J} T s w hs hw hr hk t => ?_⟩
  let u := line (-(3/4)) t
  have hu : u.re = -(3/4) := line_re _ _
  have hi : u.im = t := line_im _ _
  have hp := hc.face_bound (w:=w) (u:=u) (m:=0) 0 2 (by decide) (by decide)
    (by simp [hu];norm_num) (by simp;linarith [hw.1]) (by simp;linarith) (by simp;linarith [hw.2])
  have hn := hc.wage_pos
  have h₁ : costPair C w ≤ wage C * (wage C * (1+W)^2) := by
    unfold costPair
    gcongr
  have h₂ := ht s u hs hr hu
  have hm := size_pos u.im
  have he := hp.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  change ‖face 0 w u * step 5 s u‖ * size t ^ 2 ≤ _
  rw [norm_mul,← hi]
  apply weighted (norm_nonneg _) (norm_nonneg _) hm he _ (rfl : 0+2+2=4)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge u.im)
    (by decide : 4 ≤ 5)) (norm_nonneg _)).trans h₂
variable {s w : ℂ} (hs : Region s) (hw : w ∈ strip)
include hs hw in
theorem entry_meas : AEStronglyMeasurable (entry s w) volume := by
  have h : Continuous (entry s w) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd : DifferentiableAt ℂ (block 0 w (step 5 s)) (line (-(3/4)) t) :=
      (face_diff (by simp;norm_num) (by simp;linarith [hw.1])).mul
        (step_diff hs (final_safe (line_re _ _))).1
    exact hd.continuousAt.comp (line_cont _).continuousAt
  exact h.aestronglyMeasurable
include hs in
theorem entry_left (w : ℂ) (t : ℝ) : DifferentiableAt ℂ (fun x => entry x w t) s :=
  (step_diff hs (final_safe (line_re _ t))).2.const_mul _
include hw in
theorem entry_right (s : ℂ) (t : ℝ) : DifferentiableAt ℂ (entry s · t) w := by
  let u := line (-(3/4)) t
  have hg := gamma_diff (z:=w-u+0) (by simp [u];linarith [hw.1])
  have hd := hg.comp w (by fun_prop : DifferentiableAt ℂ (fun z => z-u+0) w)
  simp only [entry,block,face,Nat.cast_zero]
  exact ((hd.const_mul _).mul
    (by unfold oscillation;fun_prop : DifferentiableAt ℂ (fun z => oscillation z u) w)).mul_const _
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PSContinue
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
theorem stage_left {w s : ℂ} (hw : w ∈ strip) (hs : Region s) :
    DifferentiableAt ℂ (fun z => stage 5 z w) s := by
  apply regular_integral (F:=fun z => entry z w) zone_open
    (fun _ h => entry_meas h hw) (fun _ h => entry_left h w) _ hs
  intro R
  obtain ⟨A,ha⟩ := entry_bound R ‖w‖
  exact ⟨A,fun z hz h => ha z w hz hw h le_rfl⟩
theorem stage_right {w s : ℂ} (hs : Region s) (hw : w ∈ strip) :
    DifferentiableAt ℂ (stage 5 s) w := by
  apply regular_integral (F:=entry s) strip_open
    (fun _ h => entry_meas hs h) (fun _ h => entry_right h s) _ hw
  intro R
  obtain ⟨A,ha⟩ := entry_bound ‖s‖ R
  exact ⟨A,fun z hz h => ha s z hs hz le_rfl h⟩
theorem continued {s : ℝ} (hs : Initial s) {w : ℂ} (hw : w ∈ band) :
    divisor s w * mellin (coreH s) w = stage 5 s w := by
  let F := fun v : ℂ => divisor s v * mellin (coreH s) v
  have hf : DifferentiableOn ℂ F band := by
    intro v hv
    have hh := H_mellin_diff hs (strip_window hv)
    exact ((show DifferentiableAt ℂ (divisor s) v by unfold divisor;fun_prop).mul hh).differentiableWithinAt
  have hg : DifferentiableOn ℂ (stage 5 s) band :=
    fun v h => (stage_right (of_initial hs) h.1).differentiableWithinAt
  have hh : line (1/2) 0 ∈ band := ⟨⟨by simp;norm_num,by simp;norm_num⟩,by change wall < (line (1/2) 0).re;rw [line_re];linarith [wall_le]⟩
  refine (hf.analyticOnNhd band_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd band_open) band_pre hh ?_ hw
  have ht : Tendsto (line (1/2)) (𝓝[>] (0:ℝ)) (𝓝[≠] (line (1/2) 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (line_cont _).continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with x hx
    intro e
    have he := congrArg im (show line (1/2) x = line (1/2) 0 from e)
    simp at he
    exact (Set.mem_Ioi.mp hx).ne' he
  apply ht.frequently
  exact (Eventually.of_forall fun _ => fifth hs (line_re _ _)).frequently
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PSUniform
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
theorem reflected_mem {w : ℂ} (hw : w.re = -(1/2)) : w ∈ strip :=
  ⟨by linarith,by linarith⟩
theorem stage_uniform (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ {J : Family} [_T : Frame α₀ J], ∀ s w : ℂ, Region s → ‖s‖ ≤ R → w.re = -(1/2) → ‖stage 5 s w‖ ≤ M := by
  obtain ⟨C,hc⟩ := exists_cost
  obtain ⟨B,hb,ht⟩ := fifth_bound R
  let K := rate C 0 * rate C 0 * B
  refine ⟨|mass K|,abs_nonneg _,fun {J} T s w hs hr hw => ?_⟩
  rw [entry_eq]
  apply le_trans _ (le_abs_self _)
  apply norm_integral_le_of_norm_le (size_int.const_mul K)
  refine .of_forall fun t => ?_
  let u := line (-(3/4)) t
  have hu : u.re = -(3/4) := line_re _ _
  have hi : u.im = t := line_im _ _
  have h₁ := hc.gamma (z:=u+1) 0 (by simp;linarith) (by simp;linarith) (by decide)
  have h₂ := hc.gamma (z:=w-u) 0 (by simp;linarith) (by simp;linarith) (by decide)
  have ha := gamma_pair (u:=u) (w:=w) h₁ h₂ (by simp) rfl
  rw [pow_zero,pow_zero,mul_one] at ha
  have he := ht s u hs hr hu
  rw [← div_eq_mul_inv,le_div_iff₀ (by have := size_pos t;positivity)]
  change ‖face 0 w u * step 5 s u‖ * size t ^ 2 ≤ K
  rw [face,Nat.cast_zero,add_zero,norm_mul,← hi]
  rw [mul_assoc]
  exact mul_le_mul ha ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge u.im)
    (by decide : 2 ≤ 5)) (norm_nonneg _)).trans he)
    (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (by have := hc.rate_pos 0;positivity)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PSDivisor
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
theorem line_lower {w : ℂ} (hw : w.re = -(1/2)) : size w.im ≤ 3 * ‖w‖ := by
  have h := abs_re_le_norm w
  rw [hw,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  unfold size
  linarith [abs_im_le_norm w]
theorem dist_lower {w s : ℂ} {R : ℝ} (hs : Region s) (hr : ‖s‖ ≤ R)
    (hw : w.re = -(1/2)) (n : ℕ) :
    size w.im ≤ (2+2*R) * ‖w-center (n+1) s‖ := by
  have he : 1 ≤ ‖w-center (n+1) s‖ := by
    apply (le_abs.mpr (Or.inr ?_)).trans (abs_re_le_norm _)
    simp [center,mid]
    linarith [hs.1,hb₀,Nat.cast_nonneg (α:=ℝ) n]
  have h₁ := abs_im_le_norm (w-center (n+1) s)
  rw [show (w-center (n+1) s).im = w.im-2*s.im by simp [center,mid]] at h₁
  have h₂ := abs_add_le (w.im-2*s.im) (2*s.im)
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₂
  have h₃ := (abs_im_le_norm s).trans hr
  have hp := (norm_nonneg _).trans hr
  unfold size
  nlinarith
theorem divisor_lower {w s : ℂ} {R : ℝ} (hs : Region s) (hr : ‖s‖ ≤ R)
    (hw : w.re = -(1/2)) :
    size w.im ^ 5 ≤ (3*(2+2*R)^4) * ‖divisor s w‖ := by
  have hp := (norm_nonneg _).trans hr
  have he := Finset.prod_le_prod₀ (s:=range 4) (fun _ _ => (size_pos w.im).le)
    (fun n _ => dist_lower hs hr hw n)
  rw [prod_const,card_range,prod_mul_distrib,prod_const,card_range] at he
  rw [divisor,norm_mul,norm_prod,pow_succ' _ 4,mul_mul_mul_comm (3:ℝ)]
  exact mul_le_mul (line_lower hw) he (by positivity) (by positivity)
theorem divisor_ne {w s : ℂ} (hs : Region s) (hw : w.re = -(1/2)) :
    divisor s w ≠ 0 := by
  intro h
  have he := divisor_lower hs le_rfl hw
  rw [h,norm_zero,mul_zero] at he
  exact (pow_pos (size_pos _) _).not_ge he
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PSReflected
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def reflected (s w : ℂ) := stage 5 s w / divisor s w
variable {s w : ℂ} (hs : Region s) (hw : w.re = -(1/2))
include hw hs in
theorem reflected_left : DifferentiableAt ℂ (fun z => reflected z w) s :=
  (stage_left (reflected_mem hw) hs).div
    (by unfold divisor center mid;fun_prop) (divisor_ne hs hw)
include hw hs in
theorem reflected_right : DifferentiableAt ℂ (reflected s) w :=
  (stage_right hs (reflected_mem hw)).div
    (by unfold divisor;fun_prop) (divisor_ne hs hw)
theorem reflected_bound (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Family} [_T : Frame α₀ J], ∀ s w : ℂ,
    Region s → ‖s‖ ≤ R → w.re = -(1/2) → ‖reflected s w‖ * size w.im ^ 5 ≤ C := by
  obtain ⟨M,hm,h⟩ := stage_uniform R
  refine ⟨M * (3*(2+2*R)^4),by positivity,fun {J} T z v hz hr hv => ?_⟩
  rw [reflected,norm_div,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr (divisor_ne hz hv)),
    mul_assoc M]
  exact mul_le_mul (h z v hz hr hv) (divisor_lower hz hr hv)
    (pow_nonneg (size_pos _).le _) hm
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PTStage
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
theorem pair_cost {C : ℝ} (hc : Cost C) {w : ℂ} (hw : w ∈ strip) :
    costPair C w ≤ (wage C^2*9) * size w.im ^ 2 := by
  have ha : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hb : 1+‖w‖ ≤ 3*size w.im := by
    unfold size;linarith [norm_le_abs_re_add_abs_im w,abs_nonneg w.im]
  have := hc.wage_pos
  rw [costPair,← mul_assoc,← sq]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg (wage C))).trans_eq
  ring
theorem stage_strip {s : ℝ} (hs : Initial s) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ w ∈ strip, ‖stage 5 s w‖ ≤ M * size w.im ^ 2 := by
  obtain ⟨C,hc⟩ := exists_cost
  obtain ⟨A,ha,hg⟩ := step_gain hs (n:=5) (by decide) le_rfl
  let K := wage C^2*9*A
  refine ⟨|mass K|,abs_nonneg _,fun w hw => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  rw [entry_eq,mass,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((size_int.const_mul K).mul_const _)
  refine .of_forall fun t => ?_
  let u := line (-(3/4)) t
  have hu : u.re = -(3/4) := line_re _ _
  have hi : u.im = t := line_im _ _
  have hp := hc.face_bound (w:=w) (u:=u) (m:=0) 0 2 (by decide) (by decide)
    (by simp;linarith) (by simp;linarith [hw.1]) (by simp;linarith) (by simp;linarith [hw.2])
  have he := (hg u (final_safe hu) (by linarith))
  have hm := hp.trans (mul_le_mul_of_nonneg_right (pair_cost hc hw) (pow_nonneg (size_pos _).le _))
  rw [mul_right_comm K,← div_eq_mul_inv,le_div_iff₀ (by have := size_pos t;positivity)]
  change ‖face 0 w u * step 5 s u‖ * size t ^ 2 ≤ _
  rw [norm_mul,← hi]
  convert weighted (norm_nonneg _) (norm_nonneg _) (size_pos _) hm he
    (rfl : 0+2+2=4) using 1
  unfold K;ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PTInvert
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
theorem divisor_strip {s : ℝ} (hs : Initial s) {w : ℂ} (hw : w ∈ strip) (hn : 1 ≤ ‖w‖) :
    size w.im ^ 5 ≤ 2^5 * ‖divisor s w‖ := by
  have hu : size w.im ≤ 2*‖w‖ := by unfold size;linarith [abs_im_le_norm w]
  have hh (j : ℕ) : size w.im ≤ 2 * ‖w-center (j+1) s‖ := by
    have h₁ := abs_re_le_norm (w-center (j+1) s)
    have h₂ := abs_im_le_norm (w-center (j+1) s)
    have he : (w-center (j+1) s).re ≤ -1 := by
      simp [center,mid];linarith [hs.1,hw.2,hb₀,Nat.cast_nonneg (α:=ℝ) j]
    rw [show (w-center (j+1) s).im = w.im by simp [center,mid]] at h₂
    unfold size
    linarith [neg_le_abs (w-center (j+1) s).re]
  have he := Finset.prod_le_prod₀ (s:=range 4) (fun _ _ => (size_pos w.im).le)
    (fun n _ => hh n)
  rw [prod_const,card_range,prod_mul_distrib,prod_const,card_range] at he
  rw [divisor,norm_mul,norm_prod,pow_succ' _ 4,pow_succ' _ 4,mul_mul_mul_comm (2:ℝ)]
  exact mul_le_mul hu he (by positivity) (by positivity)
variable {s : ℝ} (hs : Initial s)
include hs
theorem decay_strip :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ band, 1 ≤ ‖w‖ → ‖mellin (coreH s) w‖ * size w.im ^ 3 ≤ M := by
  obtain ⟨C,hc,h⟩ := stage_strip hs
  refine ⟨2^5*C,by positivity,fun w hw hn => ?_⟩
  have he := h w hw.1
  rw [← continued hs hw,norm_mul] at he
  apply le_of_mul_le_mul_right _ (pow_pos (size_pos w.im) 2)
  rw [mul_assoc,← pow_add]
  apply (mul_le_mul_of_nonneg_left (divisor_strip hs hw.1 hn) (norm_nonneg _)).trans
  convert mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2^5) using 1 <;> ring
theorem vertical : IntAt (mellin (coreH s)) (5/4) := by
  obtain ⟨C,_,h⟩ := decay_strip hs
  apply fast (C:=C)
  · exact fun z hz => H_mellin_diff hs ⟨by linarith [wall_le],by linarith⟩
  intro z hz
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge _)
    (by decide : 2 ≤ 3)) (norm_nonneg _)).trans
    (h z ⟨⟨by linarith,by linarith⟩,by change wall < z.re; linarith [wall_le]⟩ (by linarith [re_le_norm z]))
theorem inverse {y : ℝ} (hy : 0 < y) : mellinInv (5/4) (mellin (coreH s)) y = coreH s y := by
  apply mellinInv_mellin_eq _ _ hy _ (vertical hs) (H_cont hs hy)
  exact H_convergent hs (by constructor <;> rw [ofReal_re] <;> linarith [wall_le])
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PUFilter
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
def filterAt (r : ℝ) (z : ℂ) := (1+(r:ℂ)*z)⁻¹
def smooth (r : ℝ) (F : ℂ → ℂ) (z : ℂ) := filterAt r z * F z
variable {r : ℝ} {z : ℂ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (hz : -(1/2) ≤ z.re)
include hr hz
theorem half_bound : 1/2 ≤ ‖1+(r:ℂ)*z‖ := by
  apply le_trans _ (re_le_norm _)
  simp
  nlinarith [hr.1,hr.2]
theorem safe_filter : 1+(r:ℂ)*z ≠ 0 := norm_pos_iff.mp (by linarith [half_bound hr hz])
theorem filter_bound : ‖filterAt r z‖ ≤ 2 := by
  rw [filterAt,norm_inv]
  exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) (half_bound hr hz)).trans_eq (by norm_num)
theorem filter_decay (h : 1 ≤ |z.im|) : ‖filterAt r z‖ * size z.im ≤ 2/r := by
  have he := abs_im_le_norm (1+(r:ℂ)*z)
  rw [show (1+(r:ℂ)*z).im = r*z.im by simp,abs_mul,abs_of_pos hr.1] at he
  rw [filterAt,norm_inv,inv_mul_eq_div,div_le_div_iff₀
    (norm_pos_iff.mpr (safe_filter hr hz)) hr.1]
  unfold size
  nlinarith [hr.1]
theorem filter_diff : DifferentiableAt ℂ (filterAt r) z := by
  unfold filterAt
  exact DifferentiableAt.inv (by fun_prop) (safe_filter hr hz)
omit hr hz in
theorem filter_cont (w : ℂ) : ContinuousAt (fun r => filterAt r w) 0 := by
  unfold filterAt
  exact ContinuousAt.inv₀ (by fun_prop) (by simp)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PULimit
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
theorem small : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with r h k
  exact ⟨h,le_of_lt k⟩
variable {F : ℂ → ℂ} {a : ℝ} (ha : -(1/2) ≤ a) (hf : IntAt F a)
include hf
theorem smooth_meas (r : ℝ) : AEStronglyMeasurable (fun t => smooth r F (line a t)) volume := by
  have h : Measurable (fun t => filterAt r (line a t)) := by unfold filterAt line;fun_prop
  exact h.aestronglyMeasurable.mul hf.aestronglyMeasurable
include ha
omit hf in
theorem smooth_major {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᵐ t, ‖smooth r F (line a t)‖ ≤ 2*‖F (line a t)‖ :=
  .of_forall fun t => by
    rw [smooth,norm_mul]
    exact mul_le_mul_of_nonneg_right (filter_bound hr (by rw [line_re];exact ha)) (norm_nonneg _)
theorem smooth_int {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) : IntAt (smooth r F) a :=
  (hf.norm.const_mul 2).mono' (smooth_meas hf r) (smooth_major (F:=F) ha hr)
theorem smooth_limit : Tendsto (fun r => verticalInt (smooth r F) a) (𝓝[>] 0) (𝓝 (verticalInt F a)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => 2*‖F (line a t)‖) (.of_forall (smooth_meas hf))
    (small.mono (fun _ => smooth_major (F:=F) ha)) (hf.norm.const_mul 2)
  refine .of_forall fun t => ?_
  have hh := ((filter_cont (line a t)).mul_const (F (line a t))).continuousWithinAt (s:=Set.Ioi 0)
  simpa only [ContinuousWithinAt,smooth,filterAt,ofReal_zero,zero_mul,add_zero,inv_one,one_mul] using hh
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PUShift
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
def crossing := Set.Icc (-(1/2):ℝ) (5/4)
theorem crossing_strip {z : ℂ} (hz : z.re ∈ crossing) : z ∈ strip :=
  ⟨by linarith [hz.1],by linarith [hz.2]⟩
theorem bounded_shift {F : ℂ → ℂ} {C : ℝ}
    (hd : ∀ z : ℂ, z.re ∈ crossing → DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, z.re ∈ crossing → 1 ≤ |z.im| → ‖F z‖ ≤ C)
    (hl : IntAt F (-(1/2))) (hu : IntAt F (5/4)) :
    verticalInt F (5/4) = verticalInt F (-(1/2)) := by
  apply tendsto_nhds_unique _ (smooth_limit le_rfl hl)
  refine (smooth_limit (by norm_num) hu).congr' ?_
  filter_upwards [small] with r hr
  symm
  apply move (C:=2/r*C) _ _ (smooth_int le_rfl hl hr) (smooth_int (by norm_num) hu hr)
  · intro z hz
    rw [Set.uIcc_of_le (by norm_num : -((1:ℝ)/2) ≤ 5/4)] at hz
    exact (filter_diff hr hz.1).mul (hd _ hz)
  intro z hz ht
  rw [Set.uIcc_of_le (by norm_num : -((1:ℝ)/2) ≤ 5/4)] at hz
  rw [smooth,norm_mul,mul_right_comm]
  exact mul_le_mul (filter_decay hr hz.1 ht) (hg _ hz ht) (norm_nonneg _)
    (div_nonneg (by norm_num) hr.1.le)
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Simple
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
def simple (z : ℂ) := (z*(1+z))⁻¹
lemma away_zero (h : 1/2 ≤ |z.re|) : z ≠ 0 := by
  intro he
  norm_num [he] at h
lemma away_neg (h : -(1/2) ≤ z.re) : 1+z ≠ 0 := by
  intro he
  have := congrArg re he
  simp at this
  linarith
lemma simple_bound (h : 1/2 ≤ |z.re|) (h' : -(1/2) ≤ z.re) :
    ‖simple z‖ * size z.im ^ 2 ≤ 9 := by
  have h₁ : 1/2 ≤ ‖z‖ := h.trans (abs_re_le_norm _)
  have h₂ : 1/2 ≤ ‖1+z‖ := by apply le_trans _ (re_le_norm _);simp;linarith
  have i₁ : size z.im ≤ 3*‖z‖ := by unfold size;linarith [abs_im_le_norm z]
  have i₂ : size z.im ≤ 3*‖1+z‖ := by
    have := abs_im_le_norm (1+z)
    simp only [add_im,one_im,zero_add] at this
    unfold size
    linarith
  rw [simple,norm_inv,norm_mul,inv_mul_le_iff₀ (mul_pos (by linarith) (by linarith)),sq]
  exact (mul_le_mul i₁ i₂ (size_pos _).le (by positivity)).trans_eq (by ring)
lemma simple_int (h : 1/2 ≤ |a|) (h' : -(1/2) ≤ a) : IntAt simple a := by
  refine fast (C:=9) ?_ (fun z hz => simple_bound (hz.symm ▸ h) (hz.symm ▸ h'))
  intro z hz
  subst a
  exact (show DifferentiableAt ℂ (fun v => v*(1+v)) z by fun_prop).inv
    (mul_ne_zero (away_zero h) (away_neg h'))
lemma simple_large (h : 1 ≤ |z.im|) : ‖simple z‖ ≤ 1 := by
  rw [simple,norm_inv,norm_mul]
  have h₁ : 1 ≤ ‖z‖ := h.trans (abs_im_le_norm _)
  have h₂ : 1 ≤ ‖1+z‖ := by simpa using
    (show 1 ≤ |(1+z).im| by simpa).trans (abs_im_le_norm (1+z))
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h₁ h₂)
def remove (F : ℂ → ℂ) (z : ℂ) := dslope F 0 z + F 0 / (1+z)
lemma remove_eq (F : ℂ → ℂ) (hz : z ≠ 0) (h' : -(1/2) ≤ z.re) :
    remove F z = F z / z - F 0 * simple z := by
  rw [remove,simple,dslope_of_ne _ hz,slope_def_field,sub_zero]
  have := away_neg h'
  field_simp;ring
lemma remove_diff (hF : AnalyticAt ℂ F z) (h : -(1/2) ≤ z.re) :
    DifferentiableAt ℂ (remove F) z :=
  (hF.dslope 0).differentiableAt.add ((show DifferentiableAt ℂ (fun _ => F 0) z by fun_prop).div
    (show DifferentiableAt ℂ (fun v => 1+v) z by fun_prop) (away_neg h))
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Move
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
def jump := verticalInt simple (5/4) - verticalInt simple (-(1/2))
lemma reduced_int (ha : 1/2 ≤ |a|) (ha' : -(1/2) ≤ a)
    (hF : IntAt (fun z => F z / z) a) :
    IntAt (remove F) a ∧ verticalInt (remove F) a =
      verticalInt (fun z => F z / z) a - F 0 * verticalInt simple a := by
  have he : (fun t => remove F (line a t)) = (fun t =>
      F (line a t) / line a t - F 0 * simple (line a t)) := by
    funext t
    exact remove_eq F (away_zero (by simpa using ha)) (by simpa using ha')
  have hb := simple_int ha ha'
  unfold IntAt verticalInt at *
  rw [he,integral_sub hF (hb.const_mul _),integral_const_mul]
  exact ⟨hF.sub' (hb.const_mul _),rfl⟩
lemma simple_move (hF : ∀ z : ℂ, z.re ∈ crossing → AnalyticAt ℂ F z)
    (hb : ∀ z : ℂ, z.re ∈ crossing → 1 ≤ |z.im| → ‖F z / z‖ ≤ C)
    (hl : IntAt (fun z => F z / z) (-(1/2))) (hu : IntAt (fun z => F z / z) (5/4)) :
    verticalInt (fun z => F z / z) (5/4) =
      verticalInt (fun z => F z / z) (-(1/2)) + F 0 * jump := by
  obtain ⟨hl,h₁⟩ := reduced_int (by norm_num) (by norm_num) hl
  obtain ⟨hu,h₂⟩ := reduced_int (by norm_num) (by norm_num) hu
  have hg (z : ℂ) (hz : z.re ∈ crossing) (hn : 1 ≤ |z.im|) :
      ‖remove F z‖ ≤ C + ‖F 0‖ := by
    have h₀ : z ≠ 0 := by intro h;norm_num [h] at hn
    rw [remove_eq F h₀ hz.1]
    refine (norm_sub_le ..).trans (add_le_add (hb z hz hn) ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (simple_large hn)
  have he := bounded_shift (fun z hz => remove_diff (hF z hz) hz.1) hg hl hu
  rw [h₁,h₂] at he
  unfold jump
  linear_combination he
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Weight
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def shortDen (s w : ℂ) := ∏ j ∈ range 4, (w - center (j+1) s)
def cleared (s w : ℂ) := stage 5 s w / shortDen s w
lemma reflected_div (s w : ℂ) : cleared s w / w = reflected s w := by
  rw [cleared,div_div,reflected,divisor,shortDen,mul_comm _ w]
lemma short_ne (h : w.re < 2*s.re) : shortDen s w ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro he
  rw [he] at h
  simp [center,mid] at h
  linarith [hb₀,Nat.cast_nonneg (α:=ℝ) i]
lemma cleared_left (hs : Region s) :
    DifferentiableAt ℂ (fun v => cleared v 0) s :=
  (stage_left (by constructor <;> norm_num) hs).div
    (by unfold shortDen center mid;fun_prop) (short_ne (by rw [zero_re];linarith [hs.1]))
lemma cleared_right {x : ℝ} (hs : Initial x) (hw : w.re ∈ crossing) :
    AnalyticAt ℂ (cleared x) w := by
  have hd : DifferentiableOn ℂ (cleared x) strip := by
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    apply (stage_right (of_initial hs) hw).div
    · unfold shortDen;fun_prop
    exact short_ne (by rw [ofReal_re];linarith [hw.2,hs.1])
  exact hd.analyticOnNhd strip_open _ (crossing_strip hw)
lemma cleared_top {x : ℝ} (hs : Initial x) (hw : w.re = 5/4) :
    cleared x w / w = mellin (coreH x) w := by
  have hn : w ≠ 0 := by intro e;rw [e,zero_re] at hw;norm_num at hw
  have hv : w ∈ band := ⟨⟨by linarith,by linarith⟩,by change wall < w.re;linarith [wall_le]⟩
  have hd : shortDen x w ≠ 0 := short_ne (by rw [ofReal_re];linarith [hs.1])
  rw [cleared,← continued hs hv,show divisor x w = w*shortDen x w from rfl]
  field_simp
lemma cleared_zero {x : ℝ} (hs : Initial x) (hδ : δ₀ = 0) : cleared x 0 = 0 := by
  have hv : (0:ℂ) ∈ band := ⟨⟨by norm_num,by norm_num⟩,by change wall < (0:ℂ).re;norm_num [wall,hδ]⟩
  rw [cleared,← continued hs hv,divisor,zero_mul,zero_mul,zero_div]
lemma cleared_cost {x : ℝ} (hs : Initial x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ∈ crossing → 1 ≤ |w.im| →
      ‖cleared x w / w‖ * size w.im ^ 3 ≤ C := by
  obtain ⟨C,hC,h⟩ := stage_strip hs
  refine ⟨2^5*C,by positivity,fun v hv hn => ?_⟩
  have hw := crossing_strip hv
  have hd := divisor_strip hs hw (hn.trans (abs_im_le_norm _))
  have he : divisor x v ≠ 0 := by
    intro e
    rw [e,norm_zero,mul_zero] at hd
    exact (pow_pos (size_pos v.im) _).not_ge hd
  have hj := h v hw
  rw [← div_mul_cancel₀ (stage 5 x v) he,norm_mul] at hj
  rw [reflected_div,reflected]
  apply le_of_mul_le_mul_right _ (pow_pos (size_pos v.im) 2)
  rw [mul_assoc,← pow_add]
  apply (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans
  convert mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2^5) using 1 <;> ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Bounds
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
lemma integral_cost {f : ℝ → ℂ} (h : ∀ t, ‖f t‖*size t^2 ≤ C) :
    ‖∫ t, f t‖ ≤ C * mass 1 := by
  have he : C * mass 1 = mass C := by simp [mass,integral_const_mul]
  rw [he]
  refine norm_integral_le_of_norm_le (size_int.const_mul C) (.of_forall fun t => ?_)
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (size_pos _) _)]
  exact h _
lemma mass_pos : 0 ≤ mass 1 := integral_nonneg fun _ => by
  exact mul_nonneg zero_le_one (inv_nonneg.mpr (sq_nonneg _))
lemma den_lower (hs : Region s) : (1/2:ℝ)^4 ≤ ‖shortDen s 0‖ := by
  rw [shortDen,norm_prod,← card_range 4,← prod_const]
  apply prod_le_prod₀ (by intro i hi;norm_num)
  intro i _
  rw [zero_sub,norm_neg]
  apply le_trans _ (re_le_norm _)
  simp [center,mid]
  linarith [hs.1,hb₀,Nat.cast_nonneg (α:=ℝ) i]
lemma zero_bound (R : ℝ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {J : Family} [_T : Frame α₀ J] (s : ℂ), Region s → ‖s‖ ≤ R → ‖cleared s 0‖ ≤ D := by
  obtain ⟨A,h⟩ := entry_bound R 0
  refine ⟨|A| * mass 1 / (1/2)^4,by have := mass_pos;positivity,fun {J} T s hs hr => ?_⟩
  rw [cleared,norm_div,entry_eq]
  have hu (t : ℝ) : ‖entry s 0 t‖ * size t ^ 2 ≤ |A| :=
    (h s 0 hs (by constructor <;> norm_num) hr (by simp) t).trans (le_abs_self _)
  exact div_le_div₀ (by have := mass_pos;positivity) (integral_cost hu)
    (by norm_num) (den_lower hs)
variable {J₀ : Family} [T₀ : Frame α₀ J₀]
def bottom (V : Family) (s w : ℂ) := reflected s w * V s w
def top (V : Family) (s w : ℂ) := mellin (coreH s) w * V s w
def LeftCost (V : Family) (C : ℝ) (s : ℂ) :=
   ∀ w : ℂ, w.re = -(1/2) → ‖V s w‖ ≤ C * size w.im ^ 3
lemma bottom_cost (R : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {J : Family} [_T : Frame α₀ J] {V : Family}
    {s : ℂ}, Region s → ‖s‖ ≤ R → ∀ {C : ℝ}, 0 ≤ C → LeftCost V C s →
        ∀ w : ℂ, w.re = -(1/2) → ‖bottom V s w‖ * size w.im^2 ≤ D*C := by
  obtain ⟨D,hD,h⟩ := reflected_bound R
  refine ⟨D,hD,fun {J} T {V} {v} hv hr {C} hC hc w hw => ?_⟩
  rw [bottom,norm_mul]
  have hh := size_pos w.im
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _ hw) (norm_nonneg _))
    (by positivity)).trans
  convert mul_le_mul_of_nonneg_right (h v w hv hr hw) hC using 1; ring
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Input
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
variable {J₀ : Family} [T₀ : Frame α₀ J₀]
variable {V : Family} {x R D : ℝ}
structure Start (V : Family) (x : ℝ) : Prop where
  right : ∀ w : ℂ, w.re ∈ crossing → AnalyticAt ℂ (V x) w
  grow : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, w.re ∈ crossing → ‖V x w‖ ≤ D * size w.im^3
  upper : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, w.re = 5/4 → ‖V x w‖ ≤ D
structure Finish (V : Family) : Prop where
  left : ∀ s : ℂ, Region s → ∀ w : ℂ, w.re = -(1/2) →
    DifferentiableAt ℂ (fun v => V v w) s
  right : ∀ s : ℂ, Region s → ∀ w : ℂ, w.re = -(1/2) → DifferentiableAt ℂ (V s) w
  growth : ∀ R : ℝ, ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, Region s → ‖s‖ ≤ R → LeftCost V D s
  value : δ₀ ≠ 0 → ∀ s : ℂ, Region s → DifferentiableAt ℂ (fun v => V v 0) s
lemma Start.top_int (h : Start V x) (hx : Initial x) : IntAt (top V x) (5/4) := by
  obtain ⟨D,hD,hu⟩ := h.upper
  obtain ⟨C,hC,hc⟩ := decay_strip hx
  refine fast (C:=C*D) ?_ ?_
  · intro z hz
    exact (H_mellin_diff hx ⟨by linarith [wall_le],by linarith⟩).mul
      (h.right z ⟨by linarith,hz.le⟩).differentiableAt
  intro z hz
  have hv : z ∈ band := ⟨⟨by linarith,by linarith⟩,by change wall < z.re;linarith [wall_le]⟩
  have hh := hc z hv (by linarith [re_le_norm z])
  rw [top,norm_mul,mul_right_comm]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (size_ge _) (by decide : 2 ≤ 3)) (norm_nonneg _)).trans hh) (hu z hz) (norm_nonneg _) hC
lemma Finish.bottom_int (h : Finish V) (hs : Region s) : IntAt (bottom V s) (-(1/2)) := by
  obtain ⟨D,hD,hb⟩ := h.growth ‖s‖
  obtain ⟨B,_,ht⟩ := bottom_cost ‖s‖
  exact fast (C:=B*D) (fun z hz => (reflected_right hs hz).mul (h.right _ hs z hz))
    (ht hs le_rfl hD (hb _ hs le_rfl))
def leftValue (V : Family) (s : ℂ) := verticalInt (bottom V s) (-(1/2))
lemma Finish.left_diff (h : Finish V) (hs : Region s) : DifferentiableAt ℂ (leftValue V) s := by
  refine regular_integral (F:=fun z t => bottom V z (line (-(1/2)) t)) zone_open
    (fun z hz => (h.bottom_int hz).aestronglyMeasurable)
    (fun z hz t => (reflected_left hz (line_re _ t)).mul (h.left _ hz _ (line_re _ t))) ?_ hs
  intro R
  obtain ⟨D,hD,hb⟩ := h.growth R
  obtain ⟨B,_,ht⟩ := bottom_cost R
  exact ⟨B*D,fun z hz hr t => by simpa using ht hz hr hD (hb z hz hr) _ (line_re _ t)⟩
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Transfer
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
variable {J₀ : Family} [T₀ : Frame α₀ J₀]
variable {V : Family} {x R D : ℝ}
def atZero (V : Family) (s : ℂ) := if δ₀ = 0 then 0 else V s 0
def sumValue (V : Family) (s : ℂ) :=
  leftValue V s + cleared s 0 * atZero V s * jump
lemma Finish.regular (h : Finish V) (hs : Region s) :
    DifferentiableAt ℂ (sumValue V) s := by
  have hd : DifferentiableAt ℂ (atZero V) s := by
    unfold atZero
    by_cases e : δ₀ = 0
    · simp [e]
    simpa [e] using h.value e s hs
  exact (h.left_diff hs).add (((cleared_left hs).mul hd).mul_const _)
lemma sumValue_bound (R : ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {J : Family} [_T : Frame α₀ J] {V : Family} {s : ℂ}, Region s → ‖s‖ ≤ R →
      ∀ {C : ℝ}, 0 ≤ C → LeftCost V C s → ‖atZero V s‖ ≤ C → ‖sumValue V s‖ ≤ A * C := by
  obtain ⟨B,hB,hb⟩ := bottom_cost R
  obtain ⟨D,hD,hd⟩ := zero_bound R
  have := mass_pos
  refine ⟨B*mass 1 + D*‖jump‖,by positivity,fun {J} T {W} {v} hv hr {C} hC hc hz => ?_⟩
  rw [sumValue,add_mul]
  apply (norm_add_le ..).trans
  refine add_le_add ?_ ?_
  · rw [mul_right_comm]
    exact integral_cost (C:=B*C) (f:=fun t => bottom W v (line (-(1/2)) t))
      (fun t => by simpa using hb hv hr hC hc _ (line_re _ t))
  rw [norm_mul,norm_mul,mul_right_comm D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hd v hv hr) hz (norm_nonneg _) hD) (norm_nonneg _)
def product (V : Family) (s w : ℂ) := cleared s w * V s w
def ratio (V : Family) (s w : ℂ) := product V s w / w
lemma ratio_low (V : Family) (s w : ℂ) : ratio V s w = bottom V s w := by
  rw [ratio,product,mul_div_right_comm,reflected_div,bottom]
lemma ratio_high (V : Family) (hx : Initial x) (h : w.re = 5/4) :
    ratio V x w = top V x w := by
  rw [ratio,product,mul_div_right_comm,cleared_top hx h,top]
lemma Start.ratio_bound (h : Start V x) (hx : Initial x) :
    ∃ A : ℝ, ∀ w : ℂ, w.re ∈ crossing → 1 ≤ |w.im| → ‖ratio V x w‖ ≤ A := by
  obtain ⟨B,hB,hb⟩ := cleared_cost hx
  obtain ⟨D,hD,hd⟩ := h.grow
  refine ⟨B*D,fun w hw hn => ?_⟩
  rw [ratio,product,mul_div_right_comm,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hd _ hw) (norm_nonneg _)).trans <| by
    rw [mul_comm D,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _ hw hn) hD
theorem transfer (hx : Initial x) (h : Start V x) (hv : Finish V) :
    verticalInt (top V x) (5/4) = sumValue V x := by
  obtain ⟨A,ha⟩ := h.ratio_bound hx
  have eh : (fun t => ratio V x (line (5/4) t)) = (fun t => top V x (line (5/4) t)) := by
    funext t
    exact ratio_high V hx (line_re _ _)
  have el : (fun t => ratio V x (line (-(1/2)) t)) = (fun t => bottom V x (line (-(1/2)) t)) := by
    funext t
    exact ratio_low .. 
  have hl : IntAt (ratio V x) (-(1/2)) := by rw [IntAt,el];exact hv.bottom_int (of_initial hx)
  have hu : IntAt (ratio V x) (5/4) := by rw [IntAt,eh];exact h.top_int hx
  have he := simple_move (F:=product V x)
    (fun z hz => (cleared_right hx hz).mul (h.right z hz)) ha hl hu
  change verticalInt (ratio V x) (5/4) = verticalInt (ratio V x) (-(1/2)) + _ at he
  rw [sumValue,leftValue,verticalInt,verticalInt,← eh,← el]
  rw [verticalInt,verticalInt] at he
  rw [he,product,atZero]
  split
  · simp only [cleared_zero hx ‹_›,zero_mul]
  rfl
end
end GLPrime.Eisen.Higher.Barnes
end

-- Additive.Factors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Additive
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Periodic
variable {B M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A C D E R T K : ℝ} {F G : ℂ → ℂ}
open GLPrime.Line.Series (Saving count value value_eq bounded_LSeries)
variable [NeZero q] (X : ZMod q → ℂ) (hX : ∀ i, ‖X i‖ ≤ 1)
open Barnes
open Barnes.Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {j₀ : Family} [T₀ : Frame α₀ j₀]
def scalar (X : ZMod q → ℂ) := if Odd X then regular X else LSeries (plain X)
include hX
lemma scalar_right (hs : 1 < s.re) : scalar X s = LSeries (plain X) s := by
  unfold scalar
  split
  · exact odd_agree X hX ‹_› hs
  rfl
lemma scalar_diff (hs : 1 < s.re) : AnalyticAt ℂ (scalar X) s := by
  have h : DifferentiableOn ℂ (LSeries (plain X)) {z : ℂ | 1 < z.re} :=
    fun _ hz => (Scattering.sum_diff (fun _ h => LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => hX n) h) hz).differentiableWithinAt
  exact (h.analyticOnNhd (isOpen_lt continuous_const continuous_re) s hs).congr
    (by filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with w hw
        exact (scalar_right X hX hw).symm)
lemma scalar_bound (hs : 5/4 ≤ s.re) : ‖scalar X s‖ ≤ 5 := by
  have ht : 1 < s.re := by linarith
  rw [scalar_right X hX ht]
  apply (bounded_LSeries (fun n => hX n) ht).trans
  have hd : 0 < s.re-1 := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ hd]
  linarith
omit hX
def scaleCost (T : ℝ) := T + T⁻¹^2
def scale (T : ℝ) (z : ℂ) := (T:ℂ)^(-z)
lemma scaleCost_nn (hT : 0 < T) : 0 ≤ scaleCost T := by unfold scaleCost; positivity
lemma scale_diff (hT : 0 < T) : Differentiable ℂ (scale T) := by
  unfold scale
  simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hT.ne')]
  fun_prop
lemma scale_bd (hT : 0 < T) (hz : z.re ∈ crossing) :
    ‖scale T z‖ ≤ scaleCost T := by
  rw [scale,norm_cpow_eq_rpow_re_of_pos hT,neg_re,scaleCost]
  rcases le_total 1 T with h|h
  · exact (Real.rpow_le_self_of_one_le h (by linarith [hz.1])).trans
      (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_left hT.le)
  rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg hT.le]
  exact Real.rpow_le_rpow_of_exponent_ge hT h (by norm_num;linarith [hz.2])
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Additive
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Periodic
variable {B M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A C D E R T K : ℝ} {F G : ℂ → ℂ}
open GLPrime.Line.Series (Saving count value value_eq bounded_LSeries)
variable [NeZero q] (X : ZMod q → ℂ) (hX : ∀ i, ‖X i‖ ≤ 1)
open Barnes
open Barnes.Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {j₀ : Family} [T₀ : Frame α₀ j₀]
variable (hf : Fits f C F) (hc : 0 ≤ C) (hT : 0 < T)
def multiplier (X : ZMod q → ℂ) (T : ℝ) (F : ℂ → ℂ) (s w : ℂ) :=
  scale T w * (scalar X (2*s-w)*F w)
lemma corner (hz : z.re ∈ crossing) : ‖z+2‖ ≤ 4*size z.im := by
  apply (norm_le_abs_re_add_abs_im _).trans
  norm_num [size,abs_of_pos (show 0 < z.re+2 by linarith [hz.1])]
  linarith [hz.2,abs_nonneg z.im]
lemma Fits.upper (h : Fits f C F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, w.re = 5/4 → ‖F w‖ ≤ D := by
  have hg := (h.right (5/4) (by norm_num)).summable
  refine ⟨∑' n, ‖LSeries.term f (5/4) n‖,tsum_nonneg (fun _ => norm_nonneg _),
    fun w hw => ?_⟩
  rw [← (h.right w (by linarith)).tsum_eq]
  exact tsum_of_norm_bounded hg.norm.hasSum (fun n => by
    rw [LSeries.norm_term_eq,LSeries.norm_term_eq,hw];norm_num)
lemma left_strip (hs : Region s) (hw : w.re = -(1/2)) : 5/4 ≤ (2*s-w).re := by
  simp;linarith [hs.1]
lemma cross_strip {x : ℝ} (hx : Initial x) (hw : w.re ∈ crossing) :
    5/4 ≤ (2*(x:ℂ)-w).re := by
  simp;linarith [hx.1,hw.2]
include hX hf hT
lemma start {x : ℝ} (hx : Initial x) (hC : 0 ≤ C) : Start (multiplier X T F) x := by
  have ht := scaleCost_nn hT
  refine ⟨fun w hw => ?_,⟨scaleCost T * (5*(C*4^3)),by positivity,fun w hw => ?_⟩,?_⟩
  · have hh := scalar_diff X hX (show 1 < (2*(x:ℂ)-w).re by linarith [cross_strip hx hw])
    exact (scale_diff hT |>.analyticAt w).mul ((hh.comp (by fun_prop :
      AnalyticAt ℂ (fun z => 2*(x:ℂ)-z) w)).mul (hf.diff.analyticAt w))
  · rw [multiplier,norm_mul,norm_mul,mul_assoc,mul_assoc]
    have hm : ‖F w‖ ≤ C * 4^3 * size w.im^3 := by
      rw [mul_assoc,← mul_pow]
      exact (hf.cost _ hw.1 (by linarith [hw.2])).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (corner hw) _) hC)
    exact mul_le_mul (scale_bd hT hw) (mul_le_mul (scalar_bound X hX (cross_strip hx hw))
      hm (norm_nonneg _) (by norm_num)) (by positivity) ht
  obtain ⟨D,hD,hd⟩ := hf.upper
  refine ⟨scaleCost T*(5*D),by positivity,fun w hw => ?_⟩
  have hw' : w.re ∈ crossing := ⟨by linarith,hw.le⟩
  rw [multiplier,norm_mul,norm_mul]
  exact mul_le_mul (scale_bd hT hw') (mul_le_mul (scalar_bound X hX (cross_strip hx hw'))
    (hd _ hw) (norm_nonneg _) (by norm_num)) (by positivity) ht
lemma multiplier_cost (hs : Region s) (hC : 0 ≤ C) :
    LeftCost (multiplier X T F) (scaleCost T * (5*(C*4^3))) s := by
  intro w hw
  have hw' : w.re ∈ crossing := ⟨hw.ge,by linarith⟩
  rw [multiplier,norm_mul,norm_mul,mul_assoc,mul_assoc]
  have hm : ‖F w‖ ≤ C * 4^3 * size w.im^3 := by
    rw [mul_assoc,← mul_pow]
    exact (hf.cost _ hw.ge (by linarith)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (corner hw') _) hC)
  exact mul_le_mul (scale_bd hT hw') (mul_le_mul (scalar_bound X hX (left_strip hs hw))
    hm (norm_nonneg _) (by norm_num)) (by positivity) (scaleCost_nn hT)
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Finish
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Additive
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Periodic
variable {B M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A C D E R T K : ℝ} {F G : ℂ → ℂ}
open GLPrime.Line.Series (Saving count value value_eq bounded_LSeries)
variable [NeZero q] (X : ZMod q → ℂ) (hX : ∀ i, ‖X i‖ ≤ 1)
open Barnes
open Barnes.Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {j₀ : Family} [T₀ : Frame α₀ j₀]
variable (hf : Fits f C F) (hc : 0 ≤ C) (hT : 0 < T)
variable (hδ : δ₀ ≠ 0 → Odd X)
include hX hδ hf hT hc in
lemma finish : Finish (multiplier X T F) := by
  have ht := scaleCost_nn hT
  refine ⟨fun v hv w hw => ?_,fun v hv w hw => ?_,fun _ =>
    ⟨scaleCost T * (5*(C*4^3)),by positivity,fun _ hs _ => multiplier_cost X hX hf hT hs hc⟩,
      fun he v hv => ?_⟩
  · have hh := scalar_diff X hX (show 1 < (2*v-w).re by linarith [left_strip hv hw])
    exact (hh.differentiableAt.comp v (by fun_prop :
      DifferentiableAt ℂ (fun z => 2*z-w) v) |>.mul_const (F w)).const_mul _
  · have hh := scalar_diff X hX (show 1 < (2*v-w).re by linarith [left_strip hv hw])
    exact (scale_diff hT w).mul ((hh.differentiableAt.comp w (by fun_prop :
      DifferentiableAt ℂ (fun z => 2*v-z) w)).mul (hf.diff _))
  unfold multiplier scalar
  simp only [ite_eq_left (hδ he),sub_zero]
  have hh := odd_diff X hX (hδ he) (show 0 < (2*v).re by simp;linarith [hv.1])
  exact ((hh.differentiableAt.comp v (by fun_prop :
    DifferentiableAt ℂ (fun z => 2*z) v)).mul_const _).const_mul _
def tally (q : ℕ) (R T C : ℝ) :=
  scaleCost T * (5*(C*4^3)) + 64*|R| * q*C
lemma tally_nn (hT : 0 < T) (hc : 0 ≤ C) (q : ℕ) (R : ℝ) : 0 ≤ tally q R T C := by
  unfold tally
  have := scaleCost_nn hT
  positivity
include hX hδ hf hT hc in
lemma total {R : ℝ} (hs : Region s) (hr : ‖s‖ ≤ R) :
    LeftCost (multiplier X T F) (tally q R T C) s ∧
      ‖atZero (multiplier X T F) s‖ ≤ tally q R T C := by
  have ht := scaleCost_nn hT
  constructor
  · intro w hw
    exact (multiplier_cost X hX hf hT hs hc w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (pow_nonneg (size_pos _).le _))
  rw [atZero]
  split
  · rw [norm_zero];exact tally_nn hT hc _ _
  rename_i h
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [multiplier,scalar,ite_eq_left (hδ h),sub_zero,scale,neg_zero,cpow_zero,one_mul,norm_mul]
  have h₁ := odd_bound X hX (hδ h) (show 3/4 ≤ (2*s).re by simp;linarith [hs.1])
  have h₂ := hf.cost 0 (by norm_num) (by norm_num)
  norm_num at h₂
  have h₃ : ‖2*s‖ ≤ 2*|R| := by
    rw [norm_mul,norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) (by norm_num)
  apply (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))) h₂
    (norm_nonneg _) (by positivity)).trans_eq
  ring
end GLPrime.Eisen.Higher.Additive
end
end

-- TransformR.RRTransform
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def strip := {s : ℂ | 3/8 < s.re ∧ s.re < 2}
theorem strip_open : IsOpen strip :=
  (isOpen_lt (show Continuous (fun _ : ℂ => (3/8:ℝ)) by fun_prop) continuous_re).inter
    (isOpen_lt continuous_re (show Continuous (fun _ : ℂ => 2) by fun_prop))
def kernel (f : ℝ → ℂ) (s : ℂ) (x : ℝ) := cexp ((1-s)*x)*f x
def laplace (f : ℝ → ℂ) (s : ℂ) := ∫ x, kernel f s x
def cost (x : ℝ) := Quartic.Band.tail ((1/40)*x)
theorem cost_int : Integrable cost := Quartic.Band.tail_int.comp_mul_left' (by norm_num : (1:ℝ)/40 ≠ 0)
structure Tails (f : ℝ → ℂ) : Prop where
  meas : AEStronglyMeasurable f
  bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖f x‖ ≤ A * Real.exp (if 0 < x then Weyl.price*x else 2*x)
variable {f : ℝ → ℂ} {s : ℂ}
theorem Tails.measurable (h : Tails f) (s : ℂ) : AEStronglyMeasurable (kernel f s) :=
  (show Continuous (fun x : ℝ => cexp ((1-s)*x)) by fun_prop).aestronglyMeasurable.mul h.meas
theorem Tails.estimate (h : Tails f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ strip, ∀ x,
    ‖kernel f s x‖ ≤ C * cost x := by
  obtain ⟨A,ha,hb⟩ := h.bound
  refine ⟨A,ha,fun s hs x => ?_⟩
  rw [kernel,norm_mul,show ‖cexp ((1-s)*x)‖ = Real.exp ((1-s.re)*x) by simp [norm_exp]]
  apply (mul_le_mul_of_nonneg_left (hb x) (Real.exp_pos _).le).trans
  rw [cost,Quartic.Band.tail,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) ha
  by_cases hx : 0 < x
  · rw [ite_eq_left hx,Weyl.price,abs_of_pos (by positivity)]
    nlinarith [hs.1]
  rw [ite_eq_right hx,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hx))]
  nlinarith [hs.2]
theorem Tails.int (h : Tails f) (hs : s ∈ strip) : Integrable (kernel f s) := by
  obtain ⟨C,_,hb⟩ := h.estimate
  exact (cost_int.const_mul C).mono' (h.measurable s) (.of_forall (hb s hs))
theorem Tails.diff (h : Tails f) (hs : s ∈ strip) : DifferentiableAt ℂ (laplace f) s := by
  obtain ⟨C,_,hb⟩ := h.estimate
  refine Arch.integral_holo (F:=kernel f) strip_open hs h.measurable
    (.of_forall (fun x => ?_)) (cost_int.const_mul C) (.of_forall fun x w hw => hb w hw x)
  exact (show Differentiable ℂ (fun w => kernel f w x) by unfold kernel;fun_prop).differentiableOn
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.RRWeight
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def bump (x : ℝ) := (rho x:ℂ)
def weight := laplace bump
theorem bump_cont : Continuous bump := continuous_ofReal.comp rho_cont
theorem bump_norm (x : ℝ) : ‖bump x‖ = rho x := Complex.norm_of_nonneg (rho_nn x)
theorem bump_tails : Tails bump := by
  obtain ⟨C,hc,hb⟩ := rho_decay 2
  refine ⟨bump_cont.aestronglyMeasurable,C,hc,fun x => ?_⟩
  rw [bump_norm]
  apply (hb x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hc)
  split
  · rw [Weyl.price]
    linarith [le_abs_self x,abs_nonneg x]
  linarith [neg_le_abs x]
theorem weight_diff {s : ℂ} (hs : s ∈ strip) : DifferentiableAt ℂ weight s :=
  bump_tails.diff hs
theorem weight_ne {t : ℝ} (ht : (t:ℂ) ∈ strip) : weight t ≠ 0 := by
  have hi := bump_tails.int ht
  let f := fun x : ℝ => Real.exp ((1-t)*x) * rho x
  have he : (fun x => (kernel bump t x).re) = f := by
    funext x
    simp only [kernel,bump,f,← ofReal_one,← ofReal_sub,← ofReal_mul,← ofReal_exp,ofReal_re]
  have hf : Integrable f := he ▸ hi.re
  obtain ⟨z,hz⟩ := rho_pos
  have hp : 0 < ∫ x, f x := integral_pos_of_integrable_nonneg_ne_zero
    ((show Continuous (fun x : ℝ => Real.exp ((1-t)*x)) by fun_prop).mul rho_cont)
    hf (fun x => mul_nonneg (Real.exp_pos _).le (rho_nn x))
    (mul_pos (Real.exp_pos _) hz).ne'
  have hr : 0 < (weight t).re := by
    have hh : (∫ x, (kernel bump t x).re) = (weight t).re := integral_re hi
    rw [← hh,he]
    exact hp
  exact fun h => by rw [h,zero_re] at hr;exact (lt_irrefl _ hr)
def amplitude (p : Weyl.Ray) := if Paired.included p then Weyl.factor p * E (-modShift p) else 0
def term (s : ℂ) (p : Weyl.Ray) := amplitude p * cexp ((1-s)*rayShift p)
def series (s : ℂ) := ∑' p, term s p
theorem amplitude_bound (p : Weyl.Ray) : ‖amplitude p‖ ≤ ‖Weyl.factor p‖ := by
  by_cases hh : Paired.included p
  case neg => simp [amplitude,hh]
  rw [amplitude,ite_eq_left hh,norm_mul,E_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mod_nn p)))
theorem term_sum {s : ℂ} (h : 1 < s.re) : Summable (term s) := by
  apply Summable.of_norm_bounded (damp_sum (sub_pos.mpr h))
  intro p
  rw [term,damp,norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    sub_re,one_re,neg_sub]
  exact mul_le_mul_of_nonneg_right (amplitude_bound p) (Real.exp_pos _).le
end
end GLPrime.Eisen.Higher.SecondOrder
end

end Ogp01AnglesTypicalProof
