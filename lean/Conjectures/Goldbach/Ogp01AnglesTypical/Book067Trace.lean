import Conjectures.Goldbach.Ogp01AnglesTypical.Book020Arch
import Conjectures.Goldbach.Ogp01AnglesTypical.Book022Rankin
import Conjectures.Goldbach.Ogp01AnglesTypical.Book053Residual
import Conjectures.Goldbach.Ogp01AnglesTypical.Book066Barnes
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Trace.Direct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
lemma tp_norm (z : ℂ) : ‖tp^z‖ = (2*π:ℝ)^z.re := by
  rw [tp_cast,norm_cpow_eq_rpow_re_of_pos (by positivity)]
lemma ratio_diff (hh : 0 < h) (hi : i ∈ pieces) (hs : Region s) (hu : Band u) :
    DifferentiableAt ℂ (ratio h i s) u ∧ DifferentiableAt ℂ (fun v => ratio h i v u) s := by
  let _inst := config hh hi 0
  exact amp_diff hs hu
lemma source_regular (hi : i ∈ pieces) (hs : Region s) (hu : Band u) (h : ℕ) (T : ℝ) :
    DifferentiableAt ℂ (fun v => source (back h i s v) i.2 T) u ∧
    DifferentiableAt ℂ (fun z => source (back h i z u) i.2 T) s := by
  have hq := source_diff (back_pos hi hs hu h) i.2 T
  exact ⟨hq.comp u (show DifferentiableAt ℂ (back h i s) u by unfold back;fun_prop),
    hq.comp s (f:=fun v => back h i v u) (show DifferentiableAt ℂ (fun v => back h i v u) s by unfold back;fun_prop)⟩
lemma before_diff (hi : i ∈ pieces) (hs : Region s) (hu : Band u) (h : ℕ) (T : ℝ) :
    DifferentiableAt ℂ (before h i T s) u := by
  have hf : DifferentiableAt ℂ (front h s) u := by unfold front;fun_prop
  have hb : DifferentiableAt ℂ (back h i s) u := by unfold back;fun_prop
  have hq : 0 < (front h s u).re := by linarith [front_pos hs hu h]
  have hr : 0 < (back h i s u).re := one_pos.trans (back_pos hi hs hu _)
  exact (((hb.sub hf).const_cpow (.inl tp_ne)).mul
    (((gamma_diff hq).comp u hf).div ((gamma_diff hr).comp u hb) (Gamma_ne_zero_of_re_pos hr))).mul
      (source_regular hi hs hu _ _).1
lemma returning_cont : Continuous returning := continuous_const.sub (line_cont 1)
theorem before_int (hh : 0 < h) (hi : i ∈ pieces) (hs : Initial σ) (T : ℝ) :
    Integrable (fun t => before h i T σ (returning t)) := by
  let _inst := config hh hi 0
  have hc : Continuous (fun t => before h i T σ (returning t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hu : EdgeLine (returning t) := .inl (returning_re _)
    exact (before_diff hi (of_initial hs) hu.band _ _).continuousAt.comp returning_cont.continuousAt
  obtain ⟨C,hC⟩ := exists_cost (α₀:=0)
  refine size_integrable hc.measurable
    ((2*π:ℝ)^(stop h i - start h + 2*σ-2) * (cap^6*C) * (levelPrice h i*tail T)) (fun t => ?_)
  have hu : EdgeLine (returning t) := .inl (returning_re _)
  have hf : ‖Gamma (front h σ (returning t)) / Gamma (back h i σ (returning t))‖ *
      size (returning t).im ^ 2 ≤ cap^6*C :=
    hC.first hs (show (returning t).re ≤ 3/2 by rw [returning_re];norm_num) 2 (by decide)
      (by rw [returning_re];norm_num)
  rw [returning_im,size_neg] at hf
  have he : (back h i σ (returning t)-front h σ (returning t)).re = stop h i - start h + 2*σ-2 := by
    simp [front,back];ring
  rw [before,norm_mul,norm_mul,tp_norm,he,mul_right_comm _ _ (size _ ^ 2),mul_assoc _ _ (size _^2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity))
    (pulse_level hi (of_initial hs) hu.band _ _) (norm_nonneg _)
    (by have := hC.pos;have := cap_pos;positivity)
theorem direct_int (hh : 0 < h) (hs : Initial σ) (T : ℝ) :
    Integrable (read (flip (weight h T σ))) := by
  rw [funext (direct_edge hh hs T)]
  exact integrable_finsetSum _ (fun i hi => (before_int hh hi hs T).const_mul _)
end GLPrime.Eisen.Higher.Trace
end
end

-- Barnes.Levels
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
variable {J₀ : Family} [T₀ : Frame α₀ J₀]
def speed (R : ℝ) (n : ℕ) : ℝ :=
  20+2*(|R|+|(b₀-a₀)/2|)+n+1
lemma speed_nn (R : ℝ) (n : ℕ) : 0 ≤ speed R n := by unfold speed;positivity
def charge (R : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => (speed R n+21)*charge R n
lemma charge_nn (R : ℝ) (n : ℕ) : 0 ≤ charge R n := by
  induction n with
  | zero => norm_num [charge]
  | succ n ih => rw [charge];have := speed_nn R n;positivity
lemma speed_bound {R : ℝ} (hr : ‖s‖ ≤ R) (n : ℕ) : 20 + ‖-center n s‖ ≤ speed R n := by
  have hm : ‖mid s‖ ≤ |R| + |(b₀-a₀)/2| := by
    rw [mid]
    apply (norm_add_le ..).trans
    refine add_le_add (hr.trans (le_abs_self _)) ?_
    rw [show ((b₀:ℂ)-a₀)/2 = ↑((b₀-a₀)/2) by push_cast; rfl,norm_real,Real.norm_eq_abs]
  have h := norm_sub_le (2*mid s+n) 1
  rw [norm_one] at h
  rw [center,norm_neg,speed]
  have he := norm_add_le (2*mid s) (n:ℂ)
  rw [norm_mul,norm_ofNat,norm_natCast] at he
  linarith
lemma rapid_step (h : Rapid coreAmp) (hs : Region s) {R : ℝ} (hr : ‖s‖ ≤ R)
    {n p : ℕ} {u : ℂ} (hu : Safe n u) (hp : n+p ≤ 10) :
    ‖step n s u‖ * size u.im ^ p ≤ charge R n := by
  induction n generalizing u p with
  | zero => rw [step,norm_zero,zero_mul];exact charge_nn _ _
  | succ n ih =>
    have hx := size_pos u.im
    by_cases hz : n = 0
    · subst n
      have hh (v : ℂ) (hv : Band v) : ‖coreAmp s v‖ * size v.im^p ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge _) (show p ≤ 10 by omega))
          (norm_nonneg _)).trans (h.small hs hv)
      have h₁ := hh u (safe_band hu)
      have h₂ := hh (u+1) (safe_band (n:=0) hu.dec.2.1)
      rw [add_im,one_im,add_zero] at h₂
      rw [step,charge,charge]
      apply (mul_le_mul_of_nonneg_right (norm_sub_le ..) (by positivity)).trans
      rw [norm_mul,ε_norm,one_mul,add_mul]
      linarith [speed_nn R 0]
    have h₁ := ih hu.dec.1 (p:=p+1) (by omega)
    have h₂ := ih hu.dec.2.1 (p:=p+1) (by omega)
    rw [add_im,one_im,add_zero] at h₂
    have hw : |u.re| ≤ 20 := abs_le.mpr ⟨by linarith [hu.1],by linarith [(safe_band hu).2]⟩
    have hy : ‖u-center n s‖ ≤ speed R n * size u.im :=
      (norm_translate hw (-center n s)).trans (mul_le_mul_of_nonneg_right (speed_bound hr n) hx.le)
    have ht : ‖u+1‖ ≤ 21*size u.im := by
      have ht := norm_translate hw 1
      norm_num at ht
      exact ht
    rw [step_succ (by omega),charge]
    apply (mul_le_mul_of_nonneg_right (norm_sub_le ..) (by positivity)).trans
    rw [norm_mul,norm_mul,ε_norm,one_mul,norm_mul,add_mul,add_mul]
    have hc (x y : ℝ) (a b : ℂ) (h₁ : ‖a‖ ≤ x * size u.im)
        (h₂ : ‖b‖ * size u.im ^ (p+1) ≤ y) (hh : 0 ≤ x) :
        ‖a‖*‖b‖*size u.im ^ p ≤ x*y := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
        (norm_nonneg _)) (by positivity)).trans
      convert mul_le_mul_of_nonneg_left h₂ hh using 1;ring
    exact add_le_add (hc _ _ _ _ hy h₁ (speed_nn ..)) (hc _ _ _ _ ht h₂ (by norm_num))
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.Fifth
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
variable {w s z : ℂ} {F : ℂ → ℂ} {a C : ℝ}
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀]
lemma fifth_bound (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {J₀ : Family} [_T₀ : Frame α₀ J₀],
      ∀ s u : ℂ, Region s → ‖s‖ ≤ R → u.re = -(3/4) →
      ‖step 5 s u‖ * size u.im ^ 5 ≤ B := by
  obtain ⟨B,hb,ht⟩ := coeff_bound 5 R
  obtain ⟨D,hh,hg⟩ := amp_final R
  refine ⟨max (B*D) (charge R 5),le_max_of_le_left (by positivity),fun {J₀} T₀ s u hs hr hu => ?_⟩
  rcases core_mode with he|h
  · rw [regular_step he (by decide) hs (final_safe hu)]
    exact le_max_of_le_left ((ht s u hs hr (final_safe hu)).trans
      (mul_le_mul_of_nonneg_left (hg s u hs hr hu) hb))
  exact le_max_of_le_right (rapid_step h hs hr (final_safe hu) (by decide))
variable {J₀ : Family} [T₀ : Frame α₀ J₀]
lemma step_gain {r : ℝ} (hs : Initial r) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 5) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℂ, Safe n u → u.re ≤ 1/4 →
      ‖step n r u‖ * size u.im ^ 4 ≤ A := by
  rcases core_mode with he|h
  · obtain ⟨A,ha,h⟩ := gain hs hn
    refine ⟨A,ha,fun u hu hl => ?_⟩
    rw [regular_step he hn (of_initial hs) hu]
    exact (h u hu hl).1
  exact ⟨charge ‖(r:ℂ)‖ n,charge_nn _ _,fun _ hu _ =>
    rapid_step h (of_initial hs) le_rfl hu (by omega)⟩
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNWaves
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def arc (u : ℂ) := Complex.sin (π*u/2)
def sine (s u : ℂ) := Gamma (u+1) * dslope arc 0 u * coreAmp s u
def cosine (s u : ℂ) := Gamma u * Complex.cos (π*u/2) * coreAmp s u
def wave (s : ℂ) (y : ℝ) (u : ℂ) := Gamma u * Complex.sin (π*u/2-(ε₀*y-δ₀:ℝ)) * coreAmp s u
def weight (F : ℂ → ℂ) (y : ℝ) (u : ℂ) := F u * (y:ℂ)^(-u)
theorem sine_eq (s : ℂ) {u : ℂ} (h : u ≠ 0) :
    sine s u = Gamma u * Complex.sin (π*u/2) * coreAmp s u := by
  rw [sine,Gamma_add_one _ h,dslope_of_ne _ h,slope_def_field]
  simp only [arc,mul_zero,zero_div,Complex.sin_zero,sub_zero]
  field_simp
theorem wave_eq (s : ℂ) (y : ℝ) {u : ℂ} (h : u ≠ 0) :
    wave s y u = sine s u * Complex.cos (ε₀*y-δ₀:ℝ) - cosine s u * Complex.sin (ε₀*y-δ₀:ℝ) := by
  rw [sine_eq _ h,cosine,wave,Complex.sin_sub];ring
theorem H_eq (s : ℂ) (y : ℝ) :
    coreH s y = verticalInt (weight (wave s y) y) (3/2) := by
  unfold coreH verticalInt
  refine integral_congr_ae (.of_forall fun t => ?_)
  unfold coreFactor along weight wave
  ring
theorem weight_diff {F : ℂ → ℂ} {y : ℝ} {u : ℂ}
    (hf : DifferentiableAt ℂ F u) (hy : 0 < y) : DifferentiableAt ℂ (weight F y) u :=
  hf.mul ((differentiableAt_id.neg).const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne')))
variable {s : ℝ} {u : ℂ} (hs : Initial s)
include hs
theorem sine_diff (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 1/4) :
    DifferentiableAt ℂ (sine s) u := by
  have h₁ : AnalyticAt ℂ arc u := by unfold arc;fun_prop
  have h₂ := (gamma_diff (z:=u+1) (by simp;linarith)).comp u
    (by fun_prop : DifferentiableAt ℂ (fun x => x+1) u)
  exact (h₂.mul (h₁.dslope 0).differentiableAt).mul
    (core_diff (of_initial hs) ⟨ha,by linarith⟩).1
theorem cosine_diff (hu : u.re = 1/4) : DifferentiableAt ℂ (cosine s) u :=
  ((gamma_diff (by linarith : 0 < u.re)).mul (by fun_prop :
    DifferentiableAt ℂ (fun x : ℂ => Complex.cos (π*x/2)) u)).mul
    (core_diff (of_initial hs) ⟨by linarith,by linarith⟩).1
theorem wave_diff (y : ℝ) (ha : 1/4 ≤ u.re) (hb : u.re ≤ 3/2) :
    DifferentiableAt ℂ (wave s y) u :=
  ((gamma_diff (by linarith : 0 < u.re)).mul (by fun_prop :
    DifferentiableAt ℂ (fun x : ℂ => Complex.sin (π*x/2-(ε₀*y-δ₀:ℝ))) u)).mul
    (core_diff (of_initial hs) ⟨by linarith,by linarith⟩).1
end
end GLPrime.Eisen.Higher.Barnes
end

-- Barnes.PNEnvelope
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def envelope (C : ℝ) := 4 * rate C 1 * price C
theorem cos_heat (u : ℂ) : ‖Complex.cos (π*u/2)‖ ≤ heat u.im := by
  apply (Packets.cosine_bound _).trans_eq
  simp only [div_ofNat_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,
    abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),heat]
  ring_nf
variable {C s : ℝ} {u : ℂ} (hc : Cost C) (hs : Initial s)
include hc
omit hs in
theorem Cost.envelope_nn : 0 ≤ envelope C :=
  mul_nonneg (mul_nonneg (by norm_num) (hc.rate_pos 1).le) (price_nn _)
omit hs in
theorem Cost.step (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 1/4) (hn : 1/4 ≤ ‖u‖) :
    ‖Gamma u‖ * heat u.im ≤ 4 * rate C 1 * size u.im := by
  have hu : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht := hc.gamma (z:=u+1) 1 (by simp;linarith) (by simp;linarith) (by decide)
  rw [Gamma_add_one _ hu,norm_mul,add_im,one_im,add_zero,pow_one] at ht
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg (Gamma u)))
    (heat_pos u.im).le]
include hs
theorem Cost.common {v : ℂ} (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 3/2)
    (hv : ‖v‖ ≤ heat u.im) (hg : ‖Gamma u‖ * heat u.im ≤ 4 * rate C 1 * size u.im) :
    ‖Gamma u * v * coreAmp s u‖ * size u.im ^ 2 ≤ envelope C := by
  have ha' := hc.core_initial hs ha hb
  have hx : ‖Gamma u * v‖ ≤ 4 * rate C 1 * size u.im :=
    (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans hg)
  rw [norm_mul,envelope]
  apply le_of_mul_le_mul_right _ (size_pos u.im)
  convert mul_le_mul hx ha' (by have := size_pos u.im;positivity)
    (by have := hc.rate_pos 1;have := size_pos u.im;positivity) using 1 <;> ring
theorem Cost.sine_bound (ha : -(3/4) ≤ u.re) (hb : u.re ≤ 1/4) (hn : 1/4 ≤ ‖u‖) :
    ‖sine s u‖ * size u.im ^ 2 ≤ envelope C := by
  rw [sine_eq _ (norm_pos_iff.mp (by linarith))]
  exact hc.common hs ha (by linarith) (by simpa using sin_heat u 0) (hc.step ha hb hn)
theorem Cost.cosine_bound (hu : u.re = 1/4) :
    ‖cosine s u‖ * size u.im ^ 2 ≤ envelope C :=
  hc.common hs (by linarith) (by linarith) (cos_heat u)
    (hc.step (by linarith) hu.le (hu.ge.trans (re_le_norm _)))
theorem Cost.wave_bound (y : ℝ) (ha : 1/4 ≤ u.re) (hb : u.re ≤ 3/2) :
    ‖wave s y u‖ * size u.im ^ 2 ≤ envelope C := by
  apply hc.common hs (by linarith) hb (sin_heat u (ε₀*y-δ₀))
  have ht := hc.gamma (z:=u) 1 (by linarith) (by norm_num;linarith) (by decide)
  rw [pow_one] at ht
  linarith [mul_nonneg (hc.rate_pos 1).le (size_pos u.im).le]
end
end GLPrime.Eisen.Higher.Barnes
end

-- Trace.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
lemma trig_diff (p : Bool) : Differentiable ℂ (trig p) := by
  unfold trig
  cases p <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
lemma trig_heat (p : Bool) (u : ℂ) : ‖trig p u‖ ≤ heat u.im := by
  cases p
  · simpa only [trig,Bool.false_eq_true,ite_false,ofReal_zero,sub_zero] using sin_heat u 0
  exact cos_heat u
lemma after_diff (hh : 0 < h) (hi : i ∈ pieces) (hs : Region s) (hu : Band u)
    (hr : 0 < u.re) (T : ℝ) (p : Bool) :
    DifferentiableAt ℂ (fun v => after h i T s v p) u := by
  have hd : DifferentiableAt ℂ (fun v : ℂ => 2*s+i.1-6-v) u := by fun_prop
  exact (((hd.const_cpow (.inl tp_ne)).const_mul 2).mul
    (((gamma_diff hr).mul (trig_diff p _)).mul (ratio_diff hh hi hs hu).1)).mul
      (source_regular hi hs hu _ _).1
lemma along_cont : Continuous along := line_cont _
lemma frame_bound {δ : ℝ} [σ₀ : Shape δ] {G : Barnes.Family} [τ : Frame δ G]
    (hc : Cost C) (hs : Initial σ) (p : Bool) (t : ℝ) :
    ‖Gamma (along t) * trig p (along t) * coreAmp σ (along t)‖ * size t^2 ≤ envelope C := by
  rw [← show size (along t).im = size t by simp]
  apply hc.common hs (by simp;norm_num) (by simp) (trig_heat p _)
  have ht := hc.gamma (z:=along t) 1 (by simp;norm_num) (by simp;norm_num) (by decide)
  rw [pow_one] at ht
  apply ht.trans
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (hc.rate_pos _).le (size_pos _).le) (by norm_num)
theorem after_int (hh : 0 < h) (hi : i ∈ pieces) (hs : Initial σ) (p : Bool) (T : ℝ) :
    Integrable (fun t => after h i T σ (along t) p) := by
  let _inst := config hh hi 0
  let _frame : Frame 0 amp := ⟨1,.inl rfl,.inl ⟨rfl,rfl⟩⟩
  have hc : Continuous (fun t => after h i T σ (along t) p) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hu : EdgeLine (along t) := .inr (along_re _)
    exact (after_diff hh hi (of_initial hs) hu.band (by simp) T p).continuousAt.comp
      along_cont.continuousAt
  obtain ⟨C,hC⟩ := exists_cost (α₀:=0)
  refine size_integrable hc.measurable
    (2*(2*π:ℝ)^(2*σ+i.1-6-3/2)*envelope C*(levelPrice h i*tail T)) (fun t => ?_)
  have hu : EdgeLine (along t) := .inr (along_re _)
  have hf : ‖Gamma (along t) * trig p (along t) * ratio h i σ (along t)‖ * size t^2 ≤
      envelope C := frame_bound hC hs p t
  have he : (2*(σ:ℂ)+i.1-6-along t).re = 2*σ+i.1-6-3/2 := by simp
  rw [after,norm_mul,norm_mul,norm_mul,norm_ofNat,tp_norm,he,mul_right_comm _ _ (size _ ^ 2),
    mul_assoc (2*_ : ℝ) _ (size _^2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity))
    (pulse_level hi (of_initial hs) hu.band _ _) (norm_nonneg _)
    (mul_nonneg (by positivity) hC.envelope_nn)
theorem transformed (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ) (T : ℝ) :
    Modes (weight h T σ) := by
  obtain ⟨hp,hm⟩ := load_both hs h T
  refine ⟨hp,hm,direct_int hh hs T,fun p => ?_⟩
  rw [funext (dual_edge hh hk hs p T)]
  exact integrable_finsetSum _ (fun i hi => (after_int hh hi hs p T).const_mul _)
theorem test_matches (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ) (T : ℝ) :
    Matches (weight h T σ) (image (weight h T σ)) :=
  (transformed hh hk hs T).matches (window_cont (by omega) _ _)
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Loss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
open Barnes.Shape
variable {δ : ℝ} [σ₀ : Shape δ]
lemma shift_down {z w : ℂ} (k : ℕ) (hl : -cap ≤ w.re) (hh : w.re + k ≤ cap) :
    ‖Gamma z / Gamma w‖ ≤ (cap*size w.im)^k * ‖Gamma z / Gamma (w+k)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hh
    have hn : ‖w+k‖ ≤ cap*size w.im := by
      simpa using cap_norm (z:=w+k) (by
        rw [abs_le,add_re,natCast_re]
        constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k])
    apply (ih (by linarith)).trans
    rw [Nat.cast_succ,← add_assoc,pow_succ,mul_assoc,div_eq_mul_inv,
      one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,mul_left_comm (Gamma z),norm_mul,
      ← div_eq_mul_inv]
    gcongr
    exact pow_nonneg (mul_nonneg cap_pos.le (size_pos _).le) _
theorem arch_loss (hc : Cost C) (hu : Band u) :
    ‖Gamma ((r₀:ℂ)+u) / Gamma ((r₀:ℂ)+1-u)‖ ≤ cap^8 * C * size u.im^8 := by
  let w : ℂ := r₀+1-u
  have h₁ : -cap ≤ w.re := by simp [w];linarith [hr₀,cap_le,hu.2]
  have h₂ : w.re + (8:ℕ) ≤ cap := by
    simp [w,cap];linarith [ha₀,hb₀,hu.1]
  have h₃ : ‖Gamma ((r₀:ℂ)+u)/Gamma (w+↑(8:ℕ))‖ ≤ C := by
    simpa only [Nat.cast_zero,add_zero,pow_zero,mul_one,one_mul] using
      hc.save (z:=(r₀:ℂ)+u) (w:=w+↑(8:ℕ)) 0
      (by simp;linarith [hr₀,hu.1]) (by simp [w];linarith [hu.2])
      (by simpa using h₂) (by simp [w])
  apply (shift_down 8 h₁ h₂).trans
  apply (mul_le_mul_of_nonneg_left h₃ (by have := size_pos w.im;have := cap_pos;positivity)).trans
  simp only [w,sub_im,ofReal_im,add_im,one_im,zero_add,zero_sub,size_neg,mul_pow]
  exact le_of_eq (by ring)
lemma plus_three (hs : Region s) : 3 ≤ ‖s+3‖ := by
  apply le_trans _ (re_le_norm _)
  simp;linarith [hs.1]
lemma plus_ne (hs : Region s) : s+3 ≠ 0 := norm_pos_iff.mp (by linarith [plus_three hs])
lemma size_slide (hs : Region s) (t : ℝ) : size t ≤ 2*‖s+3‖*size (s.im+t) := by
  have h₁ : |s.im| ≤ ‖s+3‖ := by simpa using abs_im_le_norm (s+3)
  have h₂ := abs_add_le (-s.im) (s.im+t)
  rw [neg_add_cancel_left,abs_neg] at h₂
  have h₃ := plus_three hs
  unfold size
  nlinarith [abs_nonneg (s.im+t)]
lemma save_eighteen (hc : Cost C) (hg : a₀+30 ≤ b₀) (hs : Region s) (hu : Band u) :
    ‖Gamma (a₀+1-s-u) / Gamma (b₀+s+u)‖ * size u.im^18 ≤
      (2*‖s+3‖)^18 * (9^18*C) := by
  have hh := hc.save (z:=(a₀:ℂ)+1-s-u) (w:=(b₀:ℂ)+s+u) 18
    (by simp;linarith [ha₀,hs.2,hu.2]) (by simp;linarith [hs.1,hu.1])
    (by simp [cap];linarith [hr₀,hu.2,hs.2]) (by simp;ring)
  rw [show ((a₀:ℂ)+1-s-u).im = -(s.im+u.im) by simp;ring,size_neg] at hh
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le
    (size_slide hs u.im) 18) (norm_nonneg _)).trans
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (by positivity)
def highPrice (C : ℝ) := (9^18*C) * (cap^8*C) * 2^18
lemma high_bound (hc : Cost C) (hg : a₀+30 ≤ b₀) (hs : Region s) (hu : Band u) :
    ‖amp s u‖ * size u.im^10 ≤ highPrice C * ‖s+3‖^18 := by
  have hh := mul_le_mul (save_eighteen hc hg hs hu) (arch_loss hc hu)
    (norm_nonneg _) (by have := hc.pos;positivity)
  apply le_of_mul_le_mul_right _ (pow_pos (size_pos u.im) 8)
  rw [amp,norm_mul,highPrice]
  convert hh using 1 <;> ring
omit [Shape δ] in
theorem ratio_bound (hh : 0 < h) (hi : i ∈ pieces) (hb : i.2 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s u}, Region s → Band u →
      ‖ratio h i s u‖ * size u.im^10 ≤ C * ‖s+3‖^18 := by
  let _inst := config hh hi 0
  obtain ⟨C,hC⟩ := exists_cost (α₀:=0)
  have hg : a₀ + 30 ≤ b₀ := by
    change start h + 30 ≤ stop h i
    unfold start stop
    linarith [((index_bounds hi).2.2.2).resolve_left hb]
  refine ⟨highPrice C,?_,fun {_ _} hs hu => high_bound hC hg hs hu⟩
  unfold highPrice
  have := hC.pos
  have := cap_pos (α₀:=0)
  positivity
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Normalize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
def spread (T : ℝ) := 1 + |T| + |T|⁻¹
def decayCost (h : ℕ) (T : ℝ) := spread T ^ (h+50) * tail T
lemma spread_ge (T : ℝ) : 1 ≤ spread T := by
  unfold spread; linarith [abs_nonneg T,inv_nonneg.mpr (abs_nonneg T)]
lemma spread_pos (T : ℝ) : 0 < spread T := lt_of_lt_of_le one_pos (spread_ge T)
lemma cost_pos (h : ℕ) (T : ℝ) : 0 < decayCost h T :=
  mul_pos (pow_pos (spread_pos _) _) (Real.exp_pos _)
lemma spread_bound (ht : T ≠ 0) (ha : |V| ≤ m) : |T|^V ≤ spread T^m := by
  have hp := abs_pos.mpr ht
  have hi : 0 ≤ |T|⁻¹ := by positivity
  have h := Real.rpow_le_rpow_of_exponent_le (spread_ge T) ha
  rw [Real.rpow_natCast] at h
  apply le_trans _ h
  rcases le_total 0 V with hv|hv
  · rw [abs_of_nonneg hv]
    exact Real.rpow_le_rpow hp.le (by unfold spread;linarith) hv
  rw [abs_of_nonpos hv,show |T|^V = |T|⁻¹^(-V) by rw [Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv]]
  exact Real.rpow_le_rpow hi (by unfold spread;linarith) (neg_nonneg.mpr hv)
def amplitude (h : ℕ) (i : Slot) (T : ℝ) (s u : ℂ) :=
  ratio h i s u * source (back h i s u) i.2 T * (↑|T|:ℂ)^(-u)
lemma amplitude_diff (hh : 0 < h) (hi : i ∈ pieces) (ht : T ≠ 0)
    (hs : Region s) (hu : Band u) :
    DifferentiableAt ℂ (amplitude h i T s) u ∧
      DifferentiableAt ℂ (fun z => amplitude h i T z u) s := by
  obtain ⟨h₁,h₂⟩ := ratio_diff hh hi hs hu
  obtain ⟨h₃,h₄⟩ := source_regular hi hs hu h T
  have hv : DifferentiableAt ℂ (fun v : ℂ => (↑|T|:ℂ)^(-v)) u :=
    (show DifferentiableAt ℂ (fun v : ℂ => -v) u by fun_prop).const_cpow
      (.inl (ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)))
  exact ⟨(h₁.mul h₃).mul hv,(h₂.mul h₄).mul_const _⟩
lemma amplitude_bound (hh : 0 < h) (hi : i ∈ pieces) (hb : i.2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, T ≠ 0 → ∀ {s u}, Region s → Band u →
      ‖amplitude h i T s u‖ * size u.im^10 ≤ C * decayCost h T * ‖s+3‖^18 := by
  obtain ⟨C,hC,hc⟩ := ratio_bound hh hi hb
  have hp := levelPrice_nn h i
  refine ⟨C*levelPrice h i+1,by positivity,fun {T} ht {s u} hs hu => ?_⟩
  have h₁ := pulse_level hi hs hu h T
  have h₂ : ‖(↑|T|:ℂ)^(-u)‖ ≤ spread T ^ (h+50) := by
    rw [norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr ht),neg_re]
    exact spread_bound ht (by rw [abs_le];push_cast;constructor <;>
      linarith [hu.1,hu.2,Nat.cast_nonneg (α:=ℝ) h])
  have hv := mul_le_mul (hc hs hu)
    (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hp (tail_nn _)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (a:=C*levelPrice h i) (by norm_num : (0:ℝ) ≤ 1))
      (cost_pos h T).le) (pow_nonneg (norm_nonneg (s+3)) 18))
  rw [amplitude,norm_mul,norm_mul,decayCost]
  convert hv using 1 <;> ring
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Remainder
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
structure Profile (h : ℕ) (i : Slot) (T : ℝ) (W : ℂ → ℂ) (G : Barnes.Family) : Prop where
  mode : G = ratio h i ∧ 0 < T ∨ Rapid G
  diff : ∀ {s}, Region s → DifferentiableAt ℂ W s
  factor : ∀ {s u}, Region s → Band u → amplitude h i T s u = W s * G s u
def Ready (h : ℕ) (i : Slot) : Prop :=
  ∃ C : ℝ → ℝ, (∀ S, 0 ≤ C S) ∧ ∀ {T : ℝ}, T ≠ 0 →
    ∃ (W : ℂ → ℂ) (G : Barnes.Family), Profile h i T W G ∧
      ∀ {S : ℝ} {s : ℂ}, Region s → ‖s‖ ≤ S → ‖W s‖ ≤ C S * decayCost h T
def budget (C : ℝ) (s : ℂ) := (C:ℂ) * (s+3)^18
lemma budget_ne (hc : 0 < C) (hs : Region s) : budget C s ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hc.ne') (pow_ne_zero _ (plus_ne hs))
lemma budget_diff (C : ℝ) : Differentiable ℂ (budget C) := by unfold budget;fun_prop
lemma budget_norm (hc : 0 < C) (s : ℂ) : ‖budget C s‖ = C * ‖s+3‖^18 := by
  rw [budget,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hc]
lemma quotient_rapid {W : ℂ → ℂ} {A : Barnes.Family}
    (hw : ∀ {s}, Region s → DifferentiableAt ℂ W s ∧ W s ≠ 0)
    (ha : ∀ {s u}, Region s → Band u →
      DifferentiableAt ℂ (A s) u ∧ DifferentiableAt ℂ (fun t => A t u) s)
    (hb : ∀ {s u}, Region s → Band u → ‖A s u‖ * size u.im^10 ≤ ‖W s‖) :
    Rapid (fun s u => A s u / W s) := by
  constructor
  · intro s u hs hu
    exact ⟨(ha hs hu).1.div_const _,(ha hs hu).2.div (hw hs).1 (hw hs).2⟩
  intro s u hs hu
  rw [norm_div,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr (hw hs).2),one_mul]
  exact hb hs hu
theorem remainder (hh : 0 < h) (hi : i ∈ pieces) (hb : i.2 ≠ 0) : Ready h i := by
  obtain ⟨C,hC,hc⟩ := amplitude_bound hh hi hb
  refine ⟨fun S => C*(|S|+3)^18,fun _ => by positivity,fun {T} ht => ?_⟩
  have hp := mul_pos hC (cost_pos h T)
  let W := budget (C*decayCost h T)
  have hn : ∀ {s}, Region s → W s ≠ 0 := fun {_} hs => budget_ne hp hs
  refine ⟨W,fun s u => amplitude h i T s u / W s,⟨.inr ?_,fun {_} _ => budget_diff _ _,
    fun {s u} hs hu => (mul_div_cancel₀ _ (hn hs)).symm⟩,?_⟩
  · refine quotient_rapid (fun {_} hs => ⟨budget_diff _ _,hn hs⟩)
      (fun {_ _} hs hu => amplitude_diff hh hi ht hs hu) (fun {s u} hs hu => ?_)
    rw [show ‖W s‖ = _ from budget_norm hp s]
    exact hc ht hs hu
  intro S s hs hr
  have hz : ‖s+3‖ ≤ |S|+3 := by
    apply (norm_add_le ..).trans
    norm_num
    exact hr.trans (le_abs_self _)
  rw [show ‖W s‖ = _ from budget_norm hp s,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz _) hC.le) (cost_pos h T).le
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Ready
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Hankel
variable {A B R : ℂ} {T V Z : ℝ}
open Quartic.Band (tail tail_int tail_full tail_nn)
variable {J h D : ℕ}
open Barnes
variable {i : Slot} {σ C : ℝ} {u : ℂ}
lemma zero_rapid : Rapid (fun _ _ => 0) :=
  ⟨fun _ _ => ⟨differentiableAt_const _,differentiableAt_const _⟩,fun _ _ => by simp⟩
lemma principal (hi : i ∈ pieces) (hb : i.2 = 0) (h : ℕ) : Ready h i := by
  refine ⟨fun _ => levelPrice h i,fun _ => levelPrice_nn _ _,fun {T} ht => ?_⟩
  let W : ℂ → ℂ := fun s => source (back h i s 0) i.2 T
  have hd : ∀ {s}, Region s → DifferentiableAt ℂ W s := fun {_} hs =>
    (source_regular hi hs (u:=0) (by norm_num [Band]) h T).2
  have he : ∀ {S : ℝ} {s : ℂ}, Region s → ‖s‖ ≤ S → ‖W s‖ ≤ levelPrice h i * decayCost h T := by
    intro S s hs _
    apply (pulse_level hi hs (u:=0) (by norm_num [Band]) h T).trans
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (tail_nn _) (one_le_pow₀ (spread_ge _))) (levelPrice_nn _ _)
  rcases lt_or_gt_of_ne ht with hn|hp
  · refine ⟨W,fun _ _ => 0,⟨.inr zero_rapid,hd,?_⟩,he⟩
    intro s u _ _
    simp [amplitude,source,hb,pulse,Set.indicator_of_notMem (show T ∉ Set.Ioi 0 from not_lt.mpr hn.le)]
  refine ⟨W,ratio h i,⟨.inl ⟨rfl,hp⟩,hd,?_⟩,he⟩
  intro s u _ _
  simp only [amplitude,W,source,hb,ite_true,pulse,Set.indicator_of_mem (Set.mem_Ioi.mpr hp),euler,
    abs_of_pos hp,back,add_zero]
  have hz := ofReal_ne_zero.mpr hp.ne'
  rw [show (stop h i:ℂ)+s+u-1 = (stop h i:ℂ)+s-1+u by ring,cpow_add _ _ hz,
    cpow_neg,← div_eq_mul_inv]
  field_simp [cpow_ne_zero_iff.mpr (.inl hz : (T:ℂ) ≠ 0 ∨ u = 0)]
theorem ready (hh : 0 < h) (hi : i ∈ pieces) : Ready h i := by
  by_cases hz : i.2 = 0
  · exact principal hi hz h
  exact remainder hh hi hz
def sign (T : ℝ) : ℝ := if 0 < T then 1 else -1
variable {W : ℂ → ℂ} {G : Barnes.Family}
abbrev Profile.frame (hh : 0 < h) (hi : i ∈ pieces) (hv : Profile h i T W G) (δ : ℝ) :
    @Frame δ (config hh hi δ) G := by
  let _inst := config hh hi δ
  refine ⟨sign T,by unfold sign;split <;> simp,?_⟩
  rcases hv.mode with h|h
  · exact .inl ⟨h.1,ite_eq_left h.2⟩
  exact .inr h
end GLPrime.Eisen.Higher.Trace
end
end

-- Descent.Scales
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
variable [NeZero n] [NeZero m] [NeZero p]
omit [NeZero n] [NeZero m] in
lemma sum_nat (f : ZMod p → ℂ) :
    (∑ a ∈ range p, f a) = ∑ a, f a := by
  apply sum_bij (fun (a : ℕ) _ => (a:ZMod p))
  · intro a ha; exact mem_univ _
  · intro a ha b hb h
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] at h
    exact h
  · intro b _
    exact ⟨b.val,mem_range.mpr b.val_lt,ZMod.natCast_zmod_val b⟩
  intro a _
  rfl
omit [NeZero n] in
lemma multiples (f : ZMod (p*m) → ℂ) :
    (∑ a ∈ univ.filter (fun a : ZMod (p*m) => p ∣ a.val), f a) =
      ∑ d : ZMod m, f ((p:ZMod (p*m))*d.val) := by
  symm
  refine sum_bij (fun d _ => (p:ZMod (p*m))*d.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d _
    rw [← Nat.cast_mul,mem_filter,ZMod.val_natCast,Nat.mod_eq_of_lt
      (Nat.mul_lt_mul_of_pos_left d.val_lt (NeZero.pos p))]
    exact ⟨mem_univ _,dvd_mul_right _ _⟩
  · intro d _ e _ he
    rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left d.val_lt (NeZero.pos p)),
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left e.val_lt (NeZero.pos p))] at he
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos p) he)
  · intro a ha
    obtain ⟨d,hd⟩ := (mem_filter.mp ha).2
    have hl := a.val_lt
    rw [hd] at hl
    have ht : d < m := Nat.lt_of_mul_lt_mul_left hl
    refine ⟨d,mem_univ _,?_⟩
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt ht,← Nat.cast_mul,← hd,ZMod.natCast_zmod_val]
omit [NeZero n] in
lemma phase_scale (a : ZMod (p*m)) :
    stdAddChar ((p:ZMod (p*m))*a) =
      stdAddChar (ZMod.castHom (dvd_mul_left m p) (ZMod m) a) := by
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective a
  rw [show (p:ZMod (p*m))*d = ↑((p:ℤ)*d) by push_cast; rfl,
    ZMod.stdAddChar_coe,map_intCast,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
omit [NeZero n] in
lemma rescale (f : ZMod m → ℂ) :
    (∑ a : ZMod (p*m), f (ZMod.castHom (dvd_mul_left m p) (ZMod m) a)) =
      p * ∑ b : ZMod m, f b := by
  rw [← sum_nat,← sum_nat]
  simp only [map_natCast]
  suffices ∀ k : ℕ, (∑ a ∈ range (k*m), f a) = k * ∑ b ∈ range m, f b from this p
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp [ZMod.natCast_self]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Roots
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero n] [NeZero m]
def roots (n : ℕ) [NeZero n] (t : ℤ) : ℂ :=
  ∑ x : ZMod n, if (t:ZMod n) = x^2 then (1:ℂ) else 0
def block (t : ℤ) (d : ZMod n) := quad d * stdAddChar (d*(t:ZMod n))
lemma expand (t : ℤ) (d : ZMod n) : block t d =
    ∑ x : ZMod n, stdAddChar (d*((t:ZMod n)-x^2)) := by
  rw [block,quad,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring
lemma total (t : ℤ) : ∑ d : ZMod n, block t d = n * roots n t := by
  simp_rw [expand]
  rw [sum_comm,roots,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
  simp [ZMod.card,sub_eq_zero]
lemma small (t : ℤ) (d : ZMod m) :
    block t ((n:ZMod (n*m))*(d.val:ZMod (n*m))) = n * block t d := by
  rw [expand,expand,← rescale]
  apply sum_congr rfl
  intro x _
  rw [mul_assoc,phase_scale,map_mul,map_natCast,ZMod.natCast_zmod_val,map_sub,map_intCast,map_pow]
lemma subsum (t : ℤ) :
    (∑ a ∈ univ.filter (fun a : ZMod (n*m) => n ∣ a.val), block t a) =
      (n*m:ℕ) * roots m t := by
  rw [multiples]
  simp_rw [small]
  rw [← mul_sum,total,Nat.cast_mul,mul_assoc]
variable [fp : Fact p.Prime]
lemma step (t : ℤ) (j : ℕ) : H principal t (p^(j+1)) =
    roots (p^(j+1)) t - roots (p^j) t := by
  have hr (N : ℕ) [NeZero N] (hN : N = p^(j+1)) :
      H principal t N = roots N t - roots (p^j) t := by
    have hx : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [H_eq _ _ (one_dvd _),principal,map_one,localSum,div_eq_iff hx]
    have he (a : ZMod N) : (1 : DirichletCharacter ℂ N) a =
        1 - if p ∣ a.val then 1 else 0 := by
      have ho : IsUnit a ↔ ¬p ∣ a.val := by
        have hi := ZMod.isUnit_iff_coprime a.val N
        rw [ZMod.natCast_zmod_val] at hi
        rw [hi]
        generalize a.val = z
        rw [hN,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,fp.out.coprime_iff_not_dvd]
      split
      · next hd => rw [MulChar.map_nonunit _ (mt ho.mp (not_not.mpr hd)),sub_self]
      next hn => rw [MulChar.one_apply (ho.mpr hn),sub_zero]
    have ee (a : ZMod N) : (1:DirichletCharacter ℂ N) a * quad a * stdAddChar (a*(t:ZMod N)) =
        block t a - if p ∣ a.val then block t a else 0 := by
      rw [he,block]
      split <;> ring
    simp_rw [ee]
    rw [sum_sub_distrib,total,← sum_filter]
    rw [pow_succ'] at hN
    subst N
    rw [subsum]
    ring
  exact hr _ rfl
lemma roots_one (t : ℤ) : roots 1 t = 1 := by
  rw [roots,sum_eq_single (0:ZMod 1)]
  · exact ite_eq_left (Subsingleton.elim _ _)
  · exact fun x _ hx => (hx (Subsingleton.elim _ _)).elim
  exact fun h => (h (mem_univ _)).elim
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Divide
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [fp : Fact p.Prime]
lemma divisible {x : ZMod n} (hd : p ∣ n) (ht : (p:ℤ) ∣ t)
    (he : (t:ZMod n) = x^2) [NeZero n] : p ∣ x.val := by
  have h := congrArg (ZMod.castHom hd (ZMod p)) he
  rw [map_intCast,map_pow,(ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr ht] at h
  have hr : (x.val:ZMod p) = 0 := by
    rw [← map_natCast (ZMod.castHom hd (ZMod p)),ZMod.natCast_zmod_val]
    exact eq_zero_of_pow_eq_zero h.symm
  exact (ZMod.natCast_eq_zero_iff _ _).mp hr
variable [NeZero n]
lemma filtered (ht : (p:ℤ) ∣ t) : roots (p*n) t =
    ∑ a : ZMod n, if (t:ZMod (p*n)) = ((p:ZMod (p*n))*(a.val:ZMod (p*n)))^2
      then (1:ℂ) else 0 := by
  rw [roots,← multiples (p:=p) (m:=n) (fun a => if (t:ZMod (p*n)) = a^2 then (1:ℂ) else 0)]
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hc
  apply ite_eq_right
  intro h
  exact hc (mem_filter.mpr ⟨hx,divisible (dvd_mul_right p n) ht h⟩)
omit fp [NeZero n] in
lemma down_iff (a : ℕ) :
    ((t:ZMod (p*(p*n))) = ((p:ZMod (p*(p*n)))*(a:ZMod (p*(p*n))))^2) ↔
      ((p*(p*n):ℕ):ℤ) ∣ (t-((p:ℤ)*a)^2 : ℤ) := by
  rw [← sub_eq_zero,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl
lemma down (t : ℤ) : roots (p*(p*n)) ((p:ℤ)^2*t) = p * roots n t := by
  rw [filtered (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _),roots,← rescale]
  apply sum_congr rfl
  intro a _
  have he := down_iff (p:=p) (n:=n) (t:=(p:ℤ)^2*t) a.val
  rw [Nat.cast_mul,Nat.cast_mul,mul_pow (p:ℤ),← mul_sub,← mul_assoc (p:ℤ),
    ← sq,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast fp.out.ne_zero))] at he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  rw [Int.cast_sub,Int.cast_pow,Int.cast_natCast] at he
  rw [sub_eq_zero,show (a.val:ZMod n) = _ from
    (map_natCast (ZMod.castHom (dvd_mul_left n p) (ZMod n)) a.val).symm.trans
      (congrArg _ (ZMod.natCast_zmod_val a))] at he
  simp only [he]
lemma empty (ht : (p:ℤ) ∣ t) (he : ¬(p:ℤ)^2 ∣ t) : roots (p*(p*n)) t = 0 := by
  rw [filtered ht]
  refine sum_eq_zero fun a _ => ite_eq_right ?_
  intro ha
  have h := (down_iff (n:=n) (p:=p) a.val).mp ha
  apply he
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,← sq] at h
  apply (dvd_sub_left ?_).mp ((dvd_mul_right _ _).trans h)
  exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
lemma at_p (ht : (p:ℤ) ∣ t) : roots p t = 1 := by
  rw [roots,(ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr ht,sum_eq_single (0:ZMod p)]
  · simp
  · intro a _ ha
    exact ite_eq_right (Ne.symm (pow_ne_zero _ ha))
  exact fun h => (h (mem_univ _)).elim
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Ladder
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [fp : Fact p.Prime]
lemma Hsmall (ht : (p:ℤ) ∣ t) : H principal t p = 0 := by
  have hh := step (p:=p) t 0
  simpa [at_p ht,roots_one] using hh
lemma Hmid (ht : (p:ℤ) ∣ t) : H principal t (p^2) =
    roots (p*(p*1)) t - 1 := by
  simpa only [pow_one,at_p ht,mul_one,show 1+1 = (2:ℕ) from rfl,sq] using
    step (p:=p) t 1
lemma Hlarge (j : ℕ) (t : ℤ) : H principal t (p^(j+2+1)) =
    roots (p*(p*p^(j+1))) t - roots (p*(p*p^j)) t := by
  rw [step (p:=p)]
  simp only [pow_succ' p (j+2),pow_succ' p (j+1),pow_succ' p j]
lemma Hsquare (t : ℤ) (j : ℕ) : H principal ((p:ℤ)^2*t) (p^(j+2)) =
    p * H principal t (p^j) - if j = 0 then 1 else 0 := by
  have ht : (p:ℤ) ∣ p^2*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  cases j with
  | zero =>
    rw [Hmid ht,down,roots_one,pow_zero,localSum_one,ite_eq_left rfl]
  | succ j =>
    rw [Hlarge j,down,down,step,ite_eq_right (Nat.succ_ne_zero _)]
    ring
lemma Hthin (ht : (p:ℤ) ∣ t) (he : ¬(p:ℤ)^2 ∣ t) (j : ℕ) :
    H principal t (p^(j+2)) = - (if j = 0 then 1 else 0) := by
  cases j with
  | zero => rw [Hmid ht,empty ht he,zero_sub,ite_eq_left rfl]
  | succ j => rw [Hlarge j,empty ht he,empty ht he,ite_eq_right (Nat.succ_ne_zero _),sub_zero,neg_zero]
variable [NeZero n]
omit fp in
lemma Hunit (hp : p.Coprime n) (t : ℤ) :
    H principal ((p:ℤ)^2*t) n = H principal t n := by
  have hp' := (ZMod.isUnit_iff_coprime p n).mpr hp
  have he := localSum_move (1:DirichletCharacter ℂ n) t hp'
  rw [MulChar.one_apply hp',one_pow,one_mul] at he
  rw [H_eq _ _ (one_dvd _),H_eq _ _ (one_dvd _),principal,map_one,he,
    localSum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
def term (t : ℤ) (s : ℂ) (p i : ℕ) :=
  H principal t (p^i) * Y χ p s ^ i
def top (t : ℤ) (s : ℂ) (p : ℕ) := ∑' i, term χ t s p i
def repair (t : ℤ) (s : ℂ) (p : ℕ) := top χ t s p / (1 - Y χ p s ^ 2)
lemma term_id (t : ℤ) (hs : 1 < s.re) (p i : ℕ) :
    term χ t s p i = H principal t (p^i) * χ (p^i:ℕ) * X (p^i) s := by
  have he : X (p^i) s = X p s ^ i := map_pow
    (riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)) p i
  rw [term,Y,mul_pow,Nat.cast_pow,map_pow,he,mul_assoc]
lemma term_sum [NeZero t] (hp : p.Prime) (hs : 1 < s.re) :
    Summable (term χ t s p) := by
  have h := series_summable principal t hs
  rw [LSeriesSummable,summand hs] at h
  refine Summable.of_norm_bounded (h.comp_injective (Nat.pow_right_injective hp.two_le)).norm ?_
  intro i
  rw [term_id χ t hs,mul_right_comm]
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
lemma clean_square (hp : p.Prime) (hs : 1 < s.re) : 1 - Y χ p s ^ 2 ≠ 0 := by
  rw [show 1 - Y χ p s ^ 2 = (1 - Y χ p s) * (1 + Y χ p s) by ring]
  exact mul_ne_zero (y_minus χ hp (by linarith)) (y_plus χ hp (by linarith))
lemma away (hp : p.Prime) (hr : p.Coprime r) (t : ℤ) (s : ℂ) :
    repair χ ((r:ℤ)^2*t) s p = repair χ t s p := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold repair top
  simp only [term,fun i => Hunit (hr.symm.pow_right i) t]
variable [fp : Fact p.Prime]
lemma start [NeZero t] (ht : (p:ℤ) ∣ t) (hs : 1 < s.re) :
    top χ t s p = 1 + ∑' i, term χ t s p (i+2) := by
  have he := term_sum χ (t:=t) fp.out hs
  rw [top,he.tsum_eq_zero_add,(summable_nat_add_iff 1).mpr he |>.tsum_eq_zero_add]
  simp [term,localSum_one,Hsmall ht]
lemma thin [NeZero t] (ht : (p:ℤ) ∣ t) (hn : ¬(p:ℤ)^2 ∣ t) (hs : 1 < s.re) :
    repair χ t s p = 1 := by
  rw [repair,div_eq_iff (clean_square χ fp.out hs),one_mul,start χ ht hs,tsum_eq_single 0]
  · rw [term,Hthin ht hn,ite_eq_left rfl,neg_one_mul,sub_eq_add_neg]
  intro j hj
  rw [term,Hthin ht hn,ite_eq_right hj,neg_zero,zero_mul]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Square
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable [fp : Fact p.Prime]
lemma square_step [NeZero t] (hs : 1 < s.re) :
    repair χ ((p:ℤ)^2*t) s p = 1 + p*Y χ p s ^ 2 * repair χ t s p := by
  have hh : (p:ℤ) ∣ p^2*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  let K := (p:ℂ)*Y χ p s^2
  have he : ∀ j, term χ ((p:ℤ)^2*t) s p (j+2) =
      K * term χ t s p j - if j = 0 then Y χ p s^2 else 0 := by
    intro j
    rw [term,term,Hsquare,pow_add]
    dsimp only [K]
    split
    · next hj => subst j;ring
    ring
  have hsum : Summable (fun j : ℕ => if j = 0 then Y χ p s^2 else 0) :=
    (hasSum_ite_eq 0 (Y χ p s^2)).summable
  have ha := clean_square χ fp.out hs
  rw [repair,start χ hh hs,tsum_congr he,((term_sum χ fp.out hs).mul_left K).tsum_sub hsum,
    tsum_mul_left,tsum_eq_single (0:ℕ) (fun i hi => ite_eq_right hi),ite_eq_left rfl,repair,top]
  dsimp only [K]
  field_simp
  ring
lemma free [NeZero Q] [NeZero t] (hc : p.Coprime (modulus Q t)) (hs : 1 < s.re) :
    repair χ t s p = (1 - Y (eta χ t) p s)⁻¹ := by
  have he : top χ t s p = localGood χ t s p := by
    unfold top localGood
    refine tsum_congr fun i => ?_
    rw [term_id χ t hs,gterm,good,ite_eq_left (hc.pow_left i),mul_comm (H _ _ _)]
  have hd := y_minus (eta χ t) fp.out (by linarith : 0 < s.re)
  have hq := y_plus (eta χ t) fp.out (by linarith : 0 < s.re)
  rw [repair,he,local_eq _ _ fp.out,← squared χ t fp.out hc,show
    1 - Y (eta χ t) p s ^ 2 = (1 - Y (eta χ t) p s)*(1 + Y (eta χ t) p s) by ring]
  field_simp
lemma lower [NeZero Q] [NeZero t] (hs : 1 < s.re) :
    (eta χ ((p:ℤ)^2*t)).LFunction s * repair χ t s p =
      (eta χ t).LFunction s * if p.Coprime (modulus Q t) then 1 else repair χ t s p := by
  have ht : modulus Q ((p:ℤ)^2*t) = modulus Q t * p^2 := by
    simp only [modulus,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    ring
  have hu : modulus Q t ∣ modulus Q ((p:ℤ)^2*t) := ht.symm ▸ dvd_mul_right _ _
  have hf : eta χ ((p:ℤ)^2*t) = (eta χ t).changeLevel hu := by
    apply MulChar.ext
    intro v
    let a := v.val.val
    have ha := ZMod.natCast_zmod_val v.val
    have hg : a.Coprime (modulus Q ((p:ℤ)^2*t)) := (ZMod.isUnit_iff_coprime a _).mp
      (by dsimp only [a];rw [ha];exact v.isUnit)
    have hv : a.Coprime p := hg.of_dvd_right (ht.symm ▸
      dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    rw [← ha,eta_good _ _ hg,raised _ _ hg,eta_good _ _ (hg.of_dvd_right hu)]
    congr 1
    unfold J
    split
    · rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.sq_one,one_mul]
      simpa using hv.symm
    rfl
  rw [hf,DirichletCharacter.LFunction_changeLevel hu _ (Or.inr (by
    intro hz;norm_num [hz] at hs))]
  rw [ht,Nat.primeFactors_mul (NeZero.ne _) (pow_ne_zero _ fp.out.ne_zero),
    Nat.primeFactors_pow p (by decide : 2 ≠ 0),fp.out.primeFactors]
  have hb (r : ℕ) (hr : r ∈ (modulus Q t).primeFactors) :
      1 - (eta χ t) r * (r:ℂ)^(-s) = 1 := by
    rw [eta_bad _ _ ((Nat.prime_of_mem_primeFactors hr).coprime_iff_not_dvd.not.mpr
      (not_not.mpr (Nat.dvd_of_mem_primeFactors hr))),zero_mul,sub_zero]
  rw [union_singleton]
  split
  next hc =>
    rw [prod_insert (by simpa [Nat.mem_primeFactors,fp.out,NeZero.ne _] using
      (fp.out.coprime_iff_not_dvd.mp hc)),prod_eq_one hb,mul_one,free χ hc hs,mul_assoc]
    change _ * ((1 - Y (eta χ t) p s) * (1 - Y (eta χ t) p s)⁻¹) = _
    rw [mul_inv_cancel₀ (y_minus _ fp.out (by linarith))]
  next hc =>
    have hm : p ∈ (modulus Q t).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨fp.out,not_not.mp (mt fp.out.coprime_iff_not_dvd.mpr hc),NeZero.ne _⟩
    rw [insert_eq_of_mem hm,prod_eq_one hb,mul_one]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Remove
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable (T : ℤ) {S : Finset ℕ}
def part (S : Finset ℕ) (n : ℕ) := if n.primeFactors ⊆ S then H χ T n else 0
def ray (p n : ℕ) :=
  if n ∈ Set.range (fun i : ℕ => p^i) then H principal T n * χ n else 0
lemma support (_hp : p.Prime) (j : ℕ) : (p^j).primeFactors ⊆ p.primeFactors := by
  by_cases hj : j = 0
  · simp [hj]
  rw [Nat.primeFactors_pow _ hj]
lemma cut {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ∉ S) :
    n.primeFactors ⊆ S → p.Coprime n := by
  intro hs
  exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hs (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)))
lemma peel (hp : p.Prime) (hc : p.Coprime Q) (hm : p ∉ S) :
    LSeries.convolution (ray χ T p) (part χ T S) = part χ T (insert p S) := by
  funext n
  rw [LSeries.convolution_def]
  dsimp only
  by_cases hn : n = 0
  · simp [hn,part]
  let j := n.factorization p
  let r := n / p^j
  have he : p^j*r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hr : r ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hn : p^j*r ≠ 0)
  have hh : p.Coprime r := Nat.coprime_ordCompl hp hn
  have hj := pow_ne_zero j hp.ne_zero
  have : NeZero r := ⟨hr⟩
  have : NeZero (p^j) := ⟨hj⟩
  rw [sum_eq_single_of_mem (p^j,r) (Nat.mem_divisorsAntidiagonal.mpr ⟨he,hn⟩)]
  · dsimp only
    have heq : n.primeFactors ⊆ insert p S ↔ r.primeFactors ⊆ S := by
      rw [← he,Nat.primeFactors_mul hj hr,union_subset_iff]
      have h₁ := support hp j
      rw [hp.primeFactors] at h₁
      refine ⟨fun h u hu => (mem_insert.mp (h.2 hu)).resolve_left ?_,
        fun h => ⟨h₁.trans (singleton_subset_iff.mpr (mem_insert_self ..)),h.trans (subset_insert ..)⟩⟩
      rintro rfl
      exact hp.coprime_iff_not_dvd.mp hh (Nat.dvd_of_mem_primeFactors hu)
    unfold part ray
    rw [ite_eq_left (show p^j ∈ Set.range (fun i : ℕ => p^i) from ⟨j,rfl⟩)]
    simp only [heq]
    split
    · rw [← he,mul_comm (p^j) r,H_mul χ (hh.symm.pow_right j) (hc.pow_left j)]
      ring
    rw [mul_zero]
  rintro ⟨a,b⟩ hab hne
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp only at eq ⊢
  unfold ray part
  split
  · next ha =>
    obtain ⟨i,rfl⟩ := ha
    split
    · next hb =>
      have hb' := right_ne_zero_of_mul (eq.symm ▸ hn : p^i*b ≠ 0)
      exact (hne (split_unique hn eq he (support hp i) (cut hp hb' hm hb).symm
        (support hp j) hh.symm)).elim
    rw [mul_zero]
  rw [zero_mul]
lemma ray_sum [NeZero T] (hp : p.Prime) (hs : 1 < s.re) :
    HasSum (LSeries.term (ray χ T p) s) (top χ T s p) := by
  rw [summand hs]
  apply ((Nat.pow_right_injective hp.two_le).hasSum_iff ?_).mp
  · apply (term_sum χ (t:=T) hp hs).hasSum.congr_fun
    intro i
    rw [term_id χ T hs,Function.comp_apply,ray,ite_eq_left
      (show p^i ∈ Set.range (fun j : ℕ => p^j) from ⟨i,rfl⟩)]
  intro n hn
  rw [ray,ite_eq_right hn,zero_mul]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Factor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable (T : ℤ) {S : Finset ℕ}
variable [NeZero Q] [NeZero T]
lemma part_sum (h : S ⊆ (modulus Q T).primeFactors) (hs : 1 < s.re) :
    LSeriesSummable (part χ T S) s := by
  rw [LSeriesSummable,summand hs]
  refine (hasSum_sum_of_ne_finset_zero (s:=((modulus Q T)^4).divisors)
    (f:=fun n => part χ T S n * X n s) ?_).summable
  intro n hn
  unfold part
  split
  · next hd =>
    have hx : H χ T n = 0 := by
      by_contra he
      exact hn (Nat.mem_divisors.mpr ⟨restricted he (hd.trans h),pow_ne_zero _ (NeZero.ne _)⟩)
    rw [hx,zero_mul]
  rw [zero_mul]
lemma decomp (h : S ⊆ (modulus Q T).primeFactors) (hd : Disjoint S Q.primeFactors)
    (hs : 1 < s.re) : LSeries (part χ T (S ∪ Q.primeFactors)) s =
      (∏ p ∈ S, top χ T s p) * LSeries (part χ T Q.primeFactors) s := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hl : S ⊆ (modulus Q T).primeFactors := (insert_subset_iff.mp h).2
    have he := (insert_subset_iff.mp h).1
    obtain ⟨hn,hf⟩ := disjoint_insert_left.mp hd
    have hp' := Nat.prime_of_mem_primeFactors he
    have hc : p.Coprime Q :=
      hp'.coprime_iff_not_dvd.mpr fun hq => hn (Nat.mem_primeFactors.mpr ⟨hp',hq,NeZero.ne _⟩)
    have hq := Nat.primeFactors_mono (dividesQ (Q:=Q) T) (NeZero.ne _)
    have hh := ray_sum χ T hp' hs
    rw [insert_union,← peel χ T hp' hc (by simp [hp,hn]),LSeries_convolution' hh.summable
      (part_sum χ T (union_subset hl hq) hs),show LSeries (ray χ T p) s = _ from hh.tsum_eq,
      ih hl hf,prod_insert hp,mul_assoc]
def outside (Q : ℕ) (T : ℤ) := (modulus Q T).primeFactors \ Q.primeFactors
lemma outside_sub : outside Q T ⊆ (modulus Q T).primeFactors := sdiff_subset
lemma corr_outside (s : ℂ) : corrProd χ T s =
    ∏ p ∈ outside Q T, (1 - Y χ p s ^ 2)⁻¹ := by
  apply (prod_subset (outside_sub T) ?_).symm
  intro p hp hn
  have hd := Nat.dvd_of_mem_primeFactors
    (show p ∈ Q.primeFactors by by_contra h;exact hn (mem_sdiff.mpr ⟨hp,h⟩))
  have hv : χ p = 0 := MulChar.map_nonunit χ
    (mt (ZMod.isUnit_iff_coprime p Q).mp (mt
      (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp (not_not.mpr hd)))
  simp [Y,hv]
def group (S : Finset ℕ) (s : ℂ) :=
  (eta χ T).LFunction s * ∏ p ∈ S, repair χ T s p
theorem split_outside (hs : 1 < s.re) : arith χ T s =
    group χ T (outside Q T) s * LSeries (part χ T Q.primeFactors) s := by
  have hi := Nat.primeFactors_mono (dividesQ (Q:=Q) T) (NeZero.ne _)
  have he := decomp χ T (outside_sub T) sdiff_disjoint hs
  rw [outside,sdiff_union_of_subset hi] at he
  have ha : LSeries (part χ T (modulus Q T).primeFactors) s = badL χ T s :=
    (badL_sum χ T hs).tsum_eq
  rw [arith,← ha,he,corr_outside,group]
  simp only [repair,div_eq_mul_inv,prod_mul_distrib,outside]
  ring
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Branches
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable (T : ℤ) {S : Finset ℕ}
variable [NeZero Q] [NeZero T]
omit [NeZero Q] [NeZero T] in
lemma star {r : ℕ} (hr : r ∈ outside Q T) :
    r.Prime ∧ r ∣ modulus Q T ∧ ¬r ∣ Q := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp ha
  have hq : Q ≠ 0 := by intro he;simp [he,modulus] at hn
  exact ⟨hp,hd,fun h => hb (Nat.mem_primeFactors.mpr ⟨hp,h,hq⟩)⟩
omit [NeZero Q] [NeZero T] in
lemma overPrime (h₂ : 2 ∣ Q) (hp : p ∈ outside Q T) : (p:ℤ) ∣ T := by
  obtain ⟨hr,hd,hq⟩ := star T hp
  rw [Int.natCast_dvd]
  rcases hr.dvd_mul.mp hd with h|h
  · rcases hr.dvd_mul.mp h with h|h
    · have : p ∣ 2 := hr.dvd_of_dvd_pow (show p ∣ 2^2 by exact h)
      exact (hq (this.trans h₂)).elim
    exact (hq h).elim
  exact h
omit [NeZero Q] [NeZero T] in
lemma drop (p : ℕ) (hpp : p.Prime) (hm : p ∉ S) (h : S ⊆ outside Q ((p:ℤ)^2*T)) :
    S ⊆ outside Q T := by
  intro r hr
  have hv : r ≠ p := by rintro rfl;exact hm hr
  have ht : modulus Q ((p:ℤ)^2*T) = modulus Q T * p^2 := by
    simp only [modulus,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast];ring
  have hs := mem_sdiff.mp (h hr)
  rw [ht] at hs
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hs.1
  refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,?_,left_ne_zero_of_mul hz⟩,hs.2⟩
  rcases hp.dvd_mul.mp hd with hd|hd
  · exact hd
  have h' := hp.dvd_of_dvd_pow hd
  exact (hv ((Nat.prime_dvd_prime_iff_eq hp hpp).mp h')).elim
def after (Q : ℕ) (T : ℤ) (p : ℕ) (S : Finset ℕ) :=
  if p.Coprime (modulus Q T) then S else insert p S
variable [fp : Fact p.Prime]
lemma branch_sub (hm : p ∉ S) (h : insert p S ⊆ outside Q ((p:ℤ)^2*T)) :
    after Q T p S ⊆ outside Q T := by
  have hd := drop T p fp.out hm (insert_subset_iff.mp h).2
  unfold after
  split
  · exact hd
  next hc =>
    have hx := (mem_sdiff.mp (h (mem_insert_self ..))).2
    exact insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨fp.out,not_not.mp (mt fp.out.coprime_iff_not_dvd.mpr hc),NeZero.ne _⟩,hx⟩,hd⟩
lemma branch_step (hm : p ∉ S) (h : insert p S ⊆ outside Q ((p:ℤ)^2*T))
    (hs : 1 < s.re) : group χ ((p:ℤ)^2*T) (insert p S) s =
      group χ ((p:ℤ)^2*T) S s + p*Y χ p s ^ 2 * group χ T (after Q T p S) s := by
  have he : (∏ r ∈ S, repair χ ((p:ℤ)^2*T) s r) = ∏ r ∈ S, repair χ T s r := by
    refine prod_congr rfl fun r hr => ?_
    have hh := (star _ (h (mem_insert_of_mem hr))).1
    have hn : r ≠ p := by rintro rfl;exact hm hr
    exact away χ hh (hh.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hh fp.out).mp hn)) T s
  rw [group,prod_insert hm,he,square_step χ hs,group,he,group]
  have hl := lower χ (t:=T) (p:=p) hs
  unfold after
  split_ifs at * with hc
  · linear_combination (p:ℂ)*Y χ p s ^ 2 * (∏ r ∈ S, repair χ T s r) * hl
  rw [prod_insert hm]
  linear_combination (p:ℂ)*Y χ p s ^ 2 * (∏ r ∈ S, repair χ T s r) * hl
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable (T : ℤ) {S : Finset ℕ}
variable [NeZero Q] [NeZero T]
variable {C : ℝ}
def Uniform (s : ℂ) (C : ℝ) :=
  0 ≤ C ∧ 0 < s.re ∧ ∀ (M : ℕ) [NeZero M] (η : DirichletCharacter ℂ M),
    ‖η.LFunction s‖ ≤ C*(M:ℝ)^3
def cost (Q : ℕ) (T : ℤ) (S : Finset ℕ) (C : ℝ) :=
  C*(modulus Q T:ℝ)^3 * 2^S.card
def Lifted (S : Finset ℕ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ s, s ≠ 1 → DifferentiableAt ℂ F s) ∧
    (∀ s : ℂ, 1 < s.re → F s = group χ T S s) ∧
    ∀ (s : ℂ) (C : ℝ), Uniform s C → ‖F s‖ ≤ cost Q T S C
variable [fp : Fact p.Prime]
omit [NeZero Q] [NeZero T] in
lemma branch_bound (hm : p ∉ S) (h : Uniform s C) :
    cost Q ((p:ℤ)^2*T) S C + ‖(p:ℂ)*Y χ p s ^ 2‖ * cost Q T (after Q T p S) C ≤
      cost Q ((p:ℤ)^2*T) (insert p S) C := by
  have h₀ := h.1
  have hc : (after Q T p S).card ≤ S.card+1 := by
    unfold after
    split <;> simp [hm]
  have ht : modulus Q ((p:ℤ)^2*T) = modulus Q T * p^2 := by
    simp only [modulus,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast];ring
  have hy : ‖(p:ℂ)*Y χ p s^2‖ ≤ p := by
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (y_lt χ fp.out h.2.1).le)
  have hp : (2:ℝ) ≤ p := by exact_mod_cast fp.out.two_le
  have hP : 2*(p:ℝ) ≤ (p:ℝ)^6 := by
    apply le_trans _ (pow_le_pow_right₀ (show (1:ℝ) ≤ p by linarith) (by decide : 2 ≤ 6))
    nlinarith
  simp only [cost,ht,card_insert_of_notMem hm,Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ C*((modulus Q T:ℝ) * (p:ℝ)^2)^3 * 2^S.card +
        p * (C*(modulus Q T:ℝ)^3 * 2^(S.card+1)) := by gcongr;norm_num
    _ ≤ _ := by
      rw [pow_succ (2:ℝ)]
      linear_combination C*(modulus Q T:ℝ)^3 * 2^S.card * hP
omit fp [NeZero Q] [NeZero T] in
lemma cost_bound (h : S ⊆ (modulus Q T).primeFactors) (hc : 0 ≤ C) :
    cost Q T S C ≤ 4*C*(modulus Q T:ℝ)^4 := by
  by_cases hz : modulus Q T = 0
  · simp [cost,hz]
  have hm : 2^S.card ≤ 4*(modulus Q T:ℝ) := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card h)).trans ?_
    rw [show (4:ℝ) = 2^2 by norm_num]
    simpa using Shim.prodK (by norm_num : (1:ℝ) ≤ 2) (Nat.pos_of_ne_zero hz)
  exact (mul_le_mul_of_nonneg_left hm (show 0 ≤ C*(modulus Q T:ℝ)^3 by positivity)).trans_eq
    (by ring)
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Induct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable (T : ℤ) {S : Finset ℕ}
variable [NeZero Q] [nt : NeZero T]
variable {C : ℝ}
lemma trivial_lift : Lifted χ T ∅ := by
  refine ⟨(eta χ T).LFunction,fun s hs => DirichletCharacter.differentiableAt_LFunction _ _ (.inl hs),
    fun s _ => by simp [group],fun s C h => ?_⟩
  simpa only [cost,card_empty,pow_zero,mul_one] using h.2.2 _ (eta χ T)
variable [fp : Fact p.Prime]
lemma thin_lift (hm : p ∉ S) (ht : (p:ℤ) ∣ T) (he : ¬ (p:ℤ)^2 ∣ T)
    (hl : Lifted χ T S) : Lifted χ T (insert p S) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hl
  refine ⟨F,hF,fun s hs => ?_,fun s C h => ?_⟩
  · rw [h₁ s hs,group,group,prod_insert hm,thin χ ht he hs,one_mul]
  have hc := h.1
  refine (h₂ _ _ h).trans ?_
  rw [cost,cost,card_insert_of_notMem hm]
  gcongr <;> norm_num
lemma square_lift (hm : p ∉ S) (h : insert p S ⊆ outside Q ((p:ℤ)^2*T))
    (hl : Lifted χ ((p:ℤ)^2*T) S) (hx : Lifted χ T (after Q T p S)) :
    Lifted χ ((p:ℤ)^2*T) (insert p S) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hl
  obtain ⟨G,hG,g₁,g₂⟩ := hx
  refine ⟨fun s => F s + p * Y χ p s ^ 2 * G s,fun s hs => ?_,fun s hs => ?_,fun s C hc => ?_⟩
  · exact (hF _ hs).add (((((Shim.diff_X fp.out s).const_mul (χ p)).pow 2).const_mul _).mul
      (hG _ hs))
  · dsimp only
    rw [h₁ _ hs,g₁ _ hs,branch_step χ T hm h hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (h₂ _ _ hc) (mul_le_mul_of_nonneg_left
    (g₂ _ _ hc) (norm_nonneg _))).trans (branch_bound χ T hm hc)
omit fp in
theorem continues (h₂ : 2 ∣ Q) (h : S ⊆ outside Q T) : Lifted χ T S := by
  revert nt
  induction T using WellFounded.induction (measure Int.natAbs).wf generalizing S with
  | h T ih =>
    intro nt
    induction S using Finset.induction_on with
    | empty => exact trivial_lift χ T
    | @insert p S hp inner =>
      have hx := (insert_subset_iff.mp h).1
      have ha := (star _ hx).1
      have : Fact p.Prime := ⟨ha⟩
      specialize inner (insert_subset_iff.mp h).2
      by_cases hd : (p:ℤ)^2 ∣ T
      · obtain ⟨t,ht⟩ := hd
        have hn : t ≠ 0 := fun he => NeZero.ne T (by simp [ht,he])
        have hs : t.natAbs < T.natAbs := by
          rw [ht,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
          exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn) (one_lt_pow₀ ha.one_lt (by decide))
        have : NeZero t := ⟨hn⟩
        have hf : ∀ {R : Finset ℕ}, R ⊆ outside Q t → Lifted χ t R :=
          fun hr => ih t hs hr
        subst T
        exact square_lift χ t hp h inner (hf (branch_sub t hp h))
      exact thin_lift χ T hp (overPrime T h₂ hx) hd inner
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable (T : ℤ) {S : Finset ℕ}
variable [NeZero Q] [NeZero T]
variable {C : ℝ}
lemma count (m : ℕ) : #(m^4).divisors ≤ 2*m^2 := by
  let S := Icc 1 (m^2)
  have h : (m^4).divisors ⊆ S ∪ S.image (fun n => m^4/n) := by
    intro n hn
    obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hn
    have hp := Nat.pos_of_mem_divisors hn
    apply mem_union.mpr
    by_cases h : n ≤ m^2
    · exact Or.inl (mem_Icc.mpr ⟨hp,h⟩)
    obtain ⟨k,hk⟩ := hd
    have hk' : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hk.symm ▸ hm : n*k ≠ 0))
    have h₁ : k ≤ m^2 := by
      by_contra! ht
      have hc := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge h) ht
      rw [← hk,← pow_add] at hc
      exact lt_irrefl _ hc
    exact Or.inr (mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk',h₁⟩,by rw [hk,Nat.mul_div_cancel _ hk']⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add_left card_image_le (#S)).trans ?_
  simp [S,two_mul]
def fixed (s : ℂ) :=
  ∑ n ∈ ((modulus Q T)^4).divisors, part χ T Q.primeFactors n * X n s
lemma fixed_eq (hs : 1 < s.re) :
    fixed χ T s = LSeries (part χ T Q.primeFactors) s := by
  have hi := Nat.primeFactors_mono (dividesQ (Q:=Q) T) (NeZero.ne _)
  rw [LSeries,summand hs]
  symm
  apply tsum_eq_sum
  intro n hn
  unfold part
  split
  · next hd =>
    have hx : H χ T n = 0 := by
      by_contra he
      exact hn (Nat.mem_divisors.mpr ⟨restricted he (hd.trans hi),pow_ne_zero _ (NeZero.ne _)⟩)
    rw [hx,zero_mul]
  rw [zero_mul]
omit [NeZero Q] [NeZero T] in
lemma fixed_diff : Differentiable ℂ (fixed χ T) := by
  intro s
  unfold fixed
  apply DifferentiableAt.fun_sum
  intro i hi
  have h : i ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)
  exact (differentiableAt_const _).mul
    (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast h : (i:ℂ) ≠ 0)))
omit [NeZero Q] [NeZero T] in
lemma fixed_bound (hs : 0 < s.re) : ‖fixed χ T s‖ ≤ 2*(modulus Q T:ℝ)^6 := by
  let m := modulus Q T
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (m:ℝ)^4) ?_).trans ?_)
  · intro n hn
    have hp := Nat.pos_of_mem_divisors hn
    have he : ‖X n s‖ ≤ 1 := by
      rw [X,Complex.norm_natCast_cpow_of_pos hp,Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) he).trans ?_
    unfold part
    split
    · exact (H_le _ _ _).trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hn).2) (Nat.mem_divisors.mp hn).1)
    rw [norm_zero];positivity
  rw [sum_const,nsmul_eq_mul]
  have hk : (#(m^4).divisors:ℝ) ≤ 2*(m:ℝ)^2 := by exact_mod_cast count m
  exact (mul_le_mul_of_nonneg_right hk (show 0 ≤ (m:ℝ)^4 by positivity)).trans_eq
    (by dsimp only [m]; ring)
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Bridge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Shim (X X_lt)
variable (χ : DirichletCharacter ℂ Q)
variable (T : ℤ) {S : Finset ℕ}
variable [NeZero Q] [NeZero T]
variable {C : ℝ}
theorem lift_arithmetic (h₂ : 2 ∣ Q) : ∃ F : ℂ → ℂ,
    (∀ s, s ≠ 1 → DifferentiableAt ℂ F s) ∧ Set.EqOn F (arith χ T) Zag.strip ∧
    ∀ s : ℂ, ∀ C : ℝ, Uniform s C → ‖F s‖ ≤ 8*C*(modulus Q T:ℝ)^10 := by
  obtain ⟨G,hG,h₁,hg⟩ := continues χ T h₂ (show outside Q T ⊆ outside Q T from Subset.rfl)
  refine ⟨G * fixed χ T,fun s hs => (hG s hs).mul (fixed_diff χ T s),?_,fun s C hu => ?_⟩
  · apply Zag.identity
    · exact fun z hz => ((hG z hz.2.2).mul (fixed_diff χ T z)).differentiableWithinAt
    · exact fun z hz => (diff_arith χ T hz.1 hz.2.2).differentiableWithinAt
    intro s hs _
    have ht : 1 < s.re := by linarith
    rw [Pi.mul_apply,h₁ _ ht,fixed_eq _ _ ht,split_outside _ _ ht]
  rw [Pi.mul_apply,norm_mul]
  have hj := (hg _ _ hu).trans (cost_bound T (outside_sub T) hu.1)
  exact (mul_le_mul hj (fixed_bound χ T hu.2.1) (norm_nonneg _) ((norm_nonneg _).trans hj)).trans_eq
    (by ring)
omit [NeZero T] in
theorem uniform_coeff (h₂ : 2 ∣ Q) (hs : s ∈ Zag.strip) (hu : Uniform s C) :
    ‖coeff χ T s‖ ≤ (8*C*(4*(Q:ℝ))^10) * |(T:ℝ)|^10 := by
  have ha := hu.1
  by_cases ht : T = 0
  · simp [ht,coeff]
  let _ : NeZero T := ⟨ht⟩
  obtain ⟨F,_,hF,hb⟩ := lift_arithmetic χ T h₂
  rw [coeff,dite_eq_right ht,← hF hs]
  refine (hb _ _ hu).trans_eq ?_
  rw [modulus,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← Int.cast_abs,
    ← Int.natCast_natAbs,Int.cast_natCast,mul_pow (4*(Q:ℝ)),← mul_assoc]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Dirichlet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) {R A : ℝ}
lemma other_edge (hn : χ ≠ 1) (hs : 1/2 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 25*Q*(1+‖s‖)^2 := by
  have hh := GoldbachGrhGrowth.norm_regularizedLFunction_le χ (by linarith : 1/8 ≤ s.re)
  simpa [regularizedL,hn] using hh
lemma primitive_left (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (hs : 0 < s.re) (hu : s.re < 1/2)
    (hg : ‖(χ⁻¹).gammaFactor (1-s)‖ ≤ A) (hi : ‖(χ.gammaFactor s)⁻¹‖ ≤ R)
    (hr : ‖1-s‖ ≤ R) :
    ‖χ.LFunction s‖ ≤ (A*25*(1+R)^2*R) * (Q:ℝ)^2 := by
  have h₀ : 1/2 ≤ (1-s).re := by simp;linarith
  have h₁ : 0 < (1-s).re := by linarith
  have hq : ‖(Q:ℂ)^((1-s)-1/2)‖ ≤ Q := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos _)]
    have hv : (1:ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
    exact (Real.rpow_le_rpow_of_exponent_le hv (show (1-s-1/2).re ≤ 1 by simp; linarith)).trans_eq
      (Real.rpow_one _)
  have h := hp.completedLFunction_one_sub (1-s)
  rw [sub_sub_cancel] at h
  have h' : (χ⁻¹).completedLFunction (1-s) = (χ⁻¹).gammaFactor (1-s) * (χ⁻¹).LFunction (1-s) := by
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl (fun he => by simp [he] at h₁)),
      mul_div_cancel₀ _ (Zag.gamma_ne _ h₁)]
  have hw := other_edge χ⁻¹ (inv_ne_one.mpr hn) h₀
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl (by rintro rfl; simp at hs)),h,h',
    div_eq_mul_inv,norm_mul,norm_mul,norm_mul,norm_mul,norm_rootNumber hp,mul_one]
  have ha := (norm_nonneg _).trans hg
  have hR := (norm_nonneg _).trans hr
  calc
    _ ≤ Q * (A * (25*Q*(1+R)^2)) * R := by
      gcongr
      exact hw.trans (by gcongr)
    _ = _ := by ring
lemma all_factors [NeZero χ.conductor] (h : 0 < s.re) (he : s ≠ 1) :
    ‖χ.LFunction s‖ ≤ ‖χ.primitiveCharacter.LFunction s‖ * (4*(Q:ℝ)) := by
  have hx := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s:=s) (.inr he)
  rw [changeLevel_primitiveCharacter] at hx
  rw [hx,norm_mul,norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hy : ∏ _p ∈ Q.primeFactors, (2:ℝ) ≤ 4*(Q:ℝ) := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    simpa using Shim.prodK (by norm_num : (1:ℝ) ≤ 2) (NeZero.pos Q)
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_).trans hy
  intro p hp
  have hu := y_lt χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) h
  change ‖1 - Y χ.primitiveCharacter p s‖ ≤ 2
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Nearby
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) {R A : ℝ}
lemma inflate (hs : 0 < s.re) (hh : s.re < 1/2) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hz : ‖riemannZeta s‖ ≤ R) (h₁ : ‖1-s‖ ≤ R)
    (hi : ∀ (M : ℕ) (η : DirichletCharacter ℂ M), ‖(η.gammaFactor s)⁻¹‖ ≤ R)
    (hg : ∀ (M : ℕ) (η : DirichletCharacter ℂ M), ‖η.gammaFactor (1-s)‖ ≤ A) :
    Uniform s (4*(4*R+A*25*(1+R)^2*R)) := by
  refine ⟨by positivity,hs,fun Q _ χ => ?_⟩
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hne : s ≠ 1 := by rintro rfl;norm_num at hh
  have hq : (χ.conductor:ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos Q) χ.conductor_dvd_level
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  have h₀ : ‖χ.primitiveCharacter.LFunction s‖ ≤ (4*R+A*25*(1+R)^2*R) * (Q:ℝ)^2 := by
    by_cases he : χ.primitiveCharacter = 1
    · rw [he]
      refine (principal_bd hs hne).trans ?_
      rw [add_mul]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [mul_right_comm]
      have hx := hq.trans (le_self_pow₀ hQ (by decide : 2 ≠ (0:ℕ)))
      gcongr
    refine (primitive_left _ χ.primitiveCharacter_isPrimitive he hs hh (hg _ _) (hi _ _) h₁).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  exact (all_factors χ hs hne).trans ((mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq
    (by ring))
def right (z : ℂ) := 𝓝[{s : ℂ | 0 < s.re}] z
def totalCap (s : ℂ) := ‖s‖ + ‖riemannZeta s‖ + ‖1-s‖ +
    ‖(Gammaℝ s)⁻¹‖ + ‖(Gammaℝ (s+1))⁻¹‖
lemma totalCap_cont (hw' : w ≠ 1) : ContinuousAt totalCap w := by
  have h₁ : ContinuousAt (fun s : ℂ => ‖riemannZeta s‖) w :=
    (differentiableAt_riemannZeta hw').continuousAt.norm
  have h₂ : Continuous (fun s : ℂ => ‖(Gammaℝ s)⁻¹‖) :=
    differentiable_Gammaℝ_inv.continuous.norm
  exact (((continuous_norm.continuousAt.add h₁).add
    (continuous_const.sub continuous_id).norm.continuousAt).add
      h₂.continuousAt).add (h₂.comp (continuous_id.add continuous_const)).continuousAt
lemma one_cap {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ {M : ℕ} (η : DirichletCharacter ℂ M) (s : ℂ), 1/2 ≤ s.re →
      ‖η.gammaFactor s‖ ≤ Real.exp (A*(1+‖s‖)^2))
    (hr : 0 ≤ R) (hs : totalCap s < R) (hh : s.re < 1/2) (h : 0 < s.re) :
    Uniform s (4*(4*R+Real.exp (A*(1+R)^2)*25*(1+R)^2*R)) ∧ ‖s‖ < R ∧ s ∈ Zag.strip := by
  unfold totalCap at hs
  have hn := norm_nonneg s
  have hn' := norm_nonneg (1-s)
  have hn₂ := norm_nonneg (riemannZeta s)
  have hn₃ := norm_nonneg ((Gammaℝ s)⁻¹)
  have hn₄ := norm_nonneg ((Gammaℝ (s+1))⁻¹)
  have hm : ‖1-s‖ ≤ R := by linarith
  refine ⟨inflate (A:=Real.exp (A*(1+R)^2)) h hh (Real.exp_pos _).le hr (by linarith) hm ?_ ?_,by linarith,
    h,by linarith,by rintro rfl;norm_num at hh⟩
  · intro M η
    rcases η.even_or_odd with h|h <;> rw [h.gammaFactor_def] <;> linarith
  intro M η
  exact (ha η _ (by simp; linarith : 1/2 ≤ (1-s).re)).trans
    (Real.exp_le_exp.mpr (by gcongr))
lemma neighborhood {R : ℝ} (hw : w.re = 0) (hR : totalCap w < R) :
    ∀ᶠ s in right w, totalCap s < R ∧ s.re < 1/2 ∧ 0 < s.re := by
  have hw' : w ≠ 1 := by rintro rfl;norm_num at hw
  have hu : ∀ᶠ s in 𝓝 w, totalCap s < R := (totalCap_cont hw').eventually (gt_mem_nhds hR)
  have hv : ∀ᶠ s in 𝓝 w, s.re < 1/2 :=
    continuous_re.continuousAt.eventually (gt_mem_nhds (by rw [hw];norm_num))
  have hi : ∀ᶠ s in right w, 0 < s.re := self_mem_nhdsWithin
  exact (hu.filter_mono nhdsWithin_le_nhds).and ((hv.filter_mono nhdsWithin_le_nhds).and hi)
lemma simultaneous_aux {R : ℝ} (hw : w.re = 0) (hR : totalCap w < R) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in right w, Uniform s C ∧ ‖s‖ < R ∧ s ∈ Zag.strip := by
  obtain ⟨A,hA,ha⟩ := Zag.gamma_major
  refine ⟨4*(4*R+Real.exp (A*(1+R)^2)*25*(1+R)^2*R),by positivity,?_⟩
  exact (neighborhood hw hR).mono fun s hs => one_cap hA ha hr hs.1 hs.2.1 hs.2.2
lemma simultaneous (hw : w.re = 0) : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ᶠ s in right w, Uniform s C ∧ ‖s‖ < R ∧ s ∈ Zag.strip := by
  have hr : 0 ≤ totalCap w + 1 := by unfold totalCap;positivity
  obtain ⟨C,hc,h⟩ := simultaneous_aux hw (lt_add_one _) hr
  exact ⟨C,_,hc,hr,h⟩
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Edge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Arch
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
  {C : ℝ}
lemma mode_edge (h₂ : 2 ∣ Q) (hs : s ∈ Zag.strip) (hu : Uniform s C)
    (hr : ‖s‖ < R) (τ : ℍ) (t : ℤ) :
    ‖mode χ k j τ s t‖ ≤ 8*C*(4*(Q:ℝ))^10 * Arch.cost k j R * Arch.budget τ.im / (t:ℝ)^2 := by
  have h₁ := uniform_coeff χ t h₂ hs hu
  by_cases ht : t = 0
  · simp [ht,mode,coeff_zero]
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have hh := bound_trans k j τ.im_pos (show s ∈ box from ⟨hs.1,hs.2.1⟩) hr ht'
  rw [mode,norm_mul,wave_norm,mul_one,norm_mul]
  refine (mul_le_mul h₁ hh (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  rw [← sq_abs]
  field_simp
lemma from_strip (hs : s ∈ Zag.strip) : s ∈ domain := ⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩
lemma kernel_edge (h₂ : 2 ∣ Q) (hw : w.re = 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ s in right w, s ∈ domain ∧ ∀ τ : ℍ, ‖kernel χ k j τ s‖ ≤ C * Arch.budget τ.im := by
  obtain ⟨C,R,hc,hr,hu⟩ := simultaneous hw
  let D := 8*C*(4*(Q:ℝ))^10*Arch.cost k j R
  have hd : 0 ≤ D := by
    have hh := cost_pos k j R hr
    unfold D;positivity
  refine ⟨D * ∑' t : ℤ, 1/(t:ℝ)^2,mul_nonneg hd (tsum_nonneg fun _ => by positivity),?_⟩
  filter_upwards [hu] with s hs
  have h := from_strip hs.2.2
  refine ⟨h,fun τ => ?_⟩
  refine (norm_tsum_le_tsum_norm (mode_sum χ k j h τ).norm).trans
    (((mode_sum χ k j h τ).norm.tsum_le_tsum (mode_edge χ k j h₂ hs.2.2 hs.1 hs.2.1 τ)
      (sum_major _)).trans_eq ?_)
  rw [← tsum_mul_left,← tsum_mul_right]
  exact tsum_congr fun t => by dsimp [D];ring
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Tame
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {F G : ℂ → ℂ}
def Tame (w : ℂ) (F : ℂ → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in right w, ‖F s‖ ≤ C
theorem Tame.of_cont (h : ContinuousAt F w) : Tame w F := by
  refine ⟨‖F w‖ + 1,by positivity,?_⟩
  have he : ∀ᶠ s in 𝓝 w, ‖F s‖ < ‖F w‖ + 1 :=
    h.norm.eventually (gt_mem_nhds (lt_add_one _))
  exact (he.mono (fun _ ht => ht.le)).filter_mono nhdsWithin_le_nhds
theorem Tame.const (a : ℂ) : Tame w (fun _ => a) := of_cont continuousAt_const
theorem Tame.congr (h : Tame w F) (he : ∀ᶠ s in right w, F s = G s) : Tame w G := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,h.and he |>.mono (fun _ ha => ha.2 ▸ ha.1)⟩
theorem Tame.add (h : Tame w F) (hg : Tame w G) :
    Tame w (fun s => F s + G s) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,g] with s hs ht using (norm_add_le _ _).trans (add_le_add hs ht)
theorem Tame.sub (h : Tame w F) (hg : Tame w G) :
    Tame w (fun s => F s - G s) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,g] with s hs ht using (norm_sub_le _ _).trans (add_le_add hs ht)
theorem Tame.mul (h : Tame w F) (hg : Tame w G) :
    Tame w (fun s => F s * G s) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := hg
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h,g] with s hs ht using (norm_mul _ _).trans_le (mul_le_mul hs ht (norm_nonneg _) hc)
theorem Tame.div_const (h : Tame w F) (a : ℂ) : Tame w (fun s => F s / a) := by
  simpa only [div_eq_mul_inv] using h.mul (const a⁻¹)
theorem Tame.div (h : Tame w F) (hg : ContinuousAt G w) (hn : G w ≠ 0) :
    Tame w (fun s => F s / G s) := by
  simp only [div_eq_mul_inv]
  exact h.mul (of_cont (hg.inv₀ hn))
theorem Tame.sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ S, Tame w (f i)) :
    Tame w (fun s => ∑ i ∈ S, f i s) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open scoped FourierTransform UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL matrix Label label lift)
open DRMeasure DeltaRankin
open Unary (theta)
variable {M c : ℕ} {τ : ℍ} {v h T R : ℝ} {f : ℕ → ℂ}
  {G H₀ : SL} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open Fold
open Arch (domain)
open Scattering (known)
def Vertical (w : ℂ) (F : ℂ → ℍ → ℂ) :=
   ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in right w, ∀ τ : ℍ, ‖F s τ‖ ≤ C * tower τ.im ^ 18
variable {F G' : ℂ → ℍ → ℂ} {X : ℂ → ℂ}
lemma Vertical.scalar (h : Tame w X) : Vertical w (fun s _ => X s) := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with s hs
  exact fun τ => hs.trans (le_mul_of_one_le_right hc (one_le_pow₀ (tower_one τ.im_pos)))
lemma Vertical.eval (h : Vertical w F) (τ : ℍ) : Tame w (fun s => F s τ) := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨_,mul_nonneg hc (pow_nonneg (tower_pos τ.im_pos).le 18),h.mono fun _ hs => hs τ⟩
lemma Vertical.add (h : Vertical w F) (g : Vertical w G') :
    Vertical w (fun s τ => F s τ + G' s τ) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := g
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,g] with s hs ht
  intro τ
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hs τ) (ht τ))
lemma Vertical.product (h : Tame w X) (g : Vertical w F) :
    Vertical w (fun s τ => X s * F s τ) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,g⟩ := g
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h,g] with s hs ht
  intro τ
  rw [norm_mul,mul_assoc]
  exact mul_le_mul hs (ht τ) (norm_nonneg _) hc
lemma in_domain (hw : w.re = 0) : ∀ᶠ s in right w, s ∈ domain := by
  obtain ⟨_,_,_,_,he⟩ := simultaneous hw
  exact he.mono fun s hs => from_strip hs.2.2
lemma trend_edge (hw : w.re = 0) : Vertical w (fun s τ => Scattering.trend τ.im s) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [in_domain hw] with s hs
  intro τ
  rw [one_mul]
  exact Scattering.trend_bound hs τ.im_pos
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (k j : ℕ)
lemma known_edge (h₂ : 2 ∣ Q) (hw : w.re = 0) :
    Vertical w (fun s τ => known χ k j τ s) := by
  apply Vertical.product (Tame.const (lead k j))
  obtain ⟨C,hc,h⟩ := kernel_edge χ k j h₂ hw
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [h] with s hs
  intro τ
  refine (hs.2 τ).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold Arch.budget tower
  gcongr
  exact le_add_of_nonneg_right τ.im_pos.le
lemma bridge_edge (h₂ : 2 ∣ Q) (hw : w.re = 0) (hn : χ^2 ≠ 1) :
    Vertical w (fun s τ => bridge χ k j τ s) :=
  (Vertical.scalar (Tame.of_cont (twist_diff χ hn w).continuousAt)).add (known_edge χ k j h₂ hw)
end GLPrime.Eisen.LocalDescent
end
end

end Ogp01AnglesTypicalProof
