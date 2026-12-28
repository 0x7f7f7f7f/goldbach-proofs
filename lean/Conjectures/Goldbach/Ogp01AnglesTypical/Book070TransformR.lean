import Conjectures.Goldbach.Ogp01AnglesTypical.Book067Trace
import Conjectures.Goldbach.Ogp01AnglesTypical.Book069Barnes
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- TransformR.RRMean
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
lemma smoothed_eq (x : ℝ) :
    Paired.smoothed x = ∑' p, amplitude p * (rho (x-rayShift p):ℂ) := by
  apply tsum_congr
  intro p
  rw [Paired.onlyRays,amplitude]
  split <;> simp [E,mul_assoc]
def shifted (s : ℂ) (p : Weyl.Ray) (x : ℝ) := term s p * kernel bump s (x-rayShift p)
theorem transform (s : ℂ) (x : ℝ) :
    kernel Paired.smoothed s x = ∑' p, shifted s p x := by
  rw [kernel,smoothed_eq,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [shifted,term,kernel,bump,ofReal_sub,mul_sub,exp_sub]
  field_simp
theorem smooth_meas : AEStronglyMeasurable Paired.smoothed := by
  have he : Paired.smoothed = fun x => ∑' p, shifted 1 p x := by
    funext x
    rw [← transform]
    simp [kernel]
  rw [he]
  refine AEStronglyMeasurable.tsum (fun p => Continuous.aestronglyMeasurable ?_)
  have hb := bump_cont
  unfold shifted kernel
  fun_prop
variable {s : ℂ}
theorem shifted_int (hs : s ∈ strip) (p : Weyl.Ray) : Integrable (shifted s p) :=
  ((bump_tails.int hs).comp_sub_right _).const_mul _
theorem shifted_cost (hr : 1 < s.re) :
    Summable (fun p => ∫ x, ‖shifted s p x‖) := by
  apply ((term_sum hr).norm.mul_right (∫ x, ‖kernel bump s x‖)).congr
  intro p
  simp only [shifted,norm_mul,integral_const_mul]
  rw [integral_sub_right_eq_self (fun x => ‖kernel bump s x‖)]
theorem eval (s : ℂ) (p : Weyl.Ray) :
    (∫ x, shifted s p x) = term s p * weight s := by
  unfold shifted
  rw [integral_const_mul,integral_sub_right_eq_self]
  rfl
theorem mellin (hs : s ∈ strip) (hr : 1 < s.re) :
    laplace Paired.smoothed s = series s * weight s := by
  simp only [laplace,transform]
  rw [← integral_tsum_of_summable_integral_norm (shifted_int hs) (shifted_cost hr)]
  simp only [eval,tsum_mul_right,series]
theorem small : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Paired.smoothed x‖ ≤ C * Real.exp (2*x) := by
  obtain ⟨C,hc,hb⟩ := rho_decay 2
  have hh := damped_nn 2
  refine ⟨damped 2 * C,by positivity,fun x => ?_⟩
  rw [smoothed_eq,damped]
  apply tsum_of_norm_bounded (((damp_sum (show (0:ℝ)<2 by norm_num)).hasSum.mul_right C).mul_right _)
  intro p
  change ‖amplitude p * (rho (x-rayShift p):ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_of_nonneg (rho_nn _)]
  apply (mul_le_mul (amplitude_bound p) (hb _) (rho_nn _) (norm_nonneg _)).trans
  apply le_trans (b:=‖Weyl.factor p‖ * (C * Real.exp (-2*rayShift p+2*x)))
  · apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hc) (norm_nonneg _)
    linarith [neg_le_abs (x-rayShift p)]
  rw [damp,Real.exp_add]
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.RRPoles
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def head (a : ℝ) (c : ℂ) := (Set.Ioi 0).indicator (fun x : ℝ => E (-(a*x))*c)
theorem head_meas (a : ℝ) (c : ℂ) : AEStronglyMeasurable (head a c) :=
  (show Continuous (fun x : ℝ => E (-(a*x))*c) by unfold E;fun_prop).aestronglyMeasurable.indicator
    measurableSet_Ioi
theorem head_eq (a : ℝ) (c s : ℂ) :
    kernel (head a c) s =
      (Set.Ioi 0).indicator (fun x : ℝ => cexp ((1-s-a)*x)*c) := by
  funext x
  by_cases h : x ∈ Set.Ioi (0:ℝ)
  · simp only [kernel,head,Set.indicator_of_mem h,E,ofReal_exp,ofReal_neg,ofReal_mul,
      ← mul_assoc,← exp_add,sub_mul]
    ring_nf
  simp [kernel,head,Set.indicator_of_notMem h]
theorem head_eval {s : ℂ} (hr : 1 < s.re) {a : ℝ} (ha : 0 ≤ a) (c : ℂ) :
    Integrable (kernel (head a c) s) ∧ (s-1+a) * laplace (head a c) s = c := by
  have hn : (1-s-a).re < 0 := by simp;linarith
  have hne : 1-s-a ≠ 0 := fun h => by rw [h,zero_re] at hn;linarith
  rw [laplace,head_eq,integrable_indicator_iff measurableSet_Ioi]
  refine ⟨(integrableOn_exp_mul_complex_Ioi hn 0).mul_const _,?_⟩
  rw [integral_indicator measurableSet_Ioi,integral_mul_const,
    integral_exp_mul_complex_Ioi hn,ofReal_zero,mul_zero,exp_zero]
  field_simp
  ring
def rest (L A : ℂ) (x : ℝ) := Paired.smoothed x - head (1/3) A x - head 0 L x
theorem rest_tails : ∃ L A : ℂ, Tails (rest L A) := by
  obtain ⟨L,A,B,hb,he⟩ := OffDiagonal.expansion (Λ:=Λ)
  obtain ⟨D,hd,hs⟩ := small
  refine ⟨L,A,((smooth_meas.sub (head_meas _ _)).sub (head_meas _ _)),
    B+D,by positivity,fun x => ?_⟩
  by_cases hx : 0 < x
  · simp only [rest,head,Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
      ite_eq_left hx,zero_mul,neg_zero,E_zero,one_mul,show 1/3*x = x/3 by ring]
    exact (he x hx.le).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  simp only [rest,head,Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx),
    sub_zero,ite_eq_right hx]
  exact (hs x).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.RRNumerator
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def numerator (L A s : ℂ) := (s-1)*(s-2/3) * laplace (rest L A) s + (s-1)*A + (s-2/3)*L
variable {L A s : ℂ}
theorem decompose (ht : Tails (rest L A)) (hs : s ∈ strip) (hr : 1 < s.re) :
    laplace (rest L A) s + laplace (head 0 L) s + laplace (head (1/3) A) s =
      series s * weight s := by
  rw [← mellin hs hr]
  have h₀ := (head_eval hr (le_refl 0) L).1
  have h₁ := (head_eval hr (show (0:ℝ) ≤ 1/3 by norm_num) A).1
  have hi := ht.int hs
  unfold laplace
  have hm : Integrable (fun x => kernel (rest L A) s x + kernel (head 0 L) s x) := hi.add h₀
  rw [← integral_add hi h₀,← integral_add hm h₁]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [kernel,rest]
  ring
theorem numerator_eval (ht : Tails (rest L A)) (hs : s ∈ strip) (hr : 1 < s.re) :
    numerator L A s = (s-1)*(s-2/3)*(series s * weight s) := by
  rw [← decompose ht hs hr,numerator]
  have h₀ := (head_eval hr (le_refl 0) L).2
  have h₁ := (head_eval hr (show (0:ℝ) ≤ 1/3 by norm_num) A).2
  push_cast at h₀ h₁
  linear_combination -(s-2/3)*h₀ - (s-1)*h₁
theorem analytic_numerator :
    ∃ F : ℂ → ℂ, (∀ s ∈ strip, DifferentiableAt ℂ F s) ∧
      ∀ s ∈ strip, 1 < s.re → F s = (s-1)*(s-2/3)*(series s * weight s) := by
  obtain ⟨L,A,ht⟩ := rest_tails
  refine ⟨numerator L A,fun s hs => ?_,fun _ hs hr => numerator_eval ht hs hr⟩
  have hh := ht.diff hs
  unfold numerator
  fun_prop
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.RRZetaCount
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def zterm (s : ℂ) (j : ℕ) := 1/(j:ℂ)^s
def flow (s : ℂ) := (Set.Ioi 0).indicator (fun x : ℝ => s * cexp (-s*x))
variable {s : ℂ}
theorem zterm_sum (hs : 1 < s.re) : Summable (zterm s) :=
  Complex.summable_one_div_nat_cpow.mpr hs
theorem zeta_sum (hs : 1 < s.re) : HasSum (zterm s) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact (zterm_sum hs).hasSum
theorem zterm_zero (hs : 0 < s.re) : zterm s 0 = 0 := by
  have hn : s ≠ 0 := fun he => by rw [he,zero_re] at hs;linarith
  simp [zterm,zero_cpow hn]
theorem zterm_eq (s : ℂ) {j : ℕ} (hj : j ≠ 0) :
    zterm s j = cexp (-s*Real.log j) := by
  rw [zterm,cpow_def_of_ne_zero (by positivity),one_div,← exp_neg,
    ← ofReal_natCast,← ofReal_log (by positivity)]
  ring_nf
theorem flow_tail (hs : 1 < s.re) :
    Tail (fun r => ∫ x in Set.Ici r, flow s x) (flow s) := by
  refine ⟨Measurable.indicator (by fun_prop) measurableSet_Ioi,?_,fun _ => rfl⟩
  have he : tilted 1 (flow s) =
      (Set.Ioi 0).indicator (fun x => ‖s‖ * Real.exp ((1-s.re)*x)) := by
    funext x
    by_cases hx : x ∈ Set.Ioi (0:ℝ)
    · simp only [flow,tilted,Set.indicator_of_mem hx,norm_mul,norm_exp,mul_re,ofReal_re,
        ofReal_im,mul_zero,sub_zero,neg_re,mul_left_comm (Real.exp _) ‖s‖,← Real.exp_add]
      ring_nf
    simp [flow,tilted,Set.indicator_of_notMem hx]
  rw [he,integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_mul_Ioi (sub_neg.mpr hs) _).const_mul _
theorem flow_value (hs : 1 < s.re) :
    readings (fun r => ∫ x in Set.Ici r, flow s x) 0 = zterm s := by
  have hn : 0 < s.re := by linarith
  have hne : s ≠ 0 := fun he => by rw [he,zero_re] at hn;linarith
  funext j
  by_cases hj : j=0
  · simp [hj,readings,zterm_zero hn]
  rw [readings,ite_eq_left hj,sub_zero,integral_Ici_eq_integral_Ioi,flow,
    setIntegral_indicator measurableSet_Ioi,Set.inter_eq_left.mpr
      (Set.Ioi_subset_Ioi (Real.log_natCast_nonneg j)),integral_const_mul,
    integral_exp_mul_complex_Ioi (a:=-s) (by simp;linarith),zterm_eq s hj]
  field_simp
theorem zeta_count (hs : 1 < s.re) :
    riemannZeta s = ∫ x in Set.Ioi (0:ℝ), (count x:ℂ)*(s*cexp (-s*x)) := by
  have hh := (flow_tail hs).counted 0
  rw [flow_value hs] at hh
  rw [(zeta_sum hs).unique hh,← integral_indicator measurableSet_Ioi]
  simp only [staircase,flow,zero_add,Set.indicator]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  split <;> simp
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.RRFraction
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def fraction (x : ℝ) := Real.exp x - (count x:ℝ)
def fracKernel (s : ℂ) (x : ℝ) := (fraction x:ℂ) * cexp (-s*x)
def fracInt (s : ℂ) := ∫ x in Set.Ioi (0:ℝ), fracKernel s x
def Z (s : ℂ) := s - s*(s-1)*fracInt s
theorem frac_nonneg (x : ℝ) : 0 ≤ fraction x := sub_nonneg.mpr (count_bound _)
theorem frac_le (x : ℝ) : fraction x ≤ 1 := by
  have h := Nat.lt_floor_add_one (Real.exp x)
  unfold fraction count
  linarith
theorem frac_meas (s : ℂ) : Measurable (fracKernel s) := by
  have hc := measurable_count
  unfold fracKernel fraction
  fun_prop
theorem frac_bound {s : ℂ} {b x : ℝ} (h : b < s.re) (hx : x ∈ Set.Ioi (0:ℝ)) :
    ‖fracKernel s x‖ ≤ Real.exp (-b*x) := by
  rw [fracKernel,norm_mul,Complex.norm_of_nonneg (frac_nonneg _),norm_exp]
  apply (mul_le_of_le_one_left (Real.exp_pos _).le (frac_le x)).trans
  simp only [Real.exp_le_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (neg_le_neg h.le) (Set.mem_Ioi.mp hx).le
theorem frac_int {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fracKernel s) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs)) 0).mono'
    (frac_meas s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact frac_bound (half_lt_self hs) hx
theorem frac_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ fracInt s := by
  let U := {w : ℂ | s.re/2 < w.re}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  refine Arch.integral_holo (F:=fracKernel) hu (half_lt_self hs)
    (fun w => (frac_meas w).aestronglyMeasurable) (.of_forall (fun x => ?_))
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs)) 0) ?_
  · exact (show Differentiable ℂ (fun w => fracKernel w x) by unfold fracKernel;fun_prop).differentiableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact fun _ hw => frac_bound hw hx
theorem Z_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Z s :=
  differentiableAt_id.sub ((differentiableAt_id.mul
    (differentiableAt_id.sub_const _)).mul (frac_diff hs))
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.RRZeta
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem Z_right {s : ℂ} (hs : 1 < s.re) : Z s = (s-1)*riemannZeta s := by
  have hn : (1-s).re < 0 := by simp;linarith
  have he : 1-s ≠ 0 := fun h => by rw [h,zero_re] at hn;linarith
  have hh : riemannZeta s =
      s * ((∫ x in Set.Ioi (0:ℝ), cexp ((1-s)*x)) - fracInt s) := by
    rw [zeta_count hs,fracInt,← integral_sub (integrableOn_exp_mul_complex_Ioi hn 0)
      (frac_int (by linarith : 0 < s.re)),← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [fracKernel,fraction,ofReal_sub,ofReal_natCast,ofReal_exp,
      show (1-s)*↑x=↑x + -s*↑x by ring,exp_add]
    ring
  rw [hh,Z,integral_exp_mul_complex_Ioi hn,ofReal_zero,mul_zero,exp_zero]
  field_simp
  ring
theorem frac_real {t : ℝ} (ht : 0 < t) : 0 ≤ (fracInt t).re := by
  have he : (∫ x in Set.Ioi (0:ℝ), (fracKernel t x).re) = (fracInt t).re :=
    integral_re (frac_int (s:=t) (by simpa))
  rw [← he]
  apply integral_nonneg
  intro x
  dsimp only
  rw [fracKernel,← ofReal_neg,← ofReal_mul,← ofReal_exp,← ofReal_mul,ofReal_re]
  exact mul_nonneg (frac_nonneg x) (Real.exp_pos _).le
theorem Z_ne {t : ℝ} (ht : 0 < t) : Z t ≠ 0 := by
  by_cases h : t ≤ 1
  · have hh : 0 < (Z t).re := by
      rw [Z,← ofReal_one,← ofReal_sub,← ofReal_mul,sub_re,mul_re,ofReal_re,
        ofReal_re,ofReal_im,zero_mul,sub_zero]
      have hq := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h)) (frac_real ht)
      linarith
    exact fun he => by rw [he,zero_re] at hh;linarith
  have hr : 1 < (t:ℂ).re := lt_of_not_ge h
  rw [Z_right hr]
  exact mul_ne_zero (sub_ne_zero.mpr (fun e => by rw [e,one_re] at hr;linarith))
    (riemannZeta_ne_zero_of_one_le_re hr.le)
def aux (s : ℂ) := Z (3*s-1)
theorem aux_diff {s : ℂ} (hs : s ∈ strip) : DifferentiableAt ℂ aux s := by
  have hp : 0 < (3*s-1).re := by simp;linarith [hs.1]
  exact (Z_diff hp).comp s (show DifferentiableAt ℂ (fun z => 3*z-1) s by fun_prop)
theorem aux_ne {t : ℝ} (ht : (t:ℂ) ∈ strip) : aux t ≠ 0 := by
  have hp : 3/8 < t := ht.1
  simpa [aux] using Z_ne (t:=3*t-1) (by linarith)
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.Clean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondOrder
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def cleanZ (s : ℂ) (n : ℕ) := if n.Coprime base then zterm s n else 0
def zeta (s : ℂ) := DirichletCharacter.LFunction (1 : DirichletCharacter ℂ base) s
lemma clean_sum (hs : 1 < s.re) : HasSum (cleanZ s) (zeta s) := by
  have ht : Summable (cleanZ s) := ((zterm_sum hs).indicator {n | n.Coprime base}).congr
    fun n => by simp [cleanZ,Set.indicator]
  rw [zeta,DirichletCharacter.LFunction_eq_LSeries _ hs,LSeries]
  convert ht.hasSum using 1
  refine tsum_congr fun n => ?_
  by_cases hn : n=0
  · simp [hn,cleanZ,zterm_zero (zero_lt_one.trans hs)]
  rw [LSeries.term_of_ne_zero hn]
  by_cases hc : n.Coprime base
  · rw [cleanZ,ite_eq_left hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc),zterm]
  rw [cleanZ,ite_eq_right hc,MulChar.map_nonunit _
    (mt (ZMod.isUnit_iff_coprime n _).mp hc),zero_div]
def missing (s : ℂ) := ∏ p ∈ base.primeFactors, (1 - (p:ℂ)^(-s))
lemma zeta_eq (hs : s ≠ 1) : zeta s = missing s * riemannZeta s :=
  DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs
lemma missing_diff : Differentiable ℂ missing := by
  apply Differentiable.fun_finsetProd
  intro p hp
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  fun_prop (disch:=positivity)
lemma missing_ne (hs : 0 < s.re) : missing s ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr ?_
  have hh : ‖(p:ℂ)^(-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_mem_primeFactors hp),neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt) (neg_neg_of_pos hs)
  intro he
  rw [← he,norm_one] at hh
  exact lt_irrefl _ hh
lemma zeta_diff (hs : 1 < s.re) : DifferentiableAt ℂ zeta s :=
  DirichletCharacter.differentiableAt_LFunction _ _ (Or.inl
    (fun he => by rw [he,one_re] at hs;exact lt_irrefl _ hs))
lemma zeta_ne (hs : 1 < s.re) : zeta s ≠ 0 := by
  rw [zeta_eq (fun he => by rw [he,one_re] at hs;exact lt_irrefl _ hs)]
  exact mul_ne_zero (missing_ne (zero_lt_one.trans hs)) (riemannZeta_ne_zero_of_one_le_re hs.le)
end GLPrime.Eisen.Higher.SecondOrder
end
end

-- TransformR.RRAtom
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi
def atom (s : ℂ) (a : ℕ × ℕ) :=
  (↑(‖active a.1 a.2‖^2):ℂ) * zterm (2*s) a.1 * zterm s a.2
def diagonal (s : ℂ) := ∑' a, atom s a
theorem log_inv {b : ℕ} (h : b ≠ 0) : (b:ℂ)⁻¹ = cexp (-(Real.log b:ℂ)) := by
  rw [exp_neg,← ofReal_exp,Real.exp_log (by positivity),ofReal_natCast]
theorem norm_raw (m : ℕ) : conj (Smoothed.raw m) * Smoothed.raw m = cexp (-(Real.log m:ℂ)) := by
  rw [Smoothed.raw,← exp_conj,map_div₀,map_neg,conj_ofReal,map_ofNat,← exp_add]
  ring_nf
theorem coeff_norm (d m : ℕ) :
    conj (Weyl.coeff d m) * Weyl.coeff d m = (↑(‖active d m‖^2):ℂ) * cexp (-(Real.log m:ℂ)) := by
  rw [Weyl.coeff,map_mul,mul_mul_mul_comm,conj_mul',norm_raw,ofReal_pow]
theorem s3 {s : ℂ} (h : 1 < s.re) : 1 < (3*s).re := by simp;linarith
theorem s31 {s : ℂ} (h : 1 < s.re) : 1 < (3*s-1).re := by simp;linarith
theorem separate {s : ℂ} (hs : 1 < s.re) (b c d m : ℕ) :
    term s (b,c,d,m) = cleanZ (3*s-1) b * (cleanZ (3*s) c * atom s (d,m)) := by
  by_cases hb' : b.Coprime base
  case neg => simp [term,amplitude,Paired.included,Nat.coprime_mul_iff_left,hb',cleanZ]
  by_cases hc' : c.Coprime base
  case neg => simp [term,amplitude,Paired.included,hc',cleanZ]
  by_cases hd' : d.Coprime base
  case neg =>
    have hh (n : ℕ) : active d n = 0 := by
      rw [active,ite_eq_right]
      intro h
      exact hd' (h.of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _))
    simp [term,amplitude,Paired.included,Nat.coprime_mul_iff_left,hd',atom,hh]
  have hb := (OffDiagonal.clean_pos hb').ne'
  have hc := (OffDiagonal.clean_pos hc').ne'
  have hd := (OffDiagonal.clean_pos hd').ne'
  have hi : Paired.included (b,c,d,m) := ⟨hc',hb'.mul_left hd'⟩
  rw [cleanZ,cleanZ,ite_eq_left hb',ite_eq_left hc']
  by_cases hm : m=0
  · simp [term,amplitude,Weyl.factor,amp,hm,atom,Weyl.coeff,active,A_zero]
  simp only [term,amplitude,ite_eq_left hi,Weyl.factor,amp,coeff_norm,atom,log_inv hb,log_inv hc,log_inv hd,
    modShift,rayShift,E,ofReal_exp,zterm_eq _ hb,zterm_eq _ hc,zterm_eq _ hd,zterm_eq _ hm]
  push_cast
  simp only [mul_assoc]
  repeat rw [mul_left_comm _ ((↑‖active d m‖:ℂ)^2)]
  simp only [← exp_add]
  ring_nf
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- TransformR.RRSplit
section
namespace GLPrime.Eisen.Higher.SecondOrder
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Weyl GLPrime.Eisen.Higher.Packets
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi
variable {s : ℂ}
theorem prod_sum {α β : Type} {f : α → ℂ} {g : β → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a*b) := by
  apply hf.mul hg
  apply Summable.of_norm_bounded (hf.summable.norm.mul_of_nonneg hg.summable.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  exact fun p => (norm_mul _ _).le
theorem atom_sum (hs : 1 < s.re) : Summable (atom s) := by
  have hh := (term_sum hs).comp_injective (show Function.Injective
    (fun p : ℕ × ℕ => ((1,1,p):Weyl.Ray)) by simp [Function.Injective])
  refine hh.congr fun p => ?_
  obtain ⟨d,m⟩ := p
  simp [separate hs,cleanZ,zterm]
theorem global_split (hs : 1 < s.re) :
    series s = zeta (3*s-1) * (zeta (3*s) * diagonal s) := by
  have hr := prod_sum (clean_sum (s31 hs)) (prod_sum (clean_sum (s3 hs)) (atom_sum hs).hasSum)
  exact (term_sum hs).hasSum.unique (hr.congr_fun (fun ⟨b,c,d,m⟩ => separate hs b c d m))
lemma active_mul {d m d' m' : ℕ} (h : (d*m).Coprime (d'*m')) :
    active (d*d') (m*m') = active d m * active d' m' := by
  have hh : ((d*d')^2*(m*m')).Coprime base ↔ (d^2*m).Coprime base ∧ (d'^2*m').Coprime base := by
    rw [mul_pow,mul_mul_mul_comm,Nat.coprime_mul_iff_left]
  simp only [active,hh,A_mul h]
  split_ifs <;> simp_all
theorem atom_zero {a : ℕ × ℕ} (h : a.1 * a.2 = 0) : atom s a = 0 := by
  rcases mul_eq_zero.mp h with ha|ha
  · simp [atom,active,ha,symm 0,A_zero]
  simp [atom,active,ha,A_zero]
end
end GLPrime.Eisen.Higher.SecondOrder
end

-- Additive.Mask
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
open MeasureTheory GLPrime.Smooth.Smoothed
variable {r : ℝ} (hr : Initial r)
def upper (t : ℝ) := line (5/4) t
lemma upper_re (t : ℝ) : (upper t).re = 5/4 := line_re _ _
def pair (X : ZMod q → ℂ) (f : ℕ → ℂ) (s w : ℂ) (p : ℕ × ℕ) :=
  LSeries.term (plain X) (2*s-w) p.1 * LSeries.term f w p.2
def axis (T : ℝ) (s w : ℂ) := scale T w * mellin (coreH s) w
def term (X : ZMod q → ℂ) (T : ℝ) (f : ℕ → ℂ) (s : ℂ) (p : ℕ × ℕ) (t : ℝ) :=
  pair X f s (upper t) p * axis T s (upper t)
omit [NeZero q] in
lemma pair_norm (s : ℂ) (p : ℕ × ℕ) (t : ℝ) :
    ‖pair X f s (upper t) p‖ = ‖pair X f s (upper 0) p‖ := by
  simp only [pair,norm_mul,LSeries.norm_term_eq,sub_re,upper_re]
include hr hX hf in
lemma pair_sum (t : ℝ) :
    HasSum (pair X f r (upper t)) (scalar X (2*(r:ℂ)-upper t)*F (upper t)) := by
  have h₁ : 1 < (2*(r:ℂ)-upper t).re := by rw [sub_re,upper_re];simp;linarith [hr.1]
  rw [scalar_right X hX h₁]
  exact SecondOrder.prod_sum (LSeriesSummable_of_bounded_of_one_lt_re (f:=plain X)
    (fun n _ => hX n) h₁).hasSum (hf.right _ (by rw [upper_re];norm_num))
include hr hT
lemma axis_int : Integrable (fun t => axis T r (upper t)) := by
  have hh := vertical hr
  unfold IntAt at hh
  have he : Measurable (fun t => scale T (upper t)) :=
    ((scale_diff hT).continuous.comp (line_cont _)).measurable
  refine (hh.norm.const_mul (scaleCost T)).mono'
    (he.aestronglyMeasurable.mul hh.aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [axis,norm_mul]
  exact mul_le_mul_of_nonneg_right (scale_bd hT (z:=upper t)
    (by rw [upper_re];constructor <;> norm_num)) (norm_nonneg _)
lemma term_int (p : ℕ × ℕ) : Integrable (term X T f r p) := by
  have hm : Measurable (fun t => pair X f r (upper t) p) := by
    unfold pair LSeries.term upper line
    split_ifs <;> fun_prop
  refine ((axis_int hT hr).norm.const_mul ‖pair X f r (upper 0) p‖).mono'
    (hm.aestronglyMeasurable.mul (axis_int hT hr).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [term,norm_mul,pair_norm X _ p t]
include hX hf
omit hT in
lemma term_sum : Summable (fun p => ∫ t, ‖term X T f r p t‖) := by
  apply ((pair_sum X hX hf hr 0).summable.norm.mul_right (∫ t, ‖axis T r (upper t)‖)).congr
  intro p
  simp only [term,norm_mul,pair_norm X _ p,integral_const_mul]
theorem values : HasSum (fun p => ∫ t, term X T f r p t)
    (verticalInt (top (multiplier X T F) r) (5/4)) := by
  have h := hasSum_integral_of_summable_integral_norm (term_int X hT hr) (term_sum X hX hf hr)
  convert h using 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  change top (multiplier X T F) r (upper t) = ∑' p, term X T f r p t
  simp only [term,tsum_mul_right,(pair_sum X hX hf hr t).tsum_eq,top,multiplier,axis]
  ring
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Inverse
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
open MeasureTheory GLPrime.Smooth.Smoothed
variable {r : ℝ} (hr : Initial r)
def angle (T : ℝ) (K m : ℕ) : ℝ := T*m/K
def tp : ℂ := ↑(2*π:ℝ)
lemma angle_pow (s w : ℂ) {K : ℕ} (hK : K ≠ 0) (hT : 0 < T) (m : ℕ) :
    ((K:ℂ)^(2*s-w))⁻¹ * ((m:ℂ)^w)⁻¹ * scale T w =
      ((K:ℂ)^(2*s))⁻¹ * (angle T K m:ℂ)^(-w) := by
  have he : (angle T K m:ℂ)^(-w) = scale T w * (m:ℂ)^(-w) / (K:ℂ)^(-w) := by
    rw [angle,ofReal_div,div_cpow_ofReal_nonneg (by positivity) (by positivity),
      ofReal_mul,mul_cpow_ofReal_nonneg (by positivity) (by positivity),scale,
      ofReal_natCast,ofReal_natCast]
  rw [he,cpow_sub _ _ (show (K:ℂ) ≠ 0 by positivity),cpow_neg (m:ℂ),cpow_neg (K:ℂ)]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring
def valueAt (X : ZMod q → ℂ) (T : ℝ) (f : ℕ → ℂ) (s : ℂ) (p : ℕ × ℕ) :=
  LSeries.term (plain X) (2*s) p.1 *
    (if p.2 = 0 then 0 else f p.2 * coreH s (angle T p.1 p.2))
include hT
omit [NeZero q] in
lemma term_eq (s : ℂ) {K m : ℕ} (hk : K ≠ 0) (hm : m ≠ 0) (t : ℝ) :
    term X T f s (K,m) t = LSeries.term (plain X) (2*s) K * f m *
      ((angle T K m:ℂ)^(-upper t) • mellin (coreH s) (upper t)) := by
  simp only [term,pair,axis,LSeries.term_of_ne_zero hk,LSeries.term_of_ne_zero hm,smul_eq_mul,
    div_eq_mul_inv]
  linear_combination plain X K * f m * mellin (coreH s) (upper t) * angle_pow s (upper t) hk hT m
include hr
omit [NeZero q] in
lemma term_value (p : ℕ × ℕ) :
    tp⁻¹ * (∫ t, term X T f r p t) = valueAt X T f r p := by
  obtain ⟨K,m⟩ := p
  by_cases hk : K = 0
  · simp [valueAt,hk,term,pair]
  by_cases hm : m = 0
  · simp [valueAt,hm,term,pair]
  simp_rw [term_eq X hT _ hk hm]
  have hy : 0 < angle T K m := by unfold angle;positivity
  simp only [valueAt,ite_eq_right hm]
  rw [integral_const_mul,← Barnes.inverse hr hy,mellinInv,real_smul]
  rw [ofReal_div,ofReal_one,one_div]
  unfold upper line tp
  push_cast
  ring
include hX hf hc hδ in
theorem dual_sum : HasSum (valueAt X T f r) (tp⁻¹ * sumValue (multiplier X T F) r) := by
  have h := (values X hX hf hT hr).mul_left tp⁻¹
  rw [Barnes.transfer hr (start X hX hf hT hr hc) (finish X hX hf hc hT hδ)] at h
  exact h.congr_fun (fun p => (term_value X hT hr p).symm)
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Scalar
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
open Barnes
open Barnes.Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {j₀ : Family} [T₀ : Frame α₀ j₀]
variable {W : ℂ → ℂ} {U : ℕ} {S : ℝ}
structure OnRegion (a : ℂ → ℕ × ℕ → ℂ) (W : ℂ → ℂ) : Prop where
  diff : ∀ z : ℂ, Region z → DifferentiableAt ℂ W z
  agree : ∀ x : ℝ, Initial x → HasSum (a x) (W x)
lemma match_sum [NeZero q] (X : ZMod q → ℂ) (hX : ∀ i, ‖X i‖ ≤ 1)
    (hδ : δ₀ ≠ 0 → Odd X) (hT : 0 < T) (hf : Fits f C F) (hc : 0 ≤ C) :
    OnRegion (valueAt X T f) (fun z => tp⁻¹ * sumValue (multiplier X T F) z) := by
  have hu := finish X hX hf hc hT hδ
  exact ⟨fun _ hs => (hu.regular hs).const_mul _,fun _ hr => dual_sum X hX hf hc hT hδ hr⟩
theorem transform_cost :
    ∃ price : ℝ → ℝ, (∀ S, 0 ≤ price S) ∧
      ∀ {J : Family} [_T : Frame α₀ J] {q : ℕ} [NeZero q] (X : ZMod q → ℂ),
      (∀ i, ‖X i‖ ≤ 1) → (δ₀ ≠ 0 → Odd X) → ∀ {T : ℝ}, 0 < T →
      ∀ {f : ℕ → ℂ} {C : ℝ}, Extend f C → 0 ≤ C →
      ∃ W : ℂ → ℂ, OnRegion (valueAt X T f) W ∧
        ∀ S : ℝ, ∀ s : ℂ, Region s → ‖s‖ ≤ S → ‖W s‖ ≤ price S * tally q S T C := by
  choose A hA ha using (sumValue_bound (α₀:=α₀))
  refine ⟨fun S => ‖tp⁻¹‖ * A S,fun S => mul_nonneg (norm_nonneg _) (hA _),
    fun {J} _T {q} iq X hX hδ {T} hT {f} {C} h hc => ?_⟩
  obtain ⟨F,hf⟩ := h
  refine ⟨_,match_sum X hX hδ hT hf hc,fun S s hs hr => ?_⟩
  obtain ⟨hb,hz⟩ := total X hX hf hc hT hδ hs hr
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha S hs hr (tally_nn hT hc _ _) hb hz) (norm_nonneg _)
def frequency (M : ℕ) := 2*π/(M:ℝ)
lemma frequency_pos (hM : 0 < M) : 0 < frequency M := by unfold frequency;positivity
lemma scale_frequency (hM : 0 < M) :
    scaleCost (frequency M) ≤ (2*π+1)*(M:ℝ)^2 := by
  unfold scaleCost frequency
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [add_mul,one_mul,inv_div]
  exact add_le_add ((div_le_self (by positivity) hm).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)))
    (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) (by linarith [Real.pi_gt_three])) _)
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Split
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
open Barnes
open Barnes.Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {j₀ : Family} [T₀ : Frame α₀ j₀]
variable {W : ℂ → ℂ} {U : ℕ} {S : ℝ}
variable [NeZero U] [NeZero M]
def mix (z : ℂ) := if δ₀ = 0 then (z+conj z)/2 else ε₀*(z-conj z)/(2*I)
lemma mix_bound (hz : ‖z‖ = 1) : ‖mix z‖ ≤ 1 := by
  unfold mix
  split
  · rw [norm_div,norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_add_le ..).trans
    rw [RCLike.norm_conj,hz]
    norm_num
  rw [norm_div,norm_mul,ε_norm,one_mul,norm_mul,norm_ofNat,norm_I,mul_one,
    div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (norm_sub_le ..).trans
  rw [RCLike.norm_conj,hz]
  norm_num
lemma mix_odd (he : δ₀ ≠ 0) (z : ℂ) : mix (conj z) = -mix z := by
  simp only [mix,ite_eq_right he,starRingEnd_self_apply];ring
def gate (x : ZMod U) (y : ZMod M) (a : ZMod M) :=
  if x = 0 ∧ IsUnit y then mix (stdAddChar (a*y⁻¹)) else 0
def selectQ (U : ℕ) (a : ZMod M) (x : ZMod (U*M)) :=
  gate (ZMod.castHom (dvd_mul_right U M) (ZMod U) x)
    (ZMod.castHom (dvd_mul_left M U) (ZMod M) x) a
def selectM (a : ZMod M) (y : ZMod M) : ℂ := if y = a then 1 else 0
lemma selectQ_le (a : ZMod M) (x : ZMod (U*M)) : ‖selectQ U a x‖ ≤ 1 := by
  rw [selectQ,gate]
  split
  · exact mix_bound (by rw [ZMod.stdAddChar_apply,Circle.norm_coe])
  simp
lemma selectM_le (a x : ZMod M) : ‖selectM a x‖ ≤ 1 := by
  unfold selectM;split <;> simp
lemma gate_neg (he : δ₀ ≠ 0) (x : ZMod U) (y a : ZMod M) :
    gate (-x) (-y) a = -gate x y a := by
  simp only [gate,neg_eq_zero,IsUnit.neg_iff]
  split
  · rename_i h
    have hh : (-y)⁻¹ = -y⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [neg_mul_neg,ZMod.mul_inv_of_unit _ h.2]
    rw [hh,mul_neg,AddChar.map_neg_eq_conj,mix_odd he]
  exact neg_zero.symm
lemma selectQ_odd (a : ZMod M) (he : δ₀ ≠ 0) : Odd (selectQ U a) := by
  intro i
  simp only [selectQ,map_neg,gate_neg he]
lemma selectQ_nat (a : ZMod M) (n : ℕ) : selectQ U a n =
    if U ∣ n ∧ n.Coprime M then mix (stdAddChar (a * (n:ZMod M)⁻¹)) else 0 := by
  simp only [selectQ,gate,map_natCast,ZMod.natCast_eq_zero_iff,ZMod.isUnit_iff_coprime]
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Level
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
open Barnes
open Barnes.Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {j₀ : Family} [T₀ : Frame α₀ j₀]
variable {W : ℂ → ℂ} {U : ℕ} {S : ℝ}
variable [NeZero U] [NeZero M]
def evaluation (U M : ℕ) [NeZero M] (f : ℕ → ℂ) (s : ℂ) (p : ℕ × ℕ) :=
  ∑ a : ZMod M, valueAt (selectQ U a) (frequency M) (mark (selectM a) f) s p
lemma evaluation_eq (s : ℂ) (q m : ℕ) :
    evaluation U M f s (q,m) =
    (if U ∣ q ∧ q.Coprime M then
      mix (stdAddChar ((m:ZMod M) * (q:ZMod M)⁻¹)) else 0) *
      (LSeries.term (fun _ => 1) (2*s) q *
        (if m = 0 then 0 else f m * coreH s (angle (frequency M) q m))) := by
  rw [evaluation,sum_eq_single (m:ZMod M)]
  · simp only [valueAt,mark,selectM,ite_true,mul_one]
    by_cases h : q = 0
    · simp [h]
    rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero h,plain,selectQ_nat]
    ring
  · intro b _ hb
    simp [valueAt,mark,selectM,Ne.symm hb]
  simp
def levelCost (S : ℝ) (U : ℕ) := (2*π+1)*5*4^3 + 64*|S| * U
lemma levelCost_nn (S : ℝ) (U : ℕ) : 0 ≤ levelCost S U := by unfold levelCost; positivity
lemma tally_le (hD : 0 ≤ D) (U d j : ℕ) (S : ℝ) :
    tally (U*M) S (frequency M) (D*(d:ℝ)^5*(M:ℝ)^j) ≤
      levelCost S U * D * (d:ℝ)^5 * (M:ℝ)^(j+2) := by
  have hM : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from NeZero.pos M)
  have hh := scale_frequency (NeZero.pos M)
  have hk := le_self_pow₀ hM (by decide : (2:ℕ) ≠ 0)
  rw [tally,Nat.cast_mul]
  have ht := mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ) ≤ 5*(D*(d:ℝ)^5*(M:ℝ)^j*4^3))
  have hu := mul_le_mul_of_nonneg_left hk
    (by positivity : (0:ℝ) ≤ 64*|S| * U * (D*(d:ℝ)^5*(M:ℝ)^j))
  rw [levelCost,pow_add]
  linarith
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Packet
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
open Barnes
open Barnes.Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {j₀ : Family} [T₀ : Frame α₀ j₀]
variable {W : ℂ → ℂ} {U : ℕ} {S : ℝ}
lemma region_sum {ι : Type*} {a : ι → ℂ → ℕ × ℕ → ℂ} {V : ι → ℂ → ℂ}
    (S : Finset ι) (h : ∀ i ∈ S, OnRegion (a i) (V i)) :
    OnRegion (fun z p => ∑ i ∈ S, a i z p) (fun z => ∑ i ∈ S, V i z) := by
  constructor
  · exact fun z hz => DifferentiableAt.fun_sum fun i hi => (h i hi).diff _ hz
  intro x hx
  exact hasSum_sum fun i hi => (h i hi).agree x hx
theorem packet :
    ∃ A : ℝ → ℝ, (∀ S, 0 ≤ A S) ∧
      ∀ {J : Family} [_T : Frame α₀ J] (U M : ℕ) [NeZero U] [NeZero M] {f : ℕ → ℂ}
        {C : ℝ}, 0 ≤ C → AllWeights f M C →
        ∃ W : ℂ → ℂ, OnRegion (evaluation U M f) W ∧
          ∀ S : ℝ, ∀ s : ℂ, Region s → ‖s‖ ≤ S →
            ‖W s‖ ≤ (M:ℝ) * (A S * tally (U*M) S (frequency M) C) := by
  obtain ⟨A,hA,h⟩ := transform_cost (α₀:=α₀)
  refine ⟨A,hA,fun {J} T U M iU iM {f} {C} hC hw => ?_⟩
  choose V hV hcost using (fun a : ZMod M => h (selectQ U a) (selectQ_le _)
    (selectQ_odd _) (frequency_pos (NeZero.pos M)) (hw (selectM a) (selectM_le a)) hC)
  refine ⟨_,region_sum univ (fun i _ => hV i),fun S s hs hr => ?_⟩
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun i _ => hcost i S s hs hr).trans_eq
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
open Voronoi
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem all_packets (U : ℕ) [NeZero U] :
    ∃ (l : ℕ) (C : ℝ → ℝ), (∀ S, 0 ≤ C S) ∧
      ∀ {J : Family} [_T : Frame α₀ J] (d M : ℕ) [NeZero M], 0 < d → d.Coprime base →
        ∃ W : ℂ → ℂ, OnRegion (evaluation U M (active d)) W ∧
          ∀ S : ℝ, ∀ s : ℂ, Region s → ‖s‖ ≤ S → ‖W s‖ ≤ C S * ((d*M:ℕ):ℝ)^l := by
  obtain ⟨A,hA,h⟩ := packet (α₀:=α₀)
  obtain ⟨D,j,hD,hj⟩ := uniform (Δ₀:=Δ₀)
  let C (S : ℝ) := A S * levelCost S U * D
  have hc (S : ℝ) : 0 ≤ C S := mul_nonneg (mul_nonneg (hA S) (levelCost_nn ..)) hD
  refine ⟨j+5,C,hc,fun {J} T d M iM hd hbase => ?_⟩
  obtain ⟨W,hW,hw⟩ := h U M (by positivity) (hj d hd hbase M (NeZero.pos _))
  refine ⟨W,hW,fun S s hs hr => (hw S s hs hr).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tally_le hD U d j S) (hA S)) (Nat.cast_nonneg M)).trans
  rw [Nat.cast_mul,mul_pow]
  have h' : (d:ℝ)^5 * (M:ℝ)^(j+3) ≤ (d:ℝ)^(j+5)*(M:ℝ)^(j+5) := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from NeZero.pos M)
    gcongr <;> omega
  apply le_trans _ (mul_le_mul_of_nonneg_left h' (hc S))
  unfold C
  rw [show j+3=j+2+1 by omega,pow_succ]
  exact le_of_eq (by ring)
end GLPrime.Eisen.Higher.Additive
end
end

-- Reciprocity.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
lemma inverse_congruence [NeZero q] [NeZero M] (hc : q.Coprime M) :
    M * rep q M + q * rep M q ≡ 1 [MOD q*M] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,Nat.cast_mul,rep_nat,ZMod.natCast_self,zero_mul,add_zero,Nat.cast_one]
    exact ZMod.coe_mul_inv_eq_one _ hc.symm
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add,Nat.cast_mul,rep_nat,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]
  exact ZMod.coe_mul_inv_eq_one _ hc
theorem phase_product [NeZero q] [NeZero M] (hc : q.Coprime M) (m : ℕ) :
    phase q m (rep q M) * phase M m (rep M q) = phase (q*M) m 1 := by
  rw [← phase_scale_right (NeZero.ne M) (Nat.mul_comm q M),
    ← phase_scale_right (NeZero.ne q) (rfl : q*M=q*M)]
  simp only [phase_std,← AddChar.map_add_eq_mul,← mul_add,← Nat.cast_add]
  rw [(ZMod.natCast_eq_natCast_iff _ _ (q*M)).mpr (inverse_congruence hc)]
def direct (M q m : ℕ) [NeZero M] : ℂ := stdAddChar ((m:ZMod M) * (q:ZMod M)⁻¹)
def reverse (M q m : ℕ) := phase q m (rep q M)
def argument (M q m : ℕ) := Additive.angle (Additive.frequency M) q m
theorem exchange [NeZero q] [NeZero M] (hc : q.Coprime M) (m : ℕ) :
    conj (reverse M q m) = direct M q m * cexp (-(argument M q m:ℂ)*I) := by
  have hh := phase_product hc m
  have he : phase (q*M) m 1 = cexp ((argument M q m:ℂ)*I) := by
    unfold phase Sieve.phase argument Additive.angle Additive.frequency
    congr 3
    push_cast;ring
  rw [he] at hh
  have hu : conj (phase q m (rep q M))*phase q m (rep q M) = 1 := by
    rw [conj_mul',Weyl.unit_phase];norm_num
  have hd : direct M q m = phase M m (rep M q) := by rw [phase_std,rep_nat,direct]
  rw [reverse,hd,neg_mul,exp_neg,← hh,← show conj (phase q m (rep q M)) *
      (phase q m (rep q M) * phase M m (rep M q)) = phase M m (rep M q)
      from by rw [← mul_assoc,hu,one_mul]]
  have hn := (norm_pos_iff.mp (by rw [Weyl.unit_phase];norm_num : 0 < ‖phase q m (rep q M)‖))
  have hn' := (norm_pos_iff.mp (by rw [Weyl.unit_phase];norm_num : 0 < ‖phase M m (rep M q)‖))
  field_simp
  rw [hu,div_self (left_ne_zero_of_mul_eq_one hu)]
def orient (T : ℝ) (z : ℂ) := if 0 < T then z else conj z
lemma conj_exp (x : ℝ) : conj (cexp (-(x:ℂ)*I)) = cexp ((x:ℂ)*I) := by
  rw [← exp_conj,map_mul,map_neg,conj_ofReal,conj_I,neg_mul_neg]
theorem signed_exchange [NeZero q] [NeZero M] (hc : q.Coprime M) (m : ℕ) (T : ℝ) :
    conj (orient T (reverse M q m)) =
      orient T (direct M q m) * cexp (-(↑(sign T * argument M q m):ℂ)*I) := by
  by_cases ht : 0 < T
  · simpa [orient,sign,ht] using exchange hc m
  simpa only [orient,sign,ite_eq_right ht,neg_one_mul,ofReal_neg,neg_neg,map_mul,conj_exp] using
    congrArg (conj : ℂ → ℂ) (exchange hc m)
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Rotate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
def even (z : ℂ) := (z+conj z)/2
def odd (z : ℂ) := -I*(z-conj z)/2
def combine (z : ℂ) (F : Bool → ℂ) := even z * F false + odd z * F true
lemma orient_even (T : ℝ) (z : ℂ) : even (orient T z) = even z := by
  unfold orient even; split
  · rfl
  rw [starRingEnd_self_apply,add_comm]
lemma orient_odd (T : ℝ) (z : ℂ) : odd (orient T z) = sign T * odd z := by
  unfold orient odd sign;split <;> simp only [ofReal_one,ofReal_neg,starRingEnd_self_apply] <;> ring
lemma odd_eq (z : ℂ) : odd z = (z-conj z)/(2*I) := by
  rw [odd,eq_div_iff (by simp)]
  linear_combination -(z-conj z)*Complex.I_sq
lemma rotate (z x : ℂ) (Y : ℝ) :
    even (z * cexp (-(Y:ℂ)*I)) * Complex.sin x + odd (z * cexp (-(Y:ℂ)*I)) * Complex.cos x =
      even z * Complex.sin (x-Y) + odd z * Complex.cos (x-Y) := by
  unfold even odd
  rw [map_mul,conj_exp,exp_mul_I,exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    Complex.sin_sub,Complex.cos_sub]
  ring_nf
  rw [Complex.I_sq]
  ring
def rotated (T δ : ℝ) (u : ℂ) (Y : ℝ) := Complex.sin (π*u/2 - ↑(sign T * Y - δ))
lemma parity_identity [NeZero q] [NeZero M] (hc : q.Coprime M) (m : ℕ) (T : ℝ) (u : ℂ) :
    combine (conj (orient T (reverse M q m))) (fun p => Trace.trig p u) =
      even (direct M q m) * rotated T 0 u (argument M q m) +
      ↑(sign T) * odd (direct M q m) * rotated T (π/2) u (argument M q m) := by
  rw [signed_exchange hc]
  change even _ * Complex.sin (π*u/2) + odd _ * Complex.cos (π*u/2) = _
  rw [rotate,orient_even,orient_odd,rotated,rotated,sub_zero,ofReal_sub,
    sub_sub_eq_add_sub,add_sub_right_comm]
  simp only [ofReal_div,ofReal_ofNat,Complex.sin_add_pi_div_two]
def kernel (T δ : ℝ) (G : Barnes.Family) (s u : ℂ) (Y : ℝ) :=
  Gamma u * G s u * rotated T δ u Y * (Y:ℂ)^(-u)
def integral (T δ : ℝ) (G : Barnes.Family) (s : ℂ) (Y : ℝ) :=
  ∫ t : ℝ, kernel T δ G s (along t) Y
lemma integral_eq (hh : 0 < h) (hi : i ∈ pieces) (hv : Profile h i T W G)
    (δ : ℝ) (s : ℂ) (Y : ℝ) :
    integral T δ G s Y =
    @Barnes.coreH δ (Trace.config hh hi δ) G (hv.frame hh hi δ) s Y := rfl
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
def mode (K L : ℕ) (T : ℝ) (W : Weight) (X : ℝ) :=
  ∑ r ∈ range K, orient T (phase K L r) * entry K W X r
def address (T : ℝ) (M q : ℕ) := if 0 < T then opposite q (M % q) else M % q
theorem residue_mem [NeZero q] (hc : q.Coprime M) : M % q ∈ units q := by
  rw [mem_units,Nat.Coprime,(Nat.mod_modEq M q).gcd_eq]
  exact ⟨Nat.mod_lt _ (NeZero.pos q),hc.symm⟩
theorem address_mem [NeZero q] (hc : q.Coprime M) (T : ℝ) :
    address T M q ∈ units q := by
  unfold address
  split
  · exact opposite_units (residue_mem hc)
  exact residue_mem hc
theorem address_phase [NeZero q] (T : ℝ) (M r : ℕ) :
    conj (phase q r (address T M q)) = orient T (phase q M r) := by
  have hx : (↑(M % q):ZMod q) = M := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_modEq M q)
  rw [phase_comm q M r,phase_std,phase_std,address,orient]
  split
  · rw [opposite_cast (Nat.mod_lt _ (NeZero.pos q)),hx,mul_neg,AddChar.map_neg_eq_conj,
      starRingEnd_self_apply]
  rw [hx]
lemma address_reverse [NeZero q] (hc : q.Coprime M) (T : ℝ) (m : ℕ) :
    phase q m (rep q (address T M q)) = conj (orient T (reverse M q m)) := by
  have hx : rep q (M % q) = rep q M := by
    rw [rep,rep,(ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_modEq M q)]
  rw [address,orient,reverse]
  split
  · rw [phase_rep_reverse (residue_mem hc),hx]
  rw [hx,starRingEnd_self_apply]
theorem invert_at {a : ℕ} [NeZero K] (ha : a < K) (F : ℕ → ℂ) :
    (∑ r ∈ range K, conj (phase K r a) * Voronoi.fourier K F r) = rad K * F a := by
  have h₁ (r : ℕ) : conj (phase K r a) * Voronoi.fourier K F r =
      (rad K)⁻¹ * ∑ b ∈ range K, conj (phase K r a) * phase K r b * F b := by
    rw [Voronoi.fourier,mul_left_comm,mul_sum]
    exact congrArg (_ * ·) (sum_congr rfl fun _ _ => by rw [mul_assoc])
  simp_rw [h₁,← mul_sum]
  rw [sum_comm]
  simp_rw [← sum_mul,phase_sum]
  rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
  · rw [ite_eq_left (Nat.ModEq.refl _),← rad_sq,sq,mul_assoc (rad K) (rad K),inv_mul_cancel_left₀ (rad_ne (NeZero.pos _))]
  intro b hb hba
  rw [ite_eq_right (show ¬a ≡ b [MOD K] from fun h => hba
    (Nat.ModEq.eq_of_lt_of_lt h ha (mem_range.mp hb)).symm),zero_mul]
theorem mode_eq {V : Weight} {Z : Bool → Weight} (h : Matches V Z) [NeZero K]
    (hk : base^2 ∣ K) (hd : 0 < d) (hK : K=d*q) (hc : q.Coprime M) (T X : ℝ) :
    mode K (d*M) T V X =
      data.ξ (-1) * (rad K * parity K (entry K (Z false) (shift K X))
        (entry K (Z true) (shift K X)) (d*address T M q)) := by
  have : NeZero q := ⟨(mul_ne_zero_iff.mp (hK.symm.trans_ne (NeZero.ne _))).2⟩
  have ha : d * address T M q < K := hK.symm ▸
    Nat.mul_lt_mul_of_pos_left (mem_units.mp (address_mem hc T)).1 hd
  rw [← invert_at ha,mul_sum,mode]
  refine sum_congr rfl fun r hr => ?_
  rw [h K hk (mem_range.mp hr),Trace.rhs,phase_scale hd.ne' hK,
    phase_scale_right hd.ne' hK,address_phase,mul_left_comm]
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
def lead (i : Slot) (s : ℂ) := 2 * tp^(2*s+i.1-7)
def atPoint (h : ℕ) (i : Slot) (T σ X t : ℝ) (p : Bool) :=
  tp⁻¹ * (Trace.after h i T σ (along t) p * liftWave t X)
theorem exp_lift (x t : ℝ) :
    E (x/2) * liftWave t x = (Real.exp (-x):ℂ)^(-along t) := by
  have h := Real.exp_pos (-x)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),← ofReal_log h.le,
    Real.log_exp,liftWave,E,E,wave,ofReal_exp,ofReal_exp,← exp_add,← exp_add]
  unfold along line
  push_cast
  congr 1;ring
lemma lead_diff (i : Slot) : Differentiable ℂ (lead i) :=
  ((show Differentiable ℂ (fun s : ℂ => 2*s+i.1-7) by fun_prop).const_cpow
    (.inl tp_ne)).const_mul _
theorem scale_factor (ht : T ≠ 0) (hy : 0 < Y) (he : Y*|T| = 2*π*Real.exp (-X))
    (t : ℝ) (i : Slot) (s : ℂ) :
    E (X/2) * (tp⁻¹ * (2 * tp^(2*s+i.1-6-along t) * liftWave t X)) =
      lead i s * (↑|T|:ℂ)^(-along t) * (Y:ℂ)^(-along t) := by
  have h : tp^(2*s+i.1-6-along t) = tp^(2*s+i.1-7) * tp * tp^(-along t) := by
    conv_rhs => arg 1; arg 2;rw [← cpow_one tp]
    rw [← cpow_add _ _ tp_ne,← cpow_add _ _ tp_ne]
    congr 1;ring
  rw [lead,h,mul_right_comm _ ((↑|T|:ℂ)^(-along t)) _,mul_assoc _ ((Y:ℂ)^(-along t)),
    ← mul_cpow_ofReal_nonneg hy.le (abs_pos.mpr ht).le,← ofReal_mul,he,
    ofReal_mul,mul_cpow_ofReal_nonneg (by positivity) (by positivity),← tp_cast,← exp_lift]
  have := tp_ne
  field_simp
lemma scale_point (ht : T ≠ 0) (hy : 0 < Y) (he : Y*|T| = 2*π*Real.exp (-X))
    (t : ℝ) (h : ℕ) (i : Slot) (σ : ℝ) (p : Bool) :
    E (X/2) * atPoint h i T σ X t p =
      lead i σ * (Gamma (along t) * Trace.amplitude h i T σ (along t)) *
        (Y:ℂ)^(-along t) * Trace.trig p (along t) := by
  rw [atPoint,Trace.after,Trace.amplitude]
  linear_combination
    (Gamma (along t) * Trace.ratio h i σ (along t) *
      Trace.source (Trace.back h i σ (along t)) i.2 T * Trace.trig p (along t)) *
      scale_factor ht hy he t i σ
lemma argument_pos (M q : ℕ) [NeZero M] [NeZero q] (hm : 0 < m) :
    0 < argument M q m := by
  have hM := NeZero.pos M
  have hq := NeZero.pos q
  unfold argument Additive.angle Additive.frequency;positivity
def coupled (M q m : ℕ) [NeZero M] (T : ℝ) (G : Barnes.Family) (s u : ℂ) :=
  even (direct M q m) * kernel T 0 G s u (argument M q m) +
    ↑(sign T)*odd (direct M q m) * kernel T (π/2) G s u (argument M q m)
lemma point_eq (hv : Profile h i T W G) (hs : Initial σ)
    [NeZero q] [NeZero M] (hc : q.Coprime M) (ht : T ≠ 0)
    (hm : 0 < m) (he : argument M q m * |T| = 2*π*Real.exp (-X)) (t : ℝ) :
    E (X/2) * combine (conj (orient T (reverse M q m))) (atPoint h i T σ X t) =
      lead i σ * W σ * coupled M q m T G σ (along t) := by
  have hu : Band (along t) := by norm_num [Band]
  have hp (p : Bool) := scale_point ht (argument_pos M q hm) he t h i σ p
  simp_rw [hv.factor (Barnes.of_initial hs) hu] at hp
  rw [combine,mul_add,mul_left_comm _ (even _),mul_left_comm _ (odd _),hp,hp,coupled,
    kernel,kernel]
  have hj := parity_identity hc m T (along t)
  unfold combine at hj
  linear_combination (lead i σ * Gamma (along t) * W σ * G σ (along t) *
    (argument M q m:ℂ)^(-along t)) * hj
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
def part (h : ℕ) (i : Slot) (T σ X : ℝ) (p : Bool) := ∫ t, atPoint h i T σ X t p
lemma point_int (hh : 0 < h) (hi : i ∈ pieces) (hs : Initial σ) (p : Bool) (T X : ℝ) :
    Integrable (fun t => atPoint h i T σ X t p) := by
  have hv := Trace.after_int hh hi hs p T
  have hm : Continuous (fun t => liftWave t X) := by unfold liftWave wave;fun_prop
  apply Integrable.const_mul
  refine (hv.norm.mul_const (Real.exp X)).mono'
    (hv.aestronglyMeasurable.mul hm.aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_mul,lifted_norm]
theorem image_parts (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ) (p : Bool) (T X : ℝ) :
    Trace.image (Trace.weight h T σ) p X =
      ∑ i ∈ pieces, Trace.decompCoeff i * part h i T σ X p := by
  rw [Trace.image,Trace.move,add_zero,Trace.synth,← integral_const_mul]
  have hv : ∀ i ∈ pieces, Integrable (fun t => Trace.decompCoeff i * atPoint h i T σ X t p) :=
    fun i hi => (point_int hh hi hs p T X).const_mul _
  simp only [part,← integral_const_mul]
  rw [← integral_finsetSum _ hv]
  apply integral_congr_ae
  filter_upwards with t
  rw [Trace.dual_edge hh hk hs,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => by rw [atPoint];ring
lemma kernel_int (hh : 0 < h) (hi : i ∈ pieces) (hv : Profile h i T W G)
    (hs : Initial σ) (δ : ℝ) (hy : 0 < Y) :
    Integrable (fun t => kernel T δ G σ (along t) Y) := by
  let _shape := Trace.config hh hi δ
  let _frame := hv.frame hh hi δ
  obtain ⟨C,hC⟩ := Barnes.exists_cost (α₀:=δ)
  have hq := (hC.wave_slice hs Y (a:=3/2) (by norm_num) le_rfl).int_weight hy
  refine hq.congr (.of_forall fun t => ?_)
  change Gamma (along t) * rotated T δ (along t) Y * G σ (along t) * (Y:ℂ)^(-along t) =
    kernel T δ G σ (along t) Y
  rw [kernel];ring
def pairValue (M q m : ℕ) [NeZero M] (T : ℝ) (G : Barnes.Family) (s : ℂ) :=
  even (direct M q m) * integral T 0 G s (argument M q m) +
    ↑(sign T)*odd (direct M q m) * integral T (π/2) G s (argument M q m)
lemma part_eq (hh : 0 < h) (hi : i ∈ pieces) (hv : Profile h i T W G) (hs : Initial σ)
    [NeZero q] [NeZero M] (hc : q.Coprime M) (ht : T ≠ 0)
    (hm : 0 < m) (he : argument M q m * |T| = 2*π*Real.exp (-X)) :
    E (X/2) * combine (conj (orient T (reverse M q m))) (part h i T σ X) =
      lead i σ * W σ * pairValue M q m T G σ := by
  have hu := point_int hh hi hs
  have hj (δ : ℝ) := kernel_int hh hi hv hs δ (argument_pos M q hm)
  have hz := integral_congr_ae (μ:=volume) (.of_forall (point_eq hv hs hc ht hm he))
  unfold combine coupled at hz
  rw [integral_const_mul,integral_const_mul,
    integral_add ((hu false T X).const_mul _) ((hu true T X).const_mul _),
    integral_add ((hj 0).const_mul _) ((hj _).const_mul _)] at hz
  simp only [integral_const_mul] at hz
  exact hz
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
def Moderate (F : Weight) := ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C*Real.exp x
lemma image_moderate {V : Weight} (h : Trace.Modes V) (p : Bool) : Moderate (Trace.image V p) := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ x, ‖Trace.synth (Trace.spectrum V p) x‖ ≤ C * Real.exp x :=
    ⟨_,Trace.synth_bound (h.dual_int p)⟩
  refine ⟨‖tp⁻¹‖ * C,fun x => ?_⟩
  rw [Trace.image,Trace.move,add_zero,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
theorem block_abs {V : Weight} (h : Moderate V) [NeZero q] (r d : ℕ) (X : ℝ) :
    Summable (fun n : ℕ => Weyl.coeff d n * phase q n r * V (X-Real.log n)) := by
  obtain ⟨C,hC⟩ := h
  have ha := Trace.cost_sum (M:=1) zero_le_one (a:=fun n => phase q n r)
    (fun n => (Weyl.unit_phase n r).le) d X
  refine Summable.of_norm_bounded (ha.mul_left C) fun n => ?_
  rw [norm_mul,Trace.cost,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
theorem block_zero (hd : ¬ d.Coprime base) (a : ℕ → ℂ) (Z : Weight) (X : ℝ) :
    block d a Z X = 0 := by
  unfold Trace.block
  refine (hasSum_zero.congr_fun (fun n => ?_)).tsum_eq
  have hz : ¬ (d^2*n).Coprime base := fun h => hd (h.coprime_dvd_left
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (dvd_mul_right _ _)))
  simp [Weyl.coeff,active,hz]
lemma parity_zero (hd : 0 < d) (hK : K=d*q) {a : ℕ} (ha : a ∈ units q)
    (hb : ¬ d.Coprime base) (F G : Weight) (X : ℝ) :
    parity K (entry K F X) (entry K G X) (d*a) = 0 := by
  subst K
  have hp := (mem_units.mp ha).2
  have hr := (mem_units.mp (opposite_units ha)).2
  rw [parity,opposite_scale hd.ne',Trace.entry_eq hd rfl hp,Trace.entry_eq hd rfl hr,
    Trace.entry_eq hd rfl hp,Trace.entry_eq hd rfl hr]
  simp [block_zero hb]
def column (d M q : ℕ) (T X : ℝ) (Z : Bool → Weight) (m : ℕ) :=
  Weyl.coeff d m * combine (conj (orient T (reverse M q m))) (fun p => Z p (X-Real.log m))
theorem parity_sum {Z : Bool → Weight} (hz : ∀ p, Moderate (Z p)) (hd : 0 < d)
    [NeZero q] (hc : q.Coprime M) (T X : ℝ) :
    HasSum (column d M q T (X-Real.log (d^2:ℕ)) Z)
      (parity (d*q) (entry (d*q) (Z false) X) (entry (d*q) (Z true) X)
        (d * address T M q)) := by
  let a := address T M q
  have ha := address_mem hc T
  have hp := (mem_units.mp ha).2
  have hr := (mem_units.mp (opposite_units ha)).2
  have hh (p : Bool) (r : ℕ) := (block_abs (hz p) (rep q r) d (X-Real.log (d^2:ℕ)) (q:=q)).hasSum
  rw [parity,opposite_scale hd.ne',Trace.entry_eq hd rfl hp,Trace.entry_eq hd rfl hr,
    Trace.entry_eq hd rfl hp,Trace.entry_eq hd rfl hr]
  refine ((((hh false a).add (hh false (opposite q a))).div_const 2).sub
    ((((hh true a).sub (hh true (opposite q a))).mul_left I).div_const 2)).congr_fun fun m => ?_
  unfold a column combine even odd
  rw [phase_rep_reverse ha,address_reverse hc]
  ring
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
variable {y : ℝ}
def point (K : ℕ) (y : ℝ) := 2*Real.log K + Real.log y
def height (d q : ℕ) (y : ℝ) := Real.log q - Real.log d - Real.log y
def scaled (d : ℕ) (y : ℝ) := (d:ℂ)*E (Real.log y/2)
def Frequency (L : ℕ) (T y : ℝ) := |T| = L*y
lemma scaled_shift (hd : 0 < d) (hq : 0 < q) (y : ℝ) :
    shift (d*q) (point (d*q) y) - Real.log (d^2:ℕ) = height d q y := by
  unfold shift point height
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow]
  push_cast;ring
lemma frequency_ne (hy : 0 < y) (he : Frequency L T y) (hl : 0 < L) : T ≠ 0 :=
  abs_pos.mp (he.symm ▸ (show (0:ℝ) < L*y by positivity))
lemma arg_eq (hy : 0 < y) (he : Frequency (d*M) T y)
    [NeZero q] [NeZero M] (hd : 0 < d) (hm : 0 < m) :
    argument M q m * |T| = 2*π*Real.exp (-(height d q y - Real.log m)) := by
  have hq := NeZero.pos q
  have hM := NeZero.pos M
  unfold Frequency at he
  rw [he,Nat.cast_mul,height,show -(Real.log q-Real.log d-Real.log y-Real.log m) =
    Real.log d+Real.log y+Real.log m-Real.log q by ring,Real.exp_sub,Real.exp_add,Real.exp_add,
    Real.exp_log (by positivity),Real.exp_log hy,Real.exp_log (by positivity),
    Real.exp_log (by positivity),argument,Additive.angle,Additive.frequency]
  field_simp
lemma E_log (hd : 0 < d) : E (Real.log d) = d := by
  rw [E,Real.exp_log (by positivity),ofReal_natCast]
lemma rad_log (hd : 0 < d) : rad d = E (Real.log d/2) := by
  rw [rad,E,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by positivity),mul_one_div]
lemma raw_log (m : ℕ) : raw m = E (-Real.log m/2) := by
  rw [raw,E,ofReal_exp,ofReal_div,ofReal_neg,ofReal_ofNat]
lemma scalar_eq (hd : 0 < d) [NeZero q] (y : ℝ) (m : ℕ) :
    rad (d*q)*raw m = scaled d y * E ((height d q y-Real.log m)/2) := by
  rw [rad_mul,rad_log hd,rad_log (NeZero.pos q),raw_log,scaled,← E_log hd,
    ← Weyl.E_add,← Weyl.E_add,← Weyl.E_add,← Weyl.E_add,height]
  congr 1;ring
lemma mode_zero {F : Weight} {Z : Bool → Weight} (h : Matches F Z) [NeZero K]
    (hk : base^2 ∣ K) (hd : 0 < d) (hK : K=d*q) (hc : q.Coprime M)
    (hb : ¬d.Coprime base) (T X : ℝ) : mode K (d*M) T F X = 0 := by
  have : NeZero q := ⟨(mul_ne_zero_iff.mp (hK.symm.trans_ne (NeZero.ne _))).2⟩
  rw [mode_eq h hk hd hK hc,parity_zero hd hK (address_mem hc T) hb,mul_zero,mul_zero]
theorem constant_zero {F : Weight} {Z : Bool → Weight} (h : Matches F Z) [NeZero K]
    (hk : base^2 ∣ K) (T X : ℝ) : mode K 0 T F X = 0 := by
  have hw := base_wide.trans ((dvd_pow_self base (by decide : (2:ℕ) ≠ 0)).trans hk)
  have hd : ¬K.Coprime base := by
    intro h
    exact (show ¬ Nat.Coprime 16 16 by decide) ((h.coprime_dvd_left hw).coprime_dvd_right base_wide)
  simpa using mode_zero h hk (NeZero.pos K) (Nat.mul_one K).symm
    (Nat.coprime_one_left 0) hd T X
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
variable {y : ℝ}
def terms (U d M : ℕ) [NeZero M] (T : ℝ) (G : Barnes.Family) (s : ℂ) (p : ℕ × ℕ) :=
  if U ∣ p.1 ∧ p.1.Coprime M then
    LSeries.term (fun _ => 1) (2*s) p.1 *
    (if p.2 = 0 then 0 else active d p.2 * pairValue M p.1 p.2 T G s) else 0
variable [NeZero U] [NeZero M]
lemma terms_eq (hh : 0 < h) (hi : i ∈ pieces) (hv : Profile h i T W G)
    (d : ℕ) (s : ℂ) (p : ℕ × ℕ) :
    terms U d M T G s p =
    @Additive.evaluation 0 (Trace.config hh hi 0) G (hv.frame hh hi 0) U M _ (active d) s p +
    @Additive.evaluation (π/2) (Trace.config hh hi (π/2)) G (hv.frame hh hi (π/2)) U M _
      (active d) s p := by
  obtain ⟨q,m⟩ := p
  rw [Additive.evaluation_eq (σ₀:=Trace.config hh hi 0) (T₀:=hv.frame hh hi 0),
    Additive.evaluation_eq (σ₀:=Trace.config hh hi (π/2)) (T₀:=hv.frame hh hi (π/2)),terms]
  dsimp only
  split
  · by_cases hz : m = 0
    · simp only [hz,ite_true,mul_zero,add_zero]
    simp only [ite_eq_right hz]
    rw [pairValue,integral_eq hh hi hv,integral_eq hh hi hv]
    have he : @Additive.mix 0 (Trace.config hh hi 0) G (hv.frame hh hi 0) (direct M q m) =
        even (direct M q m) := by
      unfold Additive.mix
      rw [ite_eq_left (show @Barnes.Shape.δ₀ 0 (Trace.config hh hi 0) = 0 from rfl)]
      rfl
    have ho : @Additive.mix (π/2) (Trace.config hh hi (π/2)) G
        (hv.frame hh hi (π/2)) (direct M q m) = sign T * odd (direct M q m) := by
      unfold Additive.mix
      rw [ite_eq_right (show @Barnes.Shape.δ₀ (π/2) (Trace.config hh hi (π/2)) ≠ 0 from
        (by positivity : π/2 ≠ (0:ℝ))),odd_eq,mul_div_assoc]
      rfl
    unfold direct at he ho ⊢
    rw [he,ho,argument]
    ring
  simp only [zero_mul,add_zero]
def Uniform (U h : ℕ) (i : Slot) (j : ℕ) (C : ℝ → ℝ) : Prop :=
  ∀ {T : ℝ} {W : ℂ → ℂ} {G : Barnes.Family}, Profile h i T W G →
    ∀ (d M : ℕ) [NeZero M], 0 < d → d.Coprime base →
      ∃ V : ℂ → ℂ, Additive.OnRegion (terms U d M T G) V ∧ ∀ S : ℝ, ∀ s : ℂ,
        Region s → ‖s‖ ≤ S → ‖V s‖ ≤ C S * ((d*M:ℕ):ℝ)^j
lemma enlarge {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) {i j : ℕ} (h : 1 ≤ X) :
    A*X^i + B*X^j ≤ (A+B)*X^(i+j) := by
  rw [add_mul]
  gcongr <;> omega
theorem uniform (hh : 0 < h) (hi : i ∈ pieces) (U : ℕ) [NeZero U] :
    ∃ (j : ℕ) (C : ℝ → ℝ), (∀ S, 0 ≤ C S) ∧ Uniform U h i j C := by
  obtain ⟨j,A,hA,ha⟩ := Additive.all_packets (Δ₀:=Δ₀) (σ₀:=Trace.config hh hi 0) U
  obtain ⟨k,B,hB,hb⟩ := Additive.all_packets (Δ₀:=Δ₀) (σ₀:=Trace.config hh hi (π/2)) U
  refine ⟨j+k,fun S => A S+B S,fun S => add_nonneg (hA S) (hB S),
    fun {T W G} hv d M _ hd hc => ?_⟩
  obtain ⟨P,hP,hp⟩ := ha (J:=G) (_T:=hv.frame hh hi 0) d M hd hc
  obtain ⟨Q,hQ,hq⟩ := hb (J:=G) (_T:=hv.frame hh hi (π/2)) d M hd hc
  refine ⟨fun s => P s+Q s,⟨fun s hs => (hP.diff _ hs).add (hQ.diff _ hs),?_⟩,?_⟩
  · intro σ hs
    exact ((hP.agree σ hs).add (hQ.agree σ hs)).congr_fun (fun p => terms_eq hh hi hv d σ p)
  intro S s hs hr
  have hl : (1:ℝ) ≤ (d*M:ℕ) := by exact_mod_cast (show 1 ≤ d*M from Nat.mul_pos hd (NeZero.pos M))
  exact (norm_add_le ..).trans ((add_le_add (hp S s hs hr) (hq S s hs hr)).trans
    (enlarge (hA S) (hB S) hl))
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Control
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
variable {y : ℝ}
variable {α : Type*}
structure Extension (f : ℝ → α → ℂ) (V : ℂ → ℂ) : Prop where
  diff : ∀ {s}, Region s → DifferentiableAt ℂ V s
  agree : ∀ {σ}, Initial σ → HasSum (f σ) (V σ)
abbrev Rows (α : Type*) := ℕ → ℕ → ℝ → ℝ → ℝ → α → ℂ
def Controlled (h : ℕ) (f : Rows α) :=
  ∃ (j : ℕ) (C : ℝ → ℝ), (∀ S, 0 ≤ C S) ∧
    ∀ {d M : ℕ} [NeZero M], 0 < d → d.Coprime base →
      ∀ {y T : ℝ}, 0 < y → Frequency (d*M) T y →
        ∃ V : ℂ → ℂ, Extension (f d M y T) V ∧ ∀ {S : ℝ} {s : ℂ}, Region s → ‖s‖ ≤ S →
          ‖V s‖ ≤ C S * ((d*M:ℕ):ℝ)^j * Trace.decayCost h T
variable {f g : Rows α}
theorem Controlled.add (hf : Controlled h f) (hg : Controlled h g) :
    Controlled h (fun d M y T σ p => f d M y T σ p + g d M y T σ p) := by
  obtain ⟨j,C,hC,hc⟩ := hf
  obtain ⟨k,B,hB,hb⟩ := hg
  refine ⟨j+k,fun S => C S+B S,fun S => add_nonneg (hC _) (hB _),
    fun {_ M} _ hd hcp {y T} hy ht => ?_⟩
  obtain ⟨P,hP,hp⟩ := hc hd hcp hy ht
  obtain ⟨Q,hQ,hq⟩ := hb hd hcp hy ht
  refine ⟨fun s => P s + Q s,⟨fun {_} hs => (hP.diff hs).add (hQ.diff hs),
    fun {_} hs => (hP.agree hs).add (hQ.agree hs)⟩,fun {S s} hs hr => ?_⟩
  apply (norm_add_le ..).trans
  apply (add_le_add (hp hs hr) (hq hs hr)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (enlarge (hC S) (hB S)
    (by exact_mod_cast (show 1 ≤ _*M from Nat.mul_pos hd (NeZero.pos M)))) (Trace.cost_pos _ _).le
theorem Controlled.sum {ι : Type*} (a : Finset ι) {F : ι → Rows α}
    (hf : ∀ i ∈ a, Controlled h (F i)) :
    Controlled h (fun d M y T σ p => ∑ i ∈ a, F i d M y T σ p) := by
  induction a using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => 0,fun _ => le_rfl,fun {_ _} _ _ _ {_ _} _ _ =>
      ⟨fun _ => 0,⟨fun _ => differentiableAt_const _,fun _ => by simp⟩,fun _ _ => by simp⟩⟩
  | @insert i a hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih (fun j hj => hf _ (mem_insert_of_mem hj)))
def leadCost (i : Slot) : ℝ := ‖Trace.decompCoeff i‖ * (2 * (2*π)^(i.1+5:ℕ))
lemma lead_cost_nn (i : Slot) : 0 ≤ leadCost i := by unfold leadCost;positivity
lemma lead_bound (i : Slot) (hs : Region s) :
    ‖Trace.decompCoeff i * lead i s‖ ≤ leadCost i := by
  rw [leadCost,lead,norm_mul,norm_mul,norm_ofNat,Trace.tp_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
  simp;linarith [hs.2]
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.One
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
variable {y : ℝ}
def one (U h : ℕ) (i : Slot) : Rows (ℕ × ℕ) := fun d M y T σ p =>
  if U ∣ p.1 ∧ p.1.Coprime M then
    let X := height d p.1 y - Real.log p.2
    LSeries.term (fun _ => 1) (2*σ) p.1 * (active d p.2 * (Trace.decompCoeff i * E (X/2) *
      combine (conj (orient T (reverse M p.1 p.2))) (part h i T σ X)))
  else 0
lemma one_eq (hh : 0 < h) (hi : i ∈ pieces) (hv : Profile h i T W G)
    (hd : 0 < d) [NeZero M] (hy : 0 < y) (ht : Frequency (d*M) T y)
    (hs : Initial σ) (U : ℕ) (p : ℕ × ℕ) :
    one U h i d M y T σ p =
      Trace.decompCoeff i * lead i σ * W σ * terms U d M T G σ p := by
  obtain ⟨q,m⟩ := p
  simp only [one,terms]
  split
  · next hp =>
      by_cases hq : q = 0
      · simp [hq]
      by_cases hm : m = 0
      · simp [hm,active,A_zero]
      have : NeZero q := ⟨hq⟩
      have hv' := frequency_ne hy ht (Nat.mul_pos hd (NeZero.pos M))
      have he := part_eq hh hi hv hs hp.2 hv' (Nat.pos_of_ne_zero hm)
        (arg_eq hy ht hd (Nat.pos_of_ne_zero hm))
      rw [ite_eq_right hm,mul_assoc (Trace.decompCoeff i),he]
      ring
  rw [mul_zero]
theorem controlled_one (hh : 0 < h) (hi : i ∈ pieces) (U : ℕ) [NeZero U] :
    Controlled h (one U h i) := by
  obtain ⟨j,C,hC,hc⟩ := uniform (Δ₀:=Δ₀) hh hi U
  obtain ⟨D,hD,hf⟩ := Trace.ready hh hi
  refine ⟨j,fun S => leadCost i * D S * C S,fun S =>
    mul_nonneg (mul_nonneg (lead_cost_nn _) (hD S)) (hC S),
    fun {d M} _ hd hb {y T} hy ht => ?_⟩
  obtain ⟨W,G,hW,hw⟩ := hf (frequency_ne hy ht (Nat.mul_pos hd (NeZero.pos M)))
  obtain ⟨V,hV,he⟩ := hc hW d M hd hb
  refine ⟨fun s => Trace.decompCoeff i * lead i s * W s * V s,
    ⟨fun {s} hs => ((((lead_diff i s).const_mul _).mul (hW.diff hs)).mul (hV.diff s hs)),
      fun {σ} hs => ((hV.agree σ hs).mul_left _).congr_fun (one_eq hh hi hW hd hy ht hs U)⟩,
    fun {S s} hs hr => ?_⟩
  have hm := mul_le_mul (lead_bound i hs) (hw hs hr) (norm_nonneg _) (lead_cost_nn _)
  rw [norm_mul,norm_mul]
  apply (mul_le_mul hm (he S s hs hr) (norm_nonneg _)
    (mul_nonneg (lead_cost_nn _) (mul_nonneg (hD _) (Trace.cost_pos _ _).le))).trans_eq
  ring
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Collect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
variable {y : ℝ}
def combined (U h : ℕ) : Rows (ℕ × ℕ) := fun d M y T σ p =>
  ∑ i ∈ pieces, one U h i d M y T σ p
theorem controlled_all (hh : 0 < h) (U : ℕ) [NeZero U] :
    Controlled h (combined U h) :=
  Controlled.sum pieces (F:=one U h) (fun _ hi => controlled_one hh hi U)
def branch (U h : ℕ) : Rows ℕ := fun d M y T σ q =>
  if U ∣ q ∧ q.Coprime M then
    LSeries.term (fun _ => 1) (2*σ) q *
      mode (d*q) (d*M) T (Trace.weight h T σ) (point (d*q) y)
  else 0
theorem sum_parts (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ) (T X : ℝ) (z : ℂ) :
    combine z (fun p => Trace.image (Trace.weight h T σ) p X) =
      ∑ i ∈ pieces, Trace.decompCoeff i * combine z (part h i T σ X) := by
  simp only [combine,image_parts hh hk hs,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring
lemma collected (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ)
    (hd : 0 < d) [NeZero q] (hp : U ∣ q ∧ q.Coprime M) (y T : ℝ) (m : ℕ) :
    scaled d y * combined U h d M y T σ (q,m) =
      LSeries.term (fun _ => 1) (2*σ) q * (rad (d*q) *
        column d M q T (height d q y) (Trace.image (Trace.weight h T σ)) m) := by
  simp only [combined,one,ite_eq_left hp,column,Weyl.coeff,sum_parts hh hk hs,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  linear_combination (LSeries.term (fun _ => 1) (2*σ) q * active d m * Trace.decompCoeff i *
    combine (conj (orient T (reverse M q m)))
      (part h i T σ (height d q y-Real.log m))) * (scalar_eq hd (q:=q) y m).symm
def branchFactor (d : ℕ) (y : ℝ) := data.ξ (-1) * scaled d y
theorem branch_sum (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ)
    (hd : 0 < d) (hU : base^2 ∣ U) (M q : ℕ) (y T : ℝ) :
    HasSum (fun m => branchFactor d y * combined U h d M y T σ (q,m))
      (branch U h d M y T σ q) := by
  rw [branch]
  split
  swap
  · next hp =>
      refine hasSum_zero.congr_fun (fun m => ?_)
      simp [combined,one,hp]
  next hp =>
    by_cases hq : q = 0
    · subst q
      simp [combined,one]
    have : NeZero q := ⟨hq⟩
    have : NeZero (d*q) := ⟨mul_ne_zero hd.ne' hq⟩
    have hb : base^2 ∣ d*q := (hU.trans hp.1).trans (dvd_mul_left ..)
    rw [mode_eq (Trace.test_matches hh hk hs T) hb hd rfl hp.2]
    have ha := parity_sum (fun p => image_moderate (Trace.transformed hh hk hs T) p)
      hd hp.2 T (shift (d*q) (point (d*q) y))
    rw [scaled_shift hd (Nat.pos_of_ne_zero hq)] at ha
    refine (((ha.mul_left (rad (d*q))).mul_left (data.ξ (-1))).mul_left _).congr_fun fun m => ?_
    rw [branchFactor,mul_assoc,collected hh hk hs hd hp,mul_left_comm]
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Layers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
variable {y : ℝ}
def full (h L : ℕ) (y T σ : ℝ) (K : ℕ) :=
  if base^2 ∣ K then LSeries.term (fun _ => 1) (2*σ) K *
    mode K L T (Trace.weight h T σ) (point K y)
  else 0
def layer (h L d : ℕ) (y T σ : ℝ) (K : ℕ) :=
  if K.gcd L = d then full h L y T σ K else 0
def parts (L : ℕ) := L.divisors.filter fun d => d.Coprime base
lemma layer_at (hd : 0 < d) (hc : d.Coprime base) (h M : ℕ) (y T σ : ℝ) (q : ℕ) :
    layer h (d*M) d y T σ (d*q) = (1/(d:ℂ)^(2*σ:ℂ)) * branch (base^2) h d M y T σ q := by
  have he : (d*q).gcd (d*M) = d ↔ q.Coprime M := by
    rw [Nat.gcd_mul_left,Nat.Coprime]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hd (h.trans (Nat.mul_one d).symm),fun h => by rw [h,mul_one]⟩
  have hb : base^2 ∣ d*q ↔ base^2 ∣ q :=
    ⟨(hc.symm.pow_left 2).dvd_of_dvd_mul_left,fun h => h.trans (dvd_mul_left ..)⟩
  simp only [layer,he,full,hb,branch]
  by_cases h₁ : q.Coprime M <;> by_cases h₂ : base^2 ∣ q <;> simp [h₁,h₂]
  by_cases hq : q = 0
  · simp [hq]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hd.ne' hq),LSeries.term_of_ne_zero hq,Nat.cast_mul,
    natCast_mul_natCast_cpow]
  ring
lemma layer_extends (hh : 0 < h) (hk : data.k = 2*h) (hd : 0 < d) (hc : d.Coprime base)
    (hv : Extension (combined (base^2) h d M y T) W) :
    Extension (layer h (d*M) d y T) (fun s => (1/(d:ℂ)^(2*s)) * (branchFactor d y * W s)) := by
  refine ⟨fun {s} hs => ?_,fun {σ} hs => ?_⟩
  · have hz : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hd' : Differentiable ℂ (fun s : ℂ => (d:ℂ)^(2*s)) :=
      (show Differentiable ℂ (fun s : ℂ => 2*s) by fun_prop).const_cpow (.inl hz)
    exact ((differentiableAt_const _).div (hd' _) (cpow_ne_zero_iff.mpr (.inl hz))).mul
      ((hv.diff hs).const_mul _)
  have hi : Function.Injective (d * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hd h
  apply (hi.hasSum_iff (fun K hn => ?_)).mp
  · have hp := ((hv.agree hs).mul_left (branchFactor d y)).prod_fiberwise
      (fun q => branch_sum hh hk hs hd (dvd_refl _) M q y T)
    exact (hp.mul_left _).congr_fun fun q => layer_at hd hc h M y T σ q
  have hz : K.gcd (d*M) ≠ d := by
    intro hh
    obtain ⟨q,hq⟩ := (hh ▸ Nat.gcd_dvd_left K (d*M) : d ∣ K)
    exact hn ⟨q,hq.symm⟩
  rw [layer,ite_eq_right hz]
lemma full_zero (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ)
    (hb : ¬ (K.gcd L).Coprime base) (y T : ℝ) : full h L y T σ K = 0 := by
  by_cases hz : K = 0
  · simp [hz,full]
  have : NeZero K := ⟨hz⟩
  rw [full]
  split
  swap
  · rfl
  next hK =>
    have hg := Nat.gcd_pos_of_pos_left L (Nat.pos_of_ne_zero hz)
    have he := (Nat.mul_div_cancel' (Nat.gcd_dvd_left K L)).symm
    have hp := mode_zero (Trace.test_matches hh hk hs T) hK hg he
      (Nat.coprime_div_gcd_div_gcd hg) hb T (point K y)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right K L)] at hp
    rw [hp,mul_zero]
lemma full_sum (hh : 0 < h) (hk : data.k = 2*h) (hs : Initial σ)
    (hL : 0 < L) (y T : ℝ) (K : ℕ) :
    full h L y T σ K = ∑ d ∈ parts L, layer h L d y T σ K := by
  by_cases hz : (K.gcd L).Coprime base
  · have hm : K.gcd L ∈ parts L := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_right _ _,hL.ne'⟩,hz⟩
    simp [layer,hm]
  rw [full_zero hh hk hs hz]
  simp only [layer,full_zero hh hk hs hz,ite_self,sum_const_zero]
end GLPrime.Eisen.Higher.Spectrum
end
end

-- Reciprocity.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Spectrum
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (liftWave lifted_norm)
open Weyl (E E_norm)
open Trace (entry block Weight Matches pieces Slot sign tp tp_ne tp_cast Profile)
open Barnes (Region Band Initial Rapid along along_re along_im)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {M K h U L : ℕ} {T V R D S X Y : ℝ} {i : Slot} {u : ℂ}
variable {G : Barnes.Family} {W : ℂ → ℂ} {σ : ℝ}
variable {y : ℝ}
lemma charge (hd : 0 < d) (hy : 0 < y) (hs : Region s) :
    ‖1/(d:ℂ)^(2*s)‖ * ‖branchFactor d y‖ ≤ d * Real.sqrt y := by
  have hz := data.ξ.unit_norm_eq_one isUnit_one.neg.unit
  have hl : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 ≤ (2*s).re := by simp;linarith [hs.1]
  rw [branchFactor,norm_mul,show ‖data.ξ (-1)‖=1 from hz,one_mul,scaled,norm_mul,
    E_norm,norm_natCast,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy,mul_one_div]
  apply mul_le_of_le_one_left (by positivity)
  rw [norm_div,norm_one,norm_natCast_cpow_of_pos hd,one_div]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hl hr)
lemma extension_sum {ι α : Type*} {V : ι → ℂ → ℂ} {f : ι → ℝ → α → ℂ}
    (a : Finset ι) (g : ℝ → α → ℂ)
    (hf : ∀ i ∈ a, Extension (f i) (V i))
    (he : ∀ {σ}, Initial σ → ∀ p, g σ p = ∑ i ∈ a, f i σ p) :
    Extension g (fun s => ∑ i ∈ a, V i s) := by
  refine ⟨fun {s} hs => DifferentiableAt.fun_sum fun i hi => (hf i hi).diff hs,
    fun {σ} hs => ?_⟩
  exact (hasSum_sum (s:=a) (fun i hi => (hf i hi).agree hs)).congr_fun (he hs)
def price (h j L : ℕ) (y T : ℝ) := (L:ℝ)^j * Real.sqrt y * Trace.decayCost h T
lemma price_nn (h j L : ℕ) (y T : ℝ) : 0 ≤ price h j L y T :=
  mul_nonneg (by positivity) (Trace.cost_pos _ _).le
theorem nonconstant (hh : 0 < h) (hk : data.k = 2*h) :
    ∃ (j : ℕ) (C : ℝ → ℝ), (∀ S, 0 ≤ C S) ∧
    ∀ {L : ℕ} {y T : ℝ}, 0 < L → 0 < y → Frequency L T y →
    ∃ W : ℂ → ℂ, Extension (full h L y T) W ∧
      ∀ {S : ℝ} {s : ℂ}, Region s → ‖s‖ ≤ S → ‖W s‖ ≤ C S * price h j L y T := by
  obtain ⟨j,C,hC,hc⟩ := controlled_all (Δ₀:=Δ₀) hh (base^2)
  refine ⟨j+2,C,hC,fun {L y T} hL hy ht => ?_⟩
  have hp (d : ℕ) (hd : d ∈ parts L) :
      ∃ V : ℂ → ℂ, Extension (layer h L d y T) V ∧
        ∀ {S : ℝ} {s : ℂ}, Region s → ‖s‖ ≤ S → ‖V s‖ ≤ C S * price h (j+1) L y T := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    obtain ⟨M,hM⟩ := Nat.dvd_of_mem_divisors ha
    have hd' := Nat.pos_of_mem_divisors ha
    subst L
    have : NeZero M := ⟨(mul_ne_zero_iff.mp hL.ne').2⟩
    obtain ⟨W,hW,hw⟩ := hc hd' hb hy ht
    refine ⟨_,layer_extends hh hk hd' hb hW,fun {S s} hs hr => ?_⟩
    rw [norm_mul,norm_mul,← mul_assoc]
    have hv : (d:ℝ) ≤ (d*M:ℕ) := by exact_mod_cast Nat.le_of_dvd hL (dvd_mul_right ..)
    apply (mul_le_mul ((charge hd' hy hs).trans
      (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _))) (hw hs hr)
        (norm_nonneg _) (by positivity)).trans_eq
    rw [price,pow_succ];ring
  choose! V hV hv using hp
  refine ⟨_,extension_sum (parts L) _ (f:=fun d => layer h L d y T) hV
    (fun {_} hs => full_sum hh hk hs hL y T),fun {S s} hs hr => ?_⟩
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun d hd => hv d hd hs hr).trans
  have hm : ((parts L).card:ℝ) ≤ L := by
    exact_mod_cast (card_filter_le _ _).trans (Nat.card_divisors_le_self L)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hm (mul_nonneg (hC _) (price_nn ..))).trans_eq
  rw [price,price,show j+2=j+1+1 by omega,pow_succ _ (j+1)]
  ring
theorem zero_frequency (hh : 0 < h) (hk : data.k = 2*h) (y T : ℝ) :
    Extension (full h 0 y T) (fun _ => 0) := by
  refine ⟨fun _ => differentiableAt_const _,fun {σ} hs =>
    hasSum_zero.congr_fun (fun K => ?_)⟩
  by_cases hz : K = 0
  · simp [hz,full]
  have : NeZero K := ⟨hz⟩
  rw [full]
  split
  next hK => rw [constant_zero (Trace.test_matches hh hk hs T) hK,mul_zero]
  rfl
end GLPrime.Eisen.Higher.Spectrum
end
end

end Ogp01AnglesTypicalProof
