import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book052Proportion
import Conjectures.Goldbach.Ogp01AnglesTypical.Book075Isolation
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Central.WBHalf
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Interval FourierTransform
set_option maxHeartbeats 3000000 in
def part (T : ℝ) (z : ℂ) := ∫ u : ℝ in (0 : ℝ)..T, (1 - (u : ℂ) / T) * Complex.exp (z * u)
set_option maxHeartbeats 3000000 in
lemma kernel_part {T : ℝ} (hT : 0 < T) (a y : ℝ) :
    kernel T a y = 2 * (part T (a + I * y)).re := by
  have hcut : ∫ ξ in (-T)..T, plane T a y ξ = ∫ ξ : ℝ, plane T a y ξ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ξ h
    have hle : T ≤ |ξ| := le_of_not_gt fun hh => h ⟨(abs_lt.mp hh).1, (abs_lt.mp hh).2.le⟩
    simp [plane, spike_out hT a ξ hle]
  have hpos : ∫ ξ in (0 : ℝ)..T, plane T a y ξ = part T (a + I * y) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [uIcc_of_le hT.le] at hξ
    have hnn : 0 ≤ 1 - ξ / T := sub_nonneg.mpr ((div_le_one hT).mpr hξ.2)
    simp only [plane, spike, tent, abs_of_nonneg hξ.1, max_eq_left hnn, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_exp]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hneg : ∫ ξ in (-T)..0, plane T a y ξ = conj (part T (a + I * y)) := by
    rw [← hpos]
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T) (plane T a y)
    simp only [neg_zero] at h
    rw [← h, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      ← integral_conj]
    simp_rw [plane_neg]
  unfold kernel
  rw [← hcut, ← intervalIntegral.integral_add_adjacent_intervals
    ((plane_cont T a y).intervalIntegrable (-T) 0) ((plane_cont T a y).intervalIntegrable 0 T),
    hneg, hpos, Complex.add_re, Complex.conj_re]
  ring
set_option maxHeartbeats 3000000 in
lemma part_zero {T : ℝ} (hT : 0 < T) : part T 0 = (T : ℂ) / 2 := by
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  unfold part
  simp only [zero_mul, Complex.exp_zero, mul_one]
  let f := fun x : ℝ => (x : ℂ) - (x : ℂ)^2 / (2*T)
  have hf : ∀ x : ℝ, HasDerivAt f (1 - (x : ℂ) / T) x := by
    intro x
    have h := (hasDerivAt_id' x).ofReal_comp
    convert h.sub ((h.pow 2).div_const (2 * (T : ℂ))) using 1
    simp
    <;> field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f]
  <;> field_simp
  <;> ring
set_option maxHeartbeats 3000000 in
lemma part_value {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ≠ 0) :
    part T z = (Complex.exp (z*T) - 1) / (T*z^2) - 1/z := by
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  let f := fun u : ℝ => (1 + ((T : ℂ) - u) * z) * Complex.exp (z * u)
  have hf : ∀ u : ℝ, HasDerivAt f
      (T * z ^ 2 * ((1 - (u : ℂ) / T) * Complex.exp (z * u))) u := by
    intro u
    have h := (hasDerivAt_id' u).ofReal_comp
    convert (((h.const_sub (T : ℂ)).mul_const z).const_add (1 : ℂ)).mul
      (h.const_mul z).cexp using 1
    simp
    <;> field_simp
    <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun u _ => hf u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h
  change T * z ^ 2 * part T z = _ at h
  simp only [f, sub_self, zero_mul, add_zero, one_mul, Complex.ofReal_zero, mul_zero,
    sub_zero, Complex.exp_zero, mul_one] at h
  field_simp
  linear_combination h
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WBDecay
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Interval FourierTransform
set_option maxHeartbeats 3000000 in
lemma kernel_bound {T : ℝ} (hT : 0 < T) (a y : ℝ) :
    |kernel T a y| * y ^ 2 ≤ 2 * ((Real.exp (a*T) + 1) / T + |a|) := by
  by_cases hy : y = 0
  · rw [hy]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  let z := (a : ℂ) + I * y
  have hz : z ≠ 0 := fun he => hy (by simpa [z] using congrArg Complex.im he)
  have hzs : ‖z‖ ^ 2 = a ^ 2 + y ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
  have hzre : (1 / z).re = a / (a ^ 2 + y ^ 2) := by
    rw [one_div, Complex.inv_re, normSq_eq_norm_sq, hzs]
    simp [z]
  have hfr : ‖(Complex.exp (z*T) - 1) / (T*z^2)‖ ≤
      ((Real.exp (a*T) + 1) / T) / (a^2 + y^2) := by
    rw [norm_div, norm_mul, norm_pow, hzs, Complex.norm_real, Real.norm_of_nonneg hT.le, div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (norm_sub_le _ _).trans (by simp [Complex.norm_exp, z])
  rw [kernel_part hT a y, part_value hT hz, Complex.sub_re, hzre,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  let A := (Complex.exp (z*T) - 1) / (T*z^2)
  have ha : |A.re - a / (a ^ 2 + y ^ 2)| ≤
      ((Real.exp (a*T) + 1) / T + |a|) / (a^2 + y^2) := by
    rw [add_div]
    refine (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hfr) ?_)
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + y ^ 2)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg a)) (abs_nonneg _)).trans
    ((le_div_iff₀ (by positivity : 0 < a ^ 2 + y ^ 2)).mp ha)) (by norm_num)
set_option maxHeartbeats 3000000 in
lemma kernel_decay {T : ℝ} (hT : 0 < T) (a : ℝ) : Decay (kernel T a) := by
  have hi : 0 ≤ ∫ ξ : ℝ, spike T a ξ := integral_nonneg (spike_nonneg T a)
  refine ⟨(∫ ξ : ℝ, spike T a ξ) + 2 * ((Real.exp (a*T) + 1) / T + |a|), by positivity, fun y => ?_⟩
  rw [le_div_iff₀ (by positivity), mul_add, mul_one]
  exact add_le_add (kernel_le hT a y) (kernel_bound hT a y)
set_option maxHeartbeats 3000000 in
lemma kernel_int {T : ℝ} (hT : 0 < T) (a : ℝ) : Integrable (kernel T a) := by
  obtain ⟨K, _, hbd⟩ := kernel_decay hT a
  refine (integrable_inv_one_add_sq.const_mul K).mono' (kernel_cont hT a).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv]
  exact hbd y
set_option maxHeartbeats 3000000 in
lemma kernel_at_zero {T : ℝ} (hT : 0 < T) : kernel T 0 0 = T := by
  rw [kernel_part hT]
  simp [part_zero hT]
  ring
set_option maxHeartbeats 3000000 in
lemma kernel_pos {T : ℝ} (hT : 0 < T) (y : ℝ) : 0 ≤ kernel T 0 y := by
  by_cases hy : y = 0
  · rw [hy, kernel_at_zero hT]; exact hT.le
  have hz : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy)
  rw [kernel_part hT, Complex.ofReal_zero, zero_add, part_value hT hz, Complex.sub_re]
  have hr : (1 / (I * y : ℂ)).re = 0 := by rw [one_div, Complex.inv_re]; simp
  rw [hr, sub_zero, mul_pow, I_sq, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
  apply mul_nonneg (by norm_num)
  rw [← neg_div_neg_eq]
  apply div_nonneg <;> apply neg_nonneg.mpr
  · apply sub_nonpos.mpr
    exact (Complex.re_le_norm _).trans (by simp [Complex.norm_exp])
  · exact mul_nonpos_of_nonneg_of_nonpos hT.le (neg_nonpos.mpr (sq_nonneg _))
set_option maxHeartbeats 3000000 in
lemma kernel_tail {T : ℝ} (hT : 1 ≤ T) (y : ℝ) : |kernel T 0 y| * y ^ 2 ≤ 4 := by
  have h := kernel_bound (by linarith : 0 < T) 0 y
  simp only [zero_mul, Real.exp_zero, abs_zero, add_zero] at h
  linarith [div_le_self (by norm_num : (0:ℝ) ≤ 1+1) hT]
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WBPoisson
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Interval FourierTransform
set_option maxHeartbeats 3000000 in
lemma integral_cx (f : ℝ → ℝ) : (∫ x : ℝ, (f x : ℂ)) = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
  simpa using (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := f))
set_option maxHeartbeats 3000000 in
lemma convolve {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (a x : ℝ) :
    (1 / Real.pi) * ∫ y : ℝ, kernel T a y * (c / (c ^ 2 + (y - x) ^ 2)) =
      kernel T (a-c) x := by
  let L := fun y : ℝ => c / (c ^ 2 + (y-x) ^ 2)
  have hc_int : Integrable L := integrable_lorentz hc x
  have hc_cont : Continuous L := continuous_lorentz hc x
  have hprod : Integrable (fun p : ℝ × ℝ => plane T a p.1 p.2 * (L p.1 : ℂ))
      (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ => plane T a p.1 p.2 * (L p.1 : ℂ)) :=
      (((Complex.continuous_ofReal.comp ((spike_cont T a).comp continuous_snd)).mul
        (by fun_prop))).mul (Complex.continuous_ofReal.comp (hc_cont.comp continuous_fst))
    refine (hc_int.mul_prod (spike_int hT a)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, plane_norm, Complex.norm_real,
      Real.norm_of_nonneg (by unfold L; positivity : 0 ≤ L p.1), mul_comm]
  have hinner (ξ : ℝ) :
      (1 / (Real.pi : ℂ)) * ∫ y : ℝ, plane T a y ξ * (L y : ℂ) =
      plane T (a-c) x ξ := by
    have hp : (fun y : ℝ => plane T a y ξ * (L y : ℂ)) =
        fun y => (spike T a ξ : ℂ) * ((L y : ℂ) * Complex.exp (I * ξ * y)) := by
      ext y; unfold plane; ring
    rw [hp, MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm (1 / (Real.pi : ℂ)), mul_assoc]
    dsimp only [L]
    rw [cauchy_fourier hc x ξ, show Complex.exp (I * ξ * x - (c * |ξ| : ℂ)) =
        (Real.exp (-c * |ξ|) : ℂ) * Complex.exp (I * ξ * x) by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
        ← mul_assoc, ← Complex.ofReal_mul]
    unfold plane spike
    rw [mul_right_comm (Real.exp _), ← Real.exp_add, show a * |ξ| + -c * |ξ| = (a-c)*|ξ| by ring]
  apply Complex.ofReal_injective
  change (((1 / Real.pi) * ∫ y : ℝ, kernel T a y * L y : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, ← integral_cx,
    kernel_integral]
  simp_rw [Complex.ofReal_mul, kernel_integral, ← MeasureTheory.integral_mul_const]
  rw [MeasureTheory.integral_integral_swap hprod, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall hinner)
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WBFourier
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Interval FourierTransform
set_option maxHeartbeats 3000000 in
def signal (T a w : ℝ) : ℂ := ((2 * Real.pi * spike T a (2 * Real.pi * w) : ℝ) : ℂ)
set_option maxHeartbeats 3000000 in
lemma signal_cont (T a : ℝ) : Continuous (signal T a) :=
  Complex.continuous_ofReal.comp (continuous_const.mul
    ((spike_cont T a).comp (continuous_const.mul continuous_id)))
set_option maxHeartbeats 3000000 in
lemma signal_int {T : ℝ} (hT : 0 < T) (a : ℝ) : Integrable (signal T a) :=
  Complex.ofRealCLM.integrable_comp
    (((spike_int hT a).comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).const_mul _)
set_option maxHeartbeats 3000000 in
lemma signal_fourier (T a y : ℝ) : 𝓕 (signal T a) y = (kernel T a y : ℂ) := by
  rw [Real.fourier_eq]
  have hch := Measure.integral_comp_mul_left (g := plane T a y) (-(2 * Real.pi))
  rw [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
    Complex.real_smul, Complex.ofReal_inv] at hch
  have hch' := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hch
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))] at hch'
  rw [kernel_integral, ← hch', ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [signal, plane]
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
    mul_comm, Complex.ofReal_mul, mul_assoc, neg_mul (2 * Real.pi) w]
  simp only [spike, tent, abs_neg]
  congr 3
  push_cast
  ring
set_option maxHeartbeats 3000000 in
lemma kernel_fourier {T : ℝ} (hT : 0 < T) (a ξ : ℝ) :
    ∫ y : ℝ, (kernel T a y : ℂ) * Complex.exp (-I * ξ * y) =
      ((2 * Real.pi * spike T a ξ : ℝ) : ℂ) := by
  have hfour_int : Integrable (𝓕 (signal T a)) := by
    have hfun : 𝓕 (signal T a) = fun y => (kernel T a y : ℂ) := funext (signal_fourier T a)
    rw [hfun]
    exact Complex.ofRealCLM.integrable_comp (kernel_int hT a)
  have hinv := (signal_cont T a).fourierInv_fourier_eq (signal_int hT a) hfour_int
  have h1 := congrFun hinv (-(ξ / (2 * Real.pi)))
  have harg : 2 * Real.pi * (-(ξ / (2 * Real.pi))) = -ξ := by field_simp [Real.pi_ne_zero]
  have hfval : signal T a (-(ξ / (2 * Real.pi))) = ((2 * Real.pi * spike T a ξ : ℝ) : ℂ) := by
    simp only [signal, harg, spike, tent, abs_neg]
  rw [Real.fourierInv_eq, hfval] at h1
  rw [← h1]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [signal_fourier, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    RCLike.inner_apply, conj_trivial, mul_comm]
  congr 1
  congr 1
  have hmul : 2 * Real.pi * (-(ξ / (2 * Real.pi)) * y) = -(ξ * y) := by
    field_simp [Real.pi_ne_zero]
  rw [hmul]
  push_cast
  ring
set_option maxHeartbeats 3000000 in
lemma kernel_mass {T : ℝ} (hT : 0 < T) (a : ℝ) : (∫ y : ℝ, kernel T a y) = 2 * Real.pi := by
  have h := kernel_fourier hT a 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, integral_cx] at h
  simpa [spike, tent] using Complex.ofReal_injective h
set_option maxHeartbeats 3000000 in
def triangle {T : ℝ} (hT : 0 < T) : Test where
  W := kernel T 1
  g := kernel T 0
  phi ξ := 2 * Real.pi * tent T ξ
  Wcont := kernel_cont hT 1
  gcont := kernel_cont hT 0
  Wint := kernel_int hT 1
  gint := kernel_int hT 0
  Wdecay := kernel_decay hT 1
  gdecay := kernel_decay hT 0
  Wmass := kernel_mass hT 1
  gmass := kernel_mass hT 0
  poisson x := by simpa using convolve hT zero_lt_one 1 x
  shift := by
    intro c hc
    have h := convolve hT (show 0 < c+1 by linarith) 1 0
    rw [show 1-(c+1) = 0-c by ring, ← convolve hT hc 0 0] at h
    simpa using h
  fw ξ := by
    rw [kernel_fourier hT]
    simp only [spike, one_mul]
    congr 1
    ring
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WADigamma
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Topology BigOperators Interval Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma integrable_times (W : ℝ → ℝ) (hC : Continuous W) (hD : Decay W) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => W y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) := by
  obtain ⟨K, hK, hbdW⟩ := hD
  have hseries_eq : ∀ y : ℝ,
      (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re =
        -Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2) +
          ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)) := by
    intro y
    have h1 := digamma_re_hasSum (a := c / 2) (y := y / 2) (by positivity)
    have harg : ((c / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I = (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 := by
      apply Complex.ext <;> simp
    rw [harg] at h1
    have hterm : ∀ n : ℕ,
        1 / ((n : ℝ) + 1) - (c / 2 + n + 1) / ((c / 2 + n + 1) ^ 2 + (y / 2) ^ 2) =
        1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2) := fun n => by
      have hd1 : (c / 2 + n + 1) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : (2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2 ≠ 0 := by positivity
      congr 1; field_simp [hd1, hd2]; ring
    have h0 : (c / 2) / ((c / 2) ^ 2 + (y / 2) ^ 2) = 2 * c / (c ^ 2 + y ^ 2) := by
      have hd1 : (c / 2) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]
    have hts := h1.tsum_eq
    simp_rw [hterm] at hts
    rw [h0] at hts
    linarith
  have hsum_bd : ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ y : ℝ,
      |(Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re| ≤ C1 + C2 * Real.sqrt |y| := by
    have hs1 : Summable (fun n : ℕ => c / (2 * ((n : ℝ) + 1) ^ 2)) := by
      have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
      have hsh := (summable_nat_add_iff 1).mpr h
      refine (hsh.mul_left (c / 2)).congr fun n => ?_
      push_cast; rw [Real.rpow_two]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    have hs2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
      have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
      have hsh := (summable_nat_add_iff 1).mpr h
      refine hsh.congr fun n => ?_
      push_cast; rw [one_div]
    have hs1_nn : 0 ≤ ∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2) := tsum_nonneg fun _ => by positivity
    refine ⟨|Real.eulerMascheroniConstant| + 2 / c + ∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2),
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ),
      by positivity,
      tsum_nonneg (fun _ => by positivity), fun y => ?_⟩
    rw [hseries_eq y]
    have htsum_le : |∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2))| ≤
        (∑' n : ℕ, c / (2 * ((n : ℝ) + 1) ^ 2)) +
          (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) * Real.sqrt |y| := by
      have hdom : Summable (fun n : ℕ => c / (2 * ((n : ℝ) + 1) ^ 2) + Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
        hs1.add ((hs2.mul_left (Real.sqrt |y|)).congr fun n => by ring)
      have hsf : Summable (fun n : ℕ => ‖1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by rw [Real.norm_eq_abs]; exact digamma_series_term_bound hc n y) hdom
      have hle := (norm_tsum_le_tsum_norm hsf).trans
        (hsf.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact digamma_series_term_bound hc n y) hdom)
      rw [Real.norm_eq_abs] at hle
      refine hle.trans_eq ?_
      rw [hs1.tsum_add ((hs2.mul_left (Real.sqrt |y|)).congr fun n => by ring)]
      congr 1
      have hpull : (fun n : ℕ => Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) =
          fun n : ℕ => Real.sqrt |y| * ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by ext n; ring
      rw [hpull, tsum_mul_left, mul_comm]
    have h0 : |2 * c / (c ^ 2 + y ^ 2)| ≤ 2 / c := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hc]
      nlinarith [sq_nonneg y]
    have ht1 := abs_add_le (-Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2))
      (∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)))
    have ht2 := abs_sub (-Real.eulerMascheroniConstant) (2 * c / (c ^ 2 + y ^ 2))
    rw [abs_neg] at ht2
    linarith
  obtain ⟨C1, C2, hC1, hC2, hdig_bd⟩ := hsum_bd
  have hcont_dig : Continuous (fun y : ℝ => (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) := by
    have hline : Continuous (fun y : ℝ => (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2) := by fun_prop
    have hmem : ∀ y : ℝ, (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 ∈
        Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.rightHalfPlane := fun y => by
      rw [Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.mem_rightHalfPlane_iff]
      simp; linarith
    have hc' : Continuous (fun y : ℝ => Complex.digamma ((((c : ℝ) : ℂ) + (y : ℂ) * I) / 2)) :=
      Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.analyticOnNhd_digamma.continuousOn.comp_continuous
        hline hmem
    exact Complex.continuous_re.comp hc'
  have hdom : Integrable (fun y : ℝ => K * C1 * (1 + y ^ 2)⁻¹ + K * C2 * (Real.sqrt |y| / (1 + y ^ 2))) :=
    (integrable_inv_one_add_sq.const_mul (K * C1)).add
      (integrable_sqrt_abs_div_one_add_sq.const_mul (K * C2))
  refine hdom.mono' ((hC).mul hcont_dig).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hW := hbdW y
  have hD := hdig_bd y
  calc |W y| * |(Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re|
      ≤ (K / (1 + y ^ 2)) * (C1 + C2 * Real.sqrt |y|) :=
        mul_le_mul hW hD (abs_nonneg _) (by positivity)
    _ = K * C1 * (1 + y ^ 2)⁻¹ + K * C2 * (Real.sqrt |y| / (1 + y ^ 2)) := by ring
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WBArch
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Interval FourierTransform
set_option maxHeartbeats 3000000 in
def archConstant := (1 / (2 * Real.pi)) * (4 * (2 * Real.pi) +
  16 * ∫ y : ℝ, Real.sqrt |y| / (1 + y^2))
set_option maxHeartbeats 3000000 in
lemma digamma_upper {a : ℝ} (ha : a = 0 ∨ a = 1) (y : ℝ) :
    (Complex.digamma ((((1 / 2 + a : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re ≤
    2 * Real.sqrt |y| + 3 / 2 := by
  have h : Real.log ((|y| + 2) / 2) ≤ 2 * Real.sqrt |y| := by
    have hrt := Real.sqrt_nonneg |y|
    calc
      _ ≤ Real.log ((1 + Real.sqrt |y|)^2) :=
        Real.log_le_log (by positivity) (by nlinarith [Real.sq_sqrt (abs_nonneg y), abs_nonneg y])
      _ ≤ _ := by
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.sqrt |y|)]
  rcases ha with rfl | rfl
  · rw [show ((((1 / 2 + 0 : ℝ) : ℂ) + (y : ℂ) * I) / 2) = 1 / 4 + ((y / 2 : ℝ) : ℂ) * I by
      push_cast; ring]
    exact (re_digamma_one_quarter_le y).trans (add_le_add_left h _)
  · rw [show ((((1 / 2 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2) = 3 / 4 + ((y / 2 : ℝ) : ℂ) * I by
      push_cast; ring]
    exact (re_digamma_three_quarters_le y).trans (add_le_add_left h _)
set_option maxHeartbeats 3000000 in
lemma arch_le {T a : ℝ} (hT : 1 ≤ T) (ha : a = 0 ∨ a = 1) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, kernel T 0 t *
        (Complex.digamma ((((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * I) / 2)).re ≤ archConstant := by
  have ht : 0 < T := by linarith
  have hi := integrable_times (kernel T 0) (kernel_cont ht 0) (kernel_decay ht 0)
    (c := 1 / 2 + a) (by rcases ha with rfl|rfl <;> norm_num)
  have h1 := (kernel_int ht 0).const_mul (4 : ℝ)
  have h2 := integrable_sqrt_abs_div_one_add_sq.const_mul (16 : ℝ)
  unfold archConstant
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← kernel_mass ht 0, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add h1 h2]
  apply integral_mono hi (h1.add h2)
  intro y
  have hnn := kernel_pos ht y
  have hrt := Real.sqrt_nonneg |y|
  simp only [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (digamma_upper ha y) hnn).trans ?_
  by_cases h : |y| ≤ 1
  · have h' : Real.sqrt |y| ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; simpa
    have hh := mul_le_mul_of_nonneg_left h' hnn
    nlinarith [show 0 ≤ Real.sqrt |y| / (1 + y ^ 2) by positivity]
  · have h' : 1 ≤ y^2 := by nlinarith [sq_abs y]
    have htail := kernel_tail hT y
    rw [abs_of_nonneg hnn] at htail
    have hdiv : kernel T 0 y ≤ 8 / (1 + y^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have he := mul_le_mul_of_nonneg_right hdiv hrt
    rw [show 8 / (1 + y^2) * Real.sqrt |y| = 8 * (Real.sqrt |y| / (1 + y^2)) by ring] at he
    linarith
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WAGamma
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Topology BigOperators Interval Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma gamma_eq (F : Test) {c0 : ℝ} (hc0 : 0 < c0) :
    (1 / Real.pi) * ∫ y : ℝ, F.W y *
        ((Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, F.g t *
        (Complex.digamma (((c0 : ℝ) + (t : ℂ) * I) / 2)).re := by
  have hc1 : 0 < c0 + 1 := by linarith
  have hseries_eq : ∀ {c : ℝ}, 0 < c → ∀ y : ℝ,
      (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re =
        -Real.eulerMascheroniConstant - 2 * c / (c ^ 2 + y ^ 2) +
          ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)) := by
    intro c hc y
    have h1 := digamma_re_hasSum (a := c / 2) (y := y / 2) (by positivity)
    have harg : ((c / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I = (((c : ℝ) : ℂ) + (y : ℂ) * I) / 2 := by
      apply Complex.ext <;> simp
    rw [harg] at h1
    have hterm : ∀ n : ℕ,
        1 / ((n : ℝ) + 1) - (c / 2 + n + 1) / ((c / 2 + n + 1) ^ 2 + (y / 2) ^ 2) =
        1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2) := fun n => by
      have hd1 : (c / 2 + n + 1) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : (2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2 ≠ 0 := by positivity
      congr 1; field_simp [hd1, hd2]; ring
    have h0 : (c / 2) / ((c / 2) ^ 2 + (y / 2) ^ 2) = 2 * c / (c ^ 2 + y ^ 2) := by
      have hd1 : (c / 2) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
      have hd2 : c ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]
    have hts := h1.tsum_eq
    simp_rw [hterm] at hts
    rw [h0] at hts
    linarith
  have hfactor : (1 / Real.pi) * ∫ y : ℝ, F.W y *
        ((Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2) =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, F.W y *
        (Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re := by
    have hpull : (fun y : ℝ => F.W y *
        ((Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2)) =
        fun y => (1 / 2) * (F.W y *
          (Complex.digamma ((((c0 + 1 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re) := by
      ext y; ring
    rw [hpull, MeasureTheory.integral_const_mul]; ring
  rw [hfactor]
  congr 1
  have hswap : ∀ (F : ℝ → ℝ), Continuous F → Integrable F →
      Integrable (fun y : ℝ => |F y| * Real.sqrt |y|) →
      ∀ {c : ℝ}, 0 < c →
      Integrable (fun y : ℝ => F y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) →
      ∫ y : ℝ, F y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re =
        -Real.eulerMascheroniConstant * (∫ y : ℝ, F y) -
        2 * (∫ y : ℝ, F y * (c / (c ^ 2 + y ^ 2))) +
        ∑' n : ℕ, ((1 / ((n : ℝ) + 1)) * (∫ y : ℝ, F y) -
          2 * (∫ y : ℝ, F y * ((2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)))) := by
    intro F hFc hFi hFrt c hc hFdig
    have hFi_abs : Integrable (fun y : ℝ => |F y|) :=
      hFi.norm.congr (Eventually.of_forall fun _ => Real.norm_eq_abs _)
    have hL_int : ∀ {d : ℝ}, 0 < d → Integrable (fun y : ℝ => F y * (d / (d ^ 2 + y ^ 2))) := fun {d} hd =>
      (hFi.norm.const_mul (1 / d)).mono'
        (hFc.mul (by simpa using continuous_lorentz hd 0)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < d / (d ^ 2 + y ^ 2)), Real.norm_eq_abs]
          have hd_le : d / (d ^ 2 + y ^ 2) ≤ 1 / d := by
            rw [div_le_div_iff₀ (by positivity) hd]; nlinarith [sq_nonneg y]
          have := mul_le_mul_of_nonneg_left hd_le (abs_nonneg (F y))
          linarith [show |F y| * (1 / d) = 1 / d * |F y| by ring])
    let term : ℕ → ℝ → ℝ := fun n y =>
      F y * (1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2))
    have hterm_meas : ∀ n : ℕ, AEStronglyMeasurable (term n) volume := fun n =>
      (hFc.mul (continuous_const.sub (continuous_const.div
        (continuous_const.add (continuous_pow 2))
        fun y => (by positivity : (0 : ℝ) < (2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2).ne'))).aestronglyMeasurable
    have hterm_int : ∀ n : ℕ, Integrable (term n) := fun n => by
      have h1 := hFi.mul_const (1 / ((n : ℝ) + 1))
      have h2 := (hL_int (d := 2 * (n : ℝ) + 2 + c) (by positivity)).const_mul 2
      refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, term]; ring
    have hsum_lint : ∑' n : ℕ, ∫⁻ y : ℝ, ‖term n y‖ₑ ≠ ⊤ := by
      have hs1 : Summable (fun n : ℕ => (c / (2 * ((n : ℝ) + 1) ^ 2)) * ∫ y : ℝ, |F y|) := by
        have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
        refine (((summable_nat_add_iff 1).mpr h).mul_left (c / 2 * ∫ y : ℝ, |F y|)).congr fun n => ?_
        push_cast; rw [Real.rpow_two]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
      have hs2 : Summable (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) *
          ∫ y : ℝ, |F y| * Real.sqrt |y|) := by
        have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
        refine (((summable_nat_add_iff 1).mpr h).mul_right (∫ y : ℝ, |F y| * Real.sqrt |y|)).congr fun n => ?_
        push_cast; rw [one_div]
      have hdom_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖term n y‖) := by
        refine Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
          (fun n => ?_) (hs1.add hs2)
        have hmaj : Integrable (fun y : ℝ =>
            (c / (2 * ((n : ℝ) + 1) ^ 2)) * |F y| +
            ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) * (|F y| * Real.sqrt |y|)) :=
          (hFi_abs.const_mul _).add (hFrt.const_mul _)
        have hle := MeasureTheory.integral_mono (hterm_int n).norm hmaj fun y => by
          dsimp [term]
          rw [abs_mul]
          have hb := digamma_series_term_bound hc n y
          calc |F y| * |1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2)|
              ≤ |F y| * (c / (2 * ((n : ℝ) + 1) ^ 2) + Real.sqrt |y| / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = (c / (2 * ((n : ℝ) + 1) ^ 2)) * |F y| +
                  ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) * (|F y| * Real.sqrt |y|) := by ring
        refine hle.trans_eq ?_
        rw [MeasureTheory.integral_add (hFi_abs.const_mul _) (hFrt.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have heq_e : ∀ n : ℕ, ∫⁻ y : ℝ, ‖term n y‖ₑ = ENNReal.ofReal (∫ y : ℝ, ‖term n y‖) := fun n => by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)]
      simp_rw [heq_e]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hdom_sum]
      exact ENNReal.ofReal_ne_top
    have htsum_eq := MeasureTheory.integral_tsum hterm_meas hsum_lint
    have hrew_f : (fun y : ℝ => F y * (Complex.digamma (((c : ℝ) + (y : ℂ) * I) / 2)).re) =
        fun y => (-Real.eulerMascheroniConstant * F y - 2 * (F y * (c / (c ^ 2 + y ^ 2)))) +
          ∑' n : ℕ, term n y := by
      ext y
      rw [hseries_eq hc y, mul_add, mul_sub, ← tsum_mul_left]
      dsimp [term]; ring
    have hpart1 : Integrable (fun y : ℝ => -Real.eulerMascheroniConstant * F y -
        2 * (F y * (c / (c ^ 2 + y ^ 2)))) :=
      (hFi.const_mul (-Real.eulerMascheroniConstant)).sub ((hL_int hc).const_mul 2)
    have hpart2 : Integrable (fun y : ℝ => ∑' n : ℕ, term n y) :=
      (hFdig.sub hpart1).congr (Eventually.of_forall fun y => by
        have hy := congrFun hrew_f y
        dsimp only [Pi.sub_apply]
        linarith)
    rw [hrew_f, MeasureTheory.integral_add hpart1 hpart2,
      MeasureTheory.integral_sub (hFi.const_mul _) ((hL_int hc).const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, htsum_eq]
    congr 1
    refine tsum_congr fun n => ?_
    have h1 := hFi.const_mul (1 / ((n : ℝ) + 1))
    have h2 := (hL_int (d := 2 * (n : ℝ) + 2 + c) (by positivity)).const_mul 2
    have hsp : term n = fun y => (1 / ((n : ℝ) + 1)) * F y -
        2 * (F y * ((2 * (n : ℝ) + 2 + c) / ((2 * (n : ℝ) + 2 + c) ^ 2 + y ^ 2))) := by
      ext y; dsimp [term]; ring
    rw [hsp, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  have hW_rt : Integrable (fun y : ℝ => |F.W y| * Real.sqrt |y|) := by
    obtain ⟨K, hK, hbd⟩ := F.Wdecay
    refine (integrable_sqrt_abs_div_one_add_sq.const_mul K).mono'
      ((F.Wcont).abs.mul (Real.continuous_sqrt.comp continuous_abs)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    calc |F.W y| * Real.sqrt |y| ≤ (K / (1 + y ^ 2)) * Real.sqrt |y| :=
          mul_le_mul_of_nonneg_right (hbd y) (Real.sqrt_nonneg _)
      _ = K * (Real.sqrt |y| / (1 + y ^ 2)) := by ring
  have hG_rt : Integrable (fun y : ℝ => |F.g y| * Real.sqrt |y|) := by
    obtain ⟨K, hK, hbd⟩ := F.gdecay
    refine (integrable_sqrt_abs_div_one_add_sq.const_mul K).mono'
      ((F.gcont).abs.mul (Real.continuous_sqrt.comp continuous_abs)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    calc |F.g y| * Real.sqrt |y| ≤ (K / (1 + y ^ 2)) * Real.sqrt |y| :=
          mul_le_mul_of_nonneg_right (hbd y) (Real.sqrt_nonneg _)
      _ = K * (Real.sqrt |y| / (1 + y ^ 2)) := by ring
  rw [hswap (F.W) (F.Wcont) (F.Wint) hW_rt hc1
      (integrable_times F.W F.Wcont F.Wdecay hc1),
    hswap (F.g) (F.gcont) (F.gint) hG_rt hc0
      (integrable_times F.g F.gcont F.gdecay hc0),
    F.Wmass, F.gmass]
  have hp0 : ∫ y : ℝ, F.W y * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) =
      ∫ t : ℝ, F.g t * (c0 / (c0 ^ 2 + t ^ 2)) := by
    have h := F.shift hc0
    exact mul_left_cancel₀ (by positivity : (1 / Real.pi) ≠ 0) h
  have hpn : ∀ n : ℕ,
      ∫ y : ℝ, F.W y * ((2 * (n : ℝ) + 2 + (c0 + 1)) / ((2 * (n : ℝ) + 2 + (c0 + 1)) ^ 2 + y ^ 2)) =
      ∫ t : ℝ, F.g t * ((2 * (n : ℝ) + 2 + c0) / ((2 * (n : ℝ) + 2 + c0) ^ 2 + t ^ 2)) := fun n => by
    have h := F.shift (c0 := 2 * (n : ℝ) + 2 + c0) (by positivity)
    rw [show 2 * (n : ℝ) + 2 + c0 + 1 = 2 * (n : ℝ) + 2 + (c0 + 1) by ring] at h
    exact mul_left_cancel₀ (by positivity : (1 / Real.pi) ≠ 0) h
  rw [hp0]
  simp_rw [hpn]
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WAFormula
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Topology BigOperators Interval Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
lemma explicit_formula (F : Test)
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    let point := fun (u y : ℝ) => ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * I
    let M := fun (γ : ℝ) => (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let aPar : ℝ := if χ (-1 : ZMod q) = 1 then 0 else 1
    Summable (fun γ : ℝ => (M γ : ℝ) * |F.g γ|) ∧
    (∑' γ : ℝ, (M γ : ℝ) * F.g γ) =
      -(1 / Real.pi) * (∑' n : ℕ,
        (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
          F.phi (Real.log (n : ℝ))) +
      (Real.log ((q : ℝ) / Real.pi) / (2 * Real.pi)) * (2 * Real.pi) +
      (1 / (2 * Real.pi)) * ∫ t : ℝ, F.g t *
        (Complex.digamma ((((1 / 2 + aPar : ℝ) : ℂ) + (t : ℂ) * I) / 2)).re := by
  classical
  intro point M aPar
  have hhad := fun y : ℝ =>
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity hGRH q hq χ hχ 1 y zero_lt_one
  have hZ0 : Summable (fun γ : ℝ => (M γ : ℝ) * (1 / (1 + γ ^ 2))) := by
    have h := (hhad 0).2.2.1
    refine h.congr fun γ => ?_
    simp [M, point]; ring
  have hZ_sum_eq : ∀ y : ℝ,
      (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2))) =
        (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
        Real.log ((q : ℝ) / Real.pi) / 2 +
        (Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2 := by
    intro y
    have h := (hhad y).2.2.2
    have hlhs : (∑' γ : ℝ, (M γ : ℝ) * 1 / (1 ^ 2 + (y - γ) ^ 2)) =
        ∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2)) :=
      tsum_congr fun γ => by ring
    have harg : (point 1 y + if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1) / 2 =
        ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) := by
      dsimp [point, aPar]
      split_ifs
      · apply Complex.ext
        · simp; norm_num
        · simp
      · apply Complex.ext
        · simp; norm_num
        · simp
    have hdig : deriv Complex.Gamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) /
        Complex.Gamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) =
        Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2) := by
      rw [Complex.digamma_def, logDeriv_apply]
    change (∑' γ : ℝ, (M γ : ℝ) * 1 / (1 ^ 2 + (y - γ) ^ 2)) =
      (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
      Real.log ((q : ℝ) / Real.pi) / 2 +
      (deriv Complex.Gamma ((point 1 y + if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1) / 2) /
        Complex.Gamma ((point 1 y + if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1) / 2)).re / 2 at h
    rw [← hlhs, h, harg, hdig]
  obtain ⟨Kg, hKg, hg_bd⟩ := F.gdecay
  have hMg_sum : Summable (fun γ : ℝ => (M γ : ℝ) * |F.g γ|) :=
    Summable.of_nonneg_of_le (fun γ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (fun γ => by
        have := mul_le_mul_of_nonneg_left (hg_bd γ) (Nat.cast_nonneg (α := ℝ) (M γ))
        linarith [show (M γ : ℝ) * (Kg / (1 + γ ^ 2)) = Kg * ((M γ : ℝ) * (1 / (1 + γ ^ 2))) by ring])
      (hZ0.mul_left Kg)
  refine ⟨hMg_sum, ?_⟩
  have hsupp_cnt : (Function.support (fun γ : ℝ => (M γ : ℝ))).Countable := by
    have hsub : Function.support (fun γ : ℝ => (M γ : ℝ)) ⊆
        Function.support (fun γ : ℝ => (M γ : ℝ) * (1 / (1 + γ ^ 2))) := by
      intro γ hγ
      simp only [Function.mem_support] at hγ ⊢
      exact mul_ne_zero hγ (by positivity)
    exact hZ0.countable_support.mono hsub
  have : Countable (Function.support (fun γ : ℝ => (M γ : ℝ))) := hsupp_cnt.to_subtype
  obtain ⟨KW, hKW, hbdW⟩ := F.Wdecay
  have hzero_swap :
      (1 / Real.pi) * ∫ y : ℝ, F.W y * (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2))) =
        ∑' γ : ℝ, (M γ : ℝ) * F.g γ := by
    let S := Function.support (fun γ : ℝ => (M γ : ℝ))
    let fz : S → ℝ → ℝ := fun γ y => F.W y * ((M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)))
    have hfz_meas : ∀ γ : S, AEStronglyMeasurable (fz γ) volume := fun γ =>
      ((F.Wcont).mul
        (continuous_const.mul (by simpa [one_pow] using continuous_lorentz zero_lt_one γ.1))).aestronglyMeasurable
    have hconv_lorentz : ∀ γ : ℝ,
        ∫ y : ℝ, (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2)) ≤ 8 * Real.pi / (1 + γ ^ 2) := fun γ => by
      have hdom : Integrable (fun y : ℝ =>
          (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹)) :=
        (integrable_inv_one_add_sq.add (integrable_inv_one_add_sq.comp_sub_right γ)).const_mul _
      have hint_l : Integrable (fun y : ℝ => (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))) :=
        hdom.mono' (Continuous.aestronglyMeasurable (by
          exact (continuous_const.div (continuous_const.add (continuous_pow 2))
              fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne').mul
            (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
              fun y => (by positivity : (0 : ℝ) < 1 + (y - γ) ^ 2).ne')))
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (by positivity)]
            have hcase : 1 + γ ^ 2 ≤ 4 * (1 + y ^ 2) ∨ 1 + γ ^ 2 ≤ 4 * (1 + (y - γ) ^ 2) := by
              by_cases hy : |γ| / 2 ≤ |y|
              · left; have : (|γ| / 2) ^ 2 ≤ |y| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg y]
                rw [div_pow, sq_abs, sq_abs] at this; linarith
              · right; have htri : |γ| / 2 ≤ |y - γ| := by
                  have := abs_sub_abs_le_abs_sub γ y
                  rw [abs_sub_comm] at this; linarith
                have : (|γ| / 2) ^ 2 ≤ |y - γ| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg (y - γ)]
                rw [div_pow, sq_abs, sq_abs] at this; linarith
            rcases hcase with h1 | h2
            · have ha : 1 / (1 + y ^ 2) ≤ 4 / (1 + γ ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              have hb : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
              have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
              calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
                  ≤ (4 / (1 + γ ^ 2)) * (1 / (1 + (y - γ) ^ 2)) :=
                    mul_le_mul_of_nonneg_right ha (by positivity)
                _ = (4 / (1 + γ ^ 2)) * (1 + (y - γ) ^ 2)⁻¹ := by rw [one_div]
                _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith
            · have ha : 1 / (1 + (y - γ) ^ 2) ≤ 4 / (1 + γ ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              have hb : 0 ≤ (1 + (y - γ) ^ 2)⁻¹ := by positivity
              have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
              calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
                  ≤ (1 / (1 + y ^ 2)) * (4 / (1 + γ ^ 2)) :=
                    mul_le_mul_of_nonneg_left ha (by positivity)
                _ = (4 / (1 + γ ^ 2)) * (1 + y ^ 2)⁻¹ := by rw [one_div, mul_comm]
                _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith)
      have hle := MeasureTheory.integral_mono hint_l hdom fun y => by
        have hcase : 1 + γ ^ 2 ≤ 4 * (1 + y ^ 2) ∨ 1 + γ ^ 2 ≤ 4 * (1 + (y - γ) ^ 2) := by
          by_cases hy : |γ| / 2 ≤ |y|
          · left; have : (|γ| / 2) ^ 2 ≤ |y| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg y]
            rw [div_pow, sq_abs, sq_abs] at this; linarith
          · right; have htri : |γ| / 2 ≤ |y - γ| := by
              have := abs_sub_abs_le_abs_sub γ y
              rw [abs_sub_comm] at this; linarith
            have : (|γ| / 2) ^ 2 ≤ |y - γ| ^ 2 := by nlinarith [abs_nonneg γ, abs_nonneg (y - γ)]
            rw [div_pow, sq_abs, sq_abs] at this; linarith
        rcases hcase with h1 | h2
        · have ha : 1 / (1 + y ^ 2) ≤ 4 / (1 + γ ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          have hb : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
          have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
          calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
              ≤ (4 / (1 + γ ^ 2)) * (1 / (1 + (y - γ) ^ 2)) :=
                mul_le_mul_of_nonneg_right ha (by positivity)
            _ = (4 / (1 + γ ^ 2)) * (1 + (y - γ) ^ 2)⁻¹ := by rw [one_div]
            _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith
        · have ha : 1 / (1 + (y - γ) ^ 2) ≤ 4 / (1 + γ ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          have hb : 0 ≤ (1 + (y - γ) ^ 2)⁻¹ := by positivity
          have hc' : 0 ≤ 4 / (1 + γ ^ 2) := by positivity
          calc (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ) ^ 2))
              ≤ (1 / (1 + y ^ 2)) * (4 / (1 + γ ^ 2)) :=
                mul_le_mul_of_nonneg_left ha (by positivity)
            _ = (4 / (1 + γ ^ 2)) * (1 + y ^ 2)⁻¹ := by rw [one_div, mul_comm]
            _ ≤ (4 / (1 + γ ^ 2)) * ((1 + y ^ 2)⁻¹ + (1 + (y - γ) ^ 2)⁻¹) := by nlinarith
      refine hle.trans_eq ?_
      have h1i : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq
      have h2i : Integrable (fun y : ℝ => (1 + (y - γ) ^ 2)⁻¹) := integrable_inv_one_add_sq.comp_sub_right γ
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add h1i h2i,
        MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => (1 + y ^ 2)⁻¹) γ,
        integral_univ_inv_one_add_sq]
      ring
    have hfz_int : ∀ γ : S, Integrable (fz γ) := fun γ =>
      ((integrable_lorentz zero_lt_one γ.1).const_mul (KW * (M γ.1 : ℝ))).mono' (hfz_meas γ)
        (Eventually.of_forall fun y => by
          dsimp [fz]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M γ.1)),
            abs_of_pos (by positivity : 0 < 1 / (1 + (y - γ.1) ^ 2))]
          have hW : |F.W y| ≤ KW := (hbdW y).trans (div_le_self hKW (by nlinarith [sq_nonneg y]))
          have hnn : 0 ≤ (M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)) := by positivity
          have := mul_le_mul_of_nonneg_right hW hnn
          simpa [one_pow, mul_assoc] using this)
    have hsum_lint : ∑' γ : S, ∫⁻ y : ℝ, ‖fz γ y‖ₑ ≠ ⊤ := by
      have hZ0_sub : Summable (fun γ : S => (8 * Real.pi * KW) * ((M γ.1 : ℝ) * (1 / (1 + γ.1 ^ 2)))) :=
        (hZ0.subtype (· ∈ S)).mul_left (8 * Real.pi * KW)
      have hdom_sum : Summable (fun γ : S => ∫ y : ℝ, ‖fz γ y‖) := by
        refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
          (fun γ => ?_) hZ0_sub
        have hdom_y : Integrable (fun y : ℝ =>
            (KW * (M γ.1 : ℝ)) * ((1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2)))) := by
          have h1 : Integrable (fun y : ℝ => 1 / (1 + (y - γ.1) ^ 2)) := by
            simpa [one_pow] using integrable_lorentz zero_lt_one γ.1
          exact (h1.const_mul (KW * (M γ.1 : ℝ))).mono'
            (Continuous.aestronglyMeasurable (by
              exact continuous_const.mul
                ((continuous_const.div (continuous_const.add (continuous_pow 2))
                    fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne').mul
                 (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
                    fun y => (by positivity : (0 : ℝ) < 1 + (y - γ.1) ^ 2).ne'))))
            (Eventually.of_forall fun y => by
              rw [Real.norm_of_nonneg (by positivity)]
              have hle1 : 1 / (1 + y ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg y]
              have hnn : 0 ≤ (KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2)) := by positivity
              calc (KW * (M γ.1 : ℝ)) * ((1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2)))
                  = ((KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2))) * (1 / (1 + y ^ 2)) := by ring
                _ ≤ ((KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2))) * 1 :=
                    mul_le_mul_of_nonneg_left hle1 hnn
                _ = (KW * (M γ.1 : ℝ)) * (1 / (1 + (y - γ.1) ^ 2)) := mul_one _)
        have hle := MeasureTheory.integral_mono (hfz_int γ).norm hdom_y fun y => by
          dsimp [fz]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M γ.1)),
            abs_of_pos (by positivity : 0 < 1 / (1 + (y - γ.1) ^ 2))]
          have := mul_le_mul_of_nonneg_right (hbdW y)
            (show 0 ≤ (M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)) by positivity)
          linarith [show (KW / (1 + y ^ 2)) * ((M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2))) =
            (KW * (M γ.1 : ℝ)) * ((1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2))) by ring]
        refine hle.trans ?_
        rw [MeasureTheory.integral_const_mul]
        calc (KW * (M γ.1 : ℝ)) * ∫ y : ℝ, (1 / (1 + y ^ 2)) * (1 / (1 + (y - γ.1) ^ 2))
            ≤ (KW * (M γ.1 : ℝ)) * (8 * Real.pi / (1 + γ.1 ^ 2)) :=
              mul_le_mul_of_nonneg_left (hconv_lorentz γ.1) (by positivity)
          _ = (8 * Real.pi * KW) * ((M γ.1 : ℝ) * (1 / (1 + γ.1 ^ 2))) := by ring
      have heq_e : ∀ γ : S, ∫⁻ y : ℝ, ‖fz γ y‖ₑ = ENNReal.ofReal (∫ y : ℝ, ‖fz γ y‖) := fun γ => by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hfz_int γ)]
      simp_rw [heq_e]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hdom_sum]
      exact ENNReal.ofReal_ne_top
    have hsw := MeasureTheory.integral_tsum hfz_meas hsum_lint
    have hlhs_eq : (fun y : ℝ => F.W y * (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2)))) =
        fun y => ∑' γ : S, fz γ y := by
      ext y
      rw [← tsum_mul_left, ← tsum_subtype_eq_of_support_subset (s := S) (fun γ hγ => by
        simp only [Function.mem_support] at hγ ⊢
        intro h0; apply hγ; simp [h0])]
    rw [hlhs_eq, hsw, ← tsum_mul_left]
    have hsub_rhs : (∑' γ : ℝ, (M γ : ℝ) * F.g γ) =
        ∑' γ : S, (M γ.1 : ℝ) * F.g γ.1 :=
      (tsum_subtype_eq_of_support_subset (s := S) (fun γ hγ => by
        simp only [Function.mem_support] at hγ ⊢
        intro h0; apply hγ; simp [h0])).symm
    rw [hsub_rhs]
    refine tsum_congr fun γ => ?_
    dsimp [fz]
    have hpull : (fun y : ℝ => F.W y * ((M γ.1 : ℝ) * (1 / (1 + (y - γ.1) ^ 2)))) =
        fun y => (M γ.1 : ℝ) * (F.W y * (1 / (1 + (y - γ.1) ^ 2))) := by ext y; ring
    rw [hpull, MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm (1 / Real.pi), mul_assoc,
      F.poisson γ.1]
  have hprime_swap :
      (1 / Real.pi) * ∫ y : ℝ, F.W y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re =
        -(1 / Real.pi) * ∑' n : ℕ,
          (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
            F.phi (Real.log (n : ℝ)) := by
    have hD_eq : ∀ y : ℝ,
        (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re =
          -(∑' n : ℕ, (LSeries.term ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
            (point 1 y) n).re) := by
      intro y
      have hre1 : 1 < (point 1 y).re := by simp [point]
      have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre1
      rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre1,
        ← DirichletCharacter.LFunction_eq_LSeries χ hre1] at h1
      have h2 : deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y) =
          -LSeries ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (point 1 y) := by
        rw [h1, neg_div, neg_neg]
      rw [h2, Complex.neg_re, LSeries]
      have hs := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre1
      have hre_sum := (Complex.reCLM.hasSum hs.hasSum).tsum_eq
      simp only [Complex.reCLM_apply] at hre_sum
      rw [hre_sum]
    have hLsum32 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
      have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
        (s := (3 / 2 : ℂ)) (by norm_num)).norm
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
      rcases n with _ | k
      · simp [LSeries.term]
      · have h1u : (1 : DirichletCharacter ℂ 1) ((k + 1 : ℕ) : ZMod 1) = 1 := by
          rw [Subsingleton.elim ((k + 1 : ℕ) : ZMod 1) 1, map_one]
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, h1u, one_mul,
          norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        simp
    let fp : ℕ → ℝ → ℝ := fun n y =>
      F.W y *
        (LSeries.term ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))
          (point 1 y) n).re
    have hfp_term_norm : ∀ n : ℕ, ∀ y : ℝ,
        ‖fp n y‖ ≤ |F.W y| * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
      intro n y
      dsimp [fp]
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases n with _ | k
      · simp [LSeries.term]
      · refine (Complex.abs_re_le_norm _).trans ?_
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        have hre_pt : (point 1 y).re = 3 / 2 := by simp [point]; norm_num
        rw [hre_pt]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))
          (by positivity)
    have hfp_meas : ∀ n : ℕ, AEStronglyMeasurable (fp n) volume := fun n => by
      dsimp [fp]
      rcases n with _ | k
      · simp [LSeries.term]; exact aestronglyMeasurable_const
      · have hcont : Continuous (fun y : ℝ =>
            LSeries.term ((fun m : ℕ => χ m) * fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
              (point 1 y) (k + 1)) := by
          simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply]
          have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          refine continuous_const.div ?_ (fun y => Complex.cpow_ne_zero_iff.mpr (.inl hne))
          exact Continuous.const_cpow (by unfold point; fun_prop) (.inl hne)
        exact ((F.Wcont).mul (Complex.continuous_re.comp hcont)).aestronglyMeasurable
    have hfp_int : ∀ n : ℕ, Integrable (fp n) := fun n =>
      ((F.Wint).norm.mul_const _).mono' (hfp_meas n)
        (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hfp_term_norm n y)
    have hsum_lint : ∑' n : ℕ, ∫⁻ y : ℝ, ‖fp n y‖ₑ ≠ ⊤ := by
      have hdom_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖fp n y‖) := by
        refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
          (fun n => ?_) (hLsum32.mul_left (∫ y : ℝ, |F.W y|))
        have hle := MeasureTheory.integral_mono (hfp_int n).norm
          ((F.Wint).norm.mul_const (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)))
          (fun y => by simpa [Real.norm_eq_abs] using hfp_term_norm n y)
        refine hle.trans_eq ?_
        rw [MeasureTheory.integral_mul_const]; rfl
      have heq_e : ∀ n : ℕ, ∫⁻ y : ℝ, ‖fp n y‖ₑ = ENNReal.ofReal (∫ y : ℝ, ‖fp n y‖) := fun n => by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hfp_int n)]
      simp_rw [heq_e]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hdom_sum]
      exact ENNReal.ofReal_ne_top
    have hsw := MeasureTheory.integral_tsum hfp_meas hsum_lint
    have hrew : (fun y : ℝ => F.W y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re) =
        fun y => -(∑' n : ℕ, fp n y) := by
      ext y; rw [hD_eq y, mul_neg, ← tsum_mul_left]
    rw [hrew, MeasureTheory.integral_neg, hsw, mul_neg, ← neg_mul]
    congr 1
    refine tsum_congr fun n => ?_
    rcases n with _ | k
    · simp [fp, LSeries.term]
    · have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      have hterm_eq : ∀ y : ℝ,
          fp (k + 1) y =
            ((χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
              (((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) : ℝ) : ℂ)) *
              ((F.W y : ℂ) * Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y))).re := by
        intro y
        dsimp [fp]
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply]
        have hcpow : (((k + 1 : ℕ) : ℂ) ^ (point 1 y))⁻¹ =
            ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y) := by
          rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hk1.le,
            Real.rpow_def_of_pos hk1, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; unfold point; push_cast; ring
        rw [div_eq_mul_inv, hcpow]
        have hpull : (F.W y : ℝ) * (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
            (((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y))).re =
            ((F.W y : ℂ) * (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
            (((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y)))).re := by
          rw [Complex.re_ofReal_mul]
        rw [hpull]
        congr 1; ring
      simp_rw [hterm_eq]
      have hint_cx : Integrable (fun y : ℝ =>
          (F.W y : ℂ) * Complex.exp (-I * Real.log ((k + 1 : ℕ) : ℝ) * y)) :=
        (F.Wint).norm.mono'
          ((Complex.continuous_ofReal.comp (F.Wcont)).mul (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [norm_mul, Complex.norm_real,
              show -I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * (y : ℂ) =
                ((-(Real.log ((k + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      have hcomm := Complex.reCLM.integral_comp_comm
        (hint_cx.const_mul (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
          ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)))
      simp only [Complex.reCLM_apply] at hcomm
      rw [hcomm, MeasureTheory.integral_const_mul, F.fw (Real.log ((k + 1 : ℕ) : ℝ)),
        abs_of_nonneg hlog_nn, Real.exp_log hk1]
      have hrat : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        calc ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ)
            = ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hk1 _ _).symm
          _ = ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
          _ = 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_neg hk1.le, ← one_div, ← Real.sqrt_eq_rpow]
      have hre_all : (χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
          ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((k + 1 : ℕ) : ℝ) * F.phi (Real.log ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ)).re =
          (ArithmeticFunction.vonMangoldt (k + 1) / Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            (χ ((k + 1 : ℕ) : ZMod q)).re * F.phi (Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hrew : χ ((k + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (k + 1) : ℂ) *
            ((((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            ((((k + 1 : ℕ) : ℝ) * F.phi (Real.log ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
            (((ArithmeticFunction.vonMangoldt (k + 1) *
              (((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ)) *
              F.phi (Real.log ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) * χ ((k + 1 : ℕ) : ZMod q) := by
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul, hrat]
        ring
      exact hre_all
  have hD_int : Integrable (fun y : ℝ =>
      F.W y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re) := by
    have hL32 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
      have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
        (s := (3 / 2 : ℂ)) (by norm_num)).norm
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
      rcases n with _ | k
      · simp [LSeries.term]
      · have h1u : (1 : DirichletCharacter ℂ 1) ((k + 1 : ℕ) : ZMod 1) = 1 := by
          rw [Subsingleton.elim ((k + 1 : ℕ) : ZMod 1) 1, map_one]
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, h1u, one_mul,
          norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        simp
    have hD_bd : ∀ y : ℝ,
        |(deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re| ≤
          ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) := fun y => by
      have hre1 : 1 < (point 1 y).re := by simp [point]
      have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre1
      rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre1,
        ← DirichletCharacter.LFunction_eq_LSeries χ hre1] at h1
      have h2 : deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y) =
          -LSeries ((fun k : ℕ => χ k) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (point 1 y) := by
        rw [h1, neg_div, neg_neg]
      rw [h2, Complex.neg_re, abs_neg]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [LSeries]
      have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre1).norm
      refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) hL32)
      rcases n with _ | k
      · simp [LSeries.term]
      · simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k)]
        have hre_pt : (point 1 y).re = 3 / 2 := by simp [point]; norm_num
        rw [hre_pt]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))
          (by positivity)
    have hχ1 : χ ≠ 1 := by
      intro he; have := hχ; rw [he, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at this; omega
    have hD_cont : Continuous (fun y : ℝ => (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re) := by
      have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
      have hL_ana : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun z _ => hL_diff.analyticAt z
      have hpt : Continuous (fun y : ℝ => point 1 y) := by unfold point; fun_prop
      have hnz : ∀ y : ℝ, χ.LFunction (point 1 y) ≠ 0 := fun y =>
        χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ1) (by simp [point])
      exact Complex.continuous_re.comp
        (((continuousOn_univ.mp hL_ana.deriv.continuousOn).comp hpt).div (hL_diff.continuous.comp hpt) hnz)
    refine ((F.Wint).norm.mul_const
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ))).mono'
      ((F.Wcont).mul hD_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hD_bd y) (abs_nonneg _)
  have hC_int : Integrable (fun y : ℝ => F.W y * (Real.log ((q : ℝ) / Real.pi) / 2)) :=
    (F.Wint).mul_const _
  have hG_int : Integrable (fun y : ℝ => F.W y *
      ((Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2)) := by
    have hc : (0 : ℝ) < 3 / 2 + aPar := by dsimp [aPar]; split_ifs <;> norm_num
    have hi := (integrable_times F.W F.Wcont F.Wdecay hc).mul_const (1 / 2)
    exact hi.congr (Eventually.of_forall fun y => by ring)
  have hDC_int : Integrable (fun y : ℝ =>
      F.W y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
      F.W y * (Real.log ((q : ℝ) / Real.pi) / 2)) := hD_int.add hC_int
  have hpt_eq : (fun y : ℝ => F.W y * (∑' γ : ℝ, (M γ : ℝ) * (1 / (1 + (y - γ) ^ 2)))) =
      fun y => (F.W y * (deriv χ.LFunction (point 1 y) / χ.LFunction (point 1 y)).re +
        F.W y * (Real.log ((q : ℝ) / Real.pi) / 2)) +
        F.W y * ((Complex.digamma ((((3 / 2 + aPar : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re / 2) := by
    ext y; rw [hZ_sum_eq y]; ring
  rw [← hzero_swap, hpt_eq, MeasureTheory.integral_add hDC_int hG_int,
    MeasureTheory.integral_add hD_int hC_int, mul_add, mul_add, hprime_swap,
    MeasureTheory.integral_mul_const, F.Wmass]
  have hc0_pos : (0 : ℝ) < 1 / 2 + aPar := by dsimp [aPar]; split_ifs <;> norm_num
  have hdig_sw := gamma_eq F hc0_pos
  have h32 : 1 / 2 + aPar + 1 = 3 / 2 + aPar := by ring
  rw [h32] at hdig_sw
  rw [hdig_sw]
  ring
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.WBCentre
section
namespace GLPrime.Eisen.Higher.TestFormula
open Complex Real MeasureTheory Filter Set AlpogeSameConductorSymZeroCountAux
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Interval FourierTransform
set_option maxHeartbeats 3000000 in
abbrev RH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2
set_option maxHeartbeats 3000000 in
def window (T : ℝ) := Finset.range (⌊Real.exp T⌋₊ + 1)
set_option maxHeartbeats 3000000 in
def weight (T : ℝ) (n : ℕ) := (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
    tent T (Real.log n)
set_option maxHeartbeats 3000000 in
lemma weight_nn (T : ℝ) (n : ℕ) : 0 ≤ weight T n :=
  mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (le_max_right _ _)
set_option maxHeartbeats 3000000 in
lemma window_mem {n : ℕ} {T : ℝ} : n ∈ window T ↔ (n : ℝ) ≤ Real.exp T := by
  rw [window, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (Real.exp_pos _).le]
set_option maxHeartbeats 3000000 in
lemma weight_zero {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : n ∉ window T) : weight T n = 0 := by
  rw [window_mem, not_le] at hn
  have hlog := (Real.lt_log_iff_exp_lt ((Real.exp_pos T).trans hn)).mpr hn
  have hge := (one_le_div hT).mpr (hlog.le.trans (le_abs_self _))
  simp [weight, tent, max_eq_right (sub_nonpos.mpr hge)]
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
set_option maxHeartbeats 3000000 in
def order : ℕ := (analyticOrderAt χ.completedLFunction (1/2 : ℂ)).toNat
set_option maxHeartbeats 3000000 in
def short (T : ℝ) : ℝ := ∑ n ∈ window T, weight T n * (χ n).re
set_option maxHeartbeats 3000000 in
lemma prime_side {T : ℝ} (hT : 0 < T) :
    -(1 / Real.pi) * (∑' n : ℕ,
        (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (χ n).re *
          (triangle hT).phi (Real.log (n : ℝ))) = -2 * short χ T := by
  rw [tsum_eq_sum (s := window T)]
  · unfold short
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [triangle, weight]
    field_simp [Real.pi_ne_zero]
  · intro n hn
    dsimp only [triangle]
    have h := weight_zero hT hn
    unfold weight at h
    linear_combination (χ n).re * 2 * Real.pi * h
set_option maxHeartbeats 3000000 in
lemma centre (hGRH : RH) (hq : 3 ≤ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T) :
    (order χ : ℝ) * T + 2 * short χ T ≤ Real.log q + archConstant := by
  have ht : 0 < T := by linarith
  let M := fun γ : ℝ => (analyticOrderAt χ.completedLFunction
    (((1 / 2 + 0 : ℝ) : ℂ) + (γ : ℂ) * I)).toNat
  let a : ℝ := if χ (-1 : ZMod q) = 1 then 0 else 1
  have ha : a = 0 ∨ a = 1 := by dsimp [a]; split_ifs <;> simp
  obtain ⟨hs, he⟩ := explicit_formula (triangle ht) hGRH hq hχ
  have hs' : Summable (fun γ : ℝ => (M γ : ℝ) * kernel T 0 γ) := by
    refine hs.congr fun γ => ?_
    exact congrArg ((M γ : ℝ) * ·) (abs_of_nonneg (kernel_pos ht γ))
  have hle := hs'.le_tsum 0 (fun y _ => mul_nonneg (Nat.cast_nonneg _) (kernel_pos ht _))
  have hz : M 0 = order χ := by simp [M, order]
  change (M 0 : ℝ) * kernel T 0 0 ≤ _ at hle
  rw [kernel_at_zero ht, hz] at hle
  rw [prime_side χ ht, div_mul_cancel₀ _ (by positivity),
    Real.log_div (by positivity) Real.pi_ne_zero] at he
  have hg := arch_le hT ha
  have hp := Real.log_nonneg (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
  exact le_trans (add_le_add_left (hle.trans_eq he) (2 * short χ T)) (by
    change -2 * short χ T + (Real.log q - Real.log Real.pi) + _ + 2 * short χ T ≤ _
    dsimp only [triangle, a] at *
    linarith)
end
end GLPrime.Eisen.Higher.TestFormula
end

-- Central.Product
section
namespace GLPrime.Eisen.Higher.Marked
open DirichletCharacter
noncomputable section
variable {f q : ℕ} (ψ : DirichletCharacter ℂ f) (χ : DirichletCharacter ℂ q)
def together : DirichletCharacter ℂ (q*f) :=
  changeLevel (dvd_mul_right q f) χ * changeLevel (dvd_mul_left f q) ψ
theorem together_apply (n : ℕ) :
    together ψ χ n = χ n * ψ n := General.combine_nat ψ χ n
theorem together_primitive [NeZero q] [NeZero f] (h : q.Coprime f)
    (hp : ψ.IsPrimitive) (hc : χ.IsPrimitive) : (together ψ χ).IsPrimitive :=
  Residual.primitive_prod h hc hp
end
end GLPrime.Eisen.Higher.Marked
end

-- Central.WCMertens
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
open Chebyshev
set_option maxHeartbeats 2000000 in
def packet (r : ℝ) := Nat.primesLE ⌊Real.exp r⌋₊
set_option maxHeartbeats 2000000 in
def income (r : ℝ) := ∑ p ∈ packet r, Real.log p / (p:ℝ)
set_option maxHeartbeats 2000000 in
lemma packet_mono : Monotone packet :=
  fun _ _ h => Nat.primesLE_mono (Nat.floor_mono (Real.exp_le_exp.mpr h))
set_option maxHeartbeats 2000000 in
lemma packet_theta (r : ℝ) : theta (Real.exp r) = ∑ p ∈ packet r, Real.log p := by
  rw [theta_eq_theta_coe_floor, theta_eq_sum_primesLE_log]; rfl
set_option maxHeartbeats 2000000 in
lemma income_step : ∀ᶠ r : ℝ in atTop, 11/20 ≤ income r - income (r-1) := by
  have ht := tendsto_theta_div_atTop.comp Real.tendsto_exp_atTop
  have hu := (tendsto_theta_div_atTop.comp
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-(1:ℝ)) tendsto_id))).mul_const
      (Real.exp (-1))
  have hc : 11/20 < 1 - 1*Real.exp (-1) := by
    rw [Real.exp_neg, one_mul]
    have h : (Real.exp 1)⁻¹ < 9/20 :=
      (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith [Real.exp_one_gt_d9])
    linarith
  filter_upwards [(ht.sub hu).eventually (lt_mem_nhds hc)] with r hr
  change _ < theta (Real.exp r) / Real.exp r -
    theta (Real.exp (r-1)) / Real.exp (r-1) * Real.exp (-1) at hr
  have he : theta (Real.exp (r-1)) / Real.exp (r-1) * Real.exp (-1) =
      theta (Real.exp (r-1)) / Real.exp r := by
    rw [sub_eq_add_neg, Real.exp_add]; field_simp
  have hsub := packet_mono (show r-1 ≤ r by linarith)
  rw [he,← sub_div,packet_theta,packet_theta,← sum_sdiff_eq_sub hsub,Finset.sum_div] at hr
  unfold income
  rw [← sum_sdiff_eq_sub hsub]
  apply hr.le.trans
  refine Finset.sum_le_sum fun p hp => ?_
  have h := levels_prop (r:=r) (d:=1) hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast h.1.pos
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hpos
    ((Real.log_le_iff_le_exp hpos).mp h.2.2)
set_option maxHeartbeats 2000000 in
lemma income_growth :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, 11/20 * (k:ℝ) ≤ income k + C := by
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually income_step)
  refine ⟨11/20 * (K:ℝ) - income K, eventually_atTop.2 ⟨K,?_⟩⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => linarith
  | succ k hk ih =>
    have h := hK (k+1) (by omega)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    push_cast
    linarith
set_option maxHeartbeats 2000000 in
lemma mertens (f : ℕ) : ∀ᶠ k : ℕ in atTop,
    10 * (k:ℝ) ≤ ∑ p ∈ packet (20*k) \ Nat.primesLE f, Real.log p / (p:ℝ) := by
  obtain ⟨C,hC⟩ := income_growth
  have hT : Tendsto (fun k : ℕ => 20 * k) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by dsimp; omega) tendsto_id
  have hU : Tendsto (fun k : ℕ => 20 * (k:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ))
      (fun k => by linarith [Nat.cast_nonneg (α:=ℝ) k]) tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually hC, (Real.tendsto_exp_atTop.comp hU).eventually
      (eventually_ge_atTop (f:ℝ)), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (C + ∑ p ∈ Nat.primesLE f, Real.log p / (p:ℝ)))] with k hk hu hv
  have hsub : Nat.primesLE f ⊆ packet (20*k) := Nat.primesLE_mono (Nat.le_floor hu)
  rw [sum_sdiff_eq_sub hsub]
  push_cast at hk
  unfold income at hk
  linarith
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Central.WCQuad
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000 in
structure Quad where
  level : ℕ
  pos : 0 < level
  chi : DirichletCharacter ℂ level
  prim : chi.IsPrimitive
  square : chi^2 = 1
set_option maxHeartbeats 2000000 in
instance (α : Quad) : NeZero α.level := ⟨α.pos.ne'⟩
namespace Quad
set_option maxHeartbeats 2000000 in
def val (α : Quad) (n : ℕ) := (α.chi n).re
set_option maxHeartbeats 2000000 in
def mult (α : Quad) := TestFormula.order α.chi
set_option maxHeartbeats 2000000 in
def plain : Quad where
  level := 1
  pos := zero_lt_one
  chi := (1 : DirichletCharacter ℂ 1)
  prim := eq_one_iff_conductor_eq_one.mp rfl
  square := one_pow 2
set_option maxHeartbeats 2000000 in
def combine (α β : Quad) (hc : α.level.Coprime β.level) : Quad where
  level := α.level * β.level
  pos := Nat.mul_pos α.pos β.pos
  chi := together β.chi α.chi
  prim := together_primitive _ _ hc β.prim α.prim
  square := by rw [Marked.together, mul_pow, ← map_pow, ← map_pow, α.square, β.square, map_one,
    map_one, mul_one]
set_option maxHeartbeats 2000000 in
lemma cast_val (α : Quad) (n : ℕ) : (α.val n : ℂ) = α.chi n := by
  rcases (MulChar.isQuadratic_iff_sq_eq_one.mpr α.square) n with h|h|h <;> simp [val,h]
set_option maxHeartbeats 2000000 in
lemma val_sq (α : Quad) {n : ℕ} (hn : n.Coprime α.level) : α.val (n^2) = 1 := by
  apply Complex.ofReal_injective
  rw [cast_val, Nat.cast_pow, map_pow, ← MulChar.pow_apply' _ two_ne_zero, α.square,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n α.level).mpr hn), ofReal_one]
set_option maxHeartbeats 2000000 in
lemma plain_val (n : ℕ) : plain.val n = 1 := by
  apply Complex.ofReal_injective
  rw [cast_val, ofReal_one]
  exact (congrArg (1 : DirichletCharacter ℂ 1) (Subsingleton.elim (n:ZMod 1) 1)).trans (map_one _)
set_option maxHeartbeats 2000000 in
lemma combine_val (α β : Quad) (hc : α.level.Coprime β.level) (n : ℕ) :
    (combine α β hc).val n = α.val n * β.val n := by
  apply Complex.ofReal_injective
  rw [cast_val, ofReal_mul, cast_val, cast_val]
  exact together_apply _ _ _
set_option maxHeartbeats 2000000 in
lemma abs_val (α : Quad) (n : ℕ) : |α.val n| ≤ 1 :=
  (abs_re_le_norm _).trans (α.chi.norm_le_one _)
set_option maxHeartbeats 2000000 in
def atPrime (p : ℕ) (hp : p.Prime) (h2 : 3 ≤ p) : Quad := by
  letI : Fact p.Prime := ⟨hp⟩
  let ξ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hx : ξ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
    apply quadraticChar_ne_one
    rw [ZMod.ringChar_zmod_n]; omega
  refine ⟨p, hp.pos, ξ, ?_, ?_⟩
  · exact (hp.eq_one_or_self_of_dvd _ ξ.conductor_dvd_level).resolve_left
      (mt eq_one_iff_conductor_eq_one.mpr hx)
  · apply MulChar.ext
    intro a
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    dsimp only [ξ]
    rw [MulChar.ringHomComp_apply, ← map_pow, quadraticChar_sq_one a.ne_zero, map_one]
end Quad
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Central.WCCost
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000 in
lemma inv_sqrt_sum (N : ℕ) :
    (∑ j ∈ range (N + 1), 1 / Real.sqrt (j:ℝ)) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hs : Real.sqrt n ≤ Real.sqrt (n+1:ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hs)
    have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1)
    exact (add_le_add_left ih _).trans (by
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; nlinarith)
set_option maxHeartbeats 2000000 in
lemma window_cost {T : ℝ} (hT : 0 < T) :
    (∑ n ∈ window T, weight T n) ≤ 2*T*Real.exp (T/2) := by
  calc
    _ ≤ ∑ n ∈ window T, T * (1 / Real.sqrt (n:ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hl : Real.log n ≤ T := by
        by_cases hz : n = 0
        · simpa [hz] using hT.le
        exact (Real.log_le_iff_le_exp (by positivity)).mpr (window_mem.mp hn)
      have ht : tent T (Real.log n) ≤ 1 :=
        max_le (sub_le_self _ (by positivity)) zero_le_one
      rw [mul_one_div]
      exact (mul_le_of_le_one_right (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.sqrt_nonneg _)) ht).trans
          (div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans hl)
            (Real.sqrt_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum,window]
      refine (mul_le_mul_of_nonneg_left (inv_sqrt_sum _) hT.le).trans ?_
      have hh : Real.exp (T/2) = Real.sqrt (Real.exp T) := by
        rw [eq_comm,Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
          pow_two, ← Real.exp_add]; congr 1; ring
      rw [hh, mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos T).le)) hT.le) (by norm_num)
set_option maxHeartbeats 2000000 in
lemma square_cost {k : ℝ} (hk : 0 < k) {p : ℕ} (hp : p.Prime)
    (hl : Real.log p ≤ 20*k) :
    p^2 ∈ window (80*k) ∧ Real.log p / (p:ℝ) ≤ 2 * weight (80*k) (p^2) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlog : Real.log ((p^2:ℕ):ℝ) = 2 * Real.log p := by
    rw [Nat.cast_pow,Real.log_pow]; norm_num
  constructor
  · rw [window_mem, ← Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity),hlog]
    linarith
  have hw : 1 / 2 ≤ tent (80*k) (Real.log ((p^2:ℕ):ℝ)) := by
    refine le_max_of_le_left ?_
    rw [abs_of_nonneg (Real.log_natCast_nonneg _), hlog, le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  rw [weight, ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero,
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.sqrt_sq hp'.le]
  rw [Nat.cast_pow] at hw
  have h := mul_le_mul_of_nonneg_left hw (div_nonneg (Real.log_natCast_nonneg p) hp'.le)
  linarith
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Central.WCBand
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000 in
structure Band (χ : Quad) (k : ℕ) where
  I : Type
  fin : Fintype I
  char : I → Quad
  prime (i : I) : (char i).level.Prime
  odd (i : I) : 3 ≤ (char i).level
  high (i : I) : χ.level < (char i).level
  lower (i : I) : 20 * (k:ℝ) < Real.log (char i).level
  upper (i : I) : Real.log (char i).level ≤ 41 * (k:ℝ)
  inj : Function.Injective (fun i => (char i).level)
set_option maxHeartbeats 2000000 in
instance Band.finAt {χ : Quad} {k : ℕ} (B : Band χ k) : Fintype B.I := B.fin
namespace Band
variable {χ : Quad} {k : ℕ} (B : Band χ k)
set_option maxHeartbeats 2000000 in
def size := (Fintype.card B.I:ℝ)
set_option maxHeartbeats 2000000 in
lemma nonneg : 0 ≤ B.size := Nat.cast_nonneg _
set_option maxHeartbeats 2000000 in
lemma coprime {i j : B.I} (h : i ≠ j) : (B.char i).level.Coprime (B.char j).level :=
  (Nat.coprime_primes (B.prime i) (B.prime j)).mpr (B.inj.ne h)
set_option maxHeartbeats 2000000 in
lemma disjoint (i : B.I) : (B.char i).level.Coprime χ.level :=
  (B.prime i).coprime_iff_not_dvd.mpr (fun h => (B.high i).not_ge (Nat.le_of_dvd χ.pos h))
set_option maxHeartbeats 2000000 in
def first (i j : B.I) : Quad :=
  if h : i = j then Quad.plain else (B.char i).combine (B.char j) (B.coprime h)
set_option maxHeartbeats 2000000 in
def second (i j : B.I) : Quad :=
  if h : i = j then χ else
    ((B.char i).combine (B.char j) (B.coprime h)).combine χ
      ((B.disjoint i).mul_left (B.disjoint j))
set_option maxHeartbeats 2000000 in
def rank (i j : B.I) : ℕ :=
  (if i = j then 0 else (B.first i j).mult) + (B.second i j).mult
set_option maxHeartbeats 2000000 in
def count := ∑ i : B.I, ∑ j : B.I, B.rank i j
set_option maxHeartbeats 2000000 in
lemma first_level {i j : B.I} (h : i ≠ j) : (B.first i j).level =
    (B.char i).level * (B.char j).level := by rw [first, dite_eq_right h]; rfl
set_option maxHeartbeats 2000000 in
lemma second_level {i j : B.I} (h : i ≠ j) : (B.second i j).level =
    (B.first i j).level * χ.level := by rw [second, dite_eq_right h, B.first_level h]; rfl
set_option maxHeartbeats 2000000 in
lemma first_ge {i j : B.I} (h : i ≠ j) : 3 ≤ (B.first i j).level := by
  rw [B.first_level h]
  exact (B.odd i).trans (Nat.le_mul_of_pos_right _ (B.char j).pos)
set_option maxHeartbeats 2000000 in
lemma second_ge {i j : B.I} (h : i ≠ j) : 3 ≤ (B.second i j).level := by
  rw [B.second_level h]
  exact (B.first_ge h).trans (Nat.le_mul_of_pos_right _ χ.pos)
set_option maxHeartbeats 2000000 in
lemma first_val (i j : B.I) (n : ℕ) : (B.first i j).val n =
    if i = j then 1 else (B.char i).val n * (B.char j).val n := by
  by_cases h : i=j
  · rw [first,dite_eq_left h,ite_eq_left h,Quad.plain_val]
  rw [first,dite_eq_right h,ite_eq_right h,Quad.combine_val]
set_option maxHeartbeats 2000000 in
lemma second_val (i j : B.I) (n : ℕ) :
    (B.second i j).val n = (B.first i j).val n * χ.val n := by
  by_cases h : i=j
  · rw [first,dite_eq_left h,second,dite_eq_left h,Quad.plain_val,one_mul]
  rw [first,dite_eq_right h,second,dite_eq_right h]
  exact Quad.combine_val ((B.char i).combine (B.char j) (B.coprime h)) χ ((B.disjoint i).mul_left (B.disjoint j)) n
end Band
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Central.WCSquare
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace Band
variable {χ : Quad} {k : ℕ} (B : Band χ k)
set_option maxHeartbeats 2000000 in
def joint (i j : B.I) (n : ℕ) := (B.first i j).val n + (B.second i j).val n
set_option maxHeartbeats 2000000 in
def mass (n : ℕ) := ∑ i : B.I, ∑ j : B.I, B.joint i j n
set_option maxHeartbeats 2000000 in
lemma mass_nn (n : ℕ) : 0 ≤ B.mass n := by
  have h₁ : 0 ≤ 1 + χ.val n := by linarith [(abs_le.mp (χ.abs_val n)).1]
  let v := fun i => (B.char i).val n
  have h₂ := mul_nonneg (sq_nonneg (∑ i : B.I, v i)) h₁
  rw [sq, sum_mul_sum, Finset.sum_mul] at h₂
  refine h₂.trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [joint, second_val, first_val, ← mul_one_add]
  apply mul_le_mul_of_nonneg_right _ h₁
  split
  next he =>
    subst j
    have h := (B.char i).abs_val n
    simpa only [v,← sq,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rfl
set_option maxHeartbeats 2000000 in
lemma mass_sq {p : ℕ} (_hp : p.Prime) (hc : p.Coprime χ.level)
    (he : ∀ i, p.Coprime (B.char i).level) :
    B.mass (p^2) = 2 * B.size^2 := by
  have h (i j : B.I) : B.joint i j (p^2) = 2 := by
    rw [joint,second_val,first_val,χ.val_sq hc,(B.char i).val_sq (he i),(B.char j).val_sq (he j)]
    split <;> norm_num
  simp only [mass, h, sum_const, card_univ, nsmul_eq_mul, size]
  ring
set_option maxHeartbeats 2000000 in
def small (k f : ℕ) := packet (20*k) \ Nat.primesLE f
set_option maxHeartbeats 2000000 in
lemma small_prime {p : ℕ} (h : p ∈ small k χ.level) :
    p.Prime ∧ χ.level < p ∧ Real.log p ≤ 20*k := by
  rw [small, Finset.mem_sdiff, packet, Nat.mem_primesLE, Nat.mem_primesLE] at h
  obtain ⟨⟨hu,hp⟩,hl⟩ := h
  exact ⟨hp, lt_of_not_ge (fun he => hl ⟨he,hp⟩),
    (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr
      ((Nat.le_floor_iff (Real.exp_pos _).le).mp hu)⟩
set_option maxHeartbeats 2000000 in
lemma mass_small {p : ℕ} (h : p ∈ small k χ.level) :
    B.mass (p^2) = 2 * B.size^2 := by
  obtain ⟨hp,hl,hu⟩ := small_prime h
  refine B.mass_sq hp (hp.coprime_iff_not_dvd.mpr fun hd => hl.not_ge
    (Nat.le_of_dvd χ.pos hd)) (fun i => (Nat.coprime_primes hp (B.prime i)).mpr ?_)
  rintro he
  rw [he] at hu
  exact (B.lower i).not_ge hu
set_option maxHeartbeats 2000000 in
lemma mass_total (hk : (0:ℝ) < k) :
    B.size^2 * (∑ p ∈ small k χ.level, Real.log p / (p:ℝ)) ≤
    ∑ n ∈ window (80*k), weight (80*k) n * B.mass n := by
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun p : ℕ => p^2) (Nat.pow_left_injective two_ne_zero).injOn
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact (square_cost hk (small_prime hp).1 (small_prime hp).2.2).1
  · intro p hp
    rw [B.mass_small hp, mul_comm (weight _ _), mul_comm (2:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (square_cost hk (small_prime hp).1 (small_prime hp).2.2).2
      (sq_nonneg _)
  · exact fun n _ _ => mul_nonneg (weight_nn _ _) (B.mass_nn n)
end Band
end
end GLPrime.Eisen.Higher.TwistFamily
end

-- Central.WCPrice
section
namespace GLPrime.Eisen.Higher.TwistFamily
open Complex Finset Filter DirichletCharacter GLPrime.Eisen.Higher.TestFormula
open GLPrime.Eisen.Quartic.Rise (levels levels_prop levels_lower)
open GLPrime.Eisen.Higher.Marked (together together_apply together_primitive)
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace Band
variable {χ : Quad} {k : ℕ} (B : Band χ k)
set_option maxHeartbeats 2000000 in
def price (i j : B.I) (T : ℝ) := ∑ n ∈ window T, weight T n * B.joint i j n
set_option maxHeartbeats 2000000 in
lemma sum_price (T : ℝ) :
    (∑ i : B.I, ∑ j : B.I, B.price i j T) = ∑ n ∈ window T, weight T n * B.mass n := by
  unfold price mass
  simp_rw [mul_sum]
  rw [sum_comm (s := window T)]
  exact sum_congr rfl fun i _ => sum_comm
set_option maxHeartbeats 2000000 in
lemma pair_price (i j : B.I) (T : ℝ) :
    B.price i j T = short (B.first i j).chi T + short (B.second i j).chi T := by
  simp only [price, joint, short, Quad.val, mul_add, sum_add_distrib]
set_option maxHeartbeats 2000000 in
lemma crude_price (i j : B.I) {T : ℝ} (hT : 0 < T) :
    B.price i j T ≤ 4*T*Real.exp (T/2) := by
  calc
    _ ≤ ∑ n ∈ window T, weight T n * 2 := by
      refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (weight_nn _ _)
      unfold joint
      linarith [(abs_le.mp ((B.first i j).abs_val n)).2,(abs_le.mp ((B.second i j).abs_val n)).2]
    _ ≤ _ := by rw [← sum_mul]; linarith [window_cost hT]
set_option maxHeartbeats 2000000 in
def levelCost (χ : Quad) (k : ℕ) :=
    164*(k:ℝ) + |Real.log χ.level| + 2 * |archConstant|
set_option maxHeartbeats 2000000 in
def diagonalCost (χ : Quad) (T : ℝ) :=
    (χ.mult : ℝ)*T + 8*T*Real.exp (T/2)
set_option maxHeartbeats 2000000 in
lemma levelCost_nn (χ : Quad) (k : ℕ) : 0 ≤ levelCost χ k := by unfold levelCost; positivity
set_option maxHeartbeats 2000000 in
lemma upper_levels {i j : B.I} (h : i ≠ j) :
    Real.log (B.first i j).level + Real.log (B.second i j).level + 2*archConstant ≤
    levelCost χ k := by
  have hi := (B.char i).pos
  have hj := (B.char j).pos
  have hh := χ.pos
  have hf := (B.first i j).pos
  rw [B.second_level h, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    B.first_level h, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  unfold levelCost
  linarith [B.upper i, B.upper j, le_abs_self (Real.log χ.level), le_abs_self archConstant]
set_option maxHeartbeats 2000000 in
lemma pair_estimate (hRH : RH) (i j : B.I) {T : ℝ} (hT : 1 ≤ T) :
    (B.rank i j:ℝ) * T + 2*B.price i j T ≤ levelCost χ k +
      (if i = j then diagonalCost χ T else 0) := by
  by_cases h : i=j
  · subst j
    have hc := B.crude_price i i (by linarith : 0 < T)
    rw [ite_eq_left rfl, rank, ite_eq_left rfl, zero_add, second, dite_eq_left rfl]
    unfold diagonalCost
    linarith [levelCost_nn χ k]
  have h1 := centre _ hRH (B.first_ge h) (B.first i j).prim hT
  have h2 := centre _ hRH (B.second_ge h) (B.second i j).prim hT
  rw [rank, ite_eq_right h, ite_eq_right h, Nat.cast_add, B.pair_price]
  unfold Quad.mult
  linarith [B.upper_levels h]
end Band
end
end GLPrime.Eisen.Higher.TwistFamily
end

end Ogp01AnglesTypicalProof
