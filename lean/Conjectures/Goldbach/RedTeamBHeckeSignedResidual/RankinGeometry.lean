import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Hybrid
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Base, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open MeasureTheory Complex UpperHalfPlane MordellHecke MordellReduction Finset
open scoped UpperHalfPlane

lemma aeq (n : ℕ) (h : 0 < n) : a n = tau n := by
  rw [tau_eq_frozen n h]
  exact (GoldbachMomentShadow.frozenTauFourier n).symm

@[simp] lemma a0 : a 0 = 0 := by
  unfold a
  rw [← GoldbachMomentShadow.frozenTauFourier]
  simp

@[simp] lemma a1 : a 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one

lemma sq (n : ℕ) : (↑(‖a n‖ ^ 2) : ℂ) = a n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [aeq _ (by omega), Complex.norm_intCast, sq_abs]
    push_cast
    rfl

lemma av (m n : ℕ) (hc : m.Coprime n) : a (m*n) = a m * a n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have h : tau (m*n) = tau m * tau n :=
    Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity m n (by omega) (by omega) hc
  rw [aeq _ (by positivity), aeq _ (by omega), aeq _ (by omega), h, Int.cast_mul]

lemma summ (t : ℝ) (ht : 12 < t) : Summable fun n : ℕ => ‖a n‖ ^ 2 / (n : ℝ) ^ t := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
    (k := 12) CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  change ∀ M : ℕ, ∑ n ∈ range M, ‖a n‖ ^ 2 ≤ C * (M : ℝ)^12 at hC
  let q : ℝ := 2^12 / (2:ℝ)^t
  have hq : q < 1 := by
    rw [show q = _ from rfl, div_lt_one (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) ht
  have hq0 : 0 ≤ q := by unfold q; positivity
  let f (n : ℕ) := ‖a n‖ ^ 2 / (n : ℝ)^t
  have hf (n) : 0 ≤ f n := by unfold f; positivity
  have hc0 : 0 ≤ C := by simpa using (sum_nonneg (fun _ _ => sq_nonneg _)).trans (hC 1)
  have aux (k : ℕ) : ∑ n ∈ range (2^k), f n ≤ C * 2^12 * ∑ i ∈ range k, q^i := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [sum_range_succ, mul_add]
      have hk : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← sum_range_add_sum_Ico f hk]
      refine add_le_add ih ?_
      calc
        _ ≤ ∑ n ∈ Ico (2^k) (2^(k+1)), ‖a n‖ ^ 2 / ((2:ℝ)^k)^t := by
          refine sum_le_sum fun n hn => div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          exact_mod_cast (mem_Ico.mp hn).1
        _ ≤ C * ((2^(k+1) : ℕ) : ℝ)^12 / ((2:ℝ)^k)^t := by
          rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
            (fun i _ _ => sq_nonneg _)).trans (hC _)
        _ = _ := by
          push_cast
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2), mul_comm (k:ℝ),
            Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
          unfold q
          rw [div_pow, pow_succ (2:ℝ) k, mul_pow, ← pow_mul, mul_comm k 12, pow_mul]
          ring
  refine summable_of_sum_range_le hf (c := C * 2^12 * ∑' i : ℕ, q^i) fun n => ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n := n)).le)
    (fun i _ _ => hf i)).trans ((aux n).trans ?_)
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hq0 hq).sum_le_tsum _
    (fun i _ => pow_nonneg hq0 i)) (by positivity)

def coef (s : ℂ) (n : ℕ) := a n ^ 2 / (n : ℂ) ^ (s + 11)
def series (s : ℂ) := ∑' n, coef s n
lemma csum {s : ℂ} (hs : 1 < s.re) : Summable (coef s) := by
  apply Summable.of_norm
  refine (summ (s+11).re (by simp; linarith)).congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn,coef]
  rw [coef,norm_div,norm_pow,norm_natCast_cpow_of_pos (by omega)]

def delta (z : ℂ) := ∑' n : ℕ, (tau (n+1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
lemma delta_eq (z : ℍ) : delta z = ModularForm.discriminant z := by
  have h := (hasSum_nat_add_iff' 1).mpr (atD z z.im_pos)
  simp only [sum_range_one, a0, zero_mul, sub_zero, D, ofComplex_apply] at h
  unfold delta
  refine HasSum.tsum_eq (h.congr_fun fun n => ?_)
  rw [aeq _ (by omega), Function.Periodic.qParam, ← Complex.exp_nat_mul]
  push_cast
  ring_nf
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Theta, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open Complex MeasureTheory
open scoped UpperHalfPlane Real

def Q (z : ℍ) (w : ℤ × ℤ) := ‖(w.1:ℂ)*z+w.2‖^2 / z.im
def theta (z : ℂ) (u : ℝ) := ∑' w : ℤ × ℤ,
      if w = (0,0) then (0 : ℝ) else
        Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))

lemma qpos (z : ℍ) {w : ℤ × ℤ} (hw : w ≠ 0) : 0 < Q z w := by
  have hn : (w.1:ℂ)*z+w.2 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    have h1 : w.1 = 0 := hi.resolve_right z.im_pos.ne'
    simp [h1] at h
    exact hw (Prod.ext h1 h)
  unfold Q
  positivity

lemma qsum (z : ℍ) {t : ℝ} (ht : 1 < t) :
    Summable fun w => 1 / Q z w ^ t := by
  have h := (EisensteinSeries.summable_one_div_norm_rpow (k := 2*t) (by linarith)).mul_left
    (EisensteinSeries.r z ^ (-(2*t)))
  have h' := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
  refine Summable.of_nonneg_of_le (fun w => by unfold Q; positivity) (fun w => ?_)
    (h'.mul_left (z.im ^ t))
  have hw := EisensteinSeries.summand_bound z (k := 2*t) (by linarith) ((finTwoArrowEquiv ℤ).symm w)
  simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hw ⊢
  rw [Q,Real.div_rpow (sq_nonneg _) z.im_pos.le,one_div, inv_div,div_eq_mul_inv,
    ← Real.rpow_natCast_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  norm_num
  exact mul_le_mul_of_nonneg_left hw (by positivity)

def gauss (z : ℍ) (u : ℝ) (w : ℤ × ℤ) := Real.exp (-π * Q z w * u)
lemma gsum (z : ℍ) {u : ℝ} (hu : 0 < u) : Summable (gauss z u) := by
  have h : Summable (fun w => if w = (0:ℤ × ℤ) then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  refine Summable.of_nonneg_of_le (fun w => (Real.exp_pos _).le) (fun w => ?_)
    (h.add ((qsum z (t := 2) (by norm_num)).mul_left (2 / (π*u)^2)))
  by_cases hw : w = 0
  · simp [hw, gauss, Q]
  have hp := qpos z hw
  simp only [if_neg hw, zero_add, gauss, Real.rpow_two]
  rw [show -π * Q z w * u = -(π*u*Q z w) by ring, Real.exp_neg]
  have he := Real.pow_div_factorial_le_exp (π*u*Q z w) (by positivity) 2
  norm_num [Nat.factorial] at he
  refine (inv_anti₀ (by positivity) he).trans_eq ?_
  field_simp

lemma full (z : ℍ) {u : ℝ} (hu : 0 < u) :
    (∑' w, (gauss z u w : ℂ)) = 1 + (theta z u : ℂ) := by
  rw [← ofReal_tsum, (gsum z hu).tsum_eq_add_tsum_ite 0, ofReal_add]
  rw [show gauss z u 0 = 1 by simp [gauss,Q], ofReal_one]
  apply congrArg (fun r : ℝ => (1:ℂ) + r)
  unfold theta
  apply tsum_congr
  intro w
  change (if w = (0,0) then 0 else gauss z u w) = _
  split_ifs
  · rfl
  unfold gauss Q
  rw [UpperHalfPlane.coe_im]
  congr 1
  ring

def phase (x y u : ℝ) (m n : ℤ) :=
  Complex.exp ((↑(-π * (u*y*(m:ℝ)^2 + y/u*(n:ℝ)^2)) : ℂ) + ↑(2*π*x*m*n)*I)

lemma intgauss {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-a*(m:ℝ)^2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-a*(n:ℝ)^2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ha))
    apply Real.exp_le_exp.mpr
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
      (by linarith)
  simpa [summable_int_iff_summable_nat_and_neg] using And.intro h h

lemma phsum (z : ℍ) {u : ℝ} (hu : 0 < u) :
    Summable (Function.uncurry (phase z.re z.im u)) := by
  apply Summable.of_norm
  refine ((intgauss (a := π*(u*z.im)) (by positivity)).mul_of_nonneg
    (intgauss (a := π*(z.im/u)) (by positivity)) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).congr fun w => ?_
  simp only [Function.uncurry, phase, norm_exp, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, ← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 1500000 in
lemma phrow (z : ℍ) {u : ℝ} (hu : 0 < u) (m : ℤ) :
    ∑' n, (gauss z u (m,n) : ℂ) =
      (1 / (Real.sqrt (u/z.im) : ℂ)) * ∑' n, phase z.re z.im u m n := by
  let a := u/z.im
  have ha : 0 < a := by unfold a; positivity
  let c := Complex.exp ((-π : ℂ) * a * (m:ℂ)^2 * ((z.re:ℂ)^2+(z.im:ℂ)^2))
  have h := Complex.tsum_exp_neg_quadratic (a := ↑a) (by simpa using ha)
    (-(a:ℂ)*m*z.re)
  rw [Real.sqrt_eq_rpow,ofReal_cpow ha.le]
  push_cast
  calc
    _ = c * ∑' n : ℤ, Complex.exp (-↑π * (a:ℂ) * n^2 + 2*π*(-(a:ℂ)*m*z.re)*n) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      unfold c gauss Q a
      rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, mul_re, intCast_re, intCast_im, add_im, mul_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      push_cast
      congr 1
      ring
    _ = _ := by
      rw [h, mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n => ?_
      unfold c phase a
      rw [← Complex.exp_add]
      push_cast
      congr 1
      have h0 : (z.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
      have h1 : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
      field_simp
      ring_nf
      simp [Complex.I_sq]
      <;> ring

lemma double (z : ℍ) (v : ℝ) (hv : 0 < v) :
      1 + (theta z v : ℂ) = (1 / (Real.sqrt (v/z.im) : ℂ)) *
        ∑' m, ∑' n, phase z.re z.im v m n := by
  refine (full z hv).symm.trans ?_
  have h : Summable (fun w => (gauss z v w : ℂ)) := Complex.summable_ofReal.mpr (gsum z hv)
  refine h.tsum_prod.trans ?_
  rw [← tsum_mul_left]
  exact tsum_congr (phrow z hv)

lemma phaseswap (z : ℍ) {u : ℝ} (hu : 0 < u) :
    (∑' m, ∑' n, phase z.re z.im u⁻¹ m n) = ∑' m, ∑' n, phase z.re z.im u m n := by
  refine Eq.trans ?_ (phsum z hu).tsum_comm
  refine tsum_congr fun m => tsum_congr fun n => ?_
  unfold phase
  rw [div_inv_eq_mul, inv_mul_eq_div]
  ring_nf

lemma rootinv (y u : ℝ) (hu : 0 < u) :
    1 / (Real.sqrt (u⁻¹/y):ℂ) = (u:ℂ)*(1 / ↑(Real.sqrt (u/y))) := by
  have hs : Real.sqrt (u/y) = u * Real.sqrt (u⁻¹/y) := by
    rw [show u/y = u^2*(u⁻¹/y) by field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.le]
  have h : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [hs,ofReal_mul,one_div, one_div, mul_inv, ← mul_assoc,mul_inv_cancel₀ h,one_mul]

lemma inversion (z : ℍ) {u : ℝ} (hu : 0 < u) :
    1 + (theta z u⁻¹ : ℂ) = (u:ℂ) * (1 + (theta z u : ℂ)) := by
  exact (double z _ (inv_pos.mpr hu)).trans
    ((congrArg₂ (· * ·) (rootinv z.im u hu) (phaseswap z hu)).trans
      ((mul_assoc _ _ _).trans (congrArg ((u:ℂ) * ·) (double z u hu).symm)))
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Mellin, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open MeasureTheory Set Real Complex
open scoped ENNReal
variable {ι : Type} [Countable ι]

lemma intSum {α : Type} [MeasurableSpace α] {μ : Measure α} {f : ι → α → ℂ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (h : ∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ < ⊤) :
    Integrable (fun x => ∑' i, f i x) μ := by
  refine ⟨?_, (lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm).trans_lt h⟩
  fun_prop

-- Adapted from Mathlib MellinEqDirichlet and DominatedConvergence, Apache 2.0.
lemma mellinInt {a : ι → ℂ} {p : ι → ℝ} {F : ℝ → ℂ} {s : ℂ}
    (hp : ∀ i, a i = 0 ∨ 0 < p i) (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ a i * rexp (-p i * t)) (F t))
    (h_sum : Summable fun i ↦ ‖a i‖ / (p i) ^ s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * F t) (Ioi 0) := by
  let f (i : ι) (t : ℝ) := (t:ℂ)^(s-1) * (a i * rexp (-p i * t))
  have hi (i : ι) : IntegrableOn (f i) (Ioi 0) := by
    unfold f
    rcases hp i with hai | hpi
    · simp [hai]
    simp_rw [← mul_assoc, mul_comm _ (a i), mul_assoc]
    have := Complex.GammaIntegral_convergent hs
    rw [← mul_zero (p i), ← integrableOn_Ioi_comp_mul_left_iff _ _ hpi] at this
    refine (IntegrableOn.congr_fun (this.const_mul (1 / p i ^ (s - 1)))
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi).const_mul _
    simp_rw [mul_comm (↑(rexp _) : ℂ), ← mul_assoc, neg_mul, ofReal_mul]
    rw [mul_cpow_ofReal_nonneg hpi.le ht.le, ← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (ofReal_ne_zero.mpr hpi.ne')
  have hj : Summable fun i => ∫ t in Ioi (0:ℝ), ‖f i t‖ := by
    unfold f
    apply Summable.of_norm
    convert! h_sum.mul_left (Real.Gamma s.re) using 2 with i
    simp_rw [← mul_assoc, mul_comm _ (a i), mul_assoc, norm_mul (a i), integral_const_mul]
    rw [← mul_div_assoc, mul_comm (Real.Gamma _), mul_div_assoc, norm_mul ‖a i‖, norm_norm]
    rcases hp i with hai | hpi
    · simp [hai]
    congr 1
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hpi
    simp_rw [← neg_mul (p i), one_div, inv_rpow hpi.le, ← div_eq_inv_mul] at this
    rw [norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)), ← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp,
      norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

  have hm (i : ι) : AEStronglyMeasurable (f i) (volume.restrict (Ioi 0)) := (hi i).1
  refine IntegrableOn.congr_fun (f := fun t => ∑' i, f i t) (intSum hm ?_) ?_ measurableSet_Ioi
  · rw [lintegral_tsum (fun i => (hm i).eNorm), lt_top_iff_ne_top]
    have he (i : ι) : ∫⁻ t in Ioi (0:ℝ), ‖f i t‖ₑ = ‖∫ t in Ioi (0:ℝ), ‖f i t‖‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg (fun t ↦ norm_nonneg (f i t)))]
      simp only [coe_nnNorm]
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hj.abs
  · exact fun t ht => ((hF t ht).mul_left _).tsum_eq
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Split, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open MeasureTheory Set Complex
open scoped Real

lemma mellinPi {ι : Type} [Countable ι] {a : ι → ℂ} {p : ι → ℝ} {F : ℝ → ℂ} {s : ℂ}
    (hp : ∀ i, a i = 0 ∨ 0 < p i) (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ a i * Real.exp (-π * p i * t)) (F t))
    (h_sum : Summable fun i ↦ ‖a i‖ / (p i) ^ s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * F t) (Ioi 0) ∧
    mellin F s = (π:ℂ)^(-s) * Gamma s * ∑' i, a i / (p i:ℂ)^s := by
  refine ⟨mellinInt (a := a) (p := fun i => π*p i) (fun i => (hp i).imp_right
    (mul_pos Real.pi_pos)) hs (by simpa only [neg_mul] using hF) ?_, ?_⟩
  · refine (h_sum.mul_left ((π^s.re)⁻¹)).congr fun i => ?_
    rcases hp i with h|h
    · simp [h]
    rw [Real.mul_rpow Real.pi_pos.le h.le]
    ring
  · rw [← (hasSum_mellin_pi_mul hp hs hF h_sum).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun i => mul_div_assoc ..

lemma splitM (F : ℝ → ℂ) {s : ℂ} (hs : 1 < s.re)
    (hf : IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * F t) (Ioi 0))
    (he : ∀ u : ℝ, 0 < u → 1 + F u⁻¹ = (u:ℂ)*(1 + F u)) :
    1 + s*(s-1)*(∫ u : ℝ in Ioi 1, F u * ((u:ℂ)^(s-1) + (u:ℂ)^(-s))) =
      s*(s-1)*mellin F s := by
  let g (u : ℝ) := (u:ℂ)^(s-1) * F u
  let j (u : ℝ) := |-(u^2)⁻¹| • g u⁻¹
  have him : (fun x : ℝ => x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩
    · intro h
      exact ⟨t⁻¹,one_lt_inv₀ h.1 |>.mpr h.2, inv_inv _⟩
  have hd : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) (Ioi 1) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hin : InjOn (fun x : ℝ => x⁻¹) (Ioi 1) := inv_injective.injOn
  have hj : IntegrableOn j (Ioi 1) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hin g).mp
    rw [him]
    exact hf.mono_set Ioo_subset_Ioi_self
  have hg : IntegrableOn g (Ioi 1) := hf.mono_set (Ioi_subset_Ioi zero_le_one)
  have hm : mellin F s = (∫ t in Ioi (1:ℝ), j t) + ∫ t in Ioi (1:ℝ), g t := by
    change (∫ t in Ioi (0:ℝ), g t) = _
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) hg, integral_Ioc_eq_integral_Ioo,
      ← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hin]
  have h1 : (-s).re < -1 := by simp; linarith
  have h2 : (-s-1).re < -1 := by simp; linarith
  have ha := integrableOn_Ioi_cpow_of_lt h1 (c := 1) one_pos
  have hb := integrableOn_Ioi_cpow_of_lt h2 (c := 1) one_pos
  have heq : EqOn (fun u : ℝ => F u * ((u:ℂ)^(s-1) + (u:ℂ)^(-s)))
      (fun u => j u + g u - ((u:ℂ)^(-s) - (u:ℂ)^(-s-1))) (Ioi 1) := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    dsimp only [j,g]
    rw [abs_neg,abs_of_pos (by positivity : 0 < (u^2)⁻¹), Complex.real_smul, ofReal_inv,
      ofReal_pow, ofReal_inv,inv_cpow_ofReal_nonneg hu0.le,cpow_neg,
      cpow_sub _ _ hu',cpow_sub _ _ hu',cpow_one, show F u⁻¹ = (u:ℂ)*(1+F u)-1 by
        linear_combination he u hu0]
    rw [inv_div,cpow_neg]
    have : (u:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu')
    field_simp
    ring
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hs1 : s-1 ≠ 0 := sub_ne_zero.mpr (by intro h; norm_num [h] at hs)
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub (f := fun u => j u + g u) (g := fun u : ℝ => (u:ℂ)^(-s) - (u:ℂ)^(-s-1)) (hj.integrable.add hg.integrable) (ha.integrable.sub hb.integrable),
    integral_add hj hg, integral_sub ha hb, integral_Ioi_cpow_of_lt h1 one_pos,
    integral_Ioi_cpow_of_lt h2 one_pos, hm]
  simp only [ofReal_one,one_cpow,sub_add_cancel, show -s+1 = -(s-1) by ring]
  field_simp
  ring
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Geometry, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Adapted from the verified Goldbach SpectralLargeSieveAndDeshouillersIwaniec
-- modules SoftDefs, Gap2DCusp, HypMeasure and Unfolding.
namespace DRMeasure
open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
def IsModInv (f : ℍ → ℂ) : Prop := ∀ (g : SL(2, ℤ)) (z : ℍ), f (g • z) = f z
abbrev CosetIdx : Type := (effectiveGamma0 1) ⧸ unitTranslationSubgroup 1
noncomputable def gapF : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2}
theorem measurableSet_gapF : MeasurableSet gapF := by
  have m1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ 1 / 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have m3 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have : gapF = {p : ℝ × ℝ | |p.1| ≤ 1 / 2} ∩ ({p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} ∩
      {p : ℝ × ℝ | 0 < p.2}) := by
    ext p; rfl
  rw [this]
  exact m1.inter (m2.inter m3)
instance instCountableSL2Z : Countable SL(2, ℤ) := by
  let _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

instance instCountableEffectiveModularGroup : Countable effectiveModularGroup :=
  to_effective_modular_matrix_surjective.countable

instance instMeasurableConstSMulEffective : MeasurableConstSMul effectiveModularGroup ℍ where
  measurable_const_smul g := (measurePreserving_effective_modular_matrix g).measurable

instance instSMulInvariantMeasureEffective :
    SMulInvariantMeasure effectiveModularGroup ℍ (volume : Measure ℍ) where
  measure_preimage_smul g _ h :=
    (measurePreserving_effective_modular_matrix g).measure_preimage h.nullMeasurableSet

instance instMeasurableConstSMulGamma0 (q : ℕ) : MeasurableConstSMul (effectiveGamma0 q) ℍ where
  measurable_const_smul g :=
    (measurePreserving_effective_modular_matrix (g : effectiveModularGroup)).measurable

instance instSMulInvariantMeasureGamma0 (q : ℕ) :
    SMulInvariantMeasure (effectiveGamma0 q) ℍ (volume : Measure ℍ) where
  measure_preimage_smul g _ h :=
    (measurePreserving_effective_modular_matrix (g : effectiveModularGroup)).measure_preimage
      h.nullMeasurableSet

instance instCountableCosetIdx : Countable CosetIdx :=
  (QuotientGroup.mk_surjective (s := unitTranslationSubgroup 1)).countable

/-! ## Level one -/

theorem effectiveGamma0_one_eq_top : effectiveGamma0 1 = ⊤ := by
  have h0 : CongruenceSubgroup.Gamma0 1 = ⊤ := by
    ext A
    simp only [Subgroup.mem_top, iff_true]
    rw [CongruenceSubgroup.Gamma0_mem]
    exact Subsingleton.elim _ _
  unfold effectiveGamma0
  rw [h0, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact to_effective_modular_matrix_surjective

theorem fdo_fundamental_gamma0_one :
    IsFundamentalDomain (effectiveGamma0 1) ModularGroup.fdo (volume : Measure ℍ) := by
  have hmem : ∀ g : effectiveModularGroup, g ∈ effectiveGamma0 1 := by
    intro g
    rw [effectiveGamma0_one_eq_top]
    trivial
  let e : effectiveModularGroup → effectiveGamma0 1 := fun g => ⟨g, hmem g⟩
  have he : Function.Bijective e :=
    ⟨fun a b h => congrArg Subtype.val h, fun b => ⟨b.1, rfl⟩⟩
  have h := effective_modular_fundamental_domain.preimage_of_equiv (f := id)
    (MeasurePreserving.id (volume : Measure ℍ)).quasiMeasurePreserving he (fun _ _ => rfl)
  rwa [Set.preimage_id] at h

/-! ## The closed and the open fundamental domain -/

theorem measurableSet_fd : MeasurableSet (ModularGroup.fd : Set ℍ) :=
  ModularGroup.isClosed_fd.measurableSet

theorem measurableSet_fdo : MeasurableSet (ModularGroup.fdo : Set ℍ) :=
  ModularGroup.isOpen_fdo.measurableSet

theorem fd_ae_eq_fdo :
    (ModularGroup.fd : Set ℍ) =ᵐ[(volume : Measure ℍ)] (ModularGroup.fdo : Set ℍ) := by
  rw [ae_eq_set]
  refine ⟨volume_modular_domain_boundary_zero, ?_⟩
  rw [Set.sdiff_eq_empty.mpr ModularGroup.fdo_subset_fd, measure_empty]

/-! ## Coordinates -/

theorem measurableSet_image_xy {A : Set ℍ} (hA : MeasurableSet A) :
    MeasurableSet (upperHalfPlaneXY '' A) :=
  measurableEmbedding_upperHalfPlaneXY.measurableSet_image.mpr hA

theorem upperHalfPlaneAt_re (p : ℝ × ℝ) : (upperHalfPlaneAt p).re = p.1 := rfl

theorem upperHalfPlaneAt_im {p : ℝ × ℝ} (hp : 0 < p.2) : (upperHalfPlaneAt p).im = p.2 :=
  if_pos hp

theorem upperHalfPlaneAt_coe {x y : ℝ} (hy : 0 < y) :
    ((upperHalfPlaneAt (x, y) : ℍ) : ℂ) = x + y * I := by
  apply Complex.ext
  · change (upperHalfPlaneAt (x, y)).re = (x + y * I).re
    rw [upperHalfPlaneAt_re]
    simp
  · change (upperHalfPlaneAt (x, y)).im = (x + y * I).im
    rw [upperHalfPlaneAt_im (p := (x, y)) hy]
    simp

theorem xy_upperHalfPlaneAt {p : ℝ × ℝ} (hp : 0 < p.2) :
    upperHalfPlaneXY (upperHalfPlaneAt p) = p :=
  Prod.ext rfl (upperHalfPlaneAt_im hp)

theorem mem_image_xy_iff {A : Set ℍ} {p : ℝ × ℝ} :
    p ∈ upperHalfPlaneXY '' A ↔ 0 < p.2 ∧ upperHalfPlaneAt p ∈ A := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.im_pos, ?_⟩
    rw [upper_half_plane_at_coordinates]
    exact hz
  · rintro ⟨hp, hA⟩
    exact ⟨upperHalfPlaneAt p, hA, xy_upperHalfPlaneAt hp⟩

theorem normSq_upperHalfPlaneAt {p : ℝ × ℝ} (hp : 0 < p.2) :
    Complex.normSq (upperHalfPlaneAt p : ℂ) = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.normSq_apply]
  change p.1 * p.1 + (upperHalfPlaneAt p).im * (upperHalfPlaneAt p).im = _
  rw [upperHalfPlaneAt_im hp]
  ring

theorem mem_fd_iff_xy {p : ℝ × ℝ} (hp : 0 < p.2) :
    upperHalfPlaneAt p ∈ ModularGroup.fd ↔ 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ |p.1| ≤ 1 / 2 := by
  change 1 ≤ Complex.normSq (upperHalfPlaneAt p : ℂ) ∧ |p.1| ≤ 1 / 2 ↔ _
  rw [normSq_upperHalfPlaneAt hp]

theorem image_fd : upperHalfPlaneXY '' ModularGroup.fd = gapF := by
  ext p
  rw [mem_image_xy_iff]
  constructor
  · rintro ⟨hp, h⟩
    rw [mem_fd_iff_xy hp] at h
    exact ⟨h.2, h.1, hp⟩
  · rintro ⟨h2, h1, hp⟩
    exact ⟨hp, (mem_fd_iff_xy hp).2 ⟨h1, h2⟩⟩

theorem image_strip :
    upperHalfPlaneXY '' unitHorocycleStrip = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0 := by
  ext p
  rw [mem_image_xy_iff]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨hp, h⟩

/-! ## The pushed-forward measure -/

/-- The density `1 / y ^ 2` on `ℝ × ℝ`. -/
noncomputable def xyDensity (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((p.2 ^ 2)⁻¹)

theorem measurable_xyDensity : Measurable xyDensity :=
  ((measurable_snd.pow_const 2).inv).ennreal_ofReal

theorem xyDensity_toReal (p : ℝ × ℝ) : (xyDensity p).toReal = (p.2 ^ 2)⁻¹ :=
  ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg _))

/-- The open upper half-plane in `ℝ × ℝ`. -/
def posY : Set (ℝ × ℝ) := {p | 0 < p.2}

theorem measurableSet_posY : MeasurableSet posY := measurableSet_lt measurable_const measurable_snd

theorem map_volume_xy :
    (volume : Measure ℍ).map upperHalfPlaneXY =
      ((volume : Measure (ℝ × ℝ)).restrict posY).withDensity xyDensity := by
  ext1 S hS
  rw [Measure.map_apply measurableEmbedding_upperHalfPlaneXY.measurable hS,
    UpperHalfPlane.volume_eq_lintegral, withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hImage : UpperHalfPlane.coe '' (upperHalfPlaneXY ⁻¹' S) =
      Complex.measurableEquivRealProd ⁻¹' (S ∩ posY) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.im_pos⟩
    · intro hz
      exact ⟨⟨z, hz.2⟩, hz.1, rfl⟩
  rw [hImage]
  have hPull : (∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' (S ∩ posY),
      upperHalfPlaneDensity z.im) =
      ∫⁻ p : ℝ × ℝ in S ∩ posY, upperHalfPlaneDensity p.2 :=
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => upperHalfPlaneDensity p.2) _
  change (∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' (S ∩ posY),
      upperHalfPlaneDensity z.im) = _
  rw [hPull]
  apply setLIntegral_congr_fun (hS.inter measurableSet_posY)
  intro p hp
  have hp₀ : 0 < p.2 := hp.2
  show upperHalfPlaneDensity p.2 = xyDensity p
  rw [upper_half_plane_density_of_pos hp₀, xyDensity, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
    Real.rpow_neg hp₀.le, Real.rpow_two]

theorem map_restrict_xy {A : Set ℍ} (hA : MeasurableSet A) :
    ((volume : Measure ℍ).restrict A).map upperHalfPlaneXY =
      ((volume : Measure (ℝ × ℝ)).restrict (upperHalfPlaneXY '' A)).withDensity xyDensity := by
  have he := measurableEmbedding_upperHalfPlaneXY
  have hS : MeasurableSet (upperHalfPlaneXY '' A) := measurableSet_image_xy hA
  have hpre : upperHalfPlaneXY ⁻¹' (upperHalfPlaneXY '' A) = A := he.injective.preimage_image A
  have hsub : upperHalfPlaneXY '' A ⊆ posY := by
    rintro _ ⟨z, -, rfl⟩
    exact z.im_pos
  conv_lhs => rw [← hpre]
  rw [← he.restrict_map, map_volume_xy, restrict_withDensity hS, Measure.restrict_restrict hS,
    Set.inter_eq_self_of_subset_left hsub]

theorem setIntegral_eq_euclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set ℍ} (hA : MeasurableSet A) (f : ℍ → E) :
    ∫ z in A, f z = ∫ p in upperHalfPlaneXY '' A, ((p.2 ^ 2)⁻¹ : ℝ) • f (upperHalfPlaneAt p) := by
  have he := measurableEmbedding_upperHalfPlaneXY
  calc ∫ z in A, f z = ∫ z in A, f (upperHalfPlaneAt (upperHalfPlaneXY z)) := by
        simp only [upper_half_plane_at_coordinates]
    _ = ∫ p, f (upperHalfPlaneAt p) ∂(((volume : Measure ℍ).restrict A).map upperHalfPlaneXY) :=
        (he.integral_map (μ := (volume : Measure ℍ).restrict A)
          (fun p => f (upperHalfPlaneAt p))).symm
    _ = _ := by
        rw [map_restrict_xy hA, integral_withDensity_eq_integral_toReal_smul measurable_xyDensity
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [xyDensity_toReal]

theorem integrableOn_iff_euclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set ℍ} (hA : MeasurableSet A) (f : ℍ → E) :
    IntegrableOn f A ↔
      IntegrableOn (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ) • f (upperHalfPlaneAt p))
        (upperHalfPlaneXY '' A) := by
  have he := measurableEmbedding_upperHalfPlaneXY
  have h1 : IntegrableOn f A ↔ Integrable (fun p => f (upperHalfPlaneAt p))
      (((volume : Measure ℍ).restrict A).map upperHalfPlaneXY) := by
    rw [he.integrable_map_iff]
    have hc : ((fun p => f (upperHalfPlaneAt p)) ∘ upperHalfPlaneXY) = f := by
      funext z
      exact congrArg f (upper_half_plane_at_coordinates z)
    rw [hc]
    rfl
  rw [h1, map_restrict_xy hA, integrable_withDensity_iff_integrable_smul' measurable_xyDensity
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [xyDensity_toReal]
  rfl

/-! ## The forms on the closed Euclidean domain `gapF` -/

theorem setIntegral_fdo_eq_fd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℍ → E) : ∫ z in ModularGroup.fdo, f z = ∫ z in ModularGroup.fd, f z :=
  (setIntegral_congr_set fd_ae_eq_fdo).symm

theorem integrableOn_fdo_iff_fd {E : Type*} [NormedAddCommGroup E] (f : ℍ → E) :
    IntegrableOn f ModularGroup.fdo ↔ IntegrableOn f ModularGroup.fd := by
  have hR : (volume : Measure ℍ).restrict ModularGroup.fdo = volume.restrict ModularGroup.fd :=
    (Measure.restrict_congr_set fd_ae_eq_fdo).symm
  change Integrable f ((volume : Measure ℍ).restrict ModularGroup.fdo) ↔
    Integrable f ((volume : Measure ℍ).restrict ModularGroup.fd)
  rw [hR]

theorem setIntegral_fdo_eq_gapF_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) :
    ∫ z in ModularGroup.fdo, g z.re z.im = ∫ p in gapF, ((p.2 ^ 2)⁻¹ : ℝ) • g p.1 p.2 := by
  rw [setIntegral_fdo_eq_fd, setIntegral_eq_euclid measurableSet_fd, image_fd]
  refine setIntegral_congr_fun measurableSet_gapF (fun p hp => ?_)
  have hp2 : 0 < p.2 := hp.2.2
  simp only [upperHalfPlaneAt_re, upperHalfPlaneAt_im hp2]

theorem integrableOn_fdo_iff_gapF_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) :
    IntegrableOn (fun z : ℍ => g z.re z.im) ModularGroup.fdo ↔
      IntegrableOn (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ) • g p.1 p.2) gapF := by
  rw [integrableOn_fdo_iff_fd, integrableOn_iff_euclid measurableSet_fd, image_fd]
  refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_gapF
  have hp2 : 0 < p.2 := hp.2.2
  simp only [upperHalfPlaneAt_re, upperHalfPlaneAt_im hp2]

theorem setIntegral_fdo_sq_mul_eq_gapF (g : ℝ → ℝ → ℂ) :
    ∫ z in ModularGroup.fdo, (z.im : ℂ) ^ 2 * g z.re z.im = ∫ p in gapF, g p.1 p.2 := by
  have h := setIntegral_fdo_eq_gapF_smul (fun x y => (y : ℂ) ^ 2 * g x y)
  rw [h]
  refine setIntegral_congr_fun measurableSet_gapF (fun p hp => ?_)
  have hp2 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.2.2.ne'
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hp2), one_mul]

theorem integrableOn_fdo_sq_mul_iff_gapF (g : ℝ → ℝ → ℂ) :
    IntegrableOn (fun z : ℍ => (z.im : ℂ) ^ 2 * g z.re z.im) ModularGroup.fdo ↔
      IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) gapF := by
  have h := integrableOn_fdo_iff_gapF_smul (fun x y => (y : ℂ) ^ 2 * g x y)
  rw [h]
  refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_gapF
  have hp2 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.2.2.ne'
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hp2), one_mul]

theorem int_vadd_inv_of_periodic {α : Type*} {W : ℍ → α}
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) (k : ℤ) (z : ℍ) : W ((k : ℝ) +ᵥ z) = W z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : (((k + 1 : ℤ) : ℝ) +ᵥ z) = (1 : ℝ) +ᵥ ((k : ℝ) +ᵥ z) := by
      rw [vadd_vadd]
      push_cast
      rw [add_comm]
    rw [h, hW]
    simpa using ih
  | pred k ih =>
    have h : ((-(k : ℤ) : ℤ) : ℝ) +ᵥ z = (1 : ℝ) +ᵥ (((-(k : ℤ) - 1 : ℤ) : ℝ) +ᵥ z) := by
      rw [vadd_vadd]
      push_cast
      ring_nf
    rw [← ih, h, hW]

theorem unitTranslation_inv_of_periodic_gen {α : Type*} {W : ℍ → α}
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∀ u : unitTranslationSubgroup 1, ∀ z, W (u • z) = W z := by
  intro u z
  obtain ⟨k, rfl⟩ := (unitTranslationEquiv 1).surjective u
  have hAct : unitTranslationEquiv 1 k • z = (k : ℝ) +ᵥ z :=
    effective_unit_translation_pow_smul 1 k z
  rw [hAct]
  exact int_vadd_inv_of_periodic hW k z

theorem unitTranslation_inv_of_periodic {W : ℍ → ℂ} (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∀ u : unitTranslationSubgroup 1, ∀ z, W (u • z) = W z :=
  unitTranslation_inv_of_periodic_gen hW

theorem periodic_of_isModInv {u : ℍ → ℂ} (hu : IsModInv u) (z : ℍ) : u ((1 : ℝ) +ᵥ z) = u z := by
  rw [← UpperHalfPlane.modular_T_smul]
  exact hu _ z

theorem isModInv_gamma0 {u : ℍ → ℂ} (hu : IsModInv u) (g : effectiveGamma0 1) (z : ℍ) :
    u (g • z) = u z := by
  obtain ⟨A, hA⟩ := to_effective_modular_matrix_surjective (g : effectiveModularGroup)
  have h : g • z = A • z := by
    change ((g : effectiveModularGroup) • z) = _
    rw [← hA]
    rfl
  rw [h, hu]

theorem measurableSet_strip : MeasurableSet unitHorocycleStrip :=
  UpperHalfPlane.continuous_re.measurable measurableSet_Ico

/-! ## Lemma 1.3 -/

/-- Lemma 1.3. -/
theorem unfold_cosets {W : ℍ → ℂ} (hWm : MeasureTheory.StronglyMeasurable W)
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z)
    (hfin : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ < ⊤) :
    MeasureTheory.IntegrableOn W unitHorocycleStrip ∧
      ∫ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z) =
        ∫ z in unitHorocycleStrip, W z :=
  gamma0_horocycle_unfold_of_finite_coset_norm 1 fdo_fundamental_gamma0_one hWm
    (unitTranslation_inv_of_periodic hW) hfin

theorem lintegral_unfold_cosets {W : ℍ → ℝ≥0∞} (hWm : Measurable W)
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z) =
      ∫⁻ z in unitHorocycleStrip, W z := by
  have hW' := unitTranslation_inv_of_periodic_gen hW
  let F := unitHorocycleStrip.indicator W
  have hFm : Measurable F := hWm.indicator measurableSet_strip
  have hper : ∀ z : ℍ, ∑' u : unitTranslationSubgroup 1, F (u • z) = W z := by
    intro z
    rw [← (unitTranslationEquiv 1).tsum_eq]
    rw [tsum_eq_single (-⌊z.re⌋)]
    · change unitHorocycleStrip.indicator W _ = W z
      rw [Set.indicator_of_mem ((unit_translation_equiv_mem_strip 1 _ z).mpr rfl), hW']
    · intro k hk
      exact Set.indicator_of_notMem
        (fun h => hk ((unit_translation_equiv_mem_strip 1 k z).mp h)) _
  have hcos : ∀ z : ℍ, ∑' g : effectiveGamma0 1, F (g • z) =
      ∑' r : CosetIdx, W (r.out⁻¹ • z) := by
    intro z
    let H := unitTranslationSubgroup 1
    let e := leftCosetPeriodizationEquiv H
    calc
      _ = ∑' p : CosetIdx × H, F (e p • z) := (e.tsum_eq (fun g => F (g • z))).symm
      _ = ∑' r : CosetIdx, ∑' u : H, F (e (r, u) • z) := tsum_prod'
      _ = _ := by
        apply tsum_congr
        intro r
        simp only [e, left_coset_periodization_equiv_apply, mul_smul]
        have h := (Equiv.inv H).tsum_eq (fun u : H => F (u • (r.out⁻¹ • z)))
        refine h.trans ?_
        exact hper (r.out⁻¹ • z)
  calc
    ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z)
        = ∫⁻ z in ModularGroup.fdo, ∑' g : effectiveGamma0 1, F (g • z) :=
          lintegral_congr fun z => (hcos z).symm
    _ = ∑' g : effectiveGamma0 1, ∫⁻ z in ModularGroup.fdo, F (g • z) :=
          lintegral_tsum fun g => (hFm.comp (measurable_const_smul g)).aemeasurable
    _ = ∫⁻ z, F z := (fdo_fundamental_gamma0_one.lintegral_eq_tsum'' F).symm
    _ = ∫⁻ z in unitHorocycleStrip, W z := lintegral_indicator measurableSet_strip _

/-! ## The strip in coordinates -/

theorem integral_strip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℍ → E} (hG : MeasureTheory.IntegrableOn G unitHorocycleStrip) :
    ∫ z in unitHorocycleStrip, G z
      = ∫ y in Set.Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..1, G (upperHalfPlaneAt (x, y)) := by
  have hI := (integrableOn_iff_euclid measurableSet_strip G).1 hG
  rw [setIntegral_eq_euclid measurableSet_strip, image_strip]
  rw [image_strip] at hI
  let Φ : ℝ × ℝ → E := fun p => ((p.2 ^ 2)⁻¹ : ℝ) • G (upperHalfPlaneAt p)
  have hR : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0) =
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hI' : Integrable Φ (((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    rw [← hR]
    exact hI
  change ∫ p, Φ p ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0)) = _
  rw [hR, integral_prod_symm Φ hI']
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  simp only [Φ]
  rw [integral_smul, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

end DRMeasure
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Rows, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open Complex DRMeasure
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane MatrixGroups

def row (r : CosetIdx) := (gamma0CuspRow 1 1 r).val

lemma rpos (r : CosetIdx) : 0 < (row r).1 ∨ (row r).1 = 0 ∧ (row r).2 = 1 :=
  (gamma0CuspRow 1 1 r).property.2.2

lemma rgcd (r : CosetIdx) : Int.gcd (row r).1 (row r).2 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp (gamma0CuspRow 1 1 r).property.2.1.symm

def signN (n : ℕ) (b : Bool) : ℤ := if b then (n:ℤ)+1 else -((n:ℤ)+1)
def vec (v : CosetIdx × ℕ × Bool) : ℤ × ℤ :=
  (signN v.2.1 v.2.2 * (row v.1).1, signN v.2.1 v.2.2 * (row v.1).2)

lemma vg (r : CosetIdx) (n : ℕ) (b : Bool) :
    Int.gcd (vec (r,n,b)).1 (vec (r,n,b)).2 = n+1 := by
  simp only [vec, Int.gcd_mul_left, rgcd, mul_one]
  cases b <;> simp [signN]
 <;> omega
lemma vinj : Function.Injective vec := by
  rintro ⟨r,n,b⟩ ⟨q,m,c⟩ h
  have hn := vg r n b
  rw [h,vg] at hn
  obtain rfl : n=m := by omega
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [vec] at hx hy
  have hn0 : (n:ℤ)+1 ≠ 0 := by omega
  have hr := rpos r
  have hq := rpos q
  have hb : b = c := by
    cases b <;> cases c <;> try rfl
    all_goals
      simp only [signN, Bool.false_eq_true, ↓reduceIte,neg_mul] at hx hy
      have he : (row r).1 = -(row q).1 := by
        apply mul_left_cancel₀ hn0
        rw [mul_neg]
        omega
      have he' : (row r).2 = -(row q).2 := by
        apply mul_left_cancel₀ hn0
        rw [mul_neg]
        omega
      omega
  subst c
  have hs : signN n b ≠ 0 := by cases b <;> simp [signN] <;> omega
  have he : row r = row q := Prod.ext (mul_left_cancel₀ hs hx) (mul_left_cancel₀ hs hy)
  have hrq := (gamma0_cusp_row_bijective 1 1).1 (Subtype.ext he)
  rw [hrq]

lemma repr (x y : ℤ) (h : Int.gcd x y = 1) :
    ∃ r : CosetIdx, ∃ b : Bool, (if b then x else -x,if b then y else -y) = row r := by
  have hh : x = 0 → y = 1 ∨ y = -1 := by
    intro hx
    simp [hx] at h
    omega
  by_cases hp : 0 < x ∨ x = 0 ∧ y = 1
  · obtain ⟨r,hr⟩ := (gamma0_cusp_row_bijective 1 1).2
      ⟨(x,y),by simp, (Int.isCoprime_iff_gcd_eq_one.mpr h).symm,hp⟩
    exact ⟨r,true,(congrArg Subtype.val hr).symm⟩
  · have hm : 0 < -x ∨ -x = 0 ∧ -y = 1 := by omega
    obtain ⟨r,hr⟩ := (gamma0_cusp_row_bijective 1 1).2
      ⟨(-x,-y),by simp, (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using h :
        Int.gcd (-x) (-y) = 1)).symm,hm⟩
    exact ⟨r,false,(congrArg Subtype.val hr).symm⟩

lemma vsurj (w : ℤ × ℤ) (hw : w ≠ 0) : w ∈ Set.range vec := by
  obtain ⟨x,y⟩ := w
  have hg : 0 < Int.gcd x y := Nat.pos_of_ne_zero (fun h => hw (Prod.ext
    (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2))
  obtain ⟨r,b,hb⟩ := repr _ _ (Int.gcd_div_gcd_div_gcd hg)
  refine ⟨(r, Int.gcd x y - 1, b), ?_⟩
  have h1 := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
  have h2 := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
  have he : ((Int.gcd x y - 1 : ℕ) : ℤ)+1 = Int.gcd x y := by omega
  cases b <;> simp [vec,← hb,signN,he, mul_comm (↑(Int.gcd x y) : ℤ), h1,h2]

lemma rim (r : CosetIdx) (z : ℍ) : (r.out⁻¹ • z).im =
    z.im / ‖((row r).1:ℂ)*z + (row r).2‖^2 := by
  have h := gamma0_cusp_representative_smul 1 1 r z
  rw [one_smul] at h
  rw [← h, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, normSq_eq_norm_sq]
  rfl

lemma vQ (z : ℍ) (r : CosetIdx) (n : ℕ) (b : Bool) :
    Q z (vec (r,n,b)) = ((n:ℝ)+1)^2 / (r.out⁻¹ • z).im := by
  rw [rim, Q]
  simp only [vec,Int.cast_mul, mul_assoc, ← mul_add, norm_mul, mul_pow]
  have he : ‖(signN n b:ℂ)‖ = (n:ℝ)+1 := by
    rw [Complex.norm_intCast]
    cases b <;> simp only [signN,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity : (0:ℝ)≤n+1)]
  rw [he,div_div_eq_mul_div]
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Eisen, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open Complex DRMeasure MeasureTheory
open scoped UpperHalfPlane Real

def E (z s : ℂ) := (1 + s * (s-1) *
      (∫ u : ℝ in Set.Ioi 1, (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s)))) / 2

lemma esum (z : ℍ) (u : ℝ) (hu : 0 < u) :
    HasSum (fun v => (1:ℂ) * Real.exp (-π * Q z (vec v) * u)) (↑(theta z u) : ℂ) := by
  simp only [one_mul]
  apply Complex.hasSum_ofReal.mpr
  have hv (v) : vec v ≠ 0 := by
    obtain ⟨r,n,b⟩ := v
    have h := vg r n b
    intro he
    simp [he] at h
  let f (w : ℤ × ℤ) := if w = 0 then 0 else gauss z u w
  have hf : Function.support f ⊆ Set.range vec := by
    intro w hw
    exact vsurj w (by intro he; simp [Function.mem_support, f,he] at hw)
  have hh : ∑' w, f w = theta z u := by
    unfold theta
    refine tsum_congr fun w => ?_
    change (if w = (0,0) then 0 else gauss z u w) = _
    split_ifs
    · rfl
    unfold gauss Q
    rw [UpperHalfPlane.coe_im]
    congr 1
    ring
  rw [← hh, ← vinj.tsum_eq hf]
  simp only [f, if_neg (hv _)]
  exact ((gsum z hu).comp_injective vinj).hasSum

lemma epow (z : ℍ) (r : CosetIdx) (n : ℕ) (b : Bool) (s : ℂ) :
    1 / (Q z (vec (r,n,b)) : ℂ)^s =
    ((r.out⁻¹ • z).im:ℂ)^s * (1/((n:ℂ)+1)^(2*s)) := by
  rw [vQ,ofReal_div,div_cpow_ofReal_nonneg (by positivity) (by positivity),one_div,inv_div,
    ofReal_pow,ofReal_add,ofReal_natCast,ofReal_one]
  have he : (((n:ℂ)+1)^2)^s = ((n:ℂ)+1)^(2*s) := by
    simpa using (natCast_cpow_natCast_mul (n+1) 2 s).symm
  rw [he, div_eq_mul_one_div]

def K (s : ℂ) := s*(s-1)*(π:ℂ)^(-s)*Gamma s * riemannZeta (2*s)

lemma eisen (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    E z s = K s * ∑' r : CosetIdx, ((r.out⁻¹ • z).im:ℂ)^s := by
  let p := Q z ∘ vec
  have hp (v) : 0 < p v := by
    rcases v with ⟨r,n,b⟩
    simp only [p,Function.comp_apply,vQ]
    positivity
  have hu : Summable (fun v => 1/(p v)^s.re) := (qsum z hs).comp_injective vinj
  have hm := mellinPi (p := p) (a := fun _ => 1) (s := s) (F := fun u => ↑(theta z u))
    (fun v => Or.inr (hp v)) (by linarith) (esum z) (by simpa using hu)
  have hsplit := splitM _ hs hm.1 (fun _ h => inversion z h)
  let f := fun v => 1/(p v : ℂ)^s
  have hf : Summable f := by
    refine Summable.of_norm (hu.congr fun v => ?_)
    rw [show f v = _ from rfl, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos (hp v)]
  have hz : 1 < (2*s).re := by simp; linarith
  have hr (r : CosetIdx) :
      ∑' v : ℕ × Bool, f (r,v) = (2*riemannZeta (2*s)) * ((r.out⁻¹ • z).im:ℂ)^s := by
    rw [(hf.prod_factor r).tsum_prod, zeta_eq_tsum_one_div_nat_add_one_cpow hz, ← tsum_mul_left,
      ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype,Fintype.sum_bool]
    simp only [f,p,Function.comp_apply,epow]
    ring
  have htot : ∑' v, f v = (2*riemannZeta (2*s)) * ∑' r : CosetIdx, ((r.out⁻¹ • z).im:ℂ)^s := by
    rw [hf.tsum_prod,← tsum_mul_left]
    exact tsum_congr hr
  rw [hm.2, htot] at hsplit
  unfold E K
  rw [hsplit]
  ring
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Bridge, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open Complex MeasureTheory DRMeasure
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane ENNReal

def dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}

lemma dom_pre : dom = measurableEquivRealProd ⁻¹' DRMeasure.gapF := by
  ext z
  change (0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖) ↔
    (|z.re| ≤ 1/2 ∧ 1 ≤ z.re^2 + z.im^2 ∧ 0 < z.im)
  have h : 1 ≤ ‖z‖ ↔ 1 ≤ z.re^2 + z.im^2 := by
    rw [← show Complex.normSq z = z.re^2 + z.im^2 by simp only [normSq_apply,pow_two],
      normSq_eq_norm_sq]
    constructor <;> intro hh <;> nlinarith [norm_nonneg z]
  rw [h]
  tauto

lemma convertDom (f : ℂ → ℂ) :
    (IntegrableOn f dom ↔ IntegrableOn (fun z : ℍ => (z.im:ℂ)^2 * f z) ModularGroup.fdo) ∧
    (∫ z in dom, f z) = ∫ z in ModularGroup.fdo, (z.im:ℂ)^2 * f z := by
  let g := fun p : ℝ × ℝ => f (measurableEquivRealProd.symm p)
  have he : f = g ∘ measurableEquivRealProd := by
    ext z <;> simp [g]
  have h := volume_preserving_equiv_real_prod
  have h1 := h.integrableOn_comp_preimage measurableEquivRealProd.measurableEmbedding
    (f := g) (s := DRMeasure.gapF)
  have h2 := h.setIntegral_preimage_emb measurableEquivRealProd.measurableEmbedding g DRMeasure.gapF
  rw [dom_pre]
  constructor
  · exact (show IntegrableOn f (measurableEquivRealProd ⁻¹' DRMeasure.gapF) ↔
      IntegrableOn g DRMeasure.gapF by rw [he]; exact h1).trans
      (integrableOn_fdo_sq_mul_iff_gapF (fun x y => g (x,y))).symm
  · refine Eq.trans ?_ (setIntegral_fdo_sq_mul_eq_gapF (fun x y => g (x,y))).symm
    rw [he]
    exact h2

def folded (f : ℍ → ℂ) (z : ℍ) := ∑' r : CosetIdx, f (r.out⁻¹ • z)
lemma unfoldInt {f : ℍ → ℂ} (hc : Continuous f)
    (hp : ∀ z : ℍ, f ((1:ℝ) +ᵥ z) = f z)
    (hi : IntegrableOn f unitHorocycleStrip) :
    IntegrableOn (folded f) ModularGroup.fdo ∧
    (∫ z in ModularGroup.fdo, folded f z) = ∫ z in unitHorocycleStrip, f z := by
  have hn : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖f (r.out⁻¹ • z)‖ₑ < ⊤ := by
    rw [lintegral_unfold_cosets (W := fun z => ‖f z‖ₑ) hc.measurable.enorm
      (fun z => congrArg (fun x : ℂ => ‖x‖ₑ) (hp z))]
    exact hi.2
  refine ⟨intSum (f := fun r : CosetIdx => fun z => f (r.out⁻¹ • z)) ?_ hn,
    (unfold_cosets hc.stronglyMeasurable hp hn).2⟩
  exact fun r => (hc.measurable.comp (measurable_const_smul r.out⁻¹)).aestronglyMeasurable
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Strip, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open Complex MeasureTheory DRMeasure UpperHalfPlane MordellHecke
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Real MatrixGroups ModularForm ComplexConjugate

def A (z : ℍ) : ℝ := ‖ModularForm.discriminant z‖^2
def avg (y : ℝ) := ∫ x in Set.Ico (0:ℝ) 1, A (upperHalfPlaneAt (x,y))
def V (z : ℍ) := (z.im:ℂ)^12 * (A z:ℂ)
def W (s : ℂ) (z : ℍ) := (z.im:ℂ)^s * V z

lemma Ac : Continuous A := by
  have h : Continuous ModularForm.discriminant := (ModularFormClass.holo CuspForm.discriminant).continuous
  exact h.norm.pow 2
lemma vinv : IsModInv V := by
  have he : V = petersson 12 ModularForm.discriminant ModularForm.discriminant := by
    funext z
    rw [V,A,petersson, ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,mul_comm]
    norm_num
  rw [he]
  intro g z
  exact SlashInvariantFormClass.petersson_smul (Γ := 𝒮ℒ) (f := CuspForm.discriminant)
    (f' := CuspForm.discriminant) (g := Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g,rfl⟩
lemma wc (s : ℂ) : Continuous (W s) := by
  have h : Continuous (fun z : ℍ => (z.im:ℂ)) := continuous_ofReal.comp continuous_im
  exact (h.cpow continuous_const (fun z => ofReal_mem_slitPlane.mpr z.im_pos)).mul
    ((h.pow 12).mul (continuous_ofReal.comp Ac))
lemma wp (s : ℂ) (z : ℍ) : W s ((1:ℝ) +ᵥ z) = W s z := by
  unfold W
  rw [periodic_of_isModInv vinv, UpperHalfPlane.vadd_im]

lemma parse (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => a n^2 * Real.exp (-π * (4*(n:ℝ)) * y)) (↑(avg y):ℂ) := by
  have h := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp (h := 1) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
    (ModularFormClass.holo CuspForm.discriminant)
    (ModularFormClass.bdd_at_infty CuspForm.discriminant) hy
  rw [inv_one,one_mul,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc] at h
  have he (x : ℝ) : upperHalfPlaneAt (x,y) =
      (⟨(x:ℂ) + y * UpperHalfPlane.I,by simpa using hy⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simpa using upperHalfPlaneAt_coe (x := x) hy
  unfold avg A
  simp_rw [he]
  refine (Complex.hasSum_ofReal.mpr h).congr_fun fun n => ?_
  rw [ofReal_mul, ← sq]
  congr 3
  <;> ring

def M (s : ℂ) := (π:ℂ)^(-(s+11)) * Gamma (s+11) * ((4:ℂ)^(s+11))⁻¹
def Y (s : ℂ) (y : ℝ) := (y:ℂ)^(s+11-1)
lemma avgInt {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y => Y s y * (avg y:ℂ)) (Set.Ioi 0) ∧
    (∫ y in Set.Ioi (0:ℝ), Y s y * (avg y:ℂ)) = M s * series s := by
  have hp (n : ℕ) : a n^2 = 0 ∨ 0 < 4*(n:ℝ) := by
    cases n
    · simp
    · right; positivity
  have hh : Summable fun n : ℕ => ‖a n^2‖ / (4*(n:ℝ))^(s+11).re := by
    refine ((summ (s+11).re (by simp; linarith)).mul_left (((4:ℝ)^(s+11).re)⁻¹)).congr fun n => ?_
    rw [norm_pow, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have h := mellinPi (s := s+11) (F := fun y => (avg y:ℂ)) hp (by simp; linarith) parse hh
  refine ⟨h.1,h.2.trans ?_⟩
  rw [M, series,mul_assoc _ (((4:ℂ)^(s+11))⁻¹)]
  apply congrArg (((π:ℂ)^(-(s+11)) * Gamma (s+11)) * ·)
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [ofReal_mul,mul_cpow_ofReal_nonneg (by norm_num) (by positivity), ofReal_natCast,coef]
  push_cast
  ring

lemma horizontal (s : ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ((y^2)⁻¹:ℝ) • W s (upperHalfPlaneAt (x,y)) =
    Y s y * (A (upperHalfPlaneAt (x,y)):ℂ) := by
  rw [W,V, upperHalfPlaneAt_im (p := (x,y)) hy, Y, Complex.real_smul, ofReal_inv, ofReal_pow]
  have hy' : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [cpow_sub _ _ hy',cpow_add _ _ hy',cpow_one,show (11:ℂ)=((11:ℕ):ℂ) by norm_num,cpow_natCast]
  field_simp
  <;> ring

lemma avgNorm (s : ℂ) {y : ℝ} (hy : 0 < y) :
    ∫ x in Set.Ico (0:ℝ) 1, ‖((y^2)⁻¹:ℝ) • W s (upperHalfPlaneAt (x,y))‖ =
      ‖Y s y * (avg y:ℂ)‖ := by
  have h (x) : 0 ≤ A (upperHalfPlaneAt (x,y)) := sq_nonneg _
  have h0 : 0 ≤ avg y := integral_nonneg h
  simp_rw [horizontal s hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h _),
    Real.norm_of_nonneg h0, integral_const_mul]
  rfl

lemma fint (f : ℍ → ℂ) (hc : Continuous f)
    (hi : IntegrableOn (fun y : ℝ => ∫ x in Set.Ico (0:ℝ) 1,
      ‖((y^2)⁻¹:ℝ) • f (upperHalfPlaneAt (x,y))‖) (Set.Ioi 0)) :
    IntegrableOn f unitHorocycleStrip := by
  rw [integrableOn_iff_euclid measurableSet_strip, image_strip]
  have hR : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0) =
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  unfold IntegrableOn
  rw [hR]
  have hm : Measurable (fun p : ℝ × ℝ => f (upperHalfPlaneAt p)) :=
    hc.measurable.comp upper_half_plane_at_measurable
  have hme : Measurable (fun p : ℝ × ℝ => ((p.2^2)⁻¹:ℝ) • f (upperHalfPlaneAt p)) :=
    (measurable_snd.pow_const 2).inv.smul hm
  refine (integrable_prod_iff' hme.aestronglyMeasurable).mpr ⟨?_,hi⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change IntegrableOn (fun x : ℝ => ((y^2)⁻¹:ℝ) • f (upperHalfPlaneAt (x,y))) (Set.Ico 0 1)
  simp_rw [upper_half_plane_at_mk _ (show 0 < y from hy)]
  have ht : Continuous (fun x : ℝ => ((y^2)⁻¹:ℝ) • f (halfPlanePoint x y hy)) :=
    (hc.comp (continuous_half_plane_row hy)).const_smul ((y^2)⁻¹:ℝ)
  exact ht.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

lemma stripInt {s : ℂ} (hs : 1 < s.re) : IntegrableOn (W s) unitHorocycleStrip := by
  apply fint _ (wc s)
  exact IntegrableOn.congr_fun (avgInt hs).1.integrable.norm
    (fun y hy => (avgNorm s hy).symm) measurableSet_Ioi

lemma stripEq {s : ℂ} (hs : 1 < s.re) :
    (∫ z in unitHorocycleStrip, W s z) = M s * series s := by
  rw [integral_strip_eq (stripInt hs),← (avgInt hs).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc, ← integral_smul]
  simp_rw [horizontal s hy, integral_const_mul, integral_complex_ofReal]
  rfl
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Euler, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open Complex MordellHecke MordellReduction

set_option maxHeartbeats 1600000 in
lemma gen (b : ℕ → ℂ) (A P x : ℂ) (h0 : b 0 = 1) (h1 : b 1 = A)
    (recb : ∀ n, b (n+2) = A*b (n+1) - P*b n)
    (hs : Summable fun n => b n ^ 2 * x ^ n) :
    (∑' n, b n ^ 2 * x ^ n) * ((1-P*x)*(1-(A^2-2*P)*x+(P*x)^2)) = 1+P*x := by
  let f (n : ℕ) := b n ^ 2 * x ^ n
  have ht (j : ℕ) : Summable fun n => f (n+j) := (summable_nat_add_iff j).mpr hs
  have H : (fun n => f (n+3)) = fun n =>
      (A^2-P)*x * f (n+2) - P*(A^2-P)*x^2 * f (n+1) + P^3*x^3 * f n := by
    funext n
    unfold f
    rw [recb (n+1), recb n, pow_add, pow_add, pow_add]
    ring
  have hh := congrArg (fun g : ℕ → ℂ => ∑' n, g n) H
  rw [((ht 2 |>.mul_left _).sub (ht 1 |>.mul_left _)).tsum_add (hs.mul_left _),
    (ht 2 |>.mul_left _).tsum_sub (ht 1 |>.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_mul_left] at hh
  change Summable f at hs
  have t0 : ∑' n, f (n+1) = (∑' n, f n) - f 0 := by rw [hs.tsum_eq_zero_add]; ring
  have t1 : ∑' n, f (n+2) = (∑' n, f (n+1)) - f 1 := by rw [(ht 1).tsum_eq_zero_add]; ring
  have t2 : ∑' n, f (n+3) = (∑' n, f (n+2)) - f 2 := by rw [(ht 2).tsum_eq_zero_add]; ring
  rw [t2, t1, t0] at hh
  unfold f at hh
  rw [h0,h1,recb 0, h0, show 0+1=1 by rfl,h1] at hh
  linear_combination hh

def den (s : ℂ) (p : ℕ) :=
  let u := (p : ℂ) ^ (-s)
  (1 - u) * (1 - ((a p)^2 / (p : ℂ)^11 - 2) * u + u^2)

lemma alg (A P x u t : ℂ) (hp : P ≠ 0) (hu : P*x=u)
    (h : t * ((1-P*x)*(1-(A^2-2*P)*x+(P*x)^2)) = 1+P*x) :
    t * ((1-u)*(1-(A^2/P-2)*u+u^2)) = 1+u := by
  rw [←hu, show (A^2/P-2)*(P*x) = (A^2-2*P)*x by field_simp]
  exact h

lemma local_eq {s : ℂ} (hs : 1 < s.re) (p : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, coef s (p^k)) * den s p = 1 + (p : ℂ)^(-s) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let b (n : ℕ) := a (p^n)
  have hr (n : ℕ) : b (n+2) = a p*b (n+1) - (p:ℂ)^11*b n := by
    have h := fourierRecurrence hp (p^(n+1))
    rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero _)), pow_succ' p n,
      Nat.mul_div_cancel_left _ hp.pos] at h
    unfold b
    rw [pow_succ' p (n+1), pow_succ' p n]
    exact eq_sub_of_add_eq h
  let x := ((p:ℂ)^(s+11))⁻¹
  have e : (fun k : ℕ => coef s (p^k)) = fun k => b k ^ 2 * x ^ k := by
    funext k
    simp only [coef,b,x, Nat.cast_pow, ← natCast_cpow_natCast_mul, mul_comm (k:ℂ),
      cpow_mul_nat,inv_pow,div_eq_mul_inv]
  have he := (csum hs).comp_injective (pow_right_strictMono₀ hp.one_lt).injective
  change Summable (fun k : ℕ => coef s (p^k)) at he
  rw [e] at he ⊢
  have h := gen b (a p) ((p:ℂ)^11) x (by simp [b]) (by simp [b]) hr he
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : (p:ℂ)^11 * x = (p:ℂ)^(-s) := by
    unfold x
    rw [cpow_add _ _ hp0, cpow_neg, show (11:ℂ) = ((11:ℕ):ℂ) by norm_num, cpow_natCast,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
  exact alg (a p) _ x _ _ (pow_ne_zero _ hp0) hu h

def fac (s : ℂ) (p : ℕ) :=
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)

lemma ratio {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) (d t : ℂ)
    (hh : t * d = 1 + (p:ℂ)^(-s)) :
    t * (1 - (p:ℂ)^(-(2*s)))⁻¹ / (1-(p:ℂ)^(-s))⁻¹ = d⁻¹ := by
  let u := (p:ℂ)^(-s)
  have hun : ‖u‖ < 1 := by
    rw [show u = _ from rfl, norm_natCast_cpow_of_pos p.property.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  have h1 : 1-u ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hun; exact lt_irrefl _ hun
  have h2 : 1+u ≠ 0 := fun h => by
    rw [show u = -1 by linear_combination h, norm_neg, norm_one] at hun
    exact lt_irrefl _ hun
  have ht : (p:ℂ)^(-(2*s)) = u^2 := by
    unfold u
    rw [← cpow_mul_nat, show -(2*s) = -s * ((2:ℕ):ℂ) by push_cast; ring]
  have hd := right_ne_zero_of_mul (hh.trans_ne h2)
  change t * (1 - (p:ℂ)^(-(2*s)))⁻¹ / (1-u)⁻¹ = d⁻¹
  rw [ht, show 1-u^2=(1-u)*(1+u) by ring, div_inv_eq_mul, (eq_div_iff hd).mpr hh]
  change (1+u)/d * ((1-u)*(1+u))⁻¹ * (1-u) = d⁻¹
  field_simp

lemma facid (s : ℂ) : fac s = {p : ℕ | p.Prime}.mulIndicator (fun p => (den s p)⁻¹) := by
  funext p
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp)]
    unfold den fac
    rw [if_pos hp, aeq p hp.pos]
  · rw [Set.mulIndicator_of_notMem hp]
    unfold fac
    rw [if_neg hp]

lemma cm (s : ℂ) {m n : ℕ} (hc : m.Coprime n) : coef s (m*n) = coef s m * coef s n := by
  unfold coef
  rw [av m n hc, Nat.cast_mul, natCast_mul_natCast_cpow, mul_pow, mul_div_mul_comm]

lemma ep {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' e, coef s (p.val ^ e)) (series s) :=
  EulerProduct.eulerProduct_hasProd (f := coef s) (by simp [coef]) (cm s)
    (csum hs).norm (by simp [coef])

lemma epAux {s : ℂ} (hs : 1 < s.re) (v d : ℕ → ℂ) (b : ℂ)
    (hp : HasProd (fun p : Nat.Primes => v p.val) b)
    (he : ∀ p : ℕ, p.Prime → v p * d p = 1 + (p:ℂ)^(-s)) :
    HasProd ({p : ℕ | p.Prime}.mulIndicator (fun p => (d p)⁻¹))
      (b * riemannZeta (2*s) / riemannZeta s) := by
  have hz := (hp.mul (riemannZeta_eulerProduct_hasProd (s := 2*s) (by simp; linarith))).div₀
    (riemannZeta_eulerProduct_hasProd hs) (riemannZeta_ne_zero_of_one_lt_re hs)
  apply hasProd_subtype_iff_mulIndicator.mp
  exact hz.congr_fun fun p => (ratio hs p _ _ (he p.val p.property)).symm

lemma euler {s : ℂ} (hs : 1 < s.re) :
    HasProd (fac s) (series s * riemannZeta (2*s) / riemannZeta s) := by
  rw [facid]
  exact epAux hs (fun p => ∑' e : ℕ, coef s (p ^ e)) (den s) (series s) (ep hs) (local_eq hs)
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Factors, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open Complex
open scoped Real

def G (s : ℂ) := Gammaℝ (s+1) * Gammaℝ (s+11) * Gammaℝ (s+12)
def xi (s : ℂ) := 1 + s*(s-1)*completedRiemannZeta₀ s

lemma xiEq {s : ℂ} (hs : 1 < s.re) :
    xi s = s*(s-1)*Gammaℝ s*riemannZeta s := by
  have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (by intro h; simp [← h] at hs)
  have hg := Gammaℝ_ne_zero_of_re_pos (s := s) (by linarith)
  rw [xi, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq]
  field_simp
  ring

lemma twopi (s : ℂ) : Gammaℂ s = 2 * (2:ℂ)^(-s) * (π:ℂ)^(-s) * Gamma s := by
  have h := mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le (-s)
  push_cast at h
  rw [Gammaℂ_def, h]
  ring

lemma twos (s : ℂ) : (2:ℂ)^13 * ((4:ℂ)^(s+11))⁻¹ =
    4 * (2:ℂ)^(-s) * (2:ℂ)^(-(s+11)) := by
  have h := natCast_mul_natCast_cpow 2 2 (s+11)
  norm_num at h
  rw [h, mul_inv, cpow_neg,cpow_neg]
  have he : (2:ℂ)^(s+11) = (2:ℂ)^s * 2^11 := by
    rw [cpow_add _ _ (by norm_num)]
    norm_cast
  rw [he, mul_inv]
  ring

lemma gammas (s : ℂ) : Gammaℝ s * G s =
    (2:ℂ)^13 * ((4:ℂ)^(s+11))⁻¹ * (π:ℂ)^(-s) * Gamma s *
      (π:ℂ)^(-(s+11)) * Gamma (s+11) := by
  have he : s+12 = s+11+1 := by ring
  rw [G, he, mul_assoc (Gammaℝ (s+1)), ← mul_assoc (Gammaℝ s),
    Gammaℝ_mul_Gammaℝ_add_one, Gammaℝ_mul_Gammaℝ_add_one, twopi, twopi,twos]
  ring

lemma finishFactors {s : ℂ} (hs : 1 < s.re) (b : ℂ) :
    (2:ℂ)^13*(s*(s-1)*(π:ℂ)^(-s)*Gamma s * riemannZeta (2*s) *
      ((π:ℂ)^(-(s+11)) * Gamma (s+11) * ((4:ℂ)^(s+11))⁻¹ * b)) =
    xi s * G s * (b * riemannZeta (2*s) / riemannZeta s) := by
  rw [xiEq hs, mul_right_comm _ (riemannZeta s) (G s), mul_assoc _ (Gammaℝ s) (G s), gammas]
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [mul_assoc _ (riemannZeta s),mul_div_cancel₀ _ hz]
  ring
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Assemble, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
noncomputable section
namespace DeltaRankin
open MeasureTheory DRMeasure
open scoped UpperHalfPlane

def kernel (s z : ℂ) := ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s

lemma foldW (z : ℍ) (s : ℂ) : folded (W s) z =
    (∑' r : CosetIdx, ((r.out⁻¹ • z).im:ℂ)^s) * V z := by
  rw [folded, ← tsum_mul_right]
  exact tsum_congr fun r => congrArg (((r.out⁻¹ • z).im:ℂ)^s * ·) (isModInv_gamma0 vinv _ z)

lemma kernelEq {s : ℂ} (hs : 1 < s.re) :
    (fun z : ℍ => (z.im:ℂ)^2 * kernel s z) = fun z => K s * folded (W s) z := by
  funext z
  rw [kernel, delta_eq, UpperHalfPlane.coe_im, eisen z hs, foldW, V, A,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

lemma result {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (kernel s) dom ∧
    ∃ l : ℂ, HasProd (fac s) l ∧
      (2:ℂ)^13 * (∫ z in dom, kernel s z) = xi s * G s * l := by
  obtain ⟨hi,he⟩ := unfoldInt (wc s) (wp s) (stripInt hs)
  obtain ⟨hc,hv⟩ := convertDom (kernel s)
  rw [kernelEq hs] at hc hv
  refine ⟨hc.mpr (hi.const_mul _), _, euler hs, ?_⟩
  rw [hv,integral_const_mul,he,stripEq hs]
  exact finishFactors hs (series s)
end DeltaRankin
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
theorem Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    let xi := fun s : ℂ => 1 + s * (s-1) * completedRiemannZeta₀ s
    let delta := fun z : ℂ => ∑' n : ℕ, (tau (n+1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
    let theta := fun (z : ℂ) (u : ℝ) => ∑' w : ℤ × ℤ,
      if w = (0,0) then (0 : ℝ) else
        Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))
    let E := fun (z s : ℂ) => (1 + s * (s-1) *
      (∫ u : ℝ in Set.Ioi 1, (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s)))) / 2
    let dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}
    let kernel := fun (s z : ℂ) => ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s
    let R := fun s : ℂ => (2 : ℂ)^13 * (∫ z in dom, kernel s z)
    ∀ s : ℂ, 1 < s.re →
      MeasureTheory.IntegrableOn (kernel s) dom ∧
      ∃ l : ℂ, HasProd (fac s) l ∧ R s = xi s * G s * l) := by
  exact fun _ hs => DeltaRankin.result hs
end SignedDelta
