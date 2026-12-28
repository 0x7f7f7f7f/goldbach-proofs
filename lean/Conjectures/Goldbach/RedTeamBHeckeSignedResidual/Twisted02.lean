import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Twisted01
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastTwisted02 (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Source module RedTeamAHeckeMomentShadow.DeltaAverage. -/
namespace SignedDelta
namespace HeckeShadow.Linear

open Finset Filter

noncomputable section

theorem theta :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, wt p) / (n:ℝ))
      atTop (nhds 1) := by
  have h := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact h.congr fun n => by simp [Function.comp_apply,Chebyshev.theta_eq_sum_primesLE_log,wt]

theorem weighted_compare (f : ℕ → ℝ) (hf : ∀ p, p.Prime → |f p| ≤ 1) (n : ℕ) :
    |Real.log n * ∑ p ∈ n.primesLE, f p - ∑ p ∈ n.primesLE, wt p * f p| ≤
      (n.primeCounting:ℝ)*Real.log n - ∑ p ∈ n.primesLE, wt p := by
  rw [mul_sum,← Nat.primesLE_card_eq_primeCounting,← nsmul_eq_mul,← sum_const,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun p hp => ?_))
  obtain ⟨hpn,hp'⟩ := Nat.mem_primesLE.mp hp
  have h : wt p ≤ Real.log n := Real.log_le_log (by exact_mod_cast hp'.pos)
    (by exact_mod_cast hpn)
  rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr h) (hf p hp')

theorem unweight {f : ℕ → ℝ} (hf : ∀ p, p.Prime → |f p| ≤ 1)
    {l : ℝ} (h : Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, wt p * f p) / (n:ℝ))
      atTop (nhds l)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, f p) / (n.primeCounting:ℝ))
      atTop (nhds l) := by
  have hb := Square.pi_log.sub theta
  rw [sub_self] at hb
  have hs : Tendsto (fun n : ℕ => Real.log n * (∑ p ∈ n.primesLE, f p) / n)
      atTop (nhds l) := by
    have hl := h.sub hb
    have hu := h.add hb
    rw [sub_zero] at hl
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · exact Eventually.of_forall fun n => by
        have hh := abs_le.mp (weighted_compare f hf n)
        simp only [← sub_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        linarith only [hh.1]
    exact Eventually.of_forall fun n => by
      have hh := abs_le.mp (weighted_compare f hf n)
      simp only [← sub_div,← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      linarith only [hh.2]
  have hd := hs.div Square.pi_log (by norm_num)
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hnr : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hnr
  have hn0 := zero_lt_one.trans hnr
  rw [Pi.div_apply,div_div_div_cancel_right₀ hn0.ne',mul_comm (Real.log n),mul_div_mul_right _ _ hl.ne']

theorem prime_first :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, val p) / n.primeCounting)
      atTop (nhds 0) :=
  unweight (fun _ hp => Square.val_all hp) first_moment

theorem cheb_one :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, 2 * val p) / n.primeCounting)
      atTop (nhds 0) := by
  simpa only [← mul_sum,mul_div_assoc,mul_zero] using prime_first.const_mul 2

end

end HeckeShadow.Linear
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RationalTranslate. -/
namespace SignedDelta
/-! Rational translations of a level-one form have cusp width one. -/

namespace HeckeShadow.Twist

open Matrix Matrix.GeneralLinearGroup ConjAct Function.Periodic
open UpperHalfPlane hiding I
open scoped MatrixGroups Pointwise ModularForm

noncomputable section

def shift (x : ℚ) : GL (Fin 2) ℝ := upperRightHom (x:ℝ)
def level (x : ℚ) := toConjAct (shift x)⁻¹ • 𝒮ℒ

instance arith (x : ℚ) : (level x).IsArithmetic := by
  have h : GeneralLinearGroup.map (Rat.castHom ℝ) (upperRightHom x) = shift x := by
    ext i j
    rw [GeneralLinearGroup.map_apply]
    fin_cases i <;> fin_cases j <;> simp [shift,upperRightHom_apply]
  simpa only [level,map_inv,h] using Subgroup.IsArithmetic.conj 𝒮ℒ (upperRightHom x)⁻¹

theorem width (x : ℚ) : (level x).strictWidthInfty = 1 := by
  rw [level,Subgroup.strictWidthInfty_conj_of_upperTriangular 𝒮ℒ (g := shift x)
      (by simp [shift,upperRightHom_apply]),Subgroup.strictWidthInfty_SL2Z]
  simp [shift,upperRightHom_apply]

theorem period (x : ℚ) : 1 ∈ (level x).strictPeriods :=
  width x ▸ (level x).strictWidthInfty_mem_strictPeriods

theorem det_shift (x : ℚ) : ((shift x).det:ℝ) = 1 := by
  change (↑(shift x) : Matrix (Fin 2) (Fin 2) ℝ).det = 1
  simp [shift,upperRightHom_apply,Matrix.det_fin_two]

theorem shift_apply (x : ℚ) (z : ℍ) : ↑(shift x • z) = (x:ℂ) + (z:ℂ) := by
  rw [coe_smul_of_det_pos (by rw [det_shift]; exact zero_lt_one)]
  simp [num,denom,shift,upperRightHom_apply,add_comm]

def translate (f : CuspForm 𝒮ℒ 12) (x : ℚ) : CuspForm (level x) 12 :=
  CuspForm.translate f (shift x)

theorem translate_apply (f : CuspForm 𝒮ℒ 12) (x : ℚ) (z : ℍ) :
    translate f x z = f (shift x • z) := by
  change (CuspForm.translate f (shift x)) z = _
  rw [CuspForm.coe_translate,ModularForm.slash_apply,det_shift]
  rw [σ,det_shift,ite_eq_left zero_lt_one]
  simp [denom,shift,upperRightHom_apply]

theorem coeff_shift (f : CuspForm 𝒮ℒ 12) (x : ℚ) (n : ℕ) :
    (qExpansion 1 (translate f x)).coeff n = (qExpansion 1 f).coeff n * qParam 1 (x:ℂ)^n := by
  have h : 1 ∈ (𝒮ℒ).strictPeriods :=
    Subgroup.strictWidthInfty_SL2Z ▸ (𝒮ℒ).strictWidthInfty_mem_strictPeriods
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := translate f x)
    (c := fun m => (qExpansion 1 f).coeff m * qParam 1 (x:ℂ)^m)
    zero_lt_one (period x) (fun z => ?_) n
  rw [translate_apply]
  exact (ModularForm.hasSum_qExpansion f zero_lt_one h (shift x • z)).congr_fun (fun m => by
    rw [shift_apply,smul_eq_mul]
    simp only [qParam,mul_add,add_div,Complex.exp_add,mul_pow,mul_assoc])

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.PeriodicSeries. -/
namespace SignedDelta
/-! Entire continuation by finite Fourier inversion for arbitrary periodic weights. -/

namespace HeckeShadow.Twist

open Complex Filter Function.Periodic MordellHecke

noncomputable section

variable {Q : ℕ} [NeZero Q]

def addL (x : ℚ) (s : ℂ) :=
  ModularForm.L (by decide : (0:ℤ) < 12) (translate CuspForm.discriminant x) (s + 11/2)

theorem diff_addL (x : ℚ) : Differentiable ℂ (addL x) :=
  (CuspForm.differentiable_L _ _).comp (differentiable_id.add_const _)

theorem add_sum (x : ℚ) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n => qParam 1 (x:ℂ)^n * Linear.term s n) (addL x s) := by
  have hh : ((12:ℤ):ℝ)/2+1 < (s+11/2).re := by norm_num; linarith
  have h := CuspForm.hasSum_L (by decide : (0:ℤ) < 12) (translate CuspForm.discriminant x) hh
  rw [width,ofReal_one,one_cpow,one_mul] at h
  refine h.congr_fun (fun n => ?_)
  rw [coeff_shift,Linear.term,← mul_div_assoc,mul_comm]
  rfl

def rat (j : ZMod Q) : ℚ := (j.val:ℚ)/Q

theorem phase (j : ZMod Q) (n : ℕ) :
    qParam 1 (rat j:ℂ)^n = ZMod.stdAddChar (j * (n:ZMod Q)) := by
  have ht := ZMod.toCircle_natCast (N := Q) (j.val*n)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val] at ht
  rw [ZMod.stdAddChar_apply,ht,qParam,rat,ofReal_one,div_one,← exp_nat_mul]
  push_cast
  congr 1
  ring

def L (f : ZMod Q → ℂ) (s : ℂ) :=
  (Q:ℂ)⁻¹ * ∑ j : ZMod Q, ZMod.dft f j * addL (rat j) s

def term (f : ZMod Q → ℂ) (s : ℂ) (n : ℕ) := f n * Linear.term s n

theorem diff_L (f : ZMod Q → ℂ) : Differentiable ℂ (L f) :=
  by
    unfold L
    exact (differentiable_const _).mul (Differentiable.fun_sum (fun j _ =>
      (differentiable_const _).mul (diff_addL (rat j))))

theorem term_sum (f : ZMod Q → ℂ) {s : ℂ} (hs : 2 < s.re) :
    HasSum (term f s) (L f s) := by
  have h := hasSum_sum (s := Finset.univ)
    (f := fun j : ZMod Q => fun n : ℕ =>
      ZMod.dft f j * (qParam 1 (rat j:ℂ)^n * Linear.term s n))
    (a := fun j => ZMod.dft f j * addL (rat j) s)
    (fun j _ => (add_sum (rat j) hs).mul_left _)
  refine (h.mul_left (Q:ℂ)⁻¹).congr_fun (fun n => ?_)
  have hi := congrFun (ZMod.dft.symm_apply_apply f) (n:ZMod Q)
  rw [ZMod.invDFT_apply] at hi
  simp only [smul_eq_mul] at hi
  rw [term,← hi,mul_assoc,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [phase]; ring)

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.LocalFactors. -/
namespace SignedDelta
/-!
Adapted from Conjectures.Goldbach.Shimura1975PositiveLogDerivative,
relaxing the unit norm hypothesis so bad Euler factors can be omitted.
-/

namespace HeckeShadow.Twist.Local

open Complex Filter Nat ShimuraPos

noncomputable section

theorem small {p : Primes} {s : ℂ} (hs : s ∈ U) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖a * q p s‖ < 1 := by
  change 1 < s.re at hs
  rw [norm_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha)
  rw [q, norm_natCast_cpow_of_pos p.property.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (pgt p) (by linarith)

theorem nz {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1) {s : ℂ} (hs : s ∈ U)
    (p : Primes) : lin a p s ≠ 0 := by
  have h := small (p := p) hs (ha p)
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

theorem loc {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1) :
    HasProdLocallyUniformlyOn (lin a) (P a) U := by
  unfold P lin
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact op
  intro K hK hc
  rcases K.eq_empty_or_nonempty with e|ne
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, e] using tendstoUniformlyOn_empty
  obtain ⟨w, hw, hm⟩ := hc.exists_isMinOn ne continuous_re.continuousOn
  have hw' : 1 < w.re := hK hw
  have hu : Summable fun p : Primes => (p.val : ℝ) ^ (-w.re) :=
    (Real.summable_nat_rpow.mpr (show -w.re < -1 by linarith)).subtype Nat.Prime
  refine hu.hasProdUniformlyOn_one_add hc (.of_forall fun p z hz => ?_) ?_
  · rw [norm_neg, norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (ha p))
    rw [q, norm_natCast_cpow_of_pos p.property.pos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (pgt p).le (neg_le_neg (hm hz))
  · intro p
    exact (continuous_const.mul (show Continuous (q p) from
      (show Differentiable ℂ (q p) from fun s => (dq p s).differentiableAt).continuous)).neg.continuousOn

theorem dp {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1) {s : ℂ} (hs : s ∈ U) :
    DifferentiableAt ℂ (P a) s := by
  refine ((loc ha).differentiableOn (.of_forall fun b => ?_) op).differentiableAt (op.mem_nhds hs)
  simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (s := U) (u := b)
    (f := lin a) (fun p _ z _ => (dl a p z).differentiableWithinAt)

theorem sumP {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1) {s : ℂ} (hs : s ∈ U)
    (hn : P a s ≠ 0) :
    HasSum (fun p => logDeriv (lin a p) s) (logDeriv (P a) s) := by
  refine (logDeriv_tendsto op hs (loc ha) (.of_forall fun b => ?_) hn).congr fun b => ?_
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (s := U) (u := b)
      (f := lin a) (fun p _ z _ => (dl a p z).differentiableWithinAt)
  · rw [logDeriv_fun_prod (fun p _ => nz ha hs p) (fun p _ => dl a p s)]

theorem localSum {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1) {s : ℂ} (hs : s ∈ U)
    (p : Primes) : HasSum (coeff (a p) p s) (logDeriv (lin a p) s) := by
  have hd := (((dq p s).const_mul (a p)).const_sub 1).deriv
  change deriv (lin a p) s = _ at hd
  rw [logDeriv_apply, hd]
  have e : (Real.log p.val : ℂ) = log (p.val : ℂ) := by
    rw [ofReal_log (by positivity), ofReal_natCast]
  have h := (hasSum_geometric_of_norm_lt_one (small (p := p) hs (ha p))).mul_left
    ((Real.log p.val : ℂ) * (a p * q p s))
  unfold lin
  rw [show -(a p * (q p s * log (p.val : ℂ) * -1)) / (1 - a p * q p s) =
      (Real.log p.val : ℂ) * (a p * q p s) * (1 - a p * q p s)⁻¹ by rw [e, div_eq_mul_inv]; ring]
  exact h.congr_fun fun k => by unfold coeff; rw [pow_succ]; ring

end

end HeckeShadow.Twist.Local
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.CharacterEuler. -/
namespace SignedDelta
/-! Euler product of the character twists, including the omitted primes. -/

namespace HeckeShadow.Twist

open Complex Filter MordellHecke ShimuraPos
open HeckeShadow.Linear (alpha alpha_coeff alpha_conj norm_alpha prime_rec rec_series)
open scoped ComplexConjugate

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

def char (p : Nat.Primes) := χ (p.val:ZMod Q)
def left (p : Nat.Primes) := char χ p * alpha p
def right (p : Nat.Primes) := char χ p * conj (alpha p)

omit [NeZero Q] in
theorem left_bd (p : Nat.Primes) : ‖left χ p‖ ≤ 1 := by
  rw [left,norm_mul,norm_alpha,mul_one]
  exact χ.norm_le_one _

omit [NeZero Q] in
theorem right_bd (p : Nat.Primes) : ‖right χ p‖ ≤ 1 := by
  rw [right,norm_mul,norm_conj,norm_alpha,mul_one]
  exact χ.norm_le_one _

def invL (s : ℂ) := P (left χ) s * P (right χ) s

theorem ep {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' k, term χ s (p.val^k)) (L χ s) := by
  have h (m n : ℕ) (hc : m.Coprime n) : term χ s (m*n) = term χ s m * term χ s n := by
    rw [term,Nat.cast_mul,map_mul,Linear.term_mul s hc,term,term,mul_mul_mul_comm]
  have ht := term_sum χ hs
  rw [← ht.tsum_eq]
  exact EulerProduct.eulerProduct_hasProd (by simp [term,Linear.term]) (fun hc => h _ _ hc)
    ht.summable.norm (by simp [term,Linear.term])

omit [NeZero Q] in
theorem local_den (p : Nat.Primes) (s : ℂ) :
    let x := char χ p * ((p.val:ℂ)^(s+11/2))⁻¹
    1 - a p.val * x + (p.val:ℂ)^11*x^2 = lin (left χ) p s * lin (right χ) p s := by
  let x := char χ p * ((p.val:ℂ)^(s+11/2))⁻¹
  let B := (p.val:ℂ)^(11/2:ℂ)
  have hp := ppos p
  have hv : B * x = char χ p * q p s := by
    unfold B x q
    rw [cpow_add _ _ hp,cpow_neg,mul_inv_rev,mul_left_comm,← mul_assoc ((p.val:ℂ)^(11/2:ℂ))]
    rw [mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (.inl hp)),one_mul]
  have hb : B^2 = (p.val:ℂ)^11 := by
    unfold B
    rw [← cpow_mul_nat]
    norm_num
  have hq : (p.val:ℂ)^11 * x^2 = (char χ p * q p s)^2 := by rw [← hb,← mul_pow,hv]
  change 1 - a p.val * x + (p.val:ℂ)^11*x^2 = _
  rw [hq,alpha_coeff,mul_assoc,show (p.val:ℂ)^(11/2:ℂ)*x = char χ p * q p s from hv,
    lin,lin,left,right]
  linear_combination -(char χ p * q p s)^2 * alpha_conj p

theorem local_euler {s : ℂ} (hs : 2 < s.re) (p : Nat.Primes) :
    (∑' k, term χ s (p.val^k)) * (lin (left χ) p s * lin (right χ) p s) = 1 := by
  let b (k : ℕ) := a (p.val^k)
  let x := char χ p * ((p.val:ℂ)^(s+11/2))⁻¹
  have hf : (fun k => term χ s (p.val^k)) = fun k => b k * x^k := by
    funext k
    simp only [term,Linear.term,b,x,char,Nat.cast_pow,← natCast_cpow_natCast_mul,cpow_nat_mul,
      inv_pow,div_eq_mul_inv,mul_pow,map_pow]
    ring
  have h := (term_sum χ hs).summable.comp_injective (pow_right_strictMono₀ p.property.one_lt).injective
  change Summable (fun k => term χ s (p.val^k)) at h
  rw [hf] at h ⊢
  rw [← local_den]
  exact rec_series b _ _ x (by simp [b]) (by simp [b]) (prime_rec p) h

theorem euler_aux {s : ℂ} (hs : 2 < s.re) : L χ s * invL χ s = 1 := by
  have hu : s ∈ U := by change 1 < s.re; linarith
  have h := (ep χ hs).mul (((Local.loc (left_bd χ)).hasProd hu).mul
    ((Local.loc (right_bd χ)).hasProd hu))
  exact (h.congr_fun (g := fun _ => 1) (fun p => (local_euler χ hs p).symm)).unique hasProd_one

omit [NeZero Q] in
theorem diff_invL {s : ℂ} (hs : s ∈ U) : DifferentiableAt ℂ (invL χ) s :=
  (Local.dp (left_bd χ) hs).fun_mul (Local.dp (right_bd χ) hs)

theorem euler {s : ℂ} (hs : 1 < s.re) : L χ s * invL χ s = 1 := by
  have hd : DifferentiableOn ℂ (fun s => L χ s * invL χ s) U :=
    fun s h => ((diff_L χ s).fun_mul (diff_invL χ h)).differentiableWithinAt
  have hc : IsPreconnected U := (convex_halfSpace_gt reLm.isLinear 1).isPreconnected
  have h₀ : (3:ℂ) ∈ U := by norm_num [U]
  have ht : (fun z => L χ z * invL χ z) =ᶠ[nhds (3:ℂ)] fun _ => (1:ℂ) := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (by norm_num : (2:ℝ) < (3:ℂ).re))] with z hz
    exact euler_aux χ hz
  exact (hd.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc h₀ ht hs

theorem nonzero_open {s : ℂ} (hs : 1 < s.re) : L χ s ≠ 0 ∧ invL χ s ≠ 0 :=
  mul_ne_zero_iff.mp (by rw [euler χ hs]; exact one_ne_zero)

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.LandauCone. -/
namespace SignedDelta
/-!
An Euler product with nonnegative power sums of local parameters
lies in the cone of completely monotone functions of ShimBoundary.
-/

namespace HeckeShadow.Twist

open Filter Complex ShimBoundary Finset
open scoped ComplexOrder ComplexConjugate

noncomputable section

theorem good_exp {X : ℝ} {f : ℝ → ℂ} (h : Good X f) :
    Good X (fun x => cexp (f x)) := by
  refine Good.series (u := fun n x => f x ^ n * (n.factorial:ℂ)⁻¹) (fun n => ?_) ?_
  · exact (h.pow n).mul (.const (inv_nonneg.mpr (Nat.cast_nonneg _)))
  intro x _
  simpa only [exp_eq_exp_ℂ,div_eq_mul_inv] using NormedSpace.expSeries_div_hasSum_exp (f x)

def block {ι : Type} [Fintype ι] (a : ι → ℂ) (u : ℂ) := (∏ i, (1 - a i * u))⁻¹

theorem good_block {ι : Type} [Fintype ι] (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hc : ∀ k : ℕ, (0:ℂ) ≤ ∑ i, a i ^ k) (p : Nat.Primes) :
    Good 1 (fun x => block a (((p.val:ℝ)^(-x):ℝ):ℂ)) := by
  let u := fun x : ℝ => (((p.val:ℝ)^(-x):ℝ):ℂ)
  let f := fun x : ℝ => ∑ i, -Complex.log (1 - a i * u x)
  have hu (x : ℝ) (hx : 1 < x) (i : ι) : ‖a i * u x‖ < 1 := by
    rw [norm_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (ha i))
    rw [show u x = (((p.val:ℝ)^(-x):ℝ):ℂ) from rfl,Complex.norm_of_nonneg (by positivity)]
    exact (ShimBoundary.small p.property hx).2
  have hg : Good 1 f := by
    have H : Good 1 u := .atom (ShimuraPos.pgt p)
    refine Good.series (u := fun k x => ((∑ i, a i^k) * (k:ℂ)⁻¹) * (u x)^k)
      (fun k => (Good.const (mul_nonneg (hc k) (inv_nonneg.mpr (Nat.cast_nonneg _)))).mul (H.pow k)) ?_
    intro x hx
    have hs := hasSum_sum (s := univ)
      (f := fun i (k : ℕ) => (a i * u x)^k / (k:ℂ)) (a := fun i => -Complex.log (1 - a i * u x))
      (fun i _ => hasSum_taylorSeries_neg_log (hu x hx i))
    exact hs.congr_fun (fun k => by
      simp only [sum_mul,mul_pow,div_eq_mul_inv]
      exact sum_congr rfl fun _ _ => by ring)
  refine Good.lim (l := atTop (α := ℕ)) (P := fun _ => True)
    (u := fun _ x => cexp (f x)) (.of_forall fun _ => trivial) (fun _ _ => good_exp hg) ?_
  intro x hx
  have hn (i : ι) : 1 - a i * u x ≠ 0 := by
    intro e
    have h := hu x hx i
    rw [← sub_eq_zero.mp e,norm_one] at h
    exact lt_irrefl _ h
  have he : cexp (f x) = block a (u x) := by
    rw [show f x = ∑ i, -Complex.log (1 - a i * u x) from rfl,exp_sum,block,← prod_inv_distrib]
    exact prod_congr rfl fun i _ => by rw [exp_neg,exp_log (hn i)]
  rw [he]
  exact tendsto_const_nhds

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.NineFactors. -/
namespace SignedDelta
/-! The nine Euler parameters of ζ² Sym²Δ times a twist and its conjugate. -/

namespace HeckeShadow.Twist

open Complex ShimBoundary Finset
open scoped ComplexOrder ComplexConjugate

noncomputable section

def nine (a w : ℂ) : Fin 9 → ℂ :=
  ![1,1,1,a^2,conj (a^2),w*a,w*conj a,conj (w*a),conj (w*conj a)]

theorem nine_bound {a w : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ ≤ 1) :
    ∀ i, ‖nine a w i‖ ≤ 1 := by
  intro i
  fin_cases i <;> simp [nine,norm_pow,ha,hw]

theorem power_pos {u v : ℂ} (hu : u * conj u = 1) (hv : ‖v‖ ≤ 1) :
    0 ≤ 3 + u^2 + (conj u)^2 + v*u + v*conj u + conj v * conj u + conj v*u := by
  let t := 2 * u.re
  have h₁ : u + conj u = (t:ℂ) := by rw [add_conj]
  have h₂ : 0 ≤ 1 + t^2 + 2*v.re*t := by
    have h := (abs_re_le_norm v).trans hv
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,one_pow] at h'
    nlinarith [sq_nonneg (t+v.re)]
  apply le_trans (b := ((1 + t^2 + 2*v.re*t:ℝ):ℂ)) (zero_le_real.mpr h₂)
  apply le_of_eq
  rw [ofReal_add,ofReal_add,ofReal_one,ofReal_pow,ofReal_mul (2*v.re) t,← add_conj v,← h₁]
  linear_combination 2 * hu

theorem nine_pos {a w : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    0 ≤ ∑ i, nine a w i ^ k := by
  have hu : (a^k) * conj (a^k) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,norm_pow,ha,one_pow,one_pow,ofReal_one]
  have hv : ‖w^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
  have h := power_pos hu hv
  simp only [nine,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,one_pow,add_zero,mul_pow,map_mul,map_pow,conj_conj]
  simp only [map_pow] at h
  convert h using 1
  ring

theorem nine_good (p : Nat.Primes) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Good 1 (fun x => block (nine (Linear.alpha p) w) (((p.val:ℝ)^(-x):ℝ):ℂ)) :=
  good_block _ (nine_bound (Linear.norm_alpha p) hw) (nine_pos (Linear.norm_alpha p) hw) p

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.LandauProduct. -/
namespace SignedDelta
namespace HeckeShadow.Twist

open Complex ShimBoundary Filter ShimuraPos
open scoped ComplexOrder ComplexConjugate

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

def w (y : ℂ) (p : Nat.Primes) := char χ p * q p y
def facPair (z : ℂ) (p : Nat.Primes) := lin (left χ) p z * lin (right χ) p z
def den (y : ℂ) (p : Nat.Primes) (x : ℝ) :=
  lin 1 p x * (lin 1 p x * lin 1 p x * lin Linear.beta p x * lin (ca Linear.beta) p x) *
    facPair χ ((x:ℂ)+y) p * conj (facPair χ ((x:ℂ)+y) p)

omit [NeZero Q] in
theorem w_bd {y : ℂ} (hy : y.re = 0) (p : Nat.Primes) : ‖w χ y p‖ ≤ 1 := by
  rw [w,norm_mul,q,norm_natCast_cpow_of_pos p.property.pos,neg_re,hy,neg_zero,
    Real.rpow_zero,mul_one]
  exact χ.norm_le_one _

theorem nine_eq (a b v : ℂ) (z : ℝ) :
    ((1-(z:ℂ)) * ((1-z)*(1-z)*(1-a^2*z)*(1-conj (a^2)*z)) *
      ((1-b*a*(z*v))*(1-b*conj a*(z*v))) *
      conj ((1-b*a*(z*v))*(1-b*conj a*(z*v))))⁻¹ = block (nine a (b*v)) z := by
  simp only [block,nine,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.prod_empty,mul_one,one_mul,map_mul,map_sub,map_one,conj_ofReal]
  have perm (c d r s : ℂ) : c*d*(s*r) = c*r*d*s := by ring
  rw [perm b a v z,perm b (conj a) v z,perm (conj b) (conj a) (conj v) z,
    perm (conj b) (conj (conj a)) (conj v) z]
  simp only [mul_assoc]

omit [NeZero Q] in
theorem den_eq (y : ℂ) (p : Nat.Primes) (x : ℝ) :
    (den χ y p x)⁻¹ = block (nine (Linear.alpha p) (w χ y p)) (((p.val:ℝ)^(-x):ℝ):ℂ) := by
  have hq : q p x = (((p.val:ℝ)^(-x):ℝ):ℂ) := by
    rw [ofReal_cpow (by positivity),ofReal_neg,ofReal_natCast]; rfl
  simp only [den,facPair,lin,ca,Linear.beta,Pi.one_apply,one_mul,left,right,w,qadd,hq]
  exact nine_eq _ _ _ _

def aux (D : ℂ → ℂ) (y : ℂ) (x : ℝ) :=
  riemannZeta x * (riemannZeta x * D x) * L χ ((x:ℂ)+y) * conj (L χ ((x:ℂ)+y))

theorem aux_prod {D : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (D s))
    {y : ℂ} (hy : y.re = 0) (x : ℝ) (hx : 1 < x) :
    HasProd (fun p => (den χ y p x)⁻¹) (aux χ D y x) ∧ aux χ D y x ≠ 0 := by
  have h : (x:ℂ) ∈ U := hx
  have h' : (x:ℂ)+y ∈ U := by simp [U,hy,hx]
  have h1 := (loc unit1).hasProd h
  have hb := (loc Linear.norm_beta).hasProd h
  have hc := (loc (unitc Linear.norm_beta)).hasProd h
  have hf : HasProd (facPair χ ((x:ℂ)+y)) (invL χ ((x:ℂ)+y)) :=
    ((Local.loc (left_bd χ)).hasProd h').mul ((Local.loc (right_bd χ)).hasProd h')
  let V := P 1 x * whole Linear.beta x * invL χ ((x:ℂ)+y) * conj (invL χ ((x:ℂ)+y))
  have H : HasProd (fun p => den χ y p x) V :=
    ((h1.mul (((h1.mul h1).mul hb).mul hc)).mul hf).mul (hf.map _ continuous_conj)
  have HV : aux χ D y x * V = 1 := by
    have H₁ := Linear.zeta_euler h
    have H₂ := ShimuraPos.euler he Linear.norm_beta Linear.alpha_trace h
    have H₃ := euler χ (s := (x:ℂ)+y) h'
    rw [show aux χ D y x * V =
      (riemannZeta x * P 1 x) * (riemannZeta x * D x * whole Linear.beta x) *
      (L χ ((x:ℂ)+y) * invL χ ((x:ℂ)+y)) * conj (L χ ((x:ℂ)+y) * invL χ ((x:ℂ)+y)) by
      rw [map_mul]; unfold aux V; simp only [mul_comm,mul_left_comm,mul_assoc],H₁,H₂,H₃,map_one]
    simp
  obtain ⟨hn,hV⟩ := mul_ne_zero_iff.mp (HV.trans_ne one_ne_zero)
  exact ⟨(eq_inv_of_mul_eq_one_left HV).symm ▸ (H.inv₀ hV),hn⟩

theorem good_aux {D : ℂ → ℂ} (he : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (D s))
    {y : ℂ} (hy : y.re = 0) : Good 1 (aux χ D y) := by
  refine Good.lim (l := atTop (α := Finset Nat.Primes)) (P := fun _ => True)
    (u := fun S x => ∏ p ∈ S, (den χ y p x)⁻¹) (.of_forall fun _ => trivial)
    (fun S _ => Good.prod S (u := fun p x => (den χ y p x)⁻¹) ?_)
    (fun x hx => (aux_prod χ he hy x hx).1)
  intro p
  simp only [den_eq]
  exact nine_good p _ (w_bd χ hy p)

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.TwistBoundary. -/
namespace SignedDelta
/-!
For any vertical shift, a zero at 1 would cancel both poles of the
positive auxiliary product. The resulting entire function would be
decreasing on the real axis, in contradiction with a trivial zeta zero.
-/

namespace HeckeShadow.Twist

open Complex ShimBoundary Filter
open scoped ComplexOrder ComplexConjugate

noncomputable section

theorem cancel_zeta {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h1 : F 1 = 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ z, z ≠ 1 → H z = riemannZeta z * F z := by
  obtain ⟨G,hG,hG1,he⟩ := regular F hF
  have hd : Differentiable ℂ (dslope G 1) := differentiableOn_univ.mp
    ((differentiableOn_dslope Filter.univ_mem).mpr hG.differentiableOn)
  refine ⟨_,hd,fun z hz => ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  rw [← smul_eq_mul,sub_smul_dslope,hG1,h1,sub_zero,he _ hz]

theorem no_extension {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hg : Good 1 (fun x => G x)) (h0 : G (-2) = 0) (h2 : G 2 ≠ 0) : False := by
  have hle := hG.apply_le_of_iteratedDeriv_alternating (c := ((2:ℝ):ℂ))
    (fun n _ => (hg.alt hG n).nonneg 2 one_lt_two)
    (z := ((-2:ℝ):ℂ)) (by rw [real_le_real]; norm_num)
  have hn := hg.nonneg 2 one_lt_two
  norm_num [h0] at hn hle
  exact h2 (le_antisymm hle hn)

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

theorem nonzero_shift {y : ℂ} (hy : y.re = 0) : L χ (1+y) ≠ 0 := by
  intro hz
  let F := fun z : ℂ => L χ (z+y)
  let R := conj ∘ F ∘ conj
  have hd : Differentiable ℂ F := (diff_L χ).comp (differentiable_id.add_const y)
  have hr : Differentiable ℂ R := fun z => differentiableAt_conj_conj_iff.mpr (hd _)
  have h1 : R 1 = 0 := by simp [R,F,hz]
  obtain ⟨D,hD,he,_⟩ := Square.analytic_input
  obtain ⟨H,hH,eh⟩ := cancel_zeta hd hz
  obtain ⟨J,hJ,ej⟩ := cancel_zeta hr h1
  let G := fun z => H z * J z * D z
  have hg : Differentiable ℂ G := (hH.mul hJ).mul hD
  have haux (x : ℝ) (hx : 1 < x) : G x = aux χ D y x := by
    have hn : (x:ℂ) ≠ 1 := ofReal_ne_one.mpr hx.ne'
    unfold G aux
    rw [eh _ hn,ej _ hn]
    simp only [R,F,Function.comp_apply,conj_ofReal,mul_comm,mul_left_comm,mul_assoc]
  have hgood : Good 1 (fun x => G x) := by
    refine Good.lim (l := atTop (α := ℕ)) (u := fun _ => aux χ D y)
      (P := fun _ => True) (.of_forall fun _ => trivial)
      (fun _ _ => good_aux χ he hy) (fun x hx => ?_)
    rw [haux _ hx]
    exact tendsto_const_nhds
  have h0 : G (-2) = 0 := by
    have h : riemannZeta (-2) = 0 := by simpa using riemannZeta_neg_two_mul_nat_add_one 0
    unfold G
    rw [eh _ (by norm_num),h,zero_mul,zero_mul,zero_mul]
  have h2 : G 2 ≠ 0 := by
    simpa only [← haux 2 one_lt_two,ofReal_ofNat] using (aux_prod χ he hy 2 one_lt_two).2
  exact no_extension hg hgood h0 h2

theorem nonzero_closed (s : ℂ) (hs : 1 ≤ s.re) : L χ s ≠ 0 := by
  rcases hs.eq_or_lt with e|h
  · simpa using nonzero_shift χ (y := s-1) (by simp [← e])
  exact (nonzero_open χ h).1

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.TwistLog. -/
namespace SignedDelta
/-! The Dirichlet series for the logarithmic derivative, with the conductor primes omitted. -/

namespace HeckeShadow.Twist

open Complex Filter ArithmeticFunction Finset ShimuraPos
open HeckeShadow.Square (power power_injective)
open scoped ComplexConjugate

noncomputable section

def raw (b : Nat.Primes × ℕ) : ℝ :=
  Real.log b.1.val * (2 * (Linear.alpha b.1 ^ (b.2+1)).re)
def lam : ℕ → ℝ := Function.extend power raw 0

theorem lam_power (b : Nat.Primes × ℕ) : lam (power b) = raw b :=
  power_injective.extend_apply _ _ _

theorem lam_out {n : ℕ} (hn : n ∉ Set.range power) : lam n = 0 :=
  Function.extend_apply' _ _ _ hn

theorem lam_bound (n : ℕ) : |lam n| ≤ 2 * vonMangoldt n := by
  by_cases h : n ∈ Set.range power
  · obtain ⟨⟨p,k⟩,rfl⟩ := h
    have h₁ := abs_re_le_norm (Linear.alpha p ^ (k+1))
    rw [norm_pow,Linear.norm_alpha,one_pow] at h₁
    have h₂ := Real.log_natCast_nonneg p.val
    rw [lam_power,power,raw,vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      vonMangoldt_apply_prime p.property]
    dsimp only
    rw [abs_mul,abs_of_nonneg h₂,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith
  rw [lam_out h,abs_zero]
  exact mul_nonneg (by norm_num) vonMangoldt_nonneg

theorem lam_prime (p : ℕ) (hp : p.Prime) : lam p = 2 * wt p * val p := by
  have h := lam_power (⟨p,hp⟩,0)
  have hi := abs_le.mp (Square.val_all hp)
  simp only [power,raw,Nat.zero_add,pow_one,Linear.alpha,exp_ofReal_mul_I_re,
    Real.cos_arccos hi.1 hi.2] at h
  rw [h,wt]
  ring

variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def tw (n : ℕ) := χ n * (lam n:ℂ)

theorem tw_bound (n : ℕ) : ‖tw χ n‖ ≤ 2 * vonMangoldt n := by
  rw [tw,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans (lam_bound n)

theorem tw_sum {s : ℂ} (hs : 1 < s.re) :
    Summable (LSeries.term (tw χ) s) := by
  have h : Summable (LSeries.term (fun n => (vonMangoldt n:ℂ)) s) := LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded (h.norm.mul_left (2:ℝ)) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (tw_bound χ n) (norm_nonneg _)

theorem term_power (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term (tw χ) s (power (p,k)) =
    coeff (left χ p) p s k + coeff (right χ p) p s k := by
  have hp : power (p,k) ≠ 0 := pow_ne_zero _ p.property.ne_zero
  rw [LSeries.term_of_ne_zero hp,tw,lam_power,power,raw]
  dsimp only
  rw [Nat.cast_pow,map_pow,Nat.cast_pow,← natCast_cpow_natCast_mul,cpow_nat_mul,
    ofReal_mul,← add_conj,coeff,coeff,left,right,char,q,cpow_neg]
  simp only [mul_pow,inv_pow,map_pow,div_eq_mul_inv]
  ring

def pair (s : ℂ) (p : Nat.Primes) :=
  logDeriv (lin (left χ) p) s + logDeriv (lin (right χ) p) s

variable [NeZero Q]

theorem pair_log {s : ℂ} (hs : s ∈ U) : HasSum (pair χ s) (-logDeriv (L χ) s) := by
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp (nonzero_open χ hs).2
  rw [← Linear.invert_log (fun _ h => euler χ h) hs (diff_invL χ hs)]
  unfold invL
  rw [logDeriv_fun_mul s hl hr (Local.dp (left_bd χ) hs) (Local.dp (right_bd χ) hs)]
  exact (Local.sumP (left_bd χ) hs hl).add (Local.sumP (right_bd χ) hs hr)

theorem logarithmic {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (tw χ) s) (-logDeriv (L χ) s) := by
  have h := (tw_sum χ hs).hasSum
  have hz (n) (hn : n ∉ Set.range power) : LSeries.term (tw χ) s n = 0 := by
    simp [LSeries.term,tw,lam_out hn]
  have hh := (power_injective.hasSum_iff hz).mpr h
  have h' := hh.prod_fiberwise (g := pair χ s) (fun p => by
    simp only [Function.comp_apply,term_power]
    exact (Local.localSum (left_bd χ) hs p).add (Local.localSum (right_bd χ) hs p))
  exact (h'.unique (pair_log χ hs)) ▸ h

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.SignedPNT. -/
namespace SignedDelta
/-! A Wiener–Ikehara consequence for real signed weights bounded by Λ. -/

namespace HeckeShadow.Twist

open Complex ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Finset

noncomputable section

theorem positive_pnt {f : ℕ → ℝ} {K A : ℝ} {G : ℂ → ℂ}
    (hK : 0 ≤ K) (h : ∀ n, 0 ≤ f n ∧ f n ≤ K * vonMangoldt n)
    (hc : ContinuousOn G {s | 1 ≤ s.re})
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries (fun i => (f i:ℂ)) s - A/(s-1)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, f p) / n) atTop (nhds A) := by
  have hb (N : ℕ) : (∑ i ∈ range N, f i) ≤ K*(Real.log 4+4)*N := by
    apply le_trans (sum_le_sum (fun i _ => (h i).2))
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le _) hK
  have hu := WienerIkehara.tendsto_sum_div hb hc (A := A) (fun s hs => he s hs) (fun i => (h i).1)
  have hl := hu.sub ((Chebyshev.tendsto_psi_div_atTop.sub
    Chebyshev.tendsto_theta_div_atTop).const_mul K)
  rw [sub_self,mul_zero,sub_zero] at hl
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp ht) (hu.comp ht) ?_ ?_
  · refine Eventually.of_forall (fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [← sub_div,← mul_div_assoc,← sub_div,Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast,Nat.primesLE_eq_filter_range,Nat.range_succ_eq_Icc_zero,
      sum_filter,sum_filter,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    refine sum_le_sum (fun i _ => ?_)
    split
    next hi => rw [vonMangoldt_apply_prime hi]; simp
    simpa only [sub_zero,sub_nonpos] using (h i).2
  refine Eventually.of_forall (fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [Nat.floor_natCast,Nat.primesLE_eq_filter_range,Nat.range_succ_eq_Icc_zero]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => (h i).1)

theorem signed_pnt {f : ℕ → ℝ} {K : ℝ} {G : ℂ → ℂ}
    (hK : 0 ≤ K) (h : ∀ n, |f n| ≤ K * vonMangoldt n)
    (hc : ContinuousOn G {s | 1 ≤ s.re})
    (he : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term (fun i => (f i:ℂ)) s) (G s)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, f p) / n) atTop (nhds 0) := by
  let g i := f i + K * vonMangoldt i
  have hb (i : ℕ) : 0 ≤ g i ∧ g i ≤ 2*K*vonMangoldt i := by
    obtain ⟨hl,hr⟩ := abs_le.mp (h i)
    unfold g
    constructor <;> linarith
  have hz : ContinuousOn Square.zetaAux {s | 1 ≤ s.re} := continuousOn_LFunctionResidueClassAux _
  have ha : Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, g p) / n) atTop (nhds K) := by
    refine positive_pnt (by positivity) hb (hc.add (continuousOn_const.mul hz) :
      ContinuousOn (fun z => G z + K*Square.zetaAux z) _) ?_
    intro s hs
    have hv : Summable (LSeries.term (fun n => (vonMangoldt n:ℂ)) s) := LSeriesSummable_vonMangoldt hs
    have H := (he s hs).add (hv.hasSum.mul_left (K:ℂ))
    have he' : HasSum (LSeries.term (fun i => (g i:ℂ)) s)
        (G s + K * LSeries (fun n => (vonMangoldt n:ℂ)) s) := by
      refine H.congr_fun (fun i => ?_)
      by_cases hi : i = 0
      · simp [hi]
      simp only [LSeries.term_of_ne_zero hi,g,ofReal_add,ofReal_mul,add_div,mul_div_assoc]
    rw [Pi.add_apply,Square.zetaAux_formula hs,LSeries,he'.tsum_eq,LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      logDeriv_apply]
    ring
  have ht := ha.sub (Linear.theta.const_mul K)
  rw [mul_one,sub_self] at ht
  refine ht.congr (fun n => ?_)
  have hh : (∑ p ∈ n.primesLE, g p) =
      (∑ p ∈ n.primesLE, f p) + K * (∑ p ∈ n.primesLE, wt p) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p hp => by
      unfold g
      rw [vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2,wt]
  rw [hh,add_div,mul_div_assoc,add_sub_cancel_right]

end

end HeckeShadow.Twist
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.Transvection. -/
namespace SignedDelta
/-! Conjugates of translations in bottom-row coordinates. -/

namespace HeckeShadow.Rankin

open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev Row := ℤ × ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def mat (r : Row) (x : ℝ) : Mat :=
  !![1 + x*r.1*r.2, x*r.2^2; -x*r.1^2, 1 - x*r.1*r.2]

theorem det_mat (r : Row) (x : ℝ) : (mat r x).det = 1 := by
  simp [mat,det_fin_two]
  ring

theorem mat_mul (r : Row) (x y : ℝ) : mat r x * mat r y = mat r (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

theorem mat_zero (r : Row) : mat r 0 = 1 := by simp [mat,one_fin_two]

def U (r : Row) (x : ℝ) : GL (Fin 2) ℝ :=
  ⟨mat r x,mat r (-x),by rw [mat_mul,add_neg_cancel,mat_zero],
    by rw [mat_mul,neg_add_cancel,mat_zero]⟩

theorem det_U (r : Row) (x : ℝ) : ((U r x).det:ℝ) = 1 := det_mat r x

theorem scale_U (r : Row) (m : ℤ) (x : ℝ) : U (m • r) x = U r (x*m^2) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U,mat,zsmul_eq_mul] <;> ring

def bottom (g : SL(2,ℤ)) : Row := (g 1 0,g 1 1)

theorem conjugate_U (g : SL(2,ℤ)) (x : ℝ) :
    mapGL ℝ g * U (bottom g) x = upperRightHom x * mapGL ℝ g := by
  have h : (g 0 0:ℝ) * g 1 1 - (g 0 1:ℝ)*g 1 0 = 1 := by
    exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 from
      (det_fin_two (g:Matrix _ _ ℤ)).symm.trans (det_coe g))
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U,mat,bottom,upperRightHom_apply,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination x * (g 1 0:ℝ) * h
  · linear_combination x * (g 1 1:ℝ) * h
  · ring
  · ring

def slash (f : CuspForm 𝒮ℒ 12) (r : Row) (x : ℝ) := (f:ℍ → ℂ) ∣[(12:ℤ)] U r x

theorem slash_row (f : CuspForm 𝒮ℒ 12) (g : SL(2,ℤ)) (x : ℝ) :
    ((f:ℍ → ℂ) ∣[(12:ℤ)] (upperRightHom x)) ∣[(12:ℤ)] (mapGL ℝ g) =
    slash f (bottom g) x := by
  rw [← SlashAction.slash_mul,← conjugate_U,SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) f _ ⟨g,rfl⟩]
  rfl

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RowCongruence. -/
namespace SignedDelta
/-! Changing a lattice vector by a multiple of the level. -/

namespace HeckeShadow.Rankin

open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ
def wedge (r w : Row) := r.1*w.2-r.2*w.1
def outer (r w : Row) : IMat := !![r.2*w.1, r.2*w.2; -r.1*w.1, -r.1*w.2]

def changeMat (q a b j : ℤ) (r w : Row) : IMat :=
  1 + j • outer r r - b • outer w r - (b + a*b*wedge r w) • outer r w -
    (b*q) • outer w w

set_option maxHeartbeats 1200000 in
theorem ratio_mat {q a b j : ℤ} {r w : Row} (hq : q ≠ 0)
    (hj : a-b-a*b*wedge r w = q*j) :
    mat r (a/(q:ℝ)) * mat (r + q • w) (-(b/(q:ℝ))) =
      (changeMat q a b j r w).map (Int.castRingHom ℝ) := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have he : (a:ℝ)-b-a*b*((r.1:ℝ)*w.2-r.2*w.1) = q*(j:ℝ) := by
    unfold wedge at hj
    exact_mod_cast hj
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [mat,Matrix.mul_apply,Fin.sum_univ_two,changeMat,wedge,outer,zsmul_eq_mul] <;>
    field_simp
  · linear_combination (r.1:ℝ) * r.2 * q * he
  · linear_combination (r.2:ℝ)^2 * q * he
  · linear_combination -(r.1:ℝ)^2 * q * he
  · linear_combination -(r.1:ℝ) * r.2 * q * he

theorem slash_integer (f : CuspForm 𝒮ℒ 12) {A B : GL (Fin 2) ℝ}
    (hA : (A.det:ℝ) = 1) (hB : (B.det:ℝ) = 1) (g : IMat)
    (hg : (↑(A * B⁻¹) : Mat) = g.map (Int.castRingHom ℝ)) :
    (f:ℍ → ℂ) ∣[(12:ℤ)] A = (f:ℍ → ℂ) ∣[(12:ℤ)] B := by
  have hd : (A * B⁻¹).det.val = 1 := by
    rw [map_mul,map_inv,Units.val_mul,hA,one_mul]
    have hh := (B.det).mul_inv
    rw [hB,one_mul] at hh
    exact hh
  rw [val_det_apply,hg] at hd
  change ((Int.castRingHom ℝ).mapMatrix g).det = 1 at hd
  rw [← RingHom.map_det] at hd
  change (g.det : ℝ) = 1 at hd
  have hd' : g.det = 1 := by exact_mod_cast hd
  let γ : SL(2,ℤ) := ⟨g,hd'⟩
  have h : mapGL ℝ γ = A * B⁻¹ := by
    apply Units.ext
    rw [mapGL_coe_matrix,hg]
    rfl
  have he : A = mapGL ℝ γ * B := by rw [h,inv_mul_cancel_right]
  rw [he,SlashAction.slash_mul,SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) f _ ⟨γ,rfl⟩]

theorem row_step (f : CuspForm 𝒮ℒ 12) {q : ℤ} (hq : q ≠ 0) {r w : Row} {a b : ℤ}
    (hd : q ∣ a-b-a*b*wedge r w) :
    slash f r (a/(q:ℝ)) = slash f (r+q • w) (b/(q:ℝ)) := by
  obtain ⟨j,hj⟩ := hd
  exact slash_integer f (det_U _ _) (det_U _ _) _ (ratio_mat hq hj)

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RowAverage. -/
namespace SignedDelta
/-! Averaging translations along the residue fibers of a primitive row. -/

namespace HeckeShadow.Rankin

open Matrix
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev Cells (Q : ℕ) := ZMod Q × ZMod Q
variable {Q : ℕ} [NeZero Q]

def lift (v : Cells Q) : Row := ((v.1.val:ℤ),(v.2.val:ℤ))
def move (r : Row) (v : Cells Q) := r + (Q:ℤ) • lift v
def pairing (r : Row) (v : Cells Q) : ZMod Q := (r.1:ZMod Q)*v.2 - (r.2:ZMod Q)*v.1
def prim (Q : ℕ) (r : Row) := ∃ v : Cells Q, pairing r v = 1

omit [NeZero Q] in
theorem pair_move (r : Row) (u v : Cells Q) :
    pairing (move r v) u = pairing r u := by
  simp [pairing,move,zsmul_eq_mul]

omit [NeZero Q] in
theorem prim_move (r : Row) (v : Cells Q) : prim Q (move r v) ↔ prim Q r := by
  simp only [prim,pair_move]

theorem wedge_cast (r : Row) (u v : Cells Q) :
    (wedge (move r v) (lift (v+u) - lift v):ZMod Q) = pairing r u := by
  simp [wedge,move,lift,pairing]

omit [NeZero Q] in
theorem prim_scaled {r : Row} (h : Int.gcd r.1 r.2 = 1)
    (m : ℤ) (hm : IsUnit (m:ZMod Q)) : prim Q (m • r) := by
  obtain ⟨a,b,hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  have hh : (a:ZMod Q)*r.1 + (b:ZMod Q)*r.2 = 1 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod Q)) hab
  refine ⟨(-(b:ZMod Q)*(m:ZMod Q)⁻¹,(a:ZMod Q)*(m:ZMod Q)⁻¹),?_⟩
  rw [show m • r = (m*r.1,m*r.2) by ext <;> simp [zsmul_eq_mul]]
  simp only [pairing,Int.cast_mul]
  calc
    _ = ((a:ZMod Q)*r.1 + (b:ZMod Q)*r.2) * ((m:ZMod Q)*(m:ZMod Q)⁻¹) := by ring
    _ = 1 := by rw [hh,ZMod.mul_inv_of_unit _ hm,one_mul]

omit [NeZero Q] in
theorem prim_choose {r : Row} (hr : prim Q r) (a : ZMod Q) :
    ∃ u : Cells Q, pairing r u = a := by
  obtain ⟨v,hv⟩ := hr
  refine ⟨(v.1*a,v.2*a),?_⟩
  unfold pairing at *
  dsimp only
  linear_combination a * hv

theorem move_slash (f : CuspForm 𝒮ℒ 12) (r : Row) (a : ZMod Q)
    (u : Cells Q) (hu : a - 1 - a * pairing r u = 0) (v : Cells Q) :
    slash f (move r v) (a.val/(Q:ℝ)) =
      slash f (move r (v+u)) (1/(Q:ℝ)) := by
  let w := lift (v+u) - lift v
  have he : move r v + (Q:ℤ) • w = move r (v+u) := by
    unfold move w
    rw [smul_sub]
    abel
  have hd : (Q:ℤ) ∣ (a.val:ℤ)-1-(a.val:ℤ)*1*wedge (move r v) w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [w,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val,
      mul_one,wedge_cast]
    exact hu
  have hq : (Q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have h := row_step f hq hd
  rw [he] at h
  push_cast at h
  exact h

theorem translated_sum (f : CuspForm 𝒮ℒ 12) {r : Row} (hr : prim Q r)
    {a : ZMod Q} (ha : IsUnit a) (z : ℍ) :
    (∑ v : Cells Q, slash f (move r v) (a.val/(Q:ℝ)) z) =
      ∑ v : Cells Q, slash f (move r v) (1/(Q:ℝ)) z := by
  obtain ⟨u,hu⟩ := prim_choose hr (a⁻¹ * (a-1))
  have he : a-1-a*pairing r u = 0 := by rw [hu,← mul_assoc,ZMod.mul_inv_of_unit _ ha,one_mul,sub_self]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight u) (fun v => slash f (move r v) (1/(Q:ℝ)) z))
  exact Finset.sum_congr rfl (fun v _ => congrFun (move_slash f r a u he v) z)

end

end HeckeShadow.Rankin
end SignedDelta

