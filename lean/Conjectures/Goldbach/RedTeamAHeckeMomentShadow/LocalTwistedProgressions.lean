import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalEulerBoundaries
-- SPDX-License-Identifier: Apache-2.0

/-! Translation of the discriminant and the signed Wiener–Ikehara estimate. -/

section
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
end
section
namespace HeckeShadow.Twist

open Complex Filter Function.Periodic MordellHecke

noncomputable section

variable {Q : ℕ} [NeZero Q]


def rat (j : ZMod Q) : ℚ := (j.val:ℚ)/Q

theorem phase (j : ZMod Q) (n : ℕ) :
    qParam 1 (rat j:ℂ)^n = ZMod.stdAddChar (j * (n:ZMod Q)) := by
  have ht := ZMod.toCircle_natCast (N := Q) (j.val*n)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val] at ht
  rw [ZMod.stdAddChar_apply,ht,qParam,rat,ofReal_one,div_one,← exp_nat_mul]
  push_cast
  congr 1
  ring
end
end HeckeShadow.Twist
end
section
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
end
section
namespace HeckeShadow.Twist

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

def char (p : Nat.Primes) := χ (p.val:ZMod Q)
end
end HeckeShadow.Twist
end
section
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
end
section
namespace HeckeShadow.Twist

open Complex ShimBoundary Filter ShimuraPos
open scoped ComplexOrder ComplexConjugate

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

def w (y : ℂ) (p : Nat.Primes) := char χ p * q p y

omit [NeZero Q] in
theorem w_bd {y : ℂ} (hy : y.re = 0) (p : Nat.Primes) : ‖w χ y p‖ ≤ 1 := by
  rw [w,norm_mul,q,norm_natCast_cpow_of_pos p.property.pos,neg_re,hy,neg_zero,
    Real.rpow_zero,mul_one]
  exact χ.norm_le_one _
end
end HeckeShadow.Twist
end
section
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
end
