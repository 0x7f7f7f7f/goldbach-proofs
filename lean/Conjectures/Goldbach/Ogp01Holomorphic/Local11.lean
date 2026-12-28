import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- General.Theta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
structure Data (Q : ℕ) [NeZero Q] where
  v : ℍ → Row → ℂ
  zero : ∀ z, v z 0 = 0
  cont : ∀ r, Continuous (fun z => v z r)
  decay : ∀ A : SL, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ r (z : ℍ), ‖v (A • z) r‖ ≤ C * Real.exp (-a*z.im)
variable [NeZero Q] (F : Data Q) (A : SL)
def theta (z : ℍ) (u : ℝ) :=
  ∑' r, F.v z r * (DeltaRankin.gauss z (u/(Q:ℝ)) r:ℂ)
theorem theta_meas :
    Measurable (fun p : ℍ × ℝ => theta F p.1 p.2) := by
  unfold theta
  refine Measurable.tsum fun r => ?_
  apply Measurable.mul ((F.cont r).measurable.comp measurable_fst)
  apply Complex.measurable_ofReal.comp
  unfold DeltaRankin.gauss DeltaRankin.Q
  fun_prop
theorem theta_measurable :
    Measurable (fun p : ℍ × ℝ => theta F (A • p.1) p.2) :=
  tile_measurable A _ (theta_meas F)
set_option maxHeartbeats 600000 in
theorem theta_bound {a C : ℝ} (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖F.v (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) {u : ℝ} (hu : 0 < u) :
    ‖theta F (A • z) u‖ ≤ C * Real.exp (-a*z.im) *
      (Real.exp (-(u/((Q:ℕ):ℝ)/z.im)/2) * (2*z.im^2*((u/((Q:ℕ):ℝ))^2)⁻¹)) *
      ThetaReflection.mass := by
  let v := u/((Q:ℕ):ℝ)
  have hq := NeZero.pos Q
  have hv0 : 0 < v := by unfold v; positivity
  let B := Real.exp (-(v/z.im)/2) * (2*z.im^2*(v^2)⁻¹)
  have hw : HasSum (fun r => ThetaReflection.weight (moveEquiv A r)) ThetaReflection.mass :=
    (moveEquiv A).hasSum_iff.mpr ThetaReflection.weight_sum.hasSum
  refine tsum_of_norm_bounded (hw.mul_left
    (C * Real.exp (-a*z.im) * B)) (fun r => ?_)
  rw [norm_mul,Complex.norm_real]
  by_cases hr : r = 0
  · rw [hr,F.zero,norm_zero,zero_mul]
    unfold B ThetaReflection.weight
    positivity
  have hnz : moveEquiv A r ≠ 0 := by
    have hh : moveEquiv A 0 = 0 := by change move _ _ = _;simp [move]
    exact fun he => hr ((moveEquiv A).injective (he.trans hh.symm))
  have he : DeltaRankin.gauss (A • z) v r = ThetaReflection.summand z v (moveEquiv A r) := by
    rw [ThetaReflection.summand,ite_eq_right (show moveEquiv A r ≠ (0,0) from hnz),DeltaRankin.gauss,Q_move,DeltaRankin.Q,UpperHalfPlane.coe_im]
    congr 1
    ring
  have ht : ‖DeltaRankin.gauss (A • z) v r‖ ≤ B * ThetaReflection.weight (moveEquiv A r) :=
    he ▸ ThetaReflection.term_bound (fd_in_dom hz) hv0 (moveEquiv A r)
  rw [mul_assoc _ B]
  exact mul_le_mul (hv r z) ht (norm_nonneg _) (by positivity)
def thetaJ (s : ℂ) (z : ℍ) (u : ℝ) := (u:ℂ)^(s-1) * theta F (A • z) u
def thetaHalf (s : ℂ) (z : ℍ) := ∫ u : ℝ in Ioi 1, thetaJ F A s z u
def halfM (s : ℂ) := ∫ z in ModularGroup.fdo, thetaHalf F A s z
def thetaMajor (Q : ℕ) (a C : ℝ) (z : ℍ) :=
  (C * 2 * ((Q:ℕ):ℝ)^2 * ThetaReflection.mass) * (z.im^2 * Real.exp (-(a/2)*z.im))
def growthRate (Q : ℕ) (a : ℝ) := 6 + ((Q:ℕ):ℝ) / a
theorem thetaJ_meas (s : ℂ) : Measurable (Function.uncurry (thetaJ F A s)) := by
  apply Measurable.mul _ (theta_measurable F A)
  change Measurable (fun p : ℍ × ℝ => (p.2:ℂ)^(s-1))
  fun_prop
theorem thetaHalf_meas (s : ℂ) : Measurable (thetaHalf F A s) :=
  ((thetaJ_meas F A s).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (1 : ℝ)))).measurable
theorem major_integral (Q : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (thetaMajor Q a C) ModularGroup.fdo := by
  have hi := fd_estimate (half_pos ha) (t:=2) (by norm_num)
  refine (hi.integrable.const_mul (C * 2 * ((Q:ℕ):ℝ)^2 * ThetaReflection.mass)).congr
    (.of_forall fun z => ?_)
  simp only [thetaMajor,Real.rpow_two]
theorem growthRate_pos (Q : ℕ) {a : ℝ} (ha : 0 < a) : 0 ≤ growthRate Q a := by
  unfold growthRate
  positivity
set_option maxHeartbeats 600000 in
theorem thetaJ_bound {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖F.v (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖thetaJ F A s z u‖ ≤ ThetaReflection.growth (growthRate Q a) s *
      (thetaMajor Q a C z * (u^2)⁻¹) := by
  have hn : (0:ℝ) < ((Q:ℕ):ℝ) := by exact_mod_cast NeZero.pos Q
  have hc := scale_exponent hu ha z.im_pos hn s
  have ht := theta_bound F A hC hv hz (lt_trans zero_lt_one hu)
  rw [thetaJ,norm_mul]
  refine (mul_le_mul hc ht (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq ?_
  let w := u/((Q:ℕ):ℝ)/z.im
  have h₁ : Real.exp (w/2) * Real.exp (-w/2) = 1 := by
    rw [← Real.exp_add,show w/2 + -w/2 = 0 by ring,Real.exp_zero]
  have h₂ : Real.exp (a*z.im/2) * Real.exp (-a*z.im) = Real.exp (-(a/2)*z.im) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold thetaMajor growthRate
  rw [← h₂,div_pow,inv_div]
  unfold w at h₁
  linear_combination
    (C * 2 * ((Q:ℕ):ℝ)^2 * ThetaReflection.mass * z.im^2 *
      Real.exp (a*z.im/2) * Real.exp (-a*z.im) * (u^2)⁻¹ *
      ThetaReflection.growth (6+((Q:ℕ):ℝ)/a) s) * h₁
set_option maxHeartbeats 500000 in
theorem thetaHalf_bound {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hv : ∀ r (z : ℍ), ‖F.v (A • z) r‖ ≤ C * Real.exp (-a*z.im))
    {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    Differentiable ℂ (fun s => thetaHalf F A s z) ∧
      ∀ s, ‖thetaHalf F A s z‖ ≤ ThetaReflection.growth (growthRate Q a) s *
        thetaMajor Q a C z := by
  have hm (s : ℂ) : Measurable (thetaJ F A s z) :=
    by
      have hz' : Measurable (fun u : ℝ => (z,u)) := measurable_prodMk_left
      have hm' := (thetaJ_meas F A s).comp hz'
      simpa only [Function.comp_def,Function.uncurry] using hm'
  have hd : ∀ᵐ u ∂volume.restrict (Ioi (1:ℝ)), Differentiable ℂ (fun s => thetaJ F A s z u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
    unfold thetaJ
    apply Differentiable.mul_const
    exact ((differentiable_id.sub (differentiable_const (1:ℂ))).const_cpow (.inl hu0))
  have hi := ThetaReflection.integrate_entire (fun s => thetaJ F A s z)
    (fun u : ℝ => thetaMajor Q a C z * (u^2)⁻¹) (growthRate Q a) (growthRate_pos Q ha)
    (ThetaReflection.inv_square.1.const_mul (thetaMajor Q a C z)) hm hd
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => thetaJ_bound F A ha hC hv hz hu)
  refine ⟨hi.2.1,fun s => ?_⟩
  simpa only [thetaHalf,integral_const_mul,ThetaReflection.inv_square.2,mul_one] using hi.2.2 s
theorem halfM_entire :
    (∀ s, IntegrableOn (thetaHalf F A s) ModularGroup.fdo) ∧
    Differentiable ℂ (halfM F A) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖halfM F A s‖ ≤ ThetaReflection.growth B s := by
  obtain ⟨a,C,ha,hC,hv⟩ := F.decay A
  have hd {z : ℍ} (hz : z ∈ ModularGroup.fd) := thetaHalf_bound F A ha hC hv hz
  have H := ThetaReflection.integrate_entire (thetaHalf F A) (thetaMajor Q a C)
    (growthRate Q a) (growthRate_pos Q ha) (major_integral Q ha C)
    (thetaHalf_meas F A)
    ((ae_restrict_mem measurableSet_fdo).mono fun z hz =>
      (hd (ModularGroup.fdo_subset_fd hz)).1)
    ((ae_restrict_mem measurableSet_fdo).mono fun z hz =>
      (hd (ModularGroup.fdo_subset_fd hz)).2)
  let D := ∫ z in ModularGroup.fdo, thetaMajor Q a C z
  refine ⟨H.1,H.2.1,growthRate Q a + |D|,add_nonneg (growthRate_pos Q ha) (abs_nonneg _),fun s => ?_⟩
  apply (H.2.2 s).trans
  unfold ThetaReflection.growth
  rw [add_mul,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hb : 1 ≤ (1+‖s‖)^2 := one_le_pow₀ (by simp)
  exact (le_abs_self D).trans ((le_mul_of_one_le_right (abs_nonneg D) hb).trans
    (by linarith only [Real.add_one_le_exp (|D| * (1+‖s‖)^2)]))
end GLPrime.Eisen.General
end
end
-- General.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] (F : Data Q) (A : SL)
theorem V_sum (z : ℍ) {w : Row → ℂ} (hw : Summable w) :
    Summable fun r => F.v z r * w r := by
  obtain ⟨a,C,_,_,h⟩ := F.decay 1
  simp only [one_smul] at h
  refine Summable.of_norm_bounded (hw.norm.mul_left (C * Real.exp (-a*z.im))) fun r => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)
theorem theta_series_convergence (z : ℍ) {s : ℂ} (hs : 1 < s.re)
    {N : ℝ} (hn : 0 < N) :
    Summable fun r => ‖F.v z r‖ / (DeltaRankin.Q z r/N)^s.re := by
  obtain ⟨a,C,ha,hC,hv⟩ := F.decay 1
  simp only [one_smul] at hv
  refine Summable.of_nonneg_of_le (fun r => div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (q_nn z r) hn.le) _)) (fun r => ?_)
    ((DeltaRankin.qsum z hs).mul_left (C * Real.exp (-a*z.im) * N^s.re))
  rw [Real.div_rpow (q_nn z r) hn.le,div_div_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv r z) (by positivity))
    (Real.rpow_nonneg (q_nn z r) _)).trans_eq ?_
  ring
theorem theta_sum (z : ℍ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun r => F.v z r * Real.exp (-π * (DeltaRankin.Q z r/((Q:ℕ):ℝ)) * u))
      (theta F z u) := by
  have hn : 0 < Q := NeZero.pos Q
  have h := V_sum F z (Complex.summable_ofReal.mpr
    (DeltaRankin.gsum z (div_pos hu (by positivity : (0:ℝ) < ((Q:ℕ):ℝ)))))
  refine h.hasSum.congr_fun (fun r => ?_)
  unfold DeltaRankin.gauss
  rw [show -π * (DeltaRankin.Q z r/((Q:ℕ):ℝ)) * u =
    -π * DeltaRankin.Q z r * (u/((Q:ℕ):ℝ)) by ring]
theorem theta_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^(s-1) * theta F z u) (Ioi 0) ∧
    mellin (theta F z) s =
      ((π:ℂ)^(-s) * Gamma s * ((Q:ℕ):ℂ)^s) * ∑' r, F.v z r * qinv z s r := by
  have hn : (0:ℝ) < ((Q:ℕ):ℝ) := by exact_mod_cast NeZero.pos Q
  have hi := DeltaRankin.mellinPi (p:=fun r => DeltaRankin.Q z r/((Q:ℕ):ℝ))
    (a:=fun r => F.v z r) (F:=theta F z) (s:=s) (fun r => by
      by_cases hr : r = 0
      · exact .inl (by rw [hr,F.zero])
      exact .inr (div_pos (DeltaRankin.qpos z hr) hn))
    (zero_lt_one.trans hs) (fun t ht => theta_sum F z ht)
    (theta_series_convergence F z hs hn)
  refine ⟨hi.1,hi.2.trans ?_⟩
  conv_rhs => rw [mul_assoc ((π:ℂ)^(-s)*Gamma s),← tsum_mul_left]
  congr 1
  refine tsum_congr fun r => ?_
  by_cases hr : r = 0
  · simp [hr,F.zero]
  rw [qinv,ite_eq_right hr,ofReal_div,div_cpow_ofReal_nonneg (q_nn z r) hn.le,ofReal_natCast,div_div_eq_mul_div]
  ring
end GLPrime.Eisen.General
end
end
-- General.Reflection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] {F H : Data Q} {ω : ℂ}
structure Dual (F H : Data Q) (ω : ℂ) : Prop where
  norm : ‖ω‖ = 1
  refl : ∀ z : ℍ, ∀ v : ℝ, 0 < v → theta F z v⁻¹ = (v:ℂ) * (ω * theta H z v)
theorem Dual.symm (h : Dual F H ω) : Dual H F ω⁻¹ := by
  refine ⟨by rw [norm_inv,h.norm,inv_one],fun z v hv => ?_⟩
  have hn := norm_pos_iff.mp (show 0 < ‖ω‖ by rw [h.norm];norm_num)
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have ht := h.refl z _ (inv_pos.mpr hv)
  rw [inv_inv,ofReal_inv] at ht
  rw [ht]
  field_simp
variable (A : SL)
def completeR (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) :=
  halfM F A s + ω * halfM H A (1-s)
theorem completeR_reflect (h : Dual F H ω) (s : ℂ) :
    completeR F H ω A s = ω * completeR H F ω⁻¹ A (1-s) := by
  have hn := norm_pos_iff.mp (show 0 < ‖ω‖ by rw [h.norm];norm_num)
  rw [completeR,completeR,mul_add,mul_inv_cancel_left₀ hn,sub_sub_cancel,add_comm]
theorem completeR_entire (F H : Data Q) (ω : ℂ) : Differentiable ℂ (completeR F H ω A) := by
  unfold completeR
  apply Differentiable.add (halfM_entire F A).2.1
  apply Differentiable.const_mul
  exact (halfM_entire H A).2.1.comp (f:=fun s : ℂ => 1-s) ((differentiable_const _).sub differentiable_id)
theorem completeR_growth (h : Dual F H ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖completeR F H ω A s‖ ≤ Real.exp (B * (1 + ‖s‖)^2) := by
  obtain ⟨B,hB,hv⟩ := (halfM_entire F A).2.2
  obtain ⟨C,hC,k⟩ := (halfM_entire H A).2.2
  refine ⟨1+(B+4*C),by positivity,fun s => ?_⟩
  unfold completeR
  apply (norm_add_le _ _).trans
  rw [norm_mul,h.norm,one_mul]
  refine (add_le_add (hv s) (k (1-s))).trans ?_
  have hw : 1 ≤ (1+‖s‖)^2 := one_le_pow₀ (by simp)
  have hw' : 1+‖1-s‖ ≤ 2*(1+‖s‖) := by
    have hh := norm_sub_le (1:ℂ) s
    rw [norm_one] at hh
    linarith [norm_nonneg s]
  let E := Real.exp ((B+4*C)*(1+‖s‖)^2)
  have hb : ThetaReflection.growth B s ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hc : ThetaReflection.growth C (1-s) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    have hu := pow_le_pow_left₀ (by positivity) hw' 2
    linarith only [mul_le_mul_of_nonneg_left hu hC,mul_nonneg hB (sq_nonneg (1+‖s‖))]
  refine (add_le_add hb hc).trans ?_
  rw [← two_mul,add_mul,one_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hw,Real.add_one_le_exp ((1+‖s‖)^2)]) (Real.exp_pos _).le
end GLPrime.Eisen.General
end
end
-- General.Lattice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] {F H : Data Q} {ω : ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (matrix label Label lift)
open Fold (Period mask mult restricted)
variable [NeZero q] {J : ℍ → ℂ}
def Pattern (F : Data Q) (q : ℕ) [NeZero q] (s : ℂ) (J : ℍ → ℂ) :=
  ∀ (G : SL) (z : ℍ), (∑' n : ℕ, ∑ b : Bool,
    F.v z (DeltaRankin.signN n b • bottom G) *
      (((G • z).im:ℂ)^s * (1 / ((n:ℂ)+1)^(2*s)))) = 2 * (mask (label q G) * J (G • z))
theorem lattice_eq (hp : Pattern F q s J)
    (z : ℍ) (hs : 1 < s.re) :
    (∑' r, F.v z r * qinv z s r) = 2 * Fold.restricted q J z := by
  let f := fun r : Row => F.v z r * qinv z s r
  have hsupp : Function.support f ⊆ Set.range DeltaRankin.vec := by
    intro r hr
    exact DeltaRankin.vsurj r (by intro e; simp [Function.mem_support,f,qinv,e] at hr)
  have hh : Summable (f ∘ DeltaRankin.vec) :=
    (V_sum F z (qinv_sum z hs)).comp_injective DeltaRankin.vinj
  change (∑' r, f r) = _
  rw [← DeltaRankin.vinj.tsum_eq hsupp,← Function.comp_def,hh.tsum_prod,Fold.restricted,
    ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [(hh.prod_factor r).tsum_prod]
  refine Eq.trans ?_ (hp (matrix r) z)
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  simp only [Function.comp_apply,f,qinv_vec]
  simp only [vec_eq,DM.act]
def arch (Q : ℕ) (s : ℂ) := (π:ℂ)^(-s) * Gamma s * (Q:ℂ)^s
theorem thetaJ_inv (A : SL) (h : Dual F H ω) (z : ℍ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    |-(u^2)⁻¹| • thetaJ F A s z u⁻¹ =
    ω * thetaJ H A (1-s) z u := by
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [thetaJ,thetaJ,h.refl _ _ hu,abs_neg,abs_of_pos (by positivity : 0 < (u^2)⁻¹),
    Complex.real_smul,ofReal_inv,ofReal_pow,ofReal_inv,inv_cpow_ofReal_nonneg hu.le,
    cpow_sub _ _ hu',cpow_one,show 1-s-1 = -s by ring,cpow_neg]
  have hs : (u:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu')
  field_simp
def joined (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) (z : ℍ) :=
  thetaHalf F A s z + ω * thetaHalf H A (1-s) z
theorem unfolded (A : SL) (h : Dual F H ω) (hp : Pattern F q s J) (hs : 1 < s.re) (z : ℍ) :
    joined F H ω A s z = arch Q s * (2 * Fold.restricted q J (A • z)) := by
  obtain ⟨hi,hm⟩ := theta_mellin F (A • z) hs
  rw [arch,← lattice_eq hp _ hs,← hm]
  change _ = ∫ u in Ioi (0:ℝ), thetaJ F A s z u
  change IntegrableOn (thetaJ F A s z) (Ioi 0) at hi
  rw [split_zero _ hi,joined,thetaHalf,thetaHalf,← integral_const_mul]
  refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  exact fun u hu => (thetaJ_inv A h z s (zero_lt_one.trans hu)).symm
end GLPrime.Eisen.General
end
end
-- General.Completion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL} {M : ℕ}
open Rankin
variable [NeZero Q] {F H : Data Q} {ω : ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (matrix label Label lift)
open Fold (Period mask mult restricted)
variable [NeZero q] {J : ℍ → ℂ}
def completed (q : ℕ) [NeZero q] (F H : Data Q) (ω : ℂ) (s : ℂ) :=
  (∑ c : Label q, completeR F H ω (lift c) s) / (2 * Fold.mult q)
theorem symmetry (q : ℕ) [NeZero q] (h : Dual F H ω) (s : ℂ) :
    completed q F H ω s = ω * completed q H F ω⁻¹ (1-s) := by
  rw [completed,completed,← mul_div_assoc,mul_sum]
  exact congrArg (· / (2 * Fold.mult q)) (sum_congr rfl fun c _ =>
    completeR_reflect (lift c) h s)
theorem entire (q : ℕ) [NeZero q] (F H : Data Q) (ω : ℂ) :
    Differentiable ℂ (completed q F H ω) := by
  intro s
  unfold completed
  exact (DifferentiableAt.fun_sum (fun c _ => completeR_entire (lift c) F H ω s)).div_const _
theorem growth (q : ℕ) [NeZero q] (h : Dual F H ω) : Growth (completed q F H ω) :=
  (growth_sum univ (fun c : Label q => completeR F H ω (lift c)) (fun c =>
    completeR_growth (lift c) h)).scale _
theorem joined_int (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) :
    IntegrableOn (joined F H ω A s) ModularGroup.fdo :=
  ((halfM_entire F A).1 s).add (((halfM_entire H A).1 (1-s)).integrable.const_mul _)
theorem joined_eq (F H : Data Q) (ω : ℂ) (A : SL) (s : ℂ) :
    completeR F H ω A s = ∫ z in ModularGroup.fdo, joined F H ω A s z := by
  rw [completeR,halfM,halfM,← integral_const_mul,← integral_add
    ((halfM_entire F A).1 s) (((halfM_entire H A).1 (1-s)).integrable.const_mul _)]
  rfl
theorem completed_eq (h : Dual F H ω) (hs : 1 < s.re)
    (hj : Pattern F q s J) (ht : Continuous J) (hp : Period J)
    (hi : IntegrableOn J unitHorocycleStrip) :
    completed q F H ω s = arch Q s * ∫ z in unitHorocycleStrip, J z := by
  rw [completed,← (DeltaRankin.unfoldInt ht hp hi).2,div_eq_iff
    (mul_ne_zero two_ne_zero (Fold.mult_pos q))]
  simp_rw [joined_eq F H ω _ s]
  rw [← integral_finsetSum _ (fun c _ => joined_int F H ω (lift c) s),
    ← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [Fold.ae_sum ht hp hi] with z hz
  simp_rw [unfolded _ h hj hs]
  rw [← mul_sum,← mul_sum,hp.total q hz]
  ring
end GLPrime.Eisen.General
end
end
-- General.CRT
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
def times (a : ZMod M) (x : Cells M) : Cells M := (a*x.1,a*x.2)
def front (Q M : ℕ) (x : Cells (Q*M)) : Cells Q :=
  (firstMod Q M x.1,firstMod Q M x.2)
def back (Q M : ℕ) (x : Cells (Q*M)) : Cells M :=
  (lastMod Q M x.1,lastMod Q M x.2)
lemma fibers (h : Q.Coprime M) (f : Cells Q → ℂ) (g : Cells M → ℂ) :
    (∑ x : Cells (Q*M), f (front Q M x)*g (back Q M x)) =
      (∑ i, f i)*(∑ j, g j) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f:=f),Fintype.sum_prod_type (f:=g)]
  rw [← new_fibers h (fun a => ∑ b, f (a,b)) (fun a => ∑ b, g (a,b))]
  refine sum_congr rfl fun a _ => ?_
  exact new_fibers h (fun b => f (firstMod Q M a,b)) (fun b => g (lastMod Q M a,b))
def scaleBoth (u : (ZMod M)ˣ) : Equiv.Perm (Cells M) :=
  Equiv.prodCongr u.mulLeft u.mulLeft
def tensor (f : Cells Q → ℂ) (g : Cells M → ℂ) (x : Cells (Q*M)) :=
  f (front Q M x)*g (back Q M x)
theorem hat_tensor (h : Q.Coprime M) (f : Cells Q → ℂ) (g : Cells M → ℂ)
    (x : Cells (Q*M)) :
    hat (tensor f g) x =
    hat (fun u => f (times (M:ZMod Q) u)) (front Q M x) *
      hat (fun u => g (times (Q:ZMod M) u)) (back Q M x) := by
  let a : ZMod (Q*M) := (Q:ZMod (Q*M))+M
  let e := scaleBoth (scale_unit h).unit
  have he (b : Cells (Q*M)) : e b = times a b := rfl
  have h₁ (b : Cells (Q*M)) : front Q M (e b) = times (M:ZMod Q) (front Q M b) := by
    simp only [he,times,front,a,map_mul,map_add,map_natCast,ZMod.natCast_self,zero_add]
  have h₂ (b : Cells (Q*M)) : back Q M (e b) = times (Q:ZMod M) (back Q M b) := by
    simp only [he,times,back,a,map_mul,map_add,map_natCast,ZMod.natCast_self,add_zero]
  rw [hat,← Equiv.sum_comp e (fun b => stdAddChar (bracket b x) * tensor f g b),hat,hat,← fibers h]
  refine sum_congr rfl fun b _ => ?_
  have hb : bracket (e b) x = a * bracket b x := by simp [he,times,bracket];ring
  rw [hb,tensor,h₁,h₂,show stdAddChar (a*bracket b x) = _ from split_std (bracket b x)]
  simp only [bracket,front,back,map_sub,map_mul]
  ring
end GLPrime.Eisen.General
end
end
-- General.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ}
def rowAct (H : Label M) (x : Cells M) : Cells M :=
  (x.1 * H.val 0 0 + x.2 * H.val 1 0,x.1 * H.val 0 1 + x.2 * H.val 1 1)
def lastRow (H : Label M) : Cells M := (H.val 1 0,H.val 1 1)
lemma rowAct_mul (H J : Label M) (x : Cells M) :
    rowAct J (rowAct H x) = rowAct (H*J) x := by
  change _ = (x.1 * (H.val.val * J.val.val) 0 0 + x.2 * (H.val.val * J.val.val) 1 0,
    x.1 * (H.val.val * J.val.val) 0 1 + x.2 * (H.val.val * J.val.val) 1 1)
  ext <;> simp [rowAct,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
lemma lastRow_mul (H J : Label M) :
    lastRow (H*J) = rowAct J (lastRow H) := by
  change ((H.val.val * J.val.val) 1 0,(H.val.val * J.val.val) 1 1) = _
  simp [rowAct,lastRow,Matrix.mul_apply,Fin.sum_univ_two]
lemma rowAct_one (x : Cells M) : rowAct 1 x = x := by
  change (x.1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 0 + x.2 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 0,
    x.1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 1 + x.2 * (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 1) = _
  simp
def permute (H : Label M) : Equiv.Perm (Cells M) where
  toFun := rowAct H
  invFun := rowAct H⁻¹
  left_inv x := by rw [rowAct_mul,mul_inv_cancel,rowAct_one]
  right_inv x := by rw [rowAct_mul,inv_mul_cancel,rowAct_one]
lemma bracket_row (H : Label M) (x y : Cells M) :
    bracket (rowAct H x) (rowAct H y) = bracket x y := by
  have h := H.val.property
  rw [Matrix.det_fin_two] at h
  simp only [bracket,rowAct]
  linear_combination (x.1*y.2-x.2*y.1)*h
lemma times_row (H : Label M) (v : ZMod M) (x : Cells M) :
    rowAct H (times v x) = times v (rowAct H x) := by
  ext <;> simp only [rowAct,times] <;> ring
def first (v : ZMod M) (x : Cells M) : Cells M := (v*x.1,x.2)
def shift (u : (ZMod M)ˣ) : Equiv.Perm (Cells M) :=
  Equiv.prodCongr (u*u).mulLeft u.mulLeft
lemma shift_pair (u : (ZMod M)ˣ) (a x : Cells M) :
    bracket (shift u a) (times ((u⁻¹).val^2) (first u.val x)) = bracket a x := by
  change bracket (u.val*u.val*a.1,u.val*a.2) _ = _
  simp only [bracket,times,first]
  linear_combination ((u.val*(u⁻¹).val+1)*(a.1*x.2-a.2*x.1)) * u.mul_inv
def fixed (b : Cells M → ℂ) (H : Label M) (q : ℕ) (x : Cells M) :=
  b (rowAct H (first (q:ZMod M) x))
variable [NeZero M]
def dual (u : (ZMod M)ˣ) (b : Cells M → ℂ) (x : Cells M) :=
  hat b (times ((u⁻¹).val^2) x) / M
theorem hat_fixed (h : Q.Coprime M) (b : Cells M → ℂ) (H : Label M) (x : Cells M) :
    hat (fun a => fixed b H Q (times (Q:ZMod M) a)) x =
      M * fixed (dual (ZMod.unitOfCoprime Q h) b) H Q x := by
  let u := ZMod.unitOfCoprime Q h
  have ht : u.val = (Q:ZMod M) := rfl
  rw [fixed,dual,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0),
    hat,hat,← Equiv.sum_comp ((shift u).trans (permute H)) (fun a =>
      stdAddChar (bracket a (times ((u⁻¹).val^2) (rowAct H (first (Q:ZMod M) x)))) * b a)]
  refine sum_congr rfl fun a _ => ?_
  have he : first (Q:ZMod M) (times (Q:ZMod M) a) = shift u a := by
    change (Q*(Q*a.1),(Q:ZMod M)*a.2) = (u.val*u.val*a.1,u.val*a.2)
    rw [ht,mul_assoc]
  change _ = stdAddChar (bracket (rowAct H (shift u a)) _) * b (rowAct H (shift u a))
  rw [fixed,he,← times_row,bracket_row,← ht,shift_pair]
end GLPrime.Eisen.General
end
end
-- General.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (K : Label M → ZMod Q → ℂ)
def block (x : Cells (Q*M)) : ℂ :=
  ∑ H : Label M, tensor (Function.uncurry (kernel α δ (K H))) (fixed b₀ H Q) x
def sign (M : ℕ) := α M ^ 2 * root α δ
omit [NeZero M] in
theorem sign_norm (h : Q.Coprime M) (ha : α.IsPrimitive) : ‖sign α δ M‖ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime M Q).mpr h.symm
  have he : ‖α M‖ = 1 := α.unit_norm_eq_one hu.unit
  rw [sign,norm_mul,norm_pow,he,root_norm ha,one_pow,one_mul]
lemma hat_part (h : Q.Coprime M) (hn : N ∣ Q) (hd : N^2 ∣ Q) (ha : α.IsPrimitive)
    (H : Label M) (x : Cells (Q*M)) :
    hat (tensor (Function.uncurry (kernel α (ξ.changeLevel hn) (K H))) (fixed b₀ H Q)) x =
    ((Q*M:ℕ):ℂ) * sign α (ξ.changeLevel hn) M *
      tensor (Function.uncurry (kernel α⁻¹ (ξ.changeLevel hn) (K H)))
        (fixed (dual (ZMod.unitOfCoprime Q h) b₀) H Q) x := by
  rw [hat_tensor h,hat_fixed h]
  have ht (y : Cells Q) :
      hat (fun u => Function.uncurry (kernel α (ξ.changeLevel hn) (K H)) (times (M:ZMod Q) u)) y =
      α M ^ 2 * (factor α (ξ.changeLevel hn) * kernel α⁻¹ (ξ.changeLevel hn) (K H) y.1 y.2) := by
    rw [hat,Fintype.sum_prod_type,← scalar hn hd ha]
    simp only [times,Function.uncurry,hom,dft,mul_sum,bracket]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [ht,sign,Rankin.root,tensor,Nat.cast_mul]
  simp only [Function.uncurry]
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  field_simp
theorem hat_block (h : Q.Coprime M) (hn : N ∣ Q) (hd : N^2 ∣ Q) (ha : α.IsPrimitive)
    (x : Cells (Q*M)) :
    hat (block α (ξ.changeLevel hn) b₀ K) x =
    ((Q*M:ℕ):ℂ) * sign α (ξ.changeLevel hn) M *
      block α⁻¹ (ξ.changeLevel hn) (dual (ZMod.unitOfCoprime Q h) b₀) K x := by
  unfold hat block
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun H _ => hat_part α b₀ K h hn hd ha H x
lemma block_row (c d : ℤ) :
    block α δ b₀ K (rowMod (Q*M) (c,d)) =
      ∑ H : Label M, kernel α δ (K H) c d * b₀ (rowAct H (rowMod M ((Q:ℤ)*c,d))) := by
  simp only [block,tensor,Function.uncurry,front,back,fixed,first,rowMod,map_intCast,
    Int.cast_mul,Int.cast_natCast]
end GLPrime.Eisen.General
end
end
-- General.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
def Rapid (f : ℍ → ℂ) :=
  ∀ A : SL, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ z : ℍ, ‖f (A • z)‖ ≤ C * Real.exp (-a*z.im)
lemma Rapid.const_mul {f : ℍ → ℂ} (h : Rapid f) (c : ℂ) : Rapid (fun z => c * f z) := by
  intro A
  obtain ⟨a,C,ha,hC,ht⟩ := h A
  refine ⟨a,(‖c‖+1)*C,ha,by positivity,fun z => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (by linarith) (ht z) (norm_nonneg _) (by positivity)
lemma Rapid.sum {ι : Type*} [Fintype ι] {f : ι → ℍ → ℂ} (h : ∀ i, Rapid (f i)) :
    Rapid (fun z => ∑ i, f i z) := by
  intro A
  by_cases hi : Nonempty ι
  · choose a C ha hC ht using fun i => h i A
    obtain ⟨i,_,hh⟩ := exists_min_image univ a univ_nonempty
    refine ⟨a i,∑ j, C j,ha i,sum_pos (fun j _ => hC j) univ_nonempty,fun z => ?_⟩
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => (ht j z).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (hh j hj)) z.im_pos.le)) (hC j).le
  have : IsEmpty ι := not_nonempty_iff.mp hi
  exact ⟨1,1,one_pos,one_pos,fun z => by simp only [sum_of_isEmpty,norm_zero];positivity⟩
lemma Rapid.uniform {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℍ → ℂ}
    (h : ∀ i, Rapid (f i)) (A : SL) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ i (z : ℍ), ‖f i (A • z)‖ ≤ C * Real.exp (-a*z.im) := by
  choose a C ha hC ht using fun i => h i A
  obtain ⟨i,_,hh⟩ := exists_min_image univ a univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ C univ_nonempty
  refine ⟨a i,C j,ha i,hC j,fun u z => (ht u z).trans ?_⟩
  exact mul_le_mul (hj u (mem_univ _)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (hh u (mem_univ _))) z.im_pos.le)) (Real.exp_pos _).le (hC j).le
structure Test (Q M : ℕ) where
  K : ℍ → Label M → ZMod Q → ℂ
  cont : ∀ H t, Continuous (fun z => K z H t)
  decay : ∀ H t, Rapid (fun z => K z H t)
variable (T : Test Q M)
lemma block_rapid (x : Cells (Q*M)) : Rapid (fun z => block α δ b₀ (T.K z) x) := by
  unfold block tensor Function.uncurry kernel
  refine Rapid.sum fun H => ?_
  simp only [mul_comm _ (fixed ..)]
  exact Rapid.const_mul (Rapid.const_mul (Rapid.sum (fun t => (T.decay H t).const_mul _)) _) _
lemma block_cont (x : Cells (Q*M)) : Continuous (fun z => block α δ b₀ (T.K z) x) := by
  unfold block tensor Function.uncurry kernel
  exact continuous_finsetSum _ fun H _ => (continuous_const.mul
    (continuous_finsetSum _ fun t _ => continuous_const.mul (T.cont H t))).mul continuous_const
end GLPrime.Eisen.General
end
end
-- General.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (T : Test Q M)
def ZeroAt (Q : ℕ) (b₀ : Cells M → ℂ) := 1 < Q ∨ b₀ 0 = 0
def value (z : ℍ) (r : Row) :=
  if (Q:ℤ) ∣ r.1 then block α δ b₀ (T.K z) (rowMod (Q*M) (r.1/(Q:ℤ),r.2)) else 0
theorem value_eq (z : ℍ) (c d : ℤ) :
    value α δ b₀ T z (Q*c,d) = block α δ b₀ (T.K z) (rowMod (Q*M) (c,d)) := by
  have hq : (Q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  simp only [value,dvd_mul_right,ite_true,Int.mul_ediv_cancel_left _ hq]
lemma value_zero (hb : ZeroAt Q b₀) (z : ℍ) : value α δ b₀ T z 0 = 0 := by
  rw [show (0:Row) = (Q*(0:ℤ),(0:ℤ)) by rw [mul_zero];rfl,value_eq,block_row]
  apply sum_eq_zero
  intro H _
  rcases hb with hq|hb
  · have : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.mpr (by omega)
    simp [kernel,MulChar.map_nonunit (α*δ⁻¹) (show ¬IsUnit (0:ZMod Q) by simp)]
  have h : rowAct H (rowMod M ((Q:ℤ)*0,0)) = 0 := by simp [rowAct,rowMod,Prod.mk_zero_zero]
  rw [h,hb,mul_zero]
def rows (hb : ZeroAt Q b₀) : Data (Q*(Q*M)) where
  v := value α δ b₀ T
  zero := value_zero α δ b₀ T hb
  cont r := by
    unfold value
    split
    · exact block_cont _ _ _ _ _
    exact continuous_const
  decay A := by
    obtain ⟨a,C,ha,hC,h⟩ := Rapid.uniform (block_rapid α δ b₀ T) A
    refine ⟨a,C,ha,hC,fun r z => ?_⟩
    unfold value
    split
    · exact h _ _
    rw [norm_zero];positivity
theorem gauss_scale (M : ℕ) (z : ℍ) (v : ℝ) (r : Row) :
    DeltaRankin.gauss z (v/((Q*(Q*M):ℕ):ℝ)) (compress Q r) =
      DeltaRankin.gauss (dil Q z) (v/((Q*M:ℕ):ℝ)) r := by
  rw [show v/((Q*(Q*M):ℕ):ℝ) = (v/(M:ℝ))/((Q*Q:ℕ):ℝ) by
    simp only [Nat.cast_mul,div_div];ring,
    scaled_gauss,Nat.cast_mul,div_div,mul_comm (M:ℝ)]
theorem compress_theta (b₀ : Cells M → ℂ) (hb : ZeroAt Q b₀) (z : ℍ) (v : ℝ) :
    theta (rows α δ b₀ T hb) z v =
      ∑' r, cellGauss (block α δ b₀ (T.K z)) (dil Q z) v r := by
  have he : Function.support (fun r => value α δ b₀ T z r *
      (DeltaRankin.gauss z (v/((Q*(Q*M):ℕ):ℝ)) r:ℂ)) ⊆ Set.range (compress Q) := by
    rintro ⟨c,d⟩ h
    by_cases hc : (Q:ℤ) ∣ c
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨(a,d),rfl⟩
    exact (h (by simp [value,hc])).elim
  rw [theta]
  simp only [rows]
  rw [← compress_inj.tsum_eq he]
  refine tsum_congr fun r => ?_
  rw [gauss_scale,compress,value_eq]
  rfl
end GLPrime.Eisen.General
end
end
-- General.Poisson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (T : Test Q M)
variable {F H : Cells Q → ℂ} {ω : ℂ}
lemma partial_dual (h : ∀ x, hat F x = (Q:ℂ)*ω*H x) (m l : ZMod Q) :
    along F m l = ω * along H l m := by
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne Q : (Q:ℂ) ≠ 0)
  rw [← along_hat,← mul_assoc,along,along,mul_sum]
  exact sum_congr rfl fun b _ => by rw [h,mul_left_comm]
theorem exchange (h : ∀ x, hat F x = (Q:ℂ)*ω*H x) (w : ℍ) (hv : 0 < v) :
    (∑' r, cellGauss F w v⁻¹ r) = (v:ℂ) * (ω * ∑' r, cellGauss H w v r) := by
  have hw : (∑' m : ℤ, ∑' l : ℤ, cellWave F w v⁻¹ m l) =
      ω * ∑' l : ℤ, ∑' m : ℤ, cellWave H w v l m := by
    rw [← (cellWave_sum H w hv).tsum_comm,← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [cellWave,partial_dual h,wave_swap,inv_inv,cellWave,mul_assoc]
  rw [sum_gaussian _ _ (inv_pos.mpr hv),sum_gaussian _ _ hv,
    hw,rowScale,rowScale,DeltaRankin.rootinv _ v hv]
  ring
theorem reflection (h : Q.Coprime M) (hn : N ∣ Q) (hd : N^2 ∣ Q) (ha : α.IsPrimitive)
    (hb : ZeroAt Q b₀) (hc : ZeroAt Q (dual (ZMod.unitOfCoprime Q h) b₀)) :
    Dual (rows α (ξ.changeLevel hn) b₀ T hb)
      (rows α⁻¹ (ξ.changeLevel hn) (dual (ZMod.unitOfCoprime Q h) b₀) T hc)
      (sign α (ξ.changeLevel hn) M) := by
  refine ⟨sign_norm _ _ h ha,fun z v hv => ?_⟩
  rw [compress_theta,compress_theta]
  exact exchange (hat_block α b₀ (T.K z) h hn hd ha) (dil Q z) hv
end GLPrime.Eisen.General
end
end
-- General.Content
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
variable {ξ : DirichletCharacter ℂ N} {v : ℝ}
variable (α δ : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (T : Test Q M)
theorem content (z : ℍ) (x : ℤ) (r : Row) :
    value α δ b₀ T z (x • r) = α x ^ 2 * value α δ (fun y => b₀ (times (x:ZMod M) y)) T z r := by
  rcases r with ⟨c,d⟩
  have he : x • ((c,d):Row) = (x*c,x*d) := by simp
  rw [he]
  by_cases hc : (Q:ℤ) ∣ c
  · obtain ⟨a,rfl⟩ := hc
    rw [mul_left_comm x,value_eq,value_eq,block_row,block_row,mul_sum]
    refine sum_congr rfl fun H _ => ?_
    have hv : rowMod M (Q*(x*a),x*d) = times (x:ZMod M) (rowMod M (Q*a,d)) := by
      simp only [rowMod,times,Int.cast_mul,Int.cast_natCast,mul_left_comm (Q:ZMod M) x]
    rw [Int.cast_mul,Int.cast_mul,hom,hv,times_row,mul_assoc]
  · rw [show value α δ (fun y => b₀ (times (x:ZMod M) y)) T z (c,d) = 0 by simp [value,hc],mul_zero]
    unfold value
    split
    next h =>
      change (Q:ℤ) ∣ x*c at h
      have hn : ¬ IsUnit (x:ZMod Q) := by
        intro hu
        apply hc
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
        rw [Int.cast_mul] at h
        exact hu.mul_left_cancel (h.trans (mul_zero _).symm)
      simp only [block_row,kernel,Int.cast_mul x d,map_mul (α * δ⁻¹),MulChar.map_nonunit _ hn,
        zero_mul,mul_zero,sum_const_zero]
    · rfl
end GLPrime.Eisen.General
end
end
-- General.Lifts
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin hiding S
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
def subgroup (N M : ℕ) : Subgroup SL where
  carrier := {G | ∃ Y : SL, label N Y = 1 ∧ label M Y = label M G}
  one_mem' := ⟨1,map_one _,rfl⟩
  mul_mem' := by
    rintro g h ⟨X,hX,hg⟩ ⟨Y,hY,hh⟩
    exact ⟨X*Y,by rw [map_mul,hX,hY,mul_one],by rw [map_mul,map_mul,hg,hh]⟩
  inv_mem' := by
    rintro G ⟨X,hX,h⟩
    exact ⟨X⁻¹,by rw [map_inv,hX,inv_one],by rw [map_inv,map_inv,h]⟩
omit [NeZero M] in
lemma subgroup_conj (G : SL) (h : H ∈ subgroup N M) : G * H * G⁻¹ ∈ subgroup N M := by
  obtain ⟨X,hX,h⟩ := h
  exact ⟨G * X * G⁻¹,by rw [map_mul,map_mul,hX,mul_one,map_inv,mul_inv_cancel],
    by rw [map_mul,map_mul,map_mul,map_mul,h]⟩
omit [NeZero M] in
lemma subgroup_T (h : N.Coprime M) : T ∈ subgroup N M := by
  obtain ⟨v,u,he⟩ := h.isCoprime
  have hv : ((v*N:ℤ):ZMod M) = 1 := by
    rw [show (v*N:ℤ) = 1-u*M by linear_combination he]
    simp [ZMod.natCast_self]
  have hN : ((v*N:ℤ):ZMod N) = (↑(0:ℤ):ZMod N) := by simp [ZMod.natCast_self]
  refine ⟨trans (v*N),?_,?_⟩
  · simpa only [DM.trans,zpow_zero,map_one] using (trans_iff N _ _).mpr hN
  simpa only [DM.trans,zpow_one] using (trans_iff M _ 1).mpr (hv.trans Int.cast_one.symm)
omit [NeZero M] in
lemma subgroup_S (h : N.Coprime M) : S ∈ subgroup N M := by
  have ht := (subgroup N M).inv_mem (subgroup_T h)
  have he : T⁻¹ * (S*T⁻¹*S⁻¹) * T⁻¹ = S := by decide
  exact he ▸ (subgroup N M).mul_mem ((subgroup N M).mul_mem ht (subgroup_conj S ht)) ht
omit [NeZero M] in
theorem exists_lift (h : N.Coprime M) (g : Label M) :
    ∃ Y : SL, label N Y = 1 ∧ label M Y = g := by
  have hle : ⊤ ≤ subgroup N M := by
    rw [← SpecialLinearGroup.SL2Z_generators]
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with hx|hx
    · rw [hx]; exact subgroup_S h
    rw [Set.mem_singleton_iff.mp hx];exact subgroup_T h
  obtain ⟨Y,hY,hg⟩ := hle (show lift g ∈ (⊤ : Subgroup SL) from trivial)
  exact ⟨Y,hY,hg.trans (DM.label_lift g)⟩
def pick (h : N.Coprime M) (g : Label M) := (exists_lift h g).choose
omit [NeZero M] in
lemma pick_spec (h : N.Coprime M) (g : Label M) :
    label N (pick h g) = 1 ∧ label M (pick h g) = g := (exists_lift h g).choose_spec
end GLPrime.Eisen.General
end
end
-- General.Law
section
namespace GLPrime.BaseGeneralLaw
alias mul_inv_revBase := mul_inv_rev
end GLPrime.BaseGeneralLaw
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
def Law (M k : ℕ) (ξ : DirichletCharacter ℂ N) (f : ℍ → ℂ) :=
  ∀ G : SL, label M G = 1 → (N:ℤ) ∣ G 1 0 → f ∣[(k:ℤ)] G = ξ (G 1 1) • f
omit [NeZero M] in
lemma Law.compare (hf : Law M k ξ f) (he : label M G = label M H)
    (hg : (N:ℤ) ∣ G 1 0) (hh : (N:ℤ) ∣ H 1 0) (hd : (H 1 1:ZMod N) = 1) :
    f ∣[(k:ℤ)] G = ξ (G 1 1) • (f ∣[(k:ℤ)] H) := by
  have h₁ : label M (G*H⁻¹) = 1 := by rw [map_mul,he,map_inv,mul_inv_cancel]
  have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg
  have h₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  have h₄ : (H 0 0:ZMod N) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod N)) (sl2_det_coordinates H)
    simpa only [Int.cast_sub,Int.cast_mul,h₃,hd,mul_one,mul_zero,sub_zero,Int.cast_one] using h
  have h₅ : (N:ℤ) ∣ (G*H⁻¹) 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl,h₂,h₃]
  have h₆ : ((G*H⁻¹) 1 1:ZMod N) = G 1 1 := by
    simp [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl,h₂,h₄]
  have heq := congrArg (fun w : ℍ → ℂ => w ∣[(k:ℤ)] H) (hf _ h₁ h₅)
  simpa only [← SlashAction.slash_mul,inv_mul_cancel_right,h₆,SL_smul_slash] using heq
def rep (h : N.Coprime M) (k : ℕ) (f : ℍ → ℂ) (A : Label M) :=
  f ∣[(k:ℤ)] (pick h A)⁻¹
omit [NeZero M] in
lemma Law.rep_slash (hf : Law M k ξ f) (h : N.Coprime M) (A : Label M)
    (hg : (N:ℤ) ∣ G 1 0) :
    rep h k f A ∣[(k:ℤ)] G = ξ (G 1 1) • rep h k f (label M G⁻¹ * A) := by
  let X := (pick h A)⁻¹
  let Y := (pick h (label M G⁻¹ * A))⁻¹
  have hX : label N X = 1 := by unfold X;rw [map_inv,(pick_spec h _).1,inv_one]
  have hY : label N Y = 1 := by unfold Y;rw [map_inv,(pick_spec h _).1,inv_one]
  have he : label M (X*G) = label M Y := by
    unfold X Y
    rw [map_mul,map_inv,map_inv,(pick_spec h _).2,(pick_spec h _).2,map_inv,GLPrime.BaseGeneralLaw.mul_inv_revBase,inv_inv]
  have hXG : label N (X*G) = label N G := by rw [map_mul,hX,one_mul]
  have h₁ (i j : Fin 2) : ((X*G) i j:ZMod N) = G i j :=
    congrArg (fun l : Label N => l.val i j) hXG
  have h₂ : (N:ℤ) ∣ (X*G) 1 0 := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,h₁,
    ZMod.intCast_zmod_eq_zero_iff_dvd];exact hg
  obtain ⟨hh,hd⟩ := DM.lower_zero _ hY
  rw [rep,← SlashAction.slash_mul]
  change (f ∣[(k:ℤ)] (X*G)) = _
  rw [hf.compare he h₂ hh hd,h₁]
  rfl
omit [NeZero M] in
lemma Law.at_rep (hf : Law M k ξ f) (h : N.Coprime M) (A : Label M) :
    Law M k ξ (rep h k f A) := by
  intro G he hg
  rw [hf.rep_slash h A hg,map_inv,he,inv_one,one_mul]
end GLPrime.Eisen.General
end
end
-- General.Ratio
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
def representative (h : Q.Coprime M) (a : ZMod Q) : ℤ :=
  (M:ℤ) * ((a * ((ZMod.unitOfCoprime M h.symm)⁻¹).val).val:ℤ)
omit [NeZero M] in
lemma representative_val (a : ZMod Q) : (representative h a:ZMod Q) = a := by
  rw [representative,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
    mul_left_comm,show (M:ZMod Q) = (ZMod.unitOfCoprime M h.symm).val from rfl,Units.mul_inv,mul_one]
omit [NeZero Q] [NeZero M] in
lemma representative_dvd (a : ZMod Q) : (M:ℤ) ∣ representative h a := dvd_mul_right _ _
omit [NeZero M] in
lemma integral_factor (ha : (a₀:ZMod Q)*d₀*((d₀:ZMod Q)*t-c) = 1)
    (hm : (M:ℤ) ∣ a₀) (h : Q.Coprime M) (hn : N ∣ Q) :
    ∃ Y : SL, Rankin.U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) = mapGL ℝ Y * Rankin.S Q t ∧
      (N:ℤ) ∣ Y 1 0 ∧ (d₀:ZMod Q)*(Y 1 1:ZMod Q) = d₀*(t:ZMod Q)-c ∧
      (reduce M Y).val = !![0,-((ZMod.unitOfCoprime Q h)⁻¹).val;(Q:ZMod M),t] := by
  have hl : (Q:ℤ) ∣ a₀*d₀*(d₀*t-c) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha,sub_self]
  obtain ⟨j,hj⟩ := hl
  have hd : (B Q a₀ c d₀ t j).det = 1 := by
    simp [B,det_fin_two]
    linear_combination (1-a₀*c*d₀)*hj
  let Y : SL := ⟨_,hd⟩
  have he : mapGL ℝ Y = Rankin.U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) * (Rankin.S Q t)⁻¹ := by
    apply Units.ext
    rw [mapGL_coe_matrix,Rankin.ratio hj]
    rfl
  refine ⟨Y,by rw [he,inv_mul_cancel_right],dvd_mul_of_dvd_left
    (by exact_mod_cast hn : (N:ℤ) ∣ Q) (1-a₀*c*d₀),ratio_residue ha j,?_⟩
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hm
  have hj' : (j:ZMod M) = -((ZMod.unitOfCoprime Q h)⁻¹).val := by
    have ht := congrArg (fun x : ℤ => (x:ZMod M)) hj
    simp only [Int.cast_mul,hu,zero_mul,Int.cast_sub,Int.cast_one,zero_sub,Int.cast_natCast] at ht
    have hv : (Q:ZMod M) = (ZMod.unitOfCoprime Q h).val := rfl
    apply (ZMod.unitOfCoprime Q h).isUnit.mul_left_cancel
    rw [← hv,← ht,hv,mul_neg,Units.mul_inv]
  ext i l
  rw [DM.reduce_apply]
  fin_cases i <;> fin_cases l <;> simp [Y,B,hu,hj']
def canonical (h : Q.Coprime M) (t : ℤ) :=
  Rankin.U ((Q:ℤ)*(t-1),1) (representative h 1/(Q:ℝ))
end GLPrime.Eisen.General
end
end
-- General.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
omit [NeZero M] in
lemma Law.cusp_ratio (hf : Law M k ξ f)
    (ha : (a₀:ZMod Q)*d₀*((d₀:ZMod Q)*t-c) = 1)
    (hm : (M:ℤ) ∣ a₀) :
    f ∣[(k:ℤ)] Rankin.U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) =
    (ξ.changeLevel hn ((d₀:ZMod Q)*t-c) * (ξ.changeLevel hn)⁻¹ d₀) •
      (f ∣[(k:ℤ)] canonical h t) := by
  obtain ⟨Y,hY,h₀,h₁,h₂⟩ := integral_factor ha hm h hn
  have hw : (representative h 1:ZMod Q)*(↑(1:ℤ))*((↑(1:ℤ):ZMod Q)*t-(↑(t-1:ℤ))) = 1 := by
    simp [representative_val]
  obtain ⟨X,hX,h₃,h₄,h₅⟩ := integral_factor hw (representative_dvd h 1) h hn
  have hd : (X 1 1:ZMod N) = 1 := by
    have h₅' : (X 1 1:ZMod Q) = 1 := by simpa using h₄
    simpa only [map_intCast,map_one] using congrArg (ZMod.castHom hn (ZMod N)) h₅'
  have he : label M Y = label M X := Subtype.ext (Subtype.ext (h₂.trans h₅.symm))
  have hv := hf.compare he h₀ h₃ hd
  rw [ModularForm.SL_slash,ModularForm.SL_slash] at hv
  change f ∣[(k:ℤ)] mapGL ℝ Y = ξ (Y 1 1) • (f ∣[(k:ℤ)] mapGL ℝ X) at hv
  have hp : ξ (Y 1 1) = ξ.changeLevel hn ((d₀:ZMod Q)*t-c) * (ξ.changeLevel hn)⁻¹ d₀ := by
    have hu : IsUnit ((d₀:ZMod Q)*t-c) := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans ha)
    rw [← h₁] at hu ⊢
    rw [map_mul,mul_right_comm,← MulChar.mul_apply,mul_inv_cancel,
      MulChar.one_apply (isUnit_of_mul_isUnit_left hu),one_mul,
      lift_unit hn ξ (isUnit_of_mul_isUnit_right hu),map_intCast (ZMod.castHom hn (ZMod N))]
  rw [canonical,hY,hX,SlashAction.slash_mul,hv,SlashAction.slash_mul,ModularForm.smul_slash,
    σ,ite_eq_left (by rw [det_S];exact zero_lt_one),hp]
  rfl
def corePair (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (z : ℍ) (t : ZMod Q) :=
  petersson (k:ℤ) f (g ∣[(k:ℤ)] canonical h (t.val:ℤ)) z
def atRow (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (z : ℍ) (r : Row) (a : ZMod Q) :=
  petersson (k:ℤ) f (g ∣[(k:ℤ)] Rankin.U r (representative h a/(Q:ℝ))) z
omit [NeZero M] in
lemma Law.row (hg : Law M k ξ g) (α : DirichletCharacter ℂ Q) (f : ℍ → ℂ)
    (hd : IsUnit (d₀:ZMod Q)) (z : ℍ) :
    kernel α (ξ.changeLevel hn) (corePair h k f g z) c d₀ =
    coeffG α * ∑ a, α⁻¹ a * atRow h k f g z ((Q:ℤ)*c,d₀) a := by
  refine kernel_via hd _ _ _ _ _ ?_
  intro a t ha
  have he : (representative h a:ZMod Q)*d₀*((d₀:ZMod Q)*(t.val:ℤ)-c) = 1 := by
    simpa only [representative_val,Int.cast_natCast,ZMod.natCast_zmod_val] using ha
  rw [atRow,corePair,hg.cusp_ratio h hn he (representative_dvd h a)]
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val,petersson,Pi.smul_apply,smul_eq_mul]
  ring
end GLPrime.Eisen.General
end
end
-- General.Pull
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
def hor (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (a : ZMod Q) (z : ℍ) :=
  petersson (k:ℤ) f (g ∣[(k:ℤ)] upperRightHom (representative h a/(Q:ℝ))) z
omit [NeZero M] [NeZero Q] in
lemma hor_act (k : ℕ) (f g : ℍ → ℂ) (a : ZMod Q) (G : SL) (z : ℍ) :
    hor h k (f ∣[(k:ℤ)] G⁻¹) (g ∣[(k:ℤ)] G⁻¹) a (G • z) =
      atRow h k f g z (bottom G) a := by
  let x : ℝ := representative h a/(Q:ℝ)
  have he : upperRightHom x * mapGL ℝ G = mapGL ℝ G * Rankin.U (bottom G) x :=
    (conjugate_U G x).symm
  rw [hor,← petersson_slash_SL,← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one,
    ModularForm.SL_slash _ G,← SlashAction.slash_mul]
  change petersson k f ((g ∣[(k:ℤ)] G⁻¹) ∣[(k:ℤ)] (upperRightHom x * mapGL ℝ G)) z = _
  rw [he,SlashAction.slash_mul]
  have hs : (g ∣[(k:ℤ)] G⁻¹) ∣[(k:ℤ)] mapGL ℝ G = g := by
    change (g ∣[(k:ℤ)] G⁻¹) ∣[(k:ℤ)] G = g
    rw [← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one]
  rw [hs]
  rfl
omit [NeZero M] [NeZero Q] in
lemma hor_mul (k : ℕ) (f g : ℍ → ℂ) (a : ZMod Q) (z : ℍ) {u : ℂ} (hu : ‖u‖ = 1) :
    hor h k (u • f) (u • g) a z = hor h k f g a z := by
  rw [hor,hor,ModularForm.smul_slash,σ,ite_eq_left (by simp)]
  have hv : conj u * u = 1 := by rw [Complex.conj_mul',hu,Complex.ofReal_one,one_pow]
  simp only [petersson,Pi.smul_apply,smul_eq_mul,show (ContinuousAlgEquiv.refl ℝ ℂ) u = u from rfl,map_mul]
  linear_combination (conj (f z) * (g ∣[(k:ℤ)] upperRightHom (representative h a/(Q:ℝ))) z *
    (z.im:ℂ)^(k:ℤ)) * hv
omit [NeZero M] [NeZero Q] in
lemma hor_rep (hf : Law M k ξ f) (hg : Law M k ξ g)
    (hd : (N:ℤ) ∣ G 1 0) (A : Label M) (a : ZMod Q) (z : ℍ) :
    atRow h k (rep hN k f A) (rep hN k g A) z (bottom G) a =
      hor h k (rep hN k f (label M G * A)) (rep hN k g (label M G * A)) a (G • z) := by
  have ht : (N:ℤ) ∣ G⁻¹ 1 0 := by simp [SpecialLinearGroup.SL2_inv_expl,hd]
  rw [← hor_act,hf.rep_slash hN A ht,hg.rep_slash hN A ht,inv_inv,
    hor_mul h k _ _ _ _ (OGP.char_unit ξ (sl2_det_coordinates G⁻¹) ht)]
end GLPrime.Eisen.General
end
end
-- General.Input
section
namespace GLPrime.BaseGeneralInput
alias one_zpowBase := one_zpow
end GLPrime.BaseGeneralInput
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
open GLPrime.Registry (weight_sq weight_slash)
open Fold (mag mag_nn)
variable {f₀ g₀ : ℕ → ℂ} {ξ₀ : DirichletCharacter ℂ P} {ξ₁ : DirichletCharacter ℂ L}
structure Input (M k : ℕ) (ξ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop where
  form : ∃ (L : ℕ) (ν : DirichletCharacter ℂ L) (c : ℕ → ℂ), Form L k ν c ∧ waveFun c = f
  law : Law M k ξ f
omit [NeZero Q] [NeZero M] in
lemma norm_pair (k : ℕ) (f g : ℍ → ℂ) (A : GL (Fin 2) ℝ)
    (ha : (A.det:ℝ) = 1) (z : ℍ) :
    ‖petersson k f (g ∣[(k:ℤ)] A) z‖ =
      (‖f z‖ * z.im^((k:ℝ)/2)) * (‖g (A • z)‖ * (A • z).im^((k:ℝ)/2)) := by
  let g' := g ∣[(k:ℤ)] A
  have h := congrArg norm (petersson_slash k g g A z)
  rw [ha,abs_one,Complex.ofReal_one,GLPrime.BaseGeneralInput.one_zpowBase,one_mul,norm_σ,← weight_sq,← weight_sq] at h
  have he : ‖g' z‖ * z.im ^ ((k:ℝ)/2) = ‖g (A • z)‖ * (A • z).im ^ ((k:ℝ)/2) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp h
  rw [← he,mul_mul_mul_comm,← sq,← Real.rpow_mul_natCast z.im_pos.le,Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero,Real.rpow_natCast]
  simp [petersson,abs_of_pos z.im_pos,g']
omit [NeZero M] [NeZero Q] in
lemma core_decay (hf : Input M k ξ f) (hg : Input M k ξ g)
    (H : Label M) (t : ZMod Q) :
    Rapid (fun z => corePair h k (rep hN k f H) (rep hN k g H) z t) := by
  obtain ⟨_,_,c,hc,rfl⟩ := hf.form
  obtain ⟨_,_,d,hd,rfl⟩ := hg.form
  intro A
  obtain ⟨a,C,ha,hC,hh⟩ := mag_decay hc ((pick hN H)⁻¹*A)
  obtain ⟨D,hD,he⟩ := hd.bound
  refine ⟨a,C*D,ha,by positivity,fun z => ?_⟩
  dsimp only
  rw [corePair,canonical,norm_pair _ _ _ _ (det_U _ _),rep,rep,weight_slash,weight_slash,
    ← mul_smul,mul_right_comm C]
  refine mul_le_mul (hh z) (he _ (UpperHalfPlane.im_pos _)) (by positivity) (by positivity)
omit [NeZero M] [NeZero Q] in
lemma core_cont (hf : Input M k ξ f) (hg : Input M k ξ g)
    (H : Label M) (t : ZMod Q) :
    Continuous (fun z => corePair h k (rep hN k f H) (rep hN k g H) z t) := by
  obtain ⟨_,_,c,hc,rfl⟩ := hf.form
  obtain ⟨_,_,d,hd,rfl⟩ := hg.form
  unfold corePair rep
  rw [ModularForm.SL_slash,ModularForm.SL_slash,← SlashAction.slash_mul]
  exact petersson_continuous _
    (ModularFormClass.holo (CuspForm.translate hc.cusp _)).continuous
    (ModularFormClass.holo (CuspForm.translate hd.cusp _)).continuous
def test (hf : Input M k ξ f) (hg : Input M k ξ g) : Test Q M where
  K z H t := corePair h k (rep hN k f H) (rep hN k g H) z t
  cont := core_cont h hN hf hg
  decay := core_decay h hN hf hg
end GLPrime.Eisen.General
end
end
-- General.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
def twistPair (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (α : DirichletCharacter ℂ Q) (z : ℍ) :=
  coeffG α * ∑ a : ZMod Q, α⁻¹ a * hor h k f g a z
def trace (h : Q.Coprime M) (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ)
    (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (z : ℍ) :=
  ∑ H : Label M, twistPair h k (rep hN k f H) (rep hN k g H) α z * b₀ (lastRow H)
theorem bottom_eq (G : SL) (z : ℍ) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z (bottom G) =
      Fold.mask (label Q G) * trace h hN k f g α b₀ (G • z) := by
  rw [Fold.mask_label]
  by_cases hG : (Q:ℤ) ∣ G 1 0
  · rw [ite_eq_left hG,one_mul]
    obtain ⟨c,hc⟩ := hG
    rw [bottom,hc,value_eq,block_row,trace,← Equiv.sum_comp (Equiv.mulLeft (label M G))
      (fun H => twistPair h k (rep hN k f H) (rep hN k g H) α (G • z) * b₀ (lastRow H))]
    refine sum_congr rfl fun H _ => ?_
    have hv : (N:ℤ) ∣ G 1 0 :=
      dvd_trans (by exact_mod_cast hn : (N:ℤ) ∣ Q) ⟨c,hc⟩
    have hr : rowMod M (G 1 0,G 1 1) = lastRow (label M G) := rfl
    change kernel α (ξ.changeLevel hn) (corePair h k (rep hN k f H) (rep hN k g H) z)
      c (G 1 1) * _ = _
    rw [(hg.law.at_rep hN H).row h hn _ _ (char_unit_of_dvd ⟨c,hc⟩),← hc,hr,Equiv.coe_mulLeft,
      lastRow_mul,twistPair]
    simp only [← show bottom G = (G 1 0,G 1 1) from rfl,hor_rep h hN hf.law hg.law hv]
  simp [value,bottom,hG]
theorem identity (z : ℍ) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z (bottom 1) =
      trace h hN k f g α b₀ z := by
  rw [bottom_eq,Fold.mask_label,one_smul,ite_eq_left,one_mul]
  change (Q:ℤ) ∣ (1:Matrix (Fin 2) (Fin 2) ℤ) 1 0
  simp
end GLPrime.Eisen.General
end
end
-- General.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open Complex MeasureTheory DRMeasure
open Fold (mask Period)
def J (h : Q.Coprime M) (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ)
    (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (s : ℂ) (z : ℍ) :=
  (z.im:ℂ)^s * trace h hN k f g α b₀ z
include hn hf hg
lemma trace_block (z : ℍ) :
    trace h hN k f g α b₀ z =
      block α (ξ.changeLevel hn) b₀ ((test h hN hf hg).K z) (rowMod (Q*M) (0,1)) := by
  rw [← identity h hn hN α b₀ hf hg]
  have he : bottom 1 = ((Q:ℤ)*0,1) := by simp [bottom]
  rw [he,value_eq]
lemma trace_cont (s : ℂ) : Continuous (J h hN k f g α b₀ s) := by
  have ht : Continuous (trace h hN k f g α b₀) := by
    rw [show trace h hN k f g α b₀ = _ from funext (trace_block h hn hN α b₀ hf hg)]
    exact block_cont _ _ _ _ _
  have hh : Continuous (fun z : ℍ => (z.im:ℂ)) := continuous_ofReal.comp UpperHalfPlane.continuous_im
  exact (hh.cpow continuous_const (fun z => ofReal_mem_slitPlane.mpr z.im_pos)).mul ht
lemma trace_period (s : ℂ) : Period (J h hN k f g α b₀ s) := by
  intro z
  have he : bottom (DM.trans 1) = bottom 1 := by simp [bottom,DM.trans_eq]
  have hv := bottom_eq h hn hN α b₀ hf hg (DM.trans 1) z
  rw [he,identity,Fold.mask_label,ite_eq_left (by rw [trans_eq];simp),one_mul,DM.trans_z,Int.cast_one] at hv
  rw [J,UpperHalfPlane.vadd_im,← hv]
  rfl
theorem trace_int (hs : 1 < s.re) : IntegrableOn (J h hN k f g α b₀ s) unitHorocycleStrip := by
  obtain ⟨a,C,ha,hC,hv⟩ := block_rapid α (ξ.changeLevel hn) b₀ (test h hN hf hg)
    (rowMod (Q*M) (0,1)) 1
  simp only [one_smul] at hv
  refine strip_estimate measurableSet_strip ?_ (trace_cont h hn hN α b₀ hf hg s) (C := C) ha hs ?_
  · intro z hz
    exact (abs_of_nonneg hz.1).le.trans hz.2.le
  · intro z
    rw [J,norm_mul,norm_cpow_eq_rpow_re_of_pos z.im_pos,mul_left_comm C,
      trace_block h hn hN α b₀ hf hg]
    exact mul_le_mul_of_nonneg_left (hv z) (by positivity)
end GLPrime.Eisen.General
end
end
-- General.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open Complex MeasureTheory DRMeasure
open Fold (mask Period)
def rescale (b₀ : Cells M → ℂ) (n : ℕ) (x : Cells M) := b₀ (times (n:ZMod M) x)
def elem (α : DirichletCharacter ℂ Q) (s : ℂ) (n : ℕ) :=
  α (n+1:ℕ)^2 / ((n:ℂ)+1)^(2*s)
def run (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (s : ℂ) (x : Cells M) :=
  ∑' n : ℕ, elem α s n * rescale b₀ (n+1) x
omit [NeZero Q] in
lemma run_sum (hs : 1 < s.re) (x : Cells M) :
    Summable (fun n : ℕ => elem α s n * rescale b₀ (n+1) x) := by
  have h : 1 < (2*s).re := by simp; linarith
  have hh : Summable (LSeries.term (fun n : ℕ => (α^2) n) (2*s)) :=
    (α^2).LSeriesSummable_of_one_lt_re h
  have ht : Summable (elem α s) := by
    refine ((summable_nat_add_iff 1).mpr hh).congr fun n => ?_
    rw [elem,LSeries.term_of_ne_zero (Nat.succ_ne_zero n),MulChar.pow_apply' _ two_ne_zero,Nat.cast_succ (R:=ℂ)]
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun x => ‖b₀ x‖) univ_nonempty
  refine Summable.of_norm_bounded (ht.norm.mul_right ‖b₀ a‖) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ha _ (mem_univ _)) (norm_nonneg _)
theorem run_trace (k : ℕ) (f g : ℍ → ℂ) (hs : 1 < s.re) (z : ℍ) :
    trace h hN k f g α (run α b₀ s) z =
      ∑' n : ℕ, elem α s n * trace h hN k f g α (rescale b₀ (n+1)) z := by
  let w := fun H => twistPair h k (rep hN k f H) (rep hN k g H) α z
  have ht (H : Label M) : Summable (fun n : ℕ =>
      elem α s n * (w H * rescale b₀ (n+1) (lastRow H))) := by
    simpa only [mul_left_comm (w H)] using (run_sum α b₀ hs (lastRow H)).mul_left (w H)
  unfold trace run
  simp_rw [mul_sum]
  rw [Summable.tsum_finsetSum (fun H _ => ht H)]
  refine sum_congr rfl fun H _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n => mul_left_comm _ _ _
lemma row_pos (G : SL) (z : ℍ) (n : ℕ) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z ((n:ℤ) • bottom G) =
      α n ^ 2 * (mask (label Q G) * trace h hN k f g α (rescale b₀ n) (G • z)) := by
  rw [content,Int.cast_natCast]
  simp_rw [Int.cast_natCast]
  exact congrArg (α n ^ 2 * ·) (bottom_eq h hn hN α (rescale b₀ n) hf hg G z)
lemma row_both (G : SL) (z : ℍ) (n : ℕ) (b : Bool) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z (DeltaRankin.signN n b • bottom G) =
      α (n+1:ℕ)^2 * (mask (label Q G) * trace h hN k f g α (rescale b₀ (n+1)) (G • z)) := by
  cases b
  · have he : DeltaRankin.signN n false • bottom G = ((↑(n+1:ℕ):ℤ) • bottom (-G)) := by
      ext <;> simp [DeltaRankin.signN,bottom] <;> ring
    rw [he,row_pos,Fold.mask_label,Fold.mask_label,ModularGroup.SL_neg_smul]
    simp
  exact row_pos h hn hN α b₀ hf hg G z (n+1)
end GLPrime.Eisen.General
end
end
-- General.Unfold
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open Complex MeasureTheory DRMeasure
open Fold (mask Period)
variable (hb : ZeroAt Q b₀)
theorem pattern (hs : 1 < s.re) :
    Pattern (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) Q s
      (J h hN k f g α (run α b₀ s) s) := by
  intro G z
  rw [J,run_trace h hN _ _ _ _ _ hs,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Fintype.sum_bool]
  simp only [rows,row_both,elem]
  ring
def full (F : Data (Q*(Q*M))) (ω : ℂ) :=
  completed Q (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) F ω
theorem unfold_eq {F : Data (Q*(Q*M))} {ω : ℂ}
    (hd : Dual (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) F ω)
    (hs : 1 < s.re) : full h hn hN α b₀ hf hg hb F ω s =
      arch (Q*(Q*M)) s * ∫ z in unitHorocycleStrip, J h hN k f g α (run α b₀ s) s z :=
  completed_eq hd hs (pattern h hn hN α b₀ hf hg hb hs)
    (trace_cont h hn hN α _ hf hg _) (trace_period h hn hN α _ hf hg _)
    (trace_int h hn hN α _ hf hg hs)
end GLPrime.Eisen.General
end
end
-- Tempered.Space
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def takeStrand (k : ℕ) (u : ZMod M) : principal M k →ₗ[ℂ] strand k u where
  toFun c := ⟨cut u c.val,cut_strand c.property _⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change cut u (c.val+d.val) n = cut u c.val n + cut u d.val n
    unfold cut
    split <;> simp
  map_smul' w c := by
    apply Subtype.ext
    funext n
    change cut u (w • c.val) n = w • cut u c.val n
    unfold cut
    split <;> simp
lemma injective_strands (k : ℕ) :
    Function.Injective (LinearMap.pi (takeStrand (M:=M) k)) := by
  intro c d he
  apply Subtype.ext
  rw [← cut_sum M c.val,← cut_sum M d.val]
  exact sum_congr rfl fun u _ => congrArg Subtype.val (congrFun he u)
include M in
theorem principal_finite (hM : 5 ≤ M) (k : ℕ) : FiniteDimensional ℂ (principal M k) := by
  obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
  have hi (u : ZMod M) := C.strand_finite k u
  exact Module.Finite.of_injective _ (injective_strands (M:=M) k)
def nebSpace (k : ℕ) (χ : DirichletCharacter ℂ M) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ principal M k ∧ ∀ g : (ZMod M)ˣ, diamond k g c = χ g • c}
  zero_mem' := ⟨Submodule.zero_mem _,fun g => by rw [dzero,smul_zero]⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun g => by rw [dadd hc hd,h,t,smul_add]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ _ hc,fun g => by rw [dscale hc,h,smul_comm]⟩
}
lemma component_mem (hc : c ∈ principal M k) (χ : DirichletCharacter ℂ M) :
    component k χ c ∈ nebSpace k χ := by
  have hh (g : (ZMod M)ˣ) : χ g • diamond k g⁻¹ c ∈ principal M k :=
    Submodule.smul_mem _ _ (dmem hc _)
  refine ⟨Submodule.sum_mem _ (fun g _ => hh g),fun g => ?_⟩
  rw [component,dsum (fun v _ => hh v),Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun v : (ZMod M)ˣ =>
    diamond k g (χ v • diamond k v⁻¹ c))]
  refine sum_congr rfl fun v _ => ?_
  rw [Equiv.coe_mulLeft,dscale (dmem hc _),dmul hc,Units.val_mul,map_mul,smul_smul,
    mul_inv_rev,inv_mul_cancel_right]
lemma component_sum (hc : c ∈ principal M k) :
    ∑ χ : DirichletCharacter ℂ M, component k χ c = (M.totient:ℂ) • c := by
  simp only [component]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul,DirichletCharacter.sum_characters_eq]
  rw [sum_eq_single 1]
  · simp [done hc]
  · intro g _ hg
    rw [ite_eq_right (show g.val ≠ 1 from fun e => hg (Units.ext e)),zero_smul]
  simp
lemma neb_scaled (hc : c ∈ nebSpace k χ) : Scaled k χ c := by
  intro G hb ht
  have hh : (G 0 0:ZMod M)*G 1 1 = 1 := by
    have he := G.property
    rw [Matrix.det_fin_two] at he
    exact inverse_mod he ht
  let g : (ZMod M)ˣ := ⟨G 1 1,G 0 0,(mul_comm _ _).trans hh,hh⟩
  have hg : label M G = diag g := by
    apply Subtype.ext
    apply Subtype.ext
    rw [diag_eq]
    exact diag_matrix (γ:=label M G) (g:=g)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht) rfl
  rw [by_label hc.1.2.law hg,← dval hc.1,hc.2,onH_smul]
lemma neb_rule (hc : c ∈ nebSpace k χ) :
    DM.Rule (M^2) k (DM.neb χ) (series c) := (neb_scaled hc).rule
lemma make_neb (h : Scaled k χ c) (hc : c ∈ principal M k) : c ∈ nebSpace k χ := by
  refine ⟨hc,fun g => ?_⟩
  let G := DM.lift (diag g)
  have he : (DM.reduce M G).val = !![(g⁻¹).val,0;0,g.val] := by
    change (label M (DM.lift (diag g))).val.val = _
    rw [DM.label_lift,diag_eq]
  have hb : (M:ℤ) ∣ G 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have ht : (M:ℤ) ∣ G 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have hd : (G 1 1:ZMod M) = g.val := by rw [← DM.reduce_apply,he]; rfl
  apply onH_inj (M:=M) (dmem hc _).1 (smul_fourier hc.1 _)
  rw [dval hc,onH_smul,atG]
  exact hd ▸ h G hb ht
lemma neb_finite (hM : 5 ≤ M) (k : ℕ) (χ : DirichletCharacter ℂ M) :
    FiniteDimensional ℂ (nebSpace k χ) := by
  have := principal_finite hM k
  exact Module.Finite.of_injective (Submodule.inclusion
    (show nebSpace k χ ≤ principal M k from fun _ h => h.1)) (Submodule.inclusion_injective _)
lemma neb_of (hc : Fourier c) (hk : 0 < k) {C : ℝ}
    (hb : ∀ z : ℂ, 0 < z.im → ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C)
    (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : c ∈ nebSpace k χ :=
  make_neb (scaled_of h) ⟨hc,vanishing_of hc hk hb h⟩
end GLPrime.Registry.AllLevel
end
end
-- Tempered.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [Fact p.Prime]
lemma all_branch (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
    (x : Option (ZMod p)) :
    branch p k χ F ((a*z+b)/(u*z+v)) x =
      neb χ v * (u*z+v)^k * branch p k χ F z (rearrange p a b u v he x) := by
  change _ = _ * branch p k χ F z (perm (a:ZMod p) b u v x)
  cases x with
  | none =>
    rw [perm,Operators.ratio]
    split
    · by_cases hc : p.Coprime M
      · rename_i h₀
        obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
        exact infty_to_infty h he hu hz hc ht
      simp [branch,MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div u v h₀
    exact infty_to_finite h he hu hz _ ht
  | some j =>
    rw [perm]
    have hi (s t : ℤ) : (s:ZMod p)+j*t = ↑(s+j.val*t) := by simp
    rw [hi,hi,Operators.ratio]
    split
    · rename_i h₀
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
      exact finite_to_infty h he hu hz _ ht
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div (a+j.val*u) (b+j.val*v) h₀
    exact finite_to_finite h he hu hz _ _ ht
theorem all_rule (h : Rule (M^2) k (neb χ) F) :
    Rule (M^2) k (neb χ) (fun z => ∑ x, branch p k χ F z x) := by
  intro a b u v he hu z hz
  dsimp only
  rw [← Equiv.sum_comp (rearrange p a b u v he) (branch p k χ F z),mul_sum]
  exact sum_congr rfl fun x _ => all_branch h he hu hz x
omit [Fact p.Prime] in
lemma stable_rule [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k) (hp : p.Prime) :
    Rule (M^2) k (neb χ) (series (apply k p χ c)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a b u v he hu z hz
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [formula hc.1.1 hk χ (raw_pos he hz),mul_left_comm (p:ℂ),formula hc.1.1 hk χ hz]
  exact all_rule (neb_rule hc) _ _ _ _ he hu _ hz
omit [Fact p.Prime] in
lemma kept [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k)
    (hp : p.Prime) : apply k p χ c ∈ nebSpace k χ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨B,hB⟩ := principal_moderate hc.1
  obtain ⟨_,hb⟩ := growth (p:=p) hc.1.1 hB hk χ
  exact neb_of (fourier hc.1.1 _ _) hk hb (stable_rule hc hk hp)
variable [NeZero M]
def action (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p : Nat.Primes) :
    Module.End ℂ (nebSpace k χ) where
  toFun c := ⟨_,kept c.property hk p.property⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (c.val+d.val) n = apply k p.val χ c.val n + apply k p.val χ d.val n
    simp only [at_n,Pi.add_apply]
    split <;> ring
  map_smul' z c := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (z • c.val) n = z • apply k p.val χ c.val n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
lemma commuting (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p q : Nat.Primes) :
    Commute (action hk χ p) (action hk χ q) :=
  LinearMap.ext fun c => Subtype.ext (commute_apply p.property q.property k χ c.val)
end GLPrime.Registry.AllLevel
end
end
-- Tempered.Eigen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
structure Eigen (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) : Prop where
  mem : c ∈ nebSpace k χ
  one : c 1 = 1
  eigen : ∀ p : ℕ, p.Prime → apply k p χ c = c p • c
lemma Eigen.euler (hc : Eigen k χ c) : EulerLaw (up χ) (k-1) c := by
  refine ⟨hc.one,fun p hp n => ?_⟩
  rw [up_nat]
  rw [eq_sub_iff_add_eq,← at_n]
  exact congrFun (hc.eigen p hp) n
theorem Eigen.form (hc : Eigen k χ c) (hk : 2 ≤ k) :
    OGP.Form (M^2) k (up χ) c := by
  refine ⟨pow_pos (NeZero.pos M) _,hk,principal_zero hc.mem.1,hc.one,hc.mem.1.1,
    hc.mem.1.2.global,fun a b u v he hu z hz => ?_,hc.euler.hecke⟩
  rw [up_int χ he hu]
  exact neb_rule hc.mem _ _ _ _ he hu _ hz
lemma first_coeff (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → ∃ z : ℂ, apply k p χ c = z • c)
    (h0 : c 1 = 0) : c = 0 := by
  funext n
  change c n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz];exact principal_zero hc.1
    by_cases hn : n = 1
    · rwa [hn]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨m,rfl⟩ := hd
    obtain ⟨z,hz'⟩ := ho p hp
    have hlt : m < p*m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hz))
      hp.one_lt
    have he := congrFun hz' m
    rw [at_n,Pi.smul_apply,ih _ hlt,ih _ ((Nat.div_le_self m p).trans_lt hlt),
      mul_zero,ite_self,add_zero,smul_zero] at he
    exact he
lemma normalize (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → ∃ z : ℂ, apply k p χ c = z • c)
    (hn : c ≠ 0) : Eigen k χ ((c 1)⁻¹ • c) := by
  have ht : c 1 ≠ 0 := fun he => hn (first_coeff hc ho he)
  refine ⟨Submodule.smul_mem _ _ hc,by simp [ht],fun p hp => ?_⟩
  obtain ⟨z,hz⟩ := ho p hp
  have he := congrFun hz 1
  rw [at_n,mul_one,ite_eq_right hp.not_dvd_one,add_zero,Pi.smul_apply,smul_eq_mul] at he
  have hs : apply k p χ ((c 1)⁻¹ • c) = (c 1)⁻¹ • apply k p χ c := by
    funext n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [hs,hz,Pi.smul_apply,smul_eq_mul,he,mul_comm z,inv_mul_cancel_left₀ ht,smul_comm]
end GLPrime.Registry.AllLevel
end
end
-- Tempered.Descent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
lemma descend {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (P : V → Prop) (h0 : P 0)
    (h : ∀ μ : ℂ, T.HasEigenvalue μ → ∀ x, P (T x - μ • x) → P x) :
    ∀ x, P x := by
  by_contra! hx
  let S := {W : Submodule ℂ V | (∀ x ∈ W, T x ∈ W) ∧ ∃ x ∈ W, ¬ P x}
  obtain ⟨u,hu⟩ := hx
  obtain ⟨W,⟨hW,x,hw,hn⟩,hm⟩ := wellFounded_lt.has_min S
    ⟨⊤,fun _ _ => trivial,u,trivial,hu⟩
  have : Nontrivial W := ⟨⟨⟨x,hw⟩,0,fun he => hn (by rw [show x = 0 from congrArg Subtype.val he];exact h0)⟩⟩
  let A : Module.End ℂ W := T.restrict hW
  obtain ⟨μ,hμ⟩ := A.exists_eigenvalue
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  have hv' : T v.val = μ • v.val := congrArg Subtype.val hv.apply_eq_smul
  have he : T.HasEigenvalue μ := Module.End.hasEigenvalue_iff.mpr <| (Submodule.ne_bot_iff _).mpr
    ⟨v.val,Module.End.mem_eigenspace_iff.mpr hv',fun he => hv.2 (Subtype.ext he)⟩
  let D := T - μ • (LinearMap.id : V →ₗ[ℂ] V)
  have hd : ∀ z ∈ W, D z ∈ W :=
    fun z hz => W.sub_mem (hW z hz) (W.smul_mem _ hz)
  have hs : W.map D ∈ S := by
    refine ⟨?_,D x,⟨x,hw,rfl⟩,fun hp => hn (h μ he x hp)⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨T y,hW y hy,by simp [D]⟩
  refine hm _ hs (lt_of_le_not_ge ?_ ?_)
  · rintro _ ⟨z,hz,rfl⟩
    exact hd z hz
  intro hle
  let B : Module.End ℂ W := D.restrict hd
  have hb : Function.Surjective B := by
    intro y
    obtain ⟨z,hz,hzy⟩ := hle y.property
    exact ⟨⟨z,hz⟩,Subtype.ext hzy⟩
  apply hv.2
  refine Module.End.injective_of_surjective ℂ W hb ?_
  rw [map_zero]
  exact Subtype.ext (sub_eq_zero.mpr hv')
open GLPrime.Local
end GLPrime.Registry.AllLevel
end
end
-- Tempered.Tau
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
open GLPrime.Local
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (Packet)
variable {ε θ A B : ℝ} {S : Finset ℕ}
theorem small_tau (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → tau n ≤ D*(n:ℝ)^ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have hm' : 1 < ε*m := by linarith [(div_lt_iff₀' hε).mp hm]
  have hm₀ : 0 < m := by exact_mod_cast (div_pos (by norm_num) hε).trans hm
  let a := fun n => ((tau n:ℝ):ℂ)^m
  let s : ℂ := ↑(ε*m)
  have hs : LSeriesSummable a s := by
    refine divisor_summable (m:=m) (fun n => ?_) hm'
    simp [a,tau]
  let D := ∑' n, ‖LSeries.term a s n‖
  let R := 1+|D|
  have hR : 1 ≤ R := by simp [R]
  refine ⟨R,by linarith,fun n hn => ?_⟩
  have h : ‖LSeries.term a s n‖ ≤ R := by
    refine le_trans ?_ ((le_abs_self D).trans (show |D| ≤ R by simp [R]))
    exact hs.norm.le_tsum n (fun i _ => norm_nonneg _)
  rw [LSeries.term_of_ne_zero hn.ne',norm_div,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < (n:ℝ)),show a n = ((tau n:ℝ):ℂ)^m from rfl,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg (by unfold tau;positivity : 0 ≤ tau n)] at h
  have ht := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^s.re)).mp h
  apply le_of_pow_le_pow_left₀ hm₀.ne' (by have := zero_lt_one.trans_le hR; positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  exact ht.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hR hm₀.ne') (by positivity))
def size (k : ℕ) (ε : ℝ) := ((k:ℝ)-1)/2+ε
end GLPrime.Registry.AllLevel
end
end
-- Tempered.Units
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
open GLPrime.Local
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (Packet)
variable {ε θ A B : ℝ} {S : Finset ℕ}
def allowed (M : ℕ) (S : Finset ℕ) (n : ℕ) :=
  ∀ p ∈ M.primeFactors, p ∣ n → p ∈ S
end GLPrime.Registry.AllLevel
end
end
-- General.Cusp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open GLPrime.Registry
open DM (Fourier)
variable {c₁ c₂ : ℕ → ℂ}
omit [NeZero M] in
lemma label_of_dvd (hd : M ∣ L) (hg : label L G = 1) : label M G = 1 := by
  have h : reduce L G = 1 := congrArg Subtype.val hg
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  have he := congrArg (fun A => ZMod.castHom hd (ZMod M) (A i j)) h
  change (G i j:ZMod M) = (1:Matrix (Fin 2) (Fin 2) (ZMod M)) i j
  change ZMod.castHom hd (ZMod M) (reduce L G i j) =
    ZMod.castHom hd (ZMod M) ((1:Matrix (Fin 2) (Fin 2) (ZMod L)) i j) at he
  by_cases h : i = j <;> simpa only [DM.reduce_apply,map_intCast,Matrix.one_apply,h,ite_true,ite_false,map_one,map_zero] using he
omit [NeZero M] in
lemma Input.level (hf : Input M k ξ f) (hM : M ∣ L) (hL : N ∣ L) :
    Vanishing L k f := by
  obtain ⟨_,_,a,ha,rfl⟩ := hf.form
  refine ⟨ha.wave.holo,fun G hG => ?_,ha.vanishes⟩
  obtain ⟨hc,hd⟩ := DM.lower_zero _ (label_of_dvd hL hG)
  rw [hf.law _ (label_of_dvd hM hG) hc,hd,map_one,one_smul]
omit [NeZero M] in
lemma Input.other (hf : Input M k ξ f) (hM : M ∣ L) (hL : N ∣ L) (A : Label M) :
    Vanishing L k (rep hN k f A) := by
  rw [rep,by_label (hf.level hM hL).law
    (show label L (pick hN A)⁻¹ = label L (pick hN A)⁻¹ from rfl)]
  exact (hf.level hM hL).slash _
omit [NeZero M] in
lemma Law.period (hf : Law M k ξ f) (τ : ℍ) : f ((M:ℝ) +ᵥ τ) = f τ := by
  have he := hf _ (trans_kernel M) (by simp [trans_eq])
  simpa [at_trans,trans_eq] using congrFun he τ
lemma representation (hL : Vanishing L k f) (hm : Law M k ξ f) :
    Fourier (coeffs M f) ∧ onH M (coeffs M f) = f := by
  apply of_onH_sum
  have hb := hL.scalar.bdd 1
  rw [SlashAction.slash_one] at hb
  exact hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos M))
    (periodic_comp_ofComplex hm.period) hL.hol hb
lemma principal_expand (hf : Vanishing (M*L) k f) (hc : Fourier c₁)
    (he : onH M c₁ = f) [NeZero L] : DM.stretch L c₁ ∈ GLPrime.Registry.principal (M*L) k := by
  have ht : onH (M*L) (DM.stretch L c₁) = f := by
    rw [← he]
    funext z
    rw [onH,onH,series, (DM.stretch_sum hc L (div_im_pos (M*L) z.im_pos)).tsum_eq]
    unfold DM.raise
    congr 1
    push_cast
    have h : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp
  exact ⟨hc.stretch L,ht.symm ▸ hf⟩
end GLPrime.Eisen.General
end
end
-- General.Characters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Registry (firstMod lastMod)
variable {M : ℕ} [NeZero M]
open DirichletCharacter
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
def combine (x : DirichletCharacter ℂ M × DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (M*q) :=
  x.1.changeLevel (M.dvd_mul_right q) * x.2.changeLevel (q.dvd_mul_left M)
theorem combine_bijective (h : M.Coprime q) :
    Function.Bijective (combine (M:=M) (q:=q)) := by
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [combine] at he
    have ht : changeLevel (M.dvd_mul_right q) (a/c) = changeLevel (q.dvd_mul_left M) (d/b) := by
      rw [map_div,map_div,div_eq_div_iff_mul_eq_mul,mul_comm _ (changeLevel _ c)]
      exact he
    have hf := factorsThrough_gcd (a/c) (d/b) ht
    rw [h.gcd_eq_one,factorsThrough_one_iff,div_eq_one] at hf
    subst c
    exact Prod.ext rfl (changeLevel_injective _ (mul_left_cancel he))
  · rw [Nat.card_prod,card_eq_totient_of_hasEnoughRootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity,
      card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_mul h]
omit [NeZero M] [NeZero q] in
lemma combine_unit (ρ : DirichletCharacter ℂ M) {x : ZMod (M*q)} (hu : IsUnit x) :
    combine (ρ,ψ) x = ρ (firstMod M q x) * ψ (lastMod M q x) := by
  obtain ⟨u,rfl⟩ := hu
  simp only [combine,MulChar.mul_apply,changeLevel_eq_cast_of_dvd]
  rfl
omit [NeZero M] [NeZero q] in
lemma combine_nat (ρ : DirichletCharacter ℂ M) (n : ℕ) :
    combine (ρ,ψ) n = ρ n * ψ n := by
  by_cases hu : IsUnit (n:ZMod (M*q))
  · simp only [combine_unit ψ ρ hu,map_natCast]
  rw [MulChar.map_nonunit _ hu]
  by_cases hx : IsUnit (n:ZMod M)
  · have hy : ¬IsUnit (n:ZMod q) := by
      intro he
      rw [ZMod.isUnit_iff_coprime] at hx he
      exact hu ((ZMod.isUnit_iff_coprime _ _).mpr (hx.mul_right he))
    rw [MulChar.map_nonunit _ hy,mul_zero]
  rw [MulChar.map_nonunit _ hx,zero_mul]
end GLPrime.Eisen.General
end
end
-- Adjoint.Reflection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP ArithmeticFunction
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
open Complex
open Rankin (archRank argR gammaR)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Zag (arch three omega)
variable [NeZero Q]
variable [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
   (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
include hg h₂ hα hn
theorem middle : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc (-1:ℝ) 1,
    PolyAt (fun z => freeL α l g h ξ (1/2+z)) C 3 σ := by
  obtain ⟨B,hB,hb⟩ := bound_series _ (A_sum α l g hg (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hD,hd⟩ := lower_edge α l g hg h h₂ hα hn
  let C := max D B
  have hc : 0 ≤ C := hD.trans (le_max_left _ _)
  have h₁ (z : ℂ) (hz : z.re = -(1/2:ℝ)) :
      ‖freeL α l g h ξ z‖ ≤ C * ‖z+2‖^3 :=
    (hd z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h₂' (z : ℂ) (hz : z.re = 3/2) :
      ‖freeL α l g h ξ z‖ ≤ C * ‖z+2‖^3 := by
    rw [L_eq α l g hg h h₂ hα hn (by linarith)]
    exact ((hb z hz).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hc (one_le_pow₀ (slope_size (by linarith))))
  refine ⟨C*4^3,by positivity,fun σ hs z hz => ?_⟩
  have hl : -(1/2:ℝ) ≤ (1/2+z).re := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.1]
  have hr : (1/2+z).re ≤ 3/2 := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.2]
  have h₀ := Edge.maximum (free_diff α l g hg h h₂ hα hn)
    (free_growth α l g hg h h₂ hα hn) 3 h₁ h₂' hl hr
  have hv : ‖1/2+z+2‖ ≤ 4*(1+|z.im|) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    have h₂'' : (1/2+z+2).re ≤ 4 := by rw [add_re];norm_num;linarith [hs.2]
    have h₃ : 0 ≤ (1/2+z+2).re := by rw [add_re];norm_num;linarith [hs.1]
    rw [abs_of_nonneg h₃,show (1/2+z+2).im = z.im by simp]
    linarith [abs_nonneg z.im]
  refine h₀.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 3) hc
theorem reflection :
    Reflection (mark α (A l g)) (mark α⁻¹ (A l g)) (transform (params l (parity α)))
      (conductor Q) (omega α h ξ) (fun z => freeL α l g h ξ (1/2+z)) := by
  refine ⟨(free_diff α l g hg h h₂ hα hn).comp (by fun_prop : Differentiable ℂ
    (fun z : ℂ => 1/2+z)), ?_,fun z hz => L_eq α l g hg h h₂ hα hn (by simp [hz]),fun z hz => ?_⟩
  · obtain ⟨C,hC,hc⟩ := middle α l g hg h h₂ hα hn
    exact ⟨C,3,hC,hc⟩
  · rw [← sub_eq_add_neg]
    exact L_fe α l g hg h h₂ hα hn z hz
theorem smoothed (x t : ℝ) :
    sumAt (fun _ => 1) (mark α (A l g)) x t =
      omega α h ξ * sumAt (transform (params l (parity α))) (mark α⁻¹ (A l g))
        (conductor Q - x) (-t) :=
  (reflection α l g hg h h₂ hα hn).summation (strip_transform _ (params_bound l _))
    (mark_zero _ l g) (mark_zero _ l g) (A_sum _ _ _ hg (by norm_num))
    (A_sum _ _ _ hg (by norm_num)) x t
end GLPrime.Eisen.Adjoint
end
end
-- Delta.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
theorem vanish {x : ZMod Q} (hx : x^2 = 0)
    (hh : ∀ v : ZMod Q, χ (1+x*v) = 1) (ht : x ≠ 0) : gauss χ = 0 := by
  have hf (v : ZMod Q) : gauss χ =
      ∑ d : ZMod Q, (χ d * stdAddChar d) * stdAddChar ((d*x)*v) := by
    rw [gauss,gaussSum,← Equiv.sum_comp (nilpotent_unit hx v).unit.mulLeft
      (fun d => χ d * stdAddChar d)]
    refine sum_congr rfl fun d _ => ?_
    rw [Units.mulLeft_apply,IsUnit.unit_spec,map_mul,hh,one_mul,mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  have e := sum_congr (s₁:=univ) rfl (fun v _ => hf v)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm] at e
  refine (mul_eq_zero.mp (e.trans ?_)).resolve_left (by exact_mod_cast NeZero.ne Q)
  apply sum_eq_zero
  intro d _
  rw [← mul_sum]
  by_cases hd : IsUnit d
  · have h : d*x ≠ 0 := fun h' => ht (hd.mul_left_cancel (h'.trans (mul_zero d).symm))
    have he : (∑ v : ZMod Q, stdAddChar (d*x*v)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q h)
    rw [he,mul_zero]
  rw [MulChar.map_nonunit χ hd,zero_mul,zero_mul]
theorem missing {m r : ℕ} (he : Q = m*r) (hr : r.Prime) (hm : r ∣ m)
    (hc : χ.FactorsThrough m) : gauss χ = 0 := by
  have hx : (m:ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hm
  apply vanish hx
  · intro v
    have hv := nilpotent_unit hx v
    rw [hc.eq_changeLevel]
    have h₁ := DirichletCharacter.changeLevel_eq_cast_of_dvd hc.χ₀ hc.dvd hv.unit
    change _ = hc.χ₀ (ZMod.castHom hc.dvd (ZMod m) _) at h₁
    simpa only [IsUnit.unit_spec,map_add,map_one,map_mul,map_natCast,ZMod.natCast_self,
      zero_mul,add_zero] using h₁
  rw [Ne,ZMod.natCast_eq_zero_iff,he]
  have hp : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (he ▸ NeZero.ne Q))
  exact Nat.not_dvd_of_pos_of_lt hp (by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hp)
end GLPrime.Eisen.Delta
end
end
-- Delta.Induced
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
lemma norm_e (v : ZMod Q) : ‖stdAddChar v‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
end GLPrime.Eisen.Delta
end
end
-- Delta.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
def mask (u : ZMod Q) : ℂ := if IsUnit u then 1 else 0
def phi (Q : ℕ) : ℂ := Q.totient
theorem synthesis (u : ZMod Q) :
    (∑ χ : DirichletCharacter ℂ Q, χ u * gauss χ⁻¹) =
      phi Q * (mask u * stdAddChar u) := by
  by_cases hu : IsUnit u
  · rw [mask,ite_eq_left hu,one_mul,← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ Q))
      (fun χ => χ u * gauss χ⁻¹)]
    have hv (χ : DirichletCharacter ℂ Q) : χ⁻¹ u = χ u⁻¹ :=
      Rankin.eval_inv (ZMod.mul_inv_of_unit u hu)
    simp only [Equiv.inv_apply,inv_inv,hv,gauss,gaussSum,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,ite_mul,zero_mul]
    simp [phi]
  rw [mask,ite_eq_right hu,zero_mul,mul_zero]
  exact sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ hu,zero_mul]
end GLPrime.Eisen.Delta
end
end
-- Climb.Characters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
lemma rigid_product (h : B.Coprime q) (hb : β.IsPrimitive) (hp : ψ.IsPrimitive) :
    (combine (β,ψ)).IsPrimitive := by
  let d := B.dvd_mul_right q
  let e := q.dvd_mul_left B
  let a := changeLevel d β
  let b := changeLevel e ψ
  have ha : a.conductor = B := (conductor_changeLevel β d).trans hb
  have hc : b.conductor = q := (conductor_changeLevel ψ e).trans hp
  apply Nat.dvd_antisymm (a*b).conductor_dvd_level
  apply h.mul_dvd_of_dvd_of_dvd
  · have u := conductor_mul_dvd_lcm_conductor (a*b) b⁻¹
    rw [mul_inv_cancel_right,ha,conductor_inv,hc] at u
    exact h.dvd_of_dvd_mul_right (u.trans (Nat.lcm_dvd_mul _ _))
  · have u := conductor_mul_dvd_lcm_conductor (a*b) a⁻¹
    rw [mul_comm a b,mul_inv_cancel_right,mul_comm b a,hc,conductor_inv,ha] at u
    exact h.symm.dvd_of_dvd_mul_right (u.trans (Nat.lcm_dvd_mul _ _))
lemma square_base (h : ∀ p : ℕ, p.Prime → p ∣ B → p^2 ∣ B) :
    ∃ χ : DirichletCharacter ℂ B, χ.IsPrimitive := by
  have ht : ∃ χ : DirichletCharacter ℂ B, gauss χ ≠ 0 := by
    by_contra! ht
    have hv := Delta.synthesis (1:ZMod B)
    have hh : stdAddChar (1:ZMod B) ≠ 0 := norm_ne_zero_iff.mp (by rw [Delta.norm_e];norm_num)
    have hu : (B.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos B)).ne'
    simp [Delta.phi,ht,Delta.mask,hh,hu] at hv
  obtain ⟨χ,hχ⟩ := ht
  refine ⟨χ,?_⟩
  by_contra hn
  obtain ⟨s,hs⟩ := χ.conductor_dvd_level
  have hu : s ≠ 1 := fun e => by rw [e,mul_one] at hs;exact hn hs.symm
  obtain ⟨r,hr,t,ht⟩ := Nat.exists_prime_and_dvd hu
  let m := χ.conductor*t
  have he : B = m*r := by rw [hs,ht];dsimp [m];ring
  have hc : χ.FactorsThrough m :=
    χ.factorsThrough_conductor.mono _ (dvd_mul_right _ _) (he ▸ dvd_mul_right _ _)
  have hsq := h r hr (he ▸ dvd_mul_left _ _)
  rw [he,sq] at hsq
  exact hχ (Delta.missing he hr ((Nat.mul_dvd_mul_iff_right hr.pos).mp hsq) hc)
end GLPrime.Eisen.Climb
end
end
-- Climb.Family
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
lemma not_quad (hα : χ.IsPrimitive) (hr : 2 < r) (he : r^2 ∣ Q) : χ^2 ≠ 1 := by
  obtain ⟨m,hm⟩ := he
  have hy : ((r*m:ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨m,by rw [hm];ring⟩
  have hx : ((2*(r*m):ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨4*m,by rw [hm];ring⟩
  intro h
  apply gauss_ne χ hα
  apply Delta.vanish hx
  · intro v
    have hv := nilpotent_unit hy v
    have hd : (1+((r*m:ℕ):ZMod Q)*v)^2 = 1+((2*(r*m):ℕ):ZMod Q)*v := by
      push_cast at hy ⊢
      linear_combination v^2 * hy
    rw [← hd,map_pow,← MulChar.pow_apply' χ (by decide),h,MulChar.one_apply hv]
  rw [Ne,ZMod.natCast_eq_zero_iff]
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ NeZero.pos Q : 0 < r^2*m)
  apply Nat.not_dvd_of_pos_of_lt (by positivity)
  rw [hm,sq,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hr (by positivity)
structure Base (N B : ℕ) (β : DirichletCharacter ℂ B) : Prop where
  prim : β.IsPrimitive
  level : N^2 ∣ B
  factor : ∃ r, 2 < r ∧ r^2 ∣ B
lemma base_exists (hN : 0 < N) (hp : p.Prime) (hn : ¬ p ∣ N) :
    ∃ B : ℕ, 0 < B ∧ ¬ p ∣ B ∧ ∃ β : DirichletCharacter ℂ B, Base N B β := by
  obtain ⟨r,hr,hr'⟩ := Nat.exists_infinite_primes (p+3)
  have hh := hr'.pos
  have hb : 0 < (N*r)^2 := by positivity
  have hi : ¬p ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hr').mp h;omega
  let _ : NeZero ((N*r)^2) := ⟨hb.ne'⟩
  obtain ⟨β,hβ⟩ := square_base (B:=(N*r)^2) (fun q hq hd =>
    pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hd) _)
  exact ⟨_,hb,fun h => (hp.dvd_mul.mp (hp.dvd_of_dvd_pow h)).elim hn hi,β,
    hβ,pow_dvd_pow_of_dvd (dvd_mul_right _ _) _,r,by omega,
    pow_dvd_pow_of_dvd (dvd_mul_left _ _) _⟩
lemma Base.partner (hb : Base N B β) (hp : q.Prime) (hc : B.Coprime q) (hv : ψ ≠ 1) :
    (combine (β,ψ)).IsPrimitive ∧ combine (β,ψ)^2 ≠ 1 := by
  have hu : ψ.IsPrimitive :=
    (Nat.dvd_prime hp).mp ψ.conductor_dvd_level |>.resolve_left (mt
      (eq_one_iff_conductor_eq_one (χ:=ψ)).mpr hv)
  have ht := rigid_product hc hb.prim hu
  obtain ⟨r,hr,hd⟩ := hb.factor
  exact ⟨ht,not_quad ht hr (hd.trans (B.dvd_mul_right q))⟩
end GLPrime.Eisen.Climb
end
end
-- Quartic.Orthogonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
section
variable (q : ℕ) [NeZero q]
theorem orthogonal (i j : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, conj (χ i)*χ j) =
      if i.Coprime q ∧ i ≡ j [MOD q] then (q.totient:ℂ) else 0 := by
  by_cases hi : i.Coprime q
  · have hu := (ZMod.isUnit_iff_coprime i q).mpr hi
    have he (χ : DirichletCharacter ℂ q) : conj (χ i) = χ (i:ZMod q)⁻¹ := by
      rw [Rankin.char_conj,MulChar.inv_apply]
      congr 1
      exact (ZMod.inv_eq_of_mul_eq_one q _ _ (Ring.mul_inverse_cancel _ hu)).symm
    simp_rw [he,sum_char_inv_mul_char_eq ℂ hu]
    simp only [ZMod.natCast_eq_natCast_iff]; split_ifs <;> first | rfl | tauto
  have h : ¬IsUnit (i:ZMod q) := mt (ZMod.isUnit_iff_coprime i q).mp hi
  simp [MulChar.map_nonunit _ h,hi]
end
def spectrum (q : ℕ) (χ : DirichletCharacter ℂ q) (b : ℕ → ℂ) := ∑' n : ℕ, χ n * b n
variable {q d : ℕ} {f g : ℕ → ℂ}
theorem marked_sum (χ : DirichletCharacter ℂ q) (hf : Summable f) :
    Summable (fun n : ℕ => χ n * f n) := by
  apply Summable.of_norm_bounded hf.norm
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
variable [NeZero q]
namespace Band
variable {m n c : ℕ}
theorem dist_dvd : m ≡ n [MOD c] ↔ c ∣ m.dist n := by
  rcases le_total m n with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' h]
  rw [Nat.dist_eq_sub_of_le_right h,Nat.ModEq.comm,Nat.modEq_iff_dvd' h]
end Band
end GLPrime.Eisen.Quartic
end
end
-- Periodic.Hyperbola
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
lemma counted (f : ℕ → ℂ) (n : ℕ) : count f n = ∑ m ∈ Ioc 0 n, f m := by
  rw [count,show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
def short (f g : ℕ → ℂ) (n : ℕ) :=
  ∑ m ∈ Ioc 0 (Nat.sqrt n), f m * count g (n/m)
lemma short_eq (f g : ℕ → ℂ) (n : ℕ) :
    short f g n = ∑ i ∈ Ioc 0 n, ∑ j ∈ Ioc 0 n,
      if i ≤ Nat.sqrt n ∧ i*j ≤ n then f i*g j else 0 := by
  have he : Ioc 0 (Nat.sqrt n) = (Ioc 0 n).filter (· ≤ Nat.sqrt n) := by
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.sqrt_le_self n
    omega
  rw [short,he,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [counted,← GLPrime.Law.Mean.nested n (mem_Ioc.mp hi).1 g,mul_sum]
  by_cases h : i ≤ Nat.sqrt n <;> simp [h]
lemma square_eq (f g : ℕ → ℂ) (n : ℕ) :
    count f (Nat.sqrt n) * count g (Nat.sqrt n) =
      ∑ i ∈ Ioc 0 n, ∑ j ∈ Ioc 0 n, if i ≤ Nat.sqrt n ∧ j ≤ Nat.sqrt n then f i * g j else 0 := by
  have he : Ioc 0 (Nat.sqrt n) = (Ioc 0 n).filter (· ≤ Nat.sqrt n) := by
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.sqrt_le_self n
    omega
  rw [counted,counted,he,sum_filter,sum_filter,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i ≤ Nat.sqrt n <;> simp [h]
lemma hyperbola (f g : ℕ → ℂ) (n : ℕ) :
    count (LSeries.convolution (f) (g)) n = short f g n + short g f n - count f (Nat.sqrt n) * count g (Nat.sqrt n) := by
  rw [counted,LSeries.convolution_def,short_eq,short_eq,square_eq,sum_comm (f:=fun i j =>
    if i ≤ Nat.sqrt n ∧ i*j ≤ n then g i*f j else 0),← sum_add_distrib,← sum_sub_distrib]
  refine (Gain.conv_grid (H:=n) le_rfl (fun i j => f i*g j)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm j i,mul_comm (g j)]
  by_cases h : i ≤ Nat.sqrt n
  · by_cases h' : j ≤ Nat.sqrt n
    · have he : i*j ≤ n := (Nat.mul_le_mul h h').trans (Nat.sqrt_le _)
      simp [h,h',he]
    simp [h,h']
  by_cases h' : j ≤ Nat.sqrt n
  · simp [h,h']
  have he : ¬i*j ≤ n := not_le.mpr ((Nat.lt_succ_sqrt n).trans_le
    (Nat.mul_le_mul (Nat.lt_of_not_ge h) (Nat.lt_of_not_ge h')))
  simp [h,h',he]
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Savings
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
def Fast (f : ℕ → ℂ) (η D : ℝ) :=
  ∀ n : ℕ, 0 < n → ‖count f n‖ ≤ D*(n:ℝ)^(1-η)
def Envelope (f : ℕ → ℂ) (η K : ℝ) :=
  ∀ n : ℕ, (∑ m ∈ Ioc 0 n, ‖f m‖ / (m:ℝ)^(1+η/2)) ≤ K
lemma small_ratio (hη : 0 < η) (h' : η ≤ 1) (hm : m ∈ Ioc 0 (Nat.sqrt n)) :
    ((n/m:ℕ):ℝ)^(1-η) ≤ (n:ℝ)^(1-η/4) / (m:ℝ)^(1+η/2) := by
  obtain ⟨hm,hle⟩ := mem_Ioc.mp hm
  have hn : 0 < n := (hm.trans_le hle).trans_le (Nat.sqrt_le_self n)
  have hh : (m:ℝ)^2 ≤ n := by exact_mod_cast Nat.le_sqrt'.mp hle
  have hv : ((n/m:ℕ):ℝ) ≤ n/(m:ℝ) := by
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n m)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hv (sub_nonneg.mpr h')).trans ?_
  rw [Real.div_rpow (by positivity) (by positivity),le_div_iff₀ (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hs : (1+η/2) = ((2:ℕ):ℝ)*(3*η/4)+(1-η) := by norm_num;ring
  rw [hs,Real.rpow_add (by positivity : 0 < (m:ℝ)),Real.rpow_natCast_mul (by positivity),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have ht := Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ 3*η/4)
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)^(1-η))).trans_eq
    (by rw [← Real.rpow_add (by positivity)];congr 1;ring)
lemma short_bound (hη : 0 < η) (h' : η ≤ 1) (hD : 0 ≤ D)
    (hf : Envelope f η K) (hg : Fast g η D) (n : ℕ) :
    ‖short f g n‖ ≤ K*(D*(n:ℝ)^(1-η/4)) := by
  rw [short]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf (Nat.sqrt n)) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hp := (mem_Ioc.mp hi).1
  have hh : i ≤ n := (mem_Ioc.mp hi).2.trans (Nat.sqrt_le_self n)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((hg (n/i) (Nat.div_pos hh hp)).trans
    (mul_le_mul_of_nonneg_left (small_ratio hη h' hi) hD)) (norm_nonneg _) |>.trans_eq ?_
  ring
lemma common_bound (hη : 0 < η) (h' : η ≤ 1) (hD : 0 ≤ D)
    (hf : Fast f η D) (hg : Fast g η E) (hn : 0 < n) (hE : 0 ≤ E) :
    ‖count f (Nat.sqrt n) * count g (Nat.sqrt n)‖ ≤ D*E*(n:ℝ)^(1-η/4) := by
  rw [norm_mul]
  have hh := Nat.sqrt_pos.mpr hn
  refine (mul_le_mul (hf _ hh) (hg _ hh) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Real.rpow_le_rpow (by positivity) (show (Nat.sqrt n:ℝ)*Nat.sqrt n ≤ n by
    exact_mod_cast Nat.sqrt_le n) (sub_nonneg.mpr h')).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by linarith))
lemma conv_bound (hη : 0 < η) (h' : η ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : Fast f η D) (hg : Fast g η E) (hf' : Envelope f η K) (hg' : Envelope g η R) :
    Fast (LSeries.convolution (f) (g)) (η/4) (K*E+R*D+D*E) := by
  intro n hn
  rw [hyperbola,add_mul,add_mul,mul_assoc K,mul_assoc R]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (short_bound hη h' hE hf' hg n) (short_bound hη h' hD hg' hf n)))
    (common_bound hη h' hD hf hg hn hE))
end GLPrime.Eisen.Periodic
end
end
-- Periodic.Additive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open scoped ZMod
variable [NeZero q]
def hat (F : ZMod q → ℂ) (u : ZMod q) := 𝓕 F u / q
theorem invert (F : ZMod q → ℂ) (n : ZMod q) :
    (∑ u : ZMod q, hat F u * stdAddChar (n*u)) = F n := by
  have h := congrFun (ZMod.dft_dft F) (-n)
  simp only [ZMod.dft_apply (𝓕 F),mul_neg,neg_neg,smul_eq_mul] at h
  rw [show (∑ u : ZMod q, hat F u * stdAddChar (n*u)) =
    (∑ u : ZMod q, stdAddChar (u*n) * 𝓕 F u) / q by
    rw [sum_div]
    exact sum_congr rfl (fun u _ => by rw [hat,mul_comm u n];ring)]
  rw [h,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0)]
theorem hat_le (F : ZMod q → ℂ) (h : ∀ u, ‖F u‖ ≤ K) (u : ZMod q) :
    ‖hat F u‖ ≤ K := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [hat,norm_div,Complex.norm_natCast,div_le_iff₀ hq,ZMod.dft_apply]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ K ?_).trans_eq ?_)
  · intro v _
    rw [smul_eq_mul,norm_mul,Delta.norm_e,one_mul]
    exact h v
  rw [card_univ,ZMod.card,nsmul_eq_mul,mul_comm]
lemma finite_bound (F : ZMod q → ℂ) (h : ∀ u, ‖F u‖ ≤ 1)
    (f : ℕ → ℂ) (S : Finset ℕ) (hu : ∀ u : ZMod q,
    ‖∑ n ∈ S, f n * stdAddChar ((n:ZMod q)*u)‖ ≤ D) :
    ‖∑ n ∈ S, f n * F n‖ ≤ q * D := by
  have he : (∑ n ∈ S, f n * F n) =
      ∑ u : ZMod q, hat F u * ∑ n ∈ S, f n * stdAddChar ((n:ZMod q)*u) := by
    simp_rw [mul_sum]
    rw [sum_comm (s:=univ)]
    exact sum_congr rfl (fun n _ => by
      rw [← invert F n,mul_sum]
      exact sum_congr rfl (fun u _ => by ring))
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ D ?_).trans_eq ?_)
  · intro u _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hat_le F h _)).trans (hu u)
  rw [card_univ,ZMod.card,nsmul_eq_mul]
end GLPrime.Eisen.Periodic
end
end
