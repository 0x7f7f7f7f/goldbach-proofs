import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book021Fold
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Rankin.Entire
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
def completeR (s : ℂ) := halfM α δ l g A s + root α δ * halfM α⁻¹ δ l g A (1-s)
theorem completeR_reflect (hχ : α.IsPrimitive) (s : ℂ) :
    completeR α δ l g A s = root α δ * completeR α⁻¹ δ l g A (1-s) := by
  rw [completeR,completeR,mul_add,← mul_assoc (root α δ),root_pair hχ δ,
    inv_inv,sub_sub_cancel,one_mul,add_comm]
variable [Nontrivial (ZMod Q)]
variable (hg : Form N l ξ g)
include hg
theorem halfM_entire :
    (∀ s, IntegrableOn (thetaHalf α δ l g A s) ModularGroup.fdo) ∧
    Differentiable ℂ (halfM α δ l g A) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖halfM α δ l g A s‖ ≤ ThetaReflection.growth B s := by
  obtain ⟨a,C,ha,hC,hv⟩ := V_decay hg α δ A
  have hd {z : ℍ} (hz : z ∈ ModularGroup.fd) := thetaHalf_bound α δ l g A hg ha hC hv hz
  have H := ThetaReflection.integrate_entire (thetaHalf α δ l g A) (thetaMajor Q a C)
    (growthRate Q a) (growthRate_pos Q ha) (major_integral Q ha C)
    (thetaHalf_meas α δ l g A hg)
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
theorem completeR_entire : Differentiable ℂ (completeR α δ l g A) := by
  unfold completeR
  apply Differentiable.add (halfM_entire α δ l g A hg).2.1
  apply Differentiable.const_mul
  exact (halfM_entire α⁻¹ δ l g A hg).2.1.comp (f:=fun s : ℂ => 1-s) ((differentiable_const _).sub differentiable_id)
theorem completeR_growth (hχ : α.IsPrimitive) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖completeR α δ l g A s‖ ≤ Real.exp (B * (1 + ‖s‖)^2) := by
  obtain ⟨B,hB,h⟩ := (halfM_entire α δ l g A hg).2.2
  obtain ⟨C,hC,k⟩ := (halfM_entire α⁻¹ δ l g A hg).2.2
  refine ⟨1+(B+4*C),by positivity,fun s => ?_⟩
  unfold completeR
  apply (norm_add_le _ _).trans
  rw [norm_mul,root_norm hχ δ,one_mul]
  refine (add_le_add (h s) (k (1-s))).trans ?_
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
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
theorem split_zero (g : ℝ → ℂ) (hg : IntegrableOn g (Ioi 0)) :
    (∫ u in Ioi (0:ℝ), g u) = (∫ u in Ioi (1:ℝ), g u) +
      ∫ u in Ioi (1:ℝ), |-(u^2)⁻¹| • g u⁻¹ := by
  have him : (fun x : ℝ => x⁻¹) '' Ioi 1 = Set.Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hx),inv_lt_one_of_one_lt₀ hx⟩
    intro h
    exact ⟨t⁻¹,one_lt_inv₀ h.1 |>.mpr h.2,inv_inv _⟩
  have hd : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) (Ioi 1) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hin : InjOn (fun x : ℝ => x⁻¹) (Ioi 1) := inv_injective.injOn
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_eq_integral_Ioo,← him,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd hin,add_comm]
theorem q_nn (z : ℍ) (r : Row) : 0 ≤ DeltaRankin.Q z r := by
  unfold DeltaRankin.Q
  positivity
variable (hg : Form N l ξ g)
include hg
theorem theta_series_convergence (z : ℍ) {s : ℂ} (hs : 1 < s.re)
    {N : ℝ} (hn : 0 < N) :
    Summable fun r => ‖V l g α δ z r‖ / (DeltaRankin.Q z r/N)^s.re := by
  obtain ⟨a,C,ha,hC,hv⟩ := V_decay hg α δ 1
  simp only [one_smul] at hv
  refine Summable.of_nonneg_of_le (fun r => div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (q_nn z r) hn.le) _)) (fun r => ?_)
    ((DeltaRankin.qsum z hs).mul_left (C * Real.exp (-a*z.im) * N^s.re))
  rw [Real.div_rpow (q_nn z r) hn.le,div_div_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv r z) (by positivity))
    (Real.rpow_nonneg (q_nn z r) _)).trans_eq ?_
  ring
theorem theta_sum (z : ℍ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun r => V l g α δ z r * Real.exp (-π * (DeltaRankin.Q z r/((Q*Q:ℕ):ℝ)) * u))
      (theta l g α δ z u) := by
  have hn : 0 < Q := NeZero.pos Q
  have h := V_sum α δ l g hg z (Complex.summable_ofReal.mpr
    (DeltaRankin.gsum z (div_pos hu (by positivity : (0:ℝ) < ((Q*Q:ℕ):ℝ)))))
  refine h.hasSum.congr_fun (fun r => ?_)
  unfold DeltaRankin.gauss
  rw [show -π * (DeltaRankin.Q z r/((Q*Q:ℕ):ℝ)) * u =
    -π * DeltaRankin.Q z r * (u/((Q*Q:ℕ):ℝ)) by ring]
variable [Nontrivial (ZMod Q)]
theorem theta_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^(s-1) * theta l g α δ z u) (Ioi 0) ∧
    mellin (theta l g α δ z) s =
      ((π:ℂ)^(-s) * Gamma s * ((Q*Q:ℕ):ℂ)^s) * ∑' r, V l g α δ z r * qinv z s r := by
  have hn : (0:ℝ) < ((Q*Q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos Q) (NeZero.pos Q)
  have hi := DeltaRankin.mellinPi (p:=fun r => DeltaRankin.Q z r/((Q*Q:ℕ):ℝ))
    (a:=fun r => V l g α δ z r) (F:=theta l g α δ z) (s:=s) (fun r => by
      by_cases hr : r = 0
      · exact .inl (by rw [hr,V_zero])
      exact .inr (div_pos (DeltaRankin.qpos z hr) hn))
    (zero_lt_one.trans hs) (fun t ht => theta_sum α δ l g hg z ht)
    (theta_series_convergence α δ l g hg z hs hn)
  refine ⟨hi.1,hi.2.trans ?_⟩
  conv_rhs => rw [mul_assoc ((π:ℂ)^(-s)*Gamma s),← tsum_mul_left]
  congr 1
  refine tsum_congr fun r => ?_
  by_cases hr : r = 0
  · simp [hr,V_zero]
  rw [qinv,ite_eq_right hr,ofReal_div,div_cpow_ofReal_nonneg (q_nn z r) hn.le,ofReal_natCast,div_div_eq_mul_div]
  ring
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Folded
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
variable [Nontrivial (ZMod Q)] (h : N ∣ Q) (h₂ : N^2 ∣ Q)
  (hα : α.IsPrimitive) (hg : Form N l ξ g)
include h₂ hα
omit [Nontrivial (ZMod Q)] in
theorem thetaJ_inv (z : ℍ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    |-(u^2)⁻¹| • thetaJ α (ξ.changeLevel h) l g A s z u⁻¹ =
    root α (ξ.changeLevel h) * thetaJ α⁻¹ (ξ.changeLevel h) l g A (1-s) z u := by
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [thetaJ,thetaJ,theta_inv h h₂ hα _ _ _ _ hu,abs_neg,abs_of_pos (by positivity : 0 < (u^2)⁻¹),
    Complex.real_smul,ofReal_inv,ofReal_pow,ofReal_inv,inv_cpow_ofReal_nonneg hu.le,
    cpow_sub _ _ hu',cpow_one,show 1-s-1 = -s by ring,cpow_neg]
  have hs : (u:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu')
  field_simp
include hg
def archRank (Q : ℕ) (s : ℂ) := (π:ℂ)^(-s) * Gamma s * ((Q*Q:ℕ):ℂ)^s
theorem folded_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    thetaHalf α (ξ.changeLevel h) l g A s z +
      root α (ξ.changeLevel h) * thetaHalf α⁻¹ (ξ.changeLevel h) l g A (1-s) z =
      archRank Q s * ((2*L2 α s) * Fold.restricted Q (W α l g s) (A • z)) := by
  obtain ⟨hi,hm⟩ := theta_mellin α (ξ.changeLevel h) l g hg (A • z) hs
  rw [archRank,← lattice_eq α l g hg h hα _ hs,← hm]
  change _ = ∫ u in Ioi (0:ℝ), thetaJ α (ξ.changeLevel h) l g A s z u
  change IntegrableOn (thetaJ α (ξ.changeLevel h) l g A s z) (Ioi 0) at hi
  rw [split_zero _ hi,thetaHalf,thetaHalf,← integral_const_mul]
  refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  exact fun u hu => (thetaJ_inv (ξ:=ξ) α l g A h h₂ hα z s (zero_lt_one.trans hu)).symm
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
def Growth (F : ℂ → ℂ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖F z‖ ≤ Real.exp (B * (1+‖z‖)^2)
variable {F H : ℂ → ℂ}
lemma Growth.add (hf : Growth F) (hh : Growth H) : Growth (fun z => F z + H z) := by
  obtain ⟨C,hC,h⟩ := Shim08.combine F H hf hh
  exact ⟨C,hC,fun z => (norm_add_le _ _).trans (h z)⟩
lemma Growth.mul (hf : Growth F) (hh : Growth H) : Growth (fun z => F z * H z) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,j⟩ := hh
  refine ⟨C+D,by positivity,fun z => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (h z) (j z) (norm_nonneg _) (by positivity)
lemma growth_const (x : ℂ) : Growth (fun _ => x) := by
  refine ⟨‖x‖,norm_nonneg _,fun z => ?_⟩
  have hb : 1 ≤ (1+‖z‖)^2 := one_le_pow₀ (by simp)
  exact (le_mul_of_one_le_right (norm_nonneg x) hb).trans
    (by linarith only [Real.add_one_le_exp (‖x‖ * (1+‖z‖)^2)])
lemma Growth.scale (hf : Growth F) (x : ℂ) : Growth (fun z => F z / x) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (growth_const _)
lemma growth_sum {I : Type} (t : Finset I) (F : I → ℂ → ℂ) (h : ∀ i, Growth (F i)) :
    Growth (fun z => ∑ i ∈ t, F i z) := by
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty];exact growth_const _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih
lemma Growth.quotient (hf : Growth F) (hh : Growth H) {G : ℂ → ℂ}
    (df : Differentiable ℂ F) (dh : Differentiable ℂ H) (dg : Differentiable ℂ G)
    (hn : H 0 ≠ 0) (he : ∀ z, F z = H z * G z) : Growth G := by
  refine Shim08.quot_growth (fun z => F z / H 0) (fun z => H z / H 0) G (df.div_const _)
    (dh.div_const _) dg (div_self hn) (fun z => ?_) (Shim08.combine _ _ (hf.scale _) (hh.scale _))
  rw [he];ring
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Completion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
open DM (Label lift)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Fold (mult restricted)
def completed (s : ℂ) :=
  (∑ c : Label Q, completeR α δ l g (lift c) s) / (2 * mult Q)
theorem symmetry (hα : α.IsPrimitive) (s : ℂ) :
    completed α δ l g s = root α δ * completed α⁻¹ δ l g (1-s) := by
  rw [completed,completed,← mul_div_assoc,mul_sum]
  exact congrArg (· / (2 * mult Q)) (sum_congr rfl fun c _ =>
    completeR_reflect α δ l g (lift c) hα s)
variable [Nontrivial (ZMod Q)] (hg : Form N l ξ g)
include hg
theorem entire : Differentiable ℂ (completed α δ l g) := by
  intro s
  unfold completed
  exact (DifferentiableAt.fun_sum (fun c _ => completeR_entire α δ l g (lift c) hg s)).div_const _
theorem growth (hα : α.IsPrimitive) : Growth (completed α δ l g) :=
  (growth_sum univ (fun c : Label Q => completeR α δ l g (lift c)) (fun c =>
    completeR_growth α δ l g (lift c) hg hα)).scale _
def joined (s : ℂ) (z : ℍ) :=
  thetaHalf α δ l g A s z + root α δ * thetaHalf α⁻¹ δ l g A (1-s) z
theorem joined_int (s : ℂ) : IntegrableOn (joined α δ l g A s) ModularGroup.fdo :=
  ((halfM_entire α δ l g A hg).1 s).add
    (((halfM_entire α⁻¹ δ l g A hg).1 (1-s)).integrable.const_mul _)
theorem joined_eq (s : ℂ) :
    completeR α δ l g A s = ∫ z in ModularGroup.fdo, joined α δ l g A s z := by
  rw [completeR,halfM,halfM,← integral_const_mul,← integral_add
    ((halfM_entire α δ l g A hg).1 s)
    (((halfM_entire α⁻¹ δ l g A hg).1 (1-s)).integrable.const_mul _)]
  rfl
theorem completed_eq (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hα : α.IsPrimitive)
    {s : ℂ} (hs : 1 < s.re) :
    completed α (ξ.changeLevel h) l g s =
      archRank Q s * L2 α s * ∫ z in unitHorocycleStrip, W α l g s z := by
  have ht := W_cont α l g hg h hα s
  have hp := W_period α l g s
  have hi := strip_int α l g hg h hα hs
  rw [completed,← (DeltaRankin.unfoldInt ht hp hi).2,div_eq_iff
    (mul_ne_zero two_ne_zero (Fold.mult_pos Q))]
  simp_rw [joined_eq α (ξ.changeLevel h) l g _ hg s]
  rw [← integral_finsetSum _ (fun c _ => joined_int α (ξ.changeLevel h) l g (lift c) hg s),
    ← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [Fold.ae_sum ht hp hi] with z hz
  simp_rw [joined,folded_mellin α l g _ h h₂ hα hg _ hs]
  rw [← mul_sum,← mul_sum,hp.total Q hz]
  ring
end GLPrime.Eisen.Rankin
end
end

-- Strip.Small
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
def index (j : ℕ) := 1 + (j:ℝ)/2
lemma linear_le_exp {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.exp (π*u) := by
  nlinarith [Real.add_one_le_exp (π*u),Real.pi_gt_three]
lemma gain {u : ℝ} (hu : 0 ≤ u) (hj : j ≤ 1) :
    u^j ≤ Real.exp (2*π*u) := by
  have ht := Real.pi_pos
  interval_cases j
  · rw [pow_zero]
    exact Real.one_le_exp_iff.mpr (by positivity)
  rw [pow_one]
  exact (linear_le_exp hu).trans (Real.exp_le_exp.mpr (by nlinarith))
lemma cost_le {u : ℝ} (hh : 0 < h) (hj : j ≤ 1) :
    h ^ ((j:ℝ)/2) * |u| ^ j ≤ Real.exp (π*(h*u^2)) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [mul_pow,← Real.rpow_mul_natCast hh.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast,← pow_mul,mul_comm j,pow_mul,sq_abs,← mul_pow,sq (Real.exp _),← Real.exp_add]
  rw [show π*(h*u^2) + π*(h*u^2) = 2*π*(h*u^2) by ring]
  exact gain (by positivity) hj
lemma abs_decay {u : ℝ} (hu : u ≠ 0) (hh : 0 < h) (hj : j ≤ 1) :
    h ^ index j * (|u|^j * Real.exp (-(2*π*(h*u^2)))) ≤ 1/u^2 := by
  rw [le_div_iff₀ (by positivity),Real.exp_neg,index,Real.rpow_add hh,Real.rpow_one]
  have hx := mul_le_mul (linear_le_exp (show 0 ≤ h*u^2 by positivity))
    (cost_le (u:=u) hh hj) (by positivity) (by positivity)
  rw [← Real.exp_add,← two_mul,← mul_assoc (2:ℝ)] at hx
  refine le_trans (b:=((h*u^2) * (h ^ ((j:ℝ)/2) * |u| ^ j)) *
    (Real.exp (2*π*(h*u^2)))⁻¹) (le_of_eq (by ring)) ?_
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact hx
lemma theta_small (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (hz : 0 < z.im) (hy : z.im ≤ 1) :
    z.im ^ index j * ‖theta ψ j z‖ ≤ Unary.Ctheta := by
  have hsum := (Unary.theta_sum ψ hj hz).norm
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum)
    (by positivity : 0 ≤ z.im ^ index j)).trans ?_
  rw [← tsum_mul_left]
  apply (hsum.mul_left _).tsum_le_tsum _ Unary.env_sum
  intro i
  rw [uterm,norm_mul,norm_mul,Unary.wave_sq_norm,norm_pow,Complex.norm_intCast]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)) (by positivity)) (by positivity)).trans ?_
  by_cases hi : i = 0
  · have he : z.im ^ index j ≤ 1 :=
      Real.rpow_le_one hz.le hy (by unfold index;positivity)
    subst i;simp [env]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans he
  rw [env,ite_eq_right hi]
  exact abs_decay (by exact_mod_cast hi) hz hj
end GLPrime.Eisen.Strip
end
end

-- Strip.Vertical
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
def exponent (s : ℂ) := (s.re - 5) / 2
lemma weighted_low (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (s : ℂ) :
    ∃ C : ℝ, ∀ τ : ℍ, τ.im < 1 →
      (τ.im^2)⁻¹ * ‖weight f ψ k j s τ‖ ≤ C * τ.im ^ exponent s := by
  obtain ⟨B,hB,hb⟩ := hf.bound
  refine ⟨B * Unary.Ctheta,fun τ ht => ?_⟩
  have hh := theta_small ψ hj (UpperHalfPlane.im_pos τ) ht.le
  rw [UpperHalfPlane.coe_im] at hh
  have he : (τ.im^2)⁻¹ * τ.im ^ beta j s = τ.im ^ index j * τ.im ^ exponent s := by
    rw [← Real.rpow_two,← Real.rpow_neg τ.im_pos.le,← Real.rpow_add τ.im_pos,
      ← Real.rpow_add τ.im_pos]
    congr 1
    unfold index beta exponent
    ring
  rw [weight_norm]
  have hm : mag k f τ ≤ B := hb _ τ.im_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul hm hh (by positivity) hB.le) (by positivity : 0 ≤ τ.im ^ exponent s))
  linear_combination mag k f τ * ‖theta ψ j τ‖ * he
lemma weighted_high (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (hs : s ∈ Arch.domain) :
    ∃ C : ℝ, ∀ τ : ℍ, 1/2 < τ.im →
      (τ.im^2)⁻¹ * ‖weight f ψ k j s τ‖ ≤ C * τ.im ^ (-(2:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := Fold.rapid hf 1 5
  refine ⟨B * 7^5 * Unary.Ctheta,fun τ ht => ?_⟩
  have he : Fold.tower τ.im ≤ 7 * τ.im := by
    have hi : τ.im⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ τ.im_pos]; linarith
    unfold Fold.tower;linarith
  have hm := hb τ
  rw [one_smul] at hm
  have hw : mag k f τ * Fold.tower τ.im ^ 5 ≤ B * 7^5 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Fold.tower_pos τ.im_pos).le he 5)
      (Fold.mag_nn _ _ _)).trans ?_
    rw [mul_pow,mul_comm ((7:ℝ)^5),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  rw [Real.rpow_neg τ.im_pos.le,Real.rpow_two,mul_comm ((τ.im^2)⁻¹)]
  exact mul_le_mul_of_nonneg_right ((Fold.weight_bound f ψ k hj hs τ).trans
    (mul_le_mul_of_nonneg_right hw Unary.Ctheta_nn)) (by positivity)
end GLPrime.Eisen.Strip
end
end

-- Strip.Integrable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
def plane (W : ℍ → ℂ) (p : ℝ × ℝ) := ((p.2^2)⁻¹:ℝ) • W (upperHalfPlaneAt p)
lemma dominate {W : ℍ → ℂ} (hc : Continuous W) {S : Set ℝ} (hm : MeasurableSet S)
    {B : ℝ → ℝ} (hi : IntegrableOn B S) (hp : ∀ y ∈ S, 0 < y)
    (hb : ∀ τ : ℍ, τ.im ∈ S → (τ.im^2)⁻¹ * ‖W τ‖ ≤ B τ.im) :
    IntegrableOn (plane W) (Set.Ico (0:ℝ) 1 ×ˢ S) := by
  have hu : Measurable (fun p : ℝ × ℝ => W (upperHalfPlaneAt p)) :=
    hc.measurable.comp upper_half_plane_at_measurable
  have he : Measurable (plane W) := by
    unfold plane;exact (measurable_snd.pow_const (2:ℕ)).inv.smul hu
  have hd : IntegrableOn (fun p : ℝ × ℝ => B p.2) (Set.Ico (0:ℝ) 1 ×ˢ S) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    have hi₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ico 0 1) :=
      integrableOn_const (by simp)
    simpa only [one_mul] using Integrable.mul_prod hi₁ hi
  refine hd.mono' he.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod hm)] with p h
  have hy := hp _ h.2
  have hh := upperHalfPlaneAt_im hy
  rw [plane,norm_smul,Real.norm_of_nonneg (by positivity)]
  simpa only [hh] using hb (upperHalfPlaneAt p) (by rw [hh];exact h.2)
theorem integrable (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (h₁ : 3 < s.re) (h₂ : s.re < 4) :
    IntegrableOn (weight f ψ k j s) unitHorocycleStrip := by
  have hd := Fold.domain_of (s:=s) (by linarith) h₂
  have hc := Fold.weight_cont hf ψ hj s
  obtain ⟨B,hb⟩ := weighted_low hf ψ hj s
  obtain ⟨D,he⟩ := weighted_high hf ψ hj hd
  have hl : IntegrableOn (fun y : ℝ => y ^ exponent s) (Set.Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by unfold exponent;linarith)
  have hu := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1/2)
  rw [integrableOn_iff_euclid measurableSet_strip,image_strip,
    show Set.Ioi (0:ℝ) = Set.Ioo 0 1 ∪ Set.Ioi (1/2) by
      ext y;simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioo];constructor
      · intro h;by_cases h' : y < 1
        · exact Or.inl ⟨h,h'⟩
        · exact Or.inr (by linarith)
      · rintro (⟨h,_⟩|h) <;> linarith, Set.prod_union]
  exact (dominate hc measurableSet_Ioo (hl.const_mul B) (fun _ h => h.1)
    (fun τ h => hb τ h.2)).union (dominate hc measurableSet_Ioi (hu.const_mul D)
      (fun y h => (by norm_num : (0:ℝ) < 1/2).trans h) he)
end GLPrime.Eisen.Strip
end
end

-- Strip.Horizontal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
open OGP
def interval : Set ℝ := Set.Ico 0 1
def tone (n : ℕ) (x : ℝ) : ℂ := fourier (-(n:ℤ)) (x : UnitAddCircle)
def rate (n : ℕ) (h : ℝ) : ℂ := Real.exp (-(2*π*n*h))
lemma read_coeff (hf : Form N k ξ f) (hh : 0 < h) (n : ℕ) :
    (∫ x in interval, tone n x * waveFun f (line h hh x)) = f n * rate n h := by
  have he := UpperHalfPlane.qExpansion_coeff_eq_exp_mul_fourierCoeffOn one_pos
    (periodic f) hf.wave.holo hf.wave.bdd hh n
  rw [← hf.wave.coeff,div_one,fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul,
    intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc] at he
  rw [he,rate,Real.exp_neg,ofReal_inv,mul_comm _ (_:ℂ)⁻¹,← mul_assoc,inv_mul_cancel₀
    (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),one_mul]
  rfl
lemma wave_line (n : ℕ) (x : ℝ) (hh : 0 < h) :
    conj (Registry.Heat.wave ((line h hh x:ℂ) * n)) = rate n h * tone n x := by
  rw [Registry.Heat.wave,← Complex.exp_conj,tone,fourier_coe_apply,ofReal_one,div_one,
    rate,ofReal_exp,← Complex.exp_add]
  congr 1
  change conj (2 * π * I * (((x:ℂ)+h*I) * (n:ℂ))) = _
  simp only [map_mul,map_add,conj_I,conj_ofReal,map_natCast,map_ofNat]
  push_cast
  ring_nf
  rw [I_sq]
  ring
def diag (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j : ℕ) (h : ℝ) (hh : 0 < h)
    (i : ℤ) (x : ℝ) := waveFun f (line h hh x) * conj (uterm ψ j (line h hh x) i)
def coeff (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j : ℕ) (i : ℤ) :=
  f (i.natAbs^2) * conj (ψ i) * (i:ℂ)^j
def term (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j : ℕ) (h : ℝ) (i : ℤ) :=
  coeff f ψ j i * Real.exp (-π*(4*((i.natAbs^2:ℕ):ℝ))*h)
lemma int_diag (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M) (j : ℕ)
    (hh : 0 < h) (i : ℤ) :
    (∫ x in interval, diag f ψ j h hh i x) = term f ψ j h i := by
  let n := i.natAbs^2
  have he : (n:ℂ) = (i:ℂ)^2 := by
    unfold n;rw [← Int.cast_natCast,Nat.cast_pow,Int.natCast_natAbs,sq_abs,Int.cast_pow]
  have hd (x : ℝ) : diag f ψ j h hh i x = (conj (ψ i) * (i:ℂ)^j * rate n h) *
      (tone n x * waveFun f (line h hh x)) := by
    rw [diag,uterm,← he,map_mul,map_mul,map_pow,map_intCast (starRingEnd ℂ),wave_line]
    ring
  have hr : rate n h * rate n h = ↑(Real.exp (-π*(4*(n:ℝ))*h)) := by
    rw [rate,← ofReal_mul,← Real.exp_add]
    congr 2;ring
  simp_rw [hd]
  rw [integral_const_mul,read_coeff hf hh,term,coeff,← hr]
  unfold n
  ring
end GLPrime.Eisen.Strip
end
end

-- Rankin.Horizontal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Strip (interval tone rate)
variable {y₀ : ℝ}
def prodWave (z : ℍ) := conj (waveFun g z) * waveFun (tw α g) z
def avg (y : ℝ) := ∫ x in interval, prodWave α g (upperHalfPlaneAt (x,y))
def diag (y : ℝ) (hy : 0 < y) (n : ℕ) (x : ℝ) :=
  conj (waveFun g (line y hy x)) * term (tw α g) (line y hy x) n
def coeff (n : ℕ) := α n * (‖g n‖:ℂ)^2
def avgTerm (y : ℝ) (n : ℕ) := coeff α g n * Real.exp (-π*(4*(n:ℝ))*y)
omit [NeZero Q] in
lemma diag_cont (hg : Form N l ξ g) (hy : 0 < y₀) (n : ℕ) :
    Continuous (diag α g y₀ hy n) := by
  have h := hg.wave.cont.comp (line_continuous y₀ hy)
  have ht : Continuous (fun x => term (tw α g) (line y₀ hy x) n) := by
    unfold term
    have hl : Continuous (fun x => (line y₀ hy x:ℂ)) :=
      UpperHalfPlane.continuous_coe.comp (line_continuous y₀ hy)
    fun_prop
  exact h.star.mul ht
omit [NeZero Q] in
lemma int_diag (hg : Form N l ξ g) (hy : 0 < y₀) (n : ℕ) :
    (∫ x in interval, diag α g y₀ hy n x) = avgTerm α g y₀ n := by
  have ht (x : ℝ) : term (tw α g) (line y₀ hy x) n =
      tw α g n * conj (rate n y₀ * tone n x) := by
    rw [← Strip.wave_line n x hy,starRingEnd_self_apply,Registry.Heat.wave,term]
    congr 2
    ring
  have hd (x : ℝ) : diag α g y₀ hy n x = (α n * g n * rate n y₀) *
      conj (tone n x * waveFun g (line y₀ hy x)) := by
    rw [diag,ht,tw,map_mul,map_mul,rate,conj_ofReal]
    ring
  have hr : rate n y₀ * rate n y₀ = ↑(Real.exp (-π*(4*(n:ℝ))*y₀)) := by
    rw [rate,← ofReal_mul,← Real.exp_add]
    congr 2;ring
  simp_rw [hd]
  rw [integral_const_mul,integral_conj,Strip.read_coeff hg hy,avgTerm,coeff,← hr,
    ← Complex.mul_conj',map_mul,rate,conj_ofReal]
  ring
omit [NeZero Q] in
lemma term_norm (hy : 0 < y₀) (n : ℕ) (x : ℝ) :
    ‖term (tw α g) (line y₀ hy x) n‖ ≤ ‖term g (line y₀ hy 0) n‖ := by
  rw [term_eq,term_eq,smul_eq_mul,smul_eq_mul,tw,norm_mul,norm_mul,norm_mul,norm_pow,
    norm_pow,Function.Periodic.norm_qParam,Function.Periodic.norm_qParam,
    UpperHalfPlane.coe_im,UpperHalfPlane.coe_im,line_im,line_im]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (α.norm_le_one _))
    (by positivity)
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Strip (interval tone rate)
variable {y₀ : ℝ}
omit [NeZero Q] in
lemma diag_sum (hg : Form N l ξ g) (hy : 0 < y₀) :
    Summable (fun i : ℕ => ∫ x in interval, ‖diag α g y₀ hy i x‖) := by
  obtain ⟨B,hB,hb⟩ := hg.bound
  let C := B/y₀^((l:ℝ)/2)
  let t := term g (line y₀ hy 0)
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    ?_ ((hg.summ _ (line y₀ hy 0).im_pos).norm.mul_left C)
  intro i
  have hi : IntegrableOn (diag α g y₀ hy i) interval :=
    (diag_cont α l g hg hy i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have he : (∫ _x in interval, C * ‖t i‖) = C * ‖t i‖ := by
    rw [setIntegral_const]
    simp [interval,Measure.real,Real.volume_Ico]
  change _ ≤ C * ‖t i‖
  rw [← he]
  refine integral_mono hi.norm (integrableOn_const (by simp [interval])) ?_
  intro x
  have hu : ‖waveFun g (line y₀ hy x)‖ ≤ C :=
    (le_div_iff₀ (by positivity)).mpr (by simpa [waveFun] using hb _ (line y₀ hy x).im_pos)
  change ‖diag α g y₀ hy i x‖ ≤ C * ‖t i‖
  rw [diag,norm_mul,norm_conj]
  exact mul_le_mul hu (term_norm α g hy i x) (norm_nonneg _) ((norm_nonneg _).trans hu)
omit [NeZero Q] in
lemma has_avg (hg : Form N l ξ g) (hy : 0 < y₀) :
    HasSum (avgTerm α g y₀) (avg α g y₀) := by
  have hi (i : ℕ) : IntegrableOn (diag α g y₀ hy i) interval :=
    (diag_cont α l g hg hy i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have he (x : ℝ) : (∑' i, diag α g y₀ hy i x) =
      prodWave α g (upperHalfPlaneAt (x,y₀)) := by
    have hp : upperHalfPlaneAt (x,y₀) = line y₀ hy x := by
      apply UpperHalfPlane.ext
      simpa [line] using upperHalfPlaneAt_coe (x:=x) hy
    simp only [diag,tsum_mul_left,hp,prodWave,waveFun,series]
  have ha := hasSum_integral_of_summable_integral_norm hi (diag_sum α l g hg hy)
  simp_rw [he,int_diag α l g hg] at ha
  exact ha
def argR (k : ℕ) (s : ℂ) := s + k - 1
omit [NeZero Q] in
lemma horizontal (s : ℂ) (hy : 0 < y₀) (x : ℝ) :
    ((y₀^2)⁻¹:ℝ) • W α l g s (upperHalfPlaneAt (x,y₀)) =
      (y₀:ℂ)^(argR l s - 1) * prodWave α g (upperHalfPlaneAt (x,y₀)) := by
  rw [W,pair,UpperHalfPlane.petersson,upperHalfPlaneAt_im (p:=(x,y₀)) hy,argR,
    Complex.real_smul,ofReal_inv,ofReal_pow,prodWave]
  have hn := ofReal_ne_zero.mpr hy.ne'
  rw [cpow_sub _ _ hn,cpow_sub _ _ hn,cpow_one,cpow_add _ _ hn,cpow_natCast,zpow_natCast]
  ring
lemma strip_mellin (hg : Form N l ξ g) (h : N ∣ Q) (hα : α.IsPrimitive)
    (hs : 1 < s.re) :
    (∫ z in unitHorocycleStrip, W α l g s z) = mellin (avg α g) (argR l s) := by
  rw [integral_strip_eq (strip_int α l g hg h hα hs),mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc, ← integral_smul]
  simp_rw [horizontal α l g s hy,integral_const_mul]
  rfl
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Strip (interval tone rate)
variable {y₀ : ℝ}
def coefR (n : ℕ) := (wt l g n:ℂ) * α n
def gammaR (k : ℕ) (s : ℂ) :=
  (π:ℂ)^(-argR k s) * Gamma (argR k s) * 4^(-argR k s)
def rankinL (s : ℂ) := L2 α s * LSeries (coefR α l g) s
variable (hg : Form N l ξ g)
include hg
omit [NeZero Q] in
theorem coef_sum (hs : 1 < s.re) : LSeriesSummable (coefR α l g) s := by
  apply GLPrime.Line.Series.abs_conv hg _ hs
  intro n
  rw [coefR,norm_mul,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
  exact (mul_le_of_le_one_right (wt_nonneg _) (α.norm_le_one _)).trans (le_add_of_nonneg_left zero_le_one)
omit [NeZero Q] in
theorem eval_scaled (s : ℂ) (n : ℕ) :
    coeff α g n / (↑(4*(n:ℝ)):ℂ)^(argR l s) =
    (4:ℂ)^(-argR l s) * LSeries.term (coefR α l g) s n := by
  by_cases hn : n = 0
  · simp [hn,coeff,hg.zero,LSeries.term]
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have he : (n:ℂ)^(argR l s) = (n:ℂ)^s * (n:ℂ)^(l-1:ℕ) := by
    rw [argR,← cpow_natCast (n:ℂ) (l-1:ℕ),Nat.cast_sub (by have := hg.weight;omega : 1 ≤ l),
      Nat.cast_one,← cpow_add _ _ hp,add_sub_assoc]
  rw [ofReal_mul,mul_cpow_ofReal_nonneg (by norm_num) (by positivity),ofReal_natCast,he,
    coeff,LSeries.term_of_ne_zero hn,coefR,wt_eq hg.weight,ofReal_div,ofReal_pow,ofReal_pow,
    ofReal_natCast,cpow_neg]
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring
omit [NeZero Q] in
lemma mellin_sum (hs : 1 < s.re) :
    Summable fun n => ‖coeff α g n‖ / (4*(n:ℝ)) ^ (argR l s).re := by
  have ht : Summable (LSeries.term (coefR α l g) s) := coef_sum α l g hg hs
  refine (ht.mul_left ((4:ℂ)^(-argR l s))).norm.congr fun n => ?_
  rw [← eval_scaled α l g hg]
  by_cases hn : n = 0
  · simp [hn,coeff,hg.zero]
  rw [norm_div,norm_cpow_eq_rpow_re_of_pos (by positivity)]
omit [NeZero Q] in
theorem mellin_eq (hs : 1 < s.re) :
    mellin (avg α g) (argR l s) = gammaR l s * LSeries (coefR α l g) s := by
  have hn (n : ℕ) : coeff α g n = 0 ∨ 0 < 4*(n:ℝ) := by
    by_cases he : n = 0
    · left;simp [he,coeff,hg.zero]
    · right;positivity
  have ha : 0 < (argR l s).re := by simp [argR];linarith [Nat.cast_nonneg (α:=ℝ) l]
  rw [(DeltaRankin.mellinPi hn ha (fun _ hy => has_avg α l g hg hy)
    (mellin_sum α l g hg hs)).2,LSeries,gammaR,mul_assoc _ ((4:ℂ)^(-argR l s)),
    ← tsum_mul_left (a:=(4:ℂ)^(-argR l s))]
  exact congrArg _ (tsum_congr (eval_scaled α l g hg s))
theorem series_eq [Nontrivial (ZMod Q)] (h : N ∣ Q) (h₂ : N^2 ∣ Q) (hα : α.IsPrimitive)
    {s : ℂ} (hs : 1 < s.re) :
    completed α (ξ.changeLevel h) l g s =
      archRank Q s * gammaR l s * rankinL α l g s := by
  rw [completed_eq α l g hg h h₂ hα hs,strip_mellin α l g hg h hα hs,mellin_eq α l g hg hs,rankinL]
  ring
end GLPrime.Eisen.Rankin
end
end

-- Rankin.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Strip (interval tone rate)
variable {y₀ : ℝ}
omit [NeZero Q] in
lemma char_conj (χ : DirichletCharacter ℂ Q) (x : ZMod Q) : conj (χ x) = χ⁻¹ x :=
  MulChar.star_apply' χ x
omit [NeZero Q] in
lemma char_inv {x : ZMod N} (hx : IsUnit x) : ξ x * ξ⁻¹ x = 1 := by
  rw [← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hx]
omit [NeZero Q] in
lemma dual_pow (hg : Form N l ξ g) (hp : p.Prime) (hc : p.Coprime N) (j : ℕ) :
    g (p^j) = ξ (p^j:ℕ) * conj (g (p^j)) := by
  let _ : NeZero N := ⟨hg.level.ne'⟩
  have h₁ := Model.self_dual hg hp hc
  have h₂ : ξ p * ξ⁻¹ p = 1 := char_inv ((ZMod.isUnit_iff_coprime _ _).mpr hc)
  induction j using Nat.twoStepInduction with
  | zero => simp [hg.one]
  | one => simpa only [pow_one] using h₁
  | more j ih jh =>
    rw [hg.recursion hp,map_sub,map_mul,map_mul,map_mul,map_pow (starRingEnd ℂ),map_natCast (starRingEnd ℂ),char_conj]
    simp only [Nat.cast_pow,map_pow] at ih jh ⊢
    calc
      _ = (ξ p * conj (g p)) * (ξ p^(j+1) * conj (g (p^(j+1)))) -
          ξ p * (p:ℂ)^(l-1) * (ξ p^j * conj (g (p^j))) := by rw [← h₁,← ih,← jh]
      _ = _ := by
        linear_combination (ξ p^(j+1) * (p:ℂ)^(l-1) * conj (g (p^j))) * h₂
omit [NeZero Q] in
lemma dual (hg : Form N l ξ g) (hc : n.Coprime N) : g n = ξ n * conj (g n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [hg.zero]
  | one => simp [hg.one]
  | prime_pow p e hp he =>
    exact dual_pow l g hg hp (hc.of_dvd_left (dvd_pow_self _ he.ne')) e
  | coprime a b _ _ h ha hb =>
    have ha' := ha (hc.of_dvd_left (dvd_mul_right _ _))
    have hb' := hb (hc.of_dvd_left (dvd_mul_left _ _))
    rw [hg.mul _ _ h,Nat.cast_mul,map_mul,map_mul,mul_mul_mul_comm,← ha',← hb']
omit [NeZero Q] in
lemma norm_eq (hg : Form N l ξ g) (hc : n.Coprime N) :
    (‖g n‖:ℂ)^2 = ξ⁻¹ n * (g n * g n) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [← Complex.conj_mul']
  have he : ξ⁻¹ n * g n = conj (g n) := by
    conv_lhs => rw [dual l g hg hc]
    rw [← mul_assoc,mul_comm _ (ξ n),char_inv hu,one_mul]
  rw [← mul_assoc,he]
end GLPrime.Eisen.Rankin
end
end

-- Strip.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
open OGP
def avg (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j : ℕ) (h : ℝ) :=
  ∫ x in interval, Fold.pair f ψ j (upperHalfPlaneAt (x,h))
lemma diag_cont (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M) (j : ℕ)
    (hh : 0 < h) (i : ℤ) : Continuous (diag f ψ j h hh i) := by
  have he : Continuous (fun x => waveFun f (line h hh x)) :=
    hf.wave.cont.comp (line_continuous h hh)
  have ht : Continuous (fun x => uterm ψ j (line h hh x) i) := by
    unfold uterm Registry.Heat.wave
    have hl : Continuous (fun x => (line h hh x:ℂ)) :=
      UpperHalfPlane.continuous_coe.comp (line_continuous h hh)
    fun_prop
  exact he.mul ht.star
lemma diag_sum (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hh : 0 < h) :
    Summable (fun i : ℤ => ∫ x in interval, ‖diag f ψ j h hh i x‖) := by
  obtain ⟨B,hB,hb⟩ := hf.bound
  let C := B/h^((k:ℝ)/2) * Unary.shape h
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    ?_ (Unary.env_sum.mul_left C)
  intro i
  have hi : IntegrableOn (diag f ψ j h hh i) interval :=
    (diag_cont hf ψ j hh i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have he : (∫ _x in interval, C * env i) = C * env i := by
    rw [setIntegral_const]
    simp [interval,Measure.real,Real.volume_Ico]
  rw [← he]
  refine integral_mono hi.norm (integrableOn_const (by simp [interval])) ?_
  intro x
  change ‖diag f ψ j h hh i x‖ ≤ C * env i
  have ht := Unary.term_bound ψ hj (line h hh x).im_pos i
  rw [UpperHalfPlane.coe_im,line_im] at ht
  have hu : ‖waveFun f (line h hh x)‖ ≤ B / h ^ ((k:ℝ)/2) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa [waveFun] using hb _ (line h hh x).im_pos)
  rw [diag,norm_mul,norm_conj]
  unfold C
  rw [mul_assoc]
  exact mul_le_mul hu ht (norm_nonneg _) (by positivity)
lemma has_avg (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hh : 0 < h) :
    HasSum (term f ψ j h) (avg f ψ j h) := by
  have hi (i : ℤ) : IntegrableOn (diag f ψ j h hh i) interval :=
    (diag_cont hf ψ j hh i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have he (x : ℝ) : (∑' i, diag f ψ j h hh i x) =
      Fold.pair f ψ j (upperHalfPlaneAt (x,h)) := by
    have hp : upperHalfPlaneAt (x,h) = line h hh x := by
      apply UpperHalfPlane.ext
      simpa [line] using upperHalfPlaneAt_coe (x:=x) hh
    simp only [diag,tsum_mul_left,← Complex.conj_tsum,hp,Fold.pair,theta,waveFun]
  have ha := hasSum_integral_of_summable_integral_norm hi (diag_sum hf ψ hj hh)
  simp_rw [he,int_diag hf] at ha
  exact ha
end GLPrime.Eisen.Strip
end
end

-- Strip.Parity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
open OGP
def Correct (ψ : DirichletCharacter ℂ M) (j : ℕ) := ψ (-1) = (-1:ℂ)^j
def posCoef (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (j n : ℕ) :=
  2 * (f (n^2) * conj (ψ n) * (n:ℂ)^j)
def scale (n : ℕ) : ℝ := 4 * (n^2:ℕ)
lemma same (f : ℕ → ℂ) (hp : Correct ψ j) (h : ℝ) (n : ℕ) :
    term f ψ j h (-(n:ℤ)) = term f ψ j h (n:ℤ) := by
  have he : ψ (-(n:ZMod M)) = (-1:ℂ)^j * ψ n := by
    rw [← neg_one_mul (n:ZMod M),map_mul,hp]
  simp only [term,coeff,Int.natAbs_neg,Int.cast_neg,Int.cast_natCast,he,map_mul,
    map_pow,map_neg,map_one]
  rw [← neg_one_mul (n:ℂ),mul_pow]
  have hv : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  linear_combination f ((n:ℤ).natAbs^2) * conj (ψ n) * (n:ℂ)^j *
    Real.exp (-π * (4 * ↑((n:ℤ).natAbs^2:ℕ)) * h) * hv
lemma positive_avg (hf : Form N k ξ f) (hj : j ≤ 1) (hp : Correct ψ j) (hh : 0 < h) :
    HasSum (fun n : ℕ => posCoef f ψ j n * Real.exp (-π * scale n * h)) (avg f ψ j h) := by
  have ha := has_avg hf ψ hj hh
  obtain ⟨h₁,h₂⟩ := summable_int_iff_summable_nat_and_neg.mp ha.summable
  have ht := h₁.tsum_of_nat_of_neg h₂
  rw [ha.tsum_eq,show term f ψ j h 0 = 0 by simp [term,coeff,hf.zero],sub_zero,
    ← h₁.tsum_add h₂] at ht
  rw [ht]
  apply HasSum.congr_fun (h₁.add h₂).hasSum
  intro n
  rw [same f hp h n]
  simp only [term,coeff,posCoef,Int.cast_natCast,Int.natAbs_natCast,scale]
  ring
end GLPrime.Eisen.Strip
end
end

-- Strip.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
open OGP
def gammaArg (k j : ℕ) (s : ℂ) := ell k j s - 1
def constant (k j : ℕ) (s : ℂ) := (2:ℂ)*4^(-gammaArg k j s)
def seq (k : ℕ) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (n : ℕ) :=
  normalized k f (n^2) * conj (ψ n)
lemma gamma_pos (k j : ℕ) (hs : 1 < s.re) : 0 < (gammaArg k j s).re := by
  rw [gammaArg,sub_re,one_re,Fold.ell_re,Fold.beta]
  linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j]
lemma scale_eq (n : ℕ) (s : ℂ) (hn : n ≠ 0) : (scale n:ℂ)^s = (4:ℂ)^s * (n:ℂ)^(s+s) := by
  have ht : ((n:ℂ)^2)^s = (n:ℂ)^(s+s) := by
    rw [sq]
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    rw [cpow_add _ _ hne]
    simpa using Fold.num_cpow (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < n) (n:ℂ) s
  rw [scale,ofReal_mul,mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
  push_cast
  rw [ht]
lemma normalize (k : ℕ) (f : ℕ → ℂ) (hn : n ≠ 0) :
    normalized k f (n^2) = f (n^2) * (n:ℂ) ^ (1-(k:ℂ)) := by
  rw [normalized,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity) 2 _,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),ofReal_cpow (by positivity),
    ofReal_natCast,ofReal_sub,ofReal_natCast,ofReal_one,div_eq_mul_inv,← cpow_neg,neg_sub]
lemma eval_scaled (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M) (j : ℕ)
    (hs : 1 < s.re) (n : ℕ) :
    posCoef f ψ j n / (scale n:ℂ)^gammaArg k j s =
      constant k j s * LSeries.term (seq k f ψ) s n := by
  by_cases hn : n = 0
  · simp [hn,posCoef,hf.zero,LSeries.term]
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have he : (n:ℂ)^j / (n:ℂ)^(gammaArg k j s + gammaArg k j s) =
      (n:ℂ)^(1-(k:ℂ)) * Shim.X n s := by
    rw [← cpow_natCast (n:ℂ) j,← cpow_sub _ _ hp,Shim.X,← cpow_add _ _ hp]
    congr 1;unfold gammaArg ell;ring
  simp only [summand hs]
  rw [posCoef,scale_eq _ _ hn,seq,normalize k f hn,constant,cpow_neg]
  simp only [div_eq_mul_inv,mul_inv] at he ⊢
  linear_combination (2:ℂ) * f (n^2) * conj (ψ n) * ((4:ℂ)^gammaArg k j s)⁻¹ * he
end GLPrime.Eisen.Strip
end
end

-- Strip.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
open OGP
lemma seq_growth (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ‖seq k f ψ n‖ ≤ B * n := by
  obtain ⟨B,hB,h⟩ := hf.wave.mean
  refine ⟨Real.sqrt B,by positivity,fun n => ?_⟩
  rw [seq,norm_mul,norm_conj]
  refine (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
  by_cases hn : n = 0
  · simp [hn,normalized,hf.zero]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hB.le,← Nat.cast_pow]
  exact (single_le_sum (f:=wt k f) (fun i _ => wt_nonneg _)
    (mem_Ioc.mpr ⟨pow_pos (Nat.pos_of_ne_zero hn) 2,le_rfl⟩)).trans (h _)
theorem seq_sum (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hs : 2 < s.re) :
    LSeriesSummable (seq k f ψ) s := by
  obtain ⟨B,hB,h⟩ := seq_growth hf ψ
  rw [LSeriesSummable,summand (show 1 < s.re by linarith)]
  refine Summable.of_norm_bounded ((Arch.aux_sum hs).mul_left B) (fun n => ?_)
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
lemma coeff_zero (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M) (j : ℕ) :
    posCoef f ψ j 0 = 0 := by simp [posCoef,hf.zero]
lemma mellin_summable (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (j : ℕ) (hs : 2 < s.re) :
    Summable fun n => ‖posCoef f ψ j n‖ / (scale n) ^ (gammaArg k j s).re := by
  have ht : Summable (LSeries.term (seq k f ψ) s) := seq_sum hf ψ hs
  refine (ht.mul_left (constant k j s)).norm.congr fun n => ?_
  rw [← eval_scaled hf ψ j (by linarith : 1 < s.re)]
  by_cases hn : n = 0
  · simp [hn,coeff_zero hf]
  rw [norm_div,norm_cpow_eq_rpow_re_of_pos (by unfold scale;positivity)]
lemma inverse_image (hf : Form N k ξ f) (hj : j ≤ 1) (hp : Correct ψ j) (hs : 2 < s.re) :
    mellin (avg f ψ j) (gammaArg k j s) =
    (π:ℂ)^(-gammaArg k j s) * Gamma (gammaArg k j s) * constant k j s * LSeries (seq k f ψ) s := by
  have hn (n : ℕ) : posCoef f ψ j n = 0 ∨ 0 < scale n := by
    by_cases he : n = 0
    · left;rw [he,coeff_zero hf]
    · right;unfold scale;positivity
  have ha : 1 < s.re := by linarith
  rw [(DeltaRankin.mellinPi hn (gamma_pos k j ha) (fun _ hy => positive_avg hf hj hp hy)
    (mellin_summable hf ψ j hs)).2,LSeries,mul_assoc _ (constant k j s),← tsum_mul_left (a:=constant k j s)]
  exact congrArg _ (tsum_congr (eval_scaled hf ψ j ha))
end GLPrime.Eisen.Strip
end
end

-- Strip.Continuation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Strip
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped UpperHalfPlane MatrixGroups
open Complex
open Arch (B D B_slit D_slit D_conj)
open Unary (theta coeffA alpha Large)
variable {c M : ℕ} {τ : ℍ} {h v : ℝ} {f : ℕ → ℂ}
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open DM (SL)
variable {G H : SL} {d₀ : ℤ} {ψ : DirichletCharacter ℂ M} {ξ : DirichletCharacter ℂ N}
open MeasureTheory
open Fold (mag beta ell weight weight_norm)
open Unary (theta uterm env)
open DRMeasure
open scoped ENNReal
open OGP Fold
lemma horizontal (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M) (k j : ℕ) (s : ℂ)
    (hh : 0 < h) (x : ℝ) :
    ((h^2)⁻¹:ℝ) • weight f ψ k j s (upperHalfPlaneAt (x,h)) =
      (h:ℂ)^(gammaArg k j s - 1) * pair f ψ j (upperHalfPlaneAt (x,h)) := by
  rw [weight,upperHalfPlaneAt_im (p:=(x,h)) hh,gammaArg,Complex.real_smul,ofReal_inv,ofReal_pow]
  have hn := ofReal_ne_zero.mpr hh.ne'
  rw [cpow_sub _ _ hn,cpow_sub _ _ hn,cpow_one]
  ring
lemma strip_mellin (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ M) (hj : j ≤ 1)
    (h₁ : 3 < s.re) (h₂ : s.re < 4) :
    (∫ τ in unitHorocycleStrip, weight f ψ k j s τ) = mellin (avg f ψ j) (gammaArg k j s) := by
  rw [integral_strip_eq (integrable hf ψ hj h₁ h₂),mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc, ← integral_smul]
  simp_rw [horizontal f ψ k j s hy,integral_const_mul]
  rfl
def archFactor (k j : ℕ) (s : ℂ) :=
  (π:ℂ)^(-gammaArg k j s) * Gamma (gammaArg k j s) * constant k j s
lemma arg_pos (hk : 2 ≤ k) (j : ℕ) (hs : 0 < s.re) : 0 < (gammaArg k j s).re := by
  rw [gammaArg,sub_re,one_re,Fold.ell_re,Fold.beta]
  linarith [Nat.cast_nonneg (α:=ℝ) j,show (2:ℝ) ≤ k by exact_mod_cast hk]
lemma arch_ne (hk : 2 ≤ k) (j : ℕ) (hs : 0 < s.re) : archFactor k j s ≠ 0 := by
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hn))
    (Gamma_ne_zero_of_re_pos (arg_pos hk _ hs))) (mul_ne_zero two_ne_zero
      (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
lemma arch_diff (hk : 2 ≤ k) (j : ℕ) (hs : 0 < s.re) : DifferentiableAt ℂ (archFactor k j) s := by
  have hg : DifferentiableAt ℂ (gammaArg k j) s := by unfold gammaArg ell;fun_prop
  have ht := arg_pos hk j hs
  have hh := differentiableAt_Gamma (gammaArg k j s) (by
    intro m he
    rw [he,neg_re,natCast_re] at ht
    linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact ((hg.neg.const_cpow (Or.inl hn)).mul (hh.comp s hg)).mul
    ((hg.neg.const_cpow (Or.inl (by norm_num : (4:ℂ) ≠ 0))).const_mul _)
variable [NeZero Q]
def cont (χ : DirichletCharacter ℂ Q) (f : ℕ → ℂ) (ψ : DirichletCharacter ℂ M)
    (k j : ℕ) (s : ℂ) := whole χ f ψ k j s / archFactor k j s
theorem cont_holo (hf : Form N k ξ f) (hj : j ≤ 1) (ψ : DirichletCharacter ℂ M)
    (hn : χ^2 ≠ 1) (hs : s ∈ Arch.domain) :
    DifferentiableAt ℂ (cont χ f ψ k j) s :=
  (whole_holo χ hn hf ψ hj hs).div (arch_diff hf.weight j hs.1.1) (arch_ne hf.weight j hs.1.1)
theorem cont_eq (hf : Form N k ξ f) (hc : Compatible ξ ψ χ j)
    (hp : Correct ψ j) (hn : χ^2 ≠ 1) (h₁ : 3 < s.re) (h₂ : s.re < 4) :
    cont χ f ψ k j s = (χ^2).LFunction (2*s) * LSeries (seq k f ψ) s := by
  have hh : 2 < s.re := by linarith
  rw [cont,whole_eq hc hf hn hh h₂ (integrable hf ψ hc.small h₁ h₂),
    strip_mellin hf ψ hc.small h₁ h₂,inverse_image hf hc.small hp hh,twist]
  rw [div_eq_iff (arch_ne hf.weight j (by linarith)),archFactor]
  ring
end GLPrime.Eisen.Strip
end
end

-- Rankin.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Rankin
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N}
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
variable {f : ℕ → ℂ} {v : ℝ}
open DM (SL)
open Complex MeasureTheory
open DRMeasure Set
variable {G : SL}
variable (α δ : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ) (A : SL)
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Strip (interval tone rate)
variable {y₀ : ℝ}
omit [NeZero Q] in
lemma normalize_sq (hl : 2 ≤ l) (n : ℕ) :
    normalized l g (n^2) = g (n^2) / (n:ℂ)^(l-1) := by
  rw [normalized,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity) 2 _,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show (l:ℝ)-1 = ((l-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one],
    Real.rpow_natCast,ofReal_pow,ofReal_natCast]
omit [NeZero Q] in
lemma wt_piece (hl : 2 ≤ l) (hd : d ∣ n) (hn : n ≠ 0) (hc : n.Coprime N) :
    ξ⁻¹ n * (ξ d * (d:ℂ)^(l-1) * g (n*n/(d^2))) / (n:ℂ)^(l-1) =
    normalized l g ((n/d)^2) * ξ⁻¹ (n/d:ℕ) := by
  obtain ⟨m,hm⟩ := hd
  rw [hm] at hn hc ⊢
  have hd' := left_ne_zero_of_mul hn
  have hp : (d:ℂ) ≠ 0 := by exact_mod_cast hd'
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_left (dvd_mul_right d m))
  rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd'),← sq,mul_pow,mul_comm (d^2),
    Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero hd') _),normalize_sq l g hl,
    Nat.cast_mul,Nat.cast_mul,map_mul,mul_pow]
  have he : ξ⁻¹ d * ξ d = 1 := by rw [mul_comm,char_inv hu]
  rw [show ξ⁻¹ d * ξ⁻¹ m * (ξ d * (d:ℂ)^(l-1) * g (m^2)) =
    (ξ⁻¹ d*ξ d)*((d:ℂ)^(l-1) * (g (m^2) * ξ⁻¹ m)) by ring,
    he,one_mul,mul_div_mul_left _ _ (pow_ne_zero _ hp)]
  ring
omit [NeZero Q] in
theorem wt_sum (hg : Form N l ξ g) (hc : n.Coprime N) :
    (wt l g n:ℂ) = ∑ d ∈ n.divisors, normalized l g ((n/d)^2) * ξ⁻¹ (n/d:ℕ) := by
  by_cases hn : n = 0
  · simp [hn,hg.zero_wt]
  have hp := Nat.pos_of_ne_zero hn
  rw [wt_eq hg.weight,ofReal_div,ofReal_pow,ofReal_pow,ofReal_natCast,norm_eq l g hg hc,
    hg.hecke n n hp hp,Nat.gcd_self,mul_sum,sum_div]
  exact sum_congr rfl fun d hd =>
    wt_piece l g hg.weight (Nat.dvd_of_mem_divisors hd) hn hc
def sqCoef (ξ : DirichletCharacter ℂ N) (n : ℕ) :=
  normalized l g (n^2) * ξ⁻¹ n * α n
omit [NeZero Q] in
theorem convolution (hg : Form N l ξ g) (h : N ∣ Q) :
    coefR α l g = LSeries.convolution ((fun n : ℕ => α n)) (sqCoef α l g ξ) := by
  funext n
  simp only [coefR,LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => α a * sqCoef α l g ξ b)]
  have he (d : ℕ) (hd : d ∈ n.divisors) : α d * sqCoef α l g ξ (n/d) =
      (normalized l g ((n/d)^2) * ξ⁻¹ (n/d:ℕ)) * α n := by
    rw [sqCoef,mul_left_comm,← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [sum_congr rfl he,← sum_mul]
  by_cases hc : n.Coprime Q
  · rw [wt_sum l g hg (hc.of_dvd_right h)]
  have hn := α.map_nonunit (mt (ZMod.isUnit_iff_coprime n Q).mp hc)
  rw [hn,mul_zero,mul_zero]
end GLPrime.Eisen.Rankin
end
end

-- Zag.Ell
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Zag
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Set DirichletCharacter
def strip := {s : ℂ | 0 < s.re ∧ s.re < 4 ∧ s ≠ 1}
theorem open_strip : IsOpen strip :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter
    ((isOpen_lt continuous_re (continuous_const (y := (4:ℝ)))).inter (isOpen_ne_fun continuous_id (continuous_const (y := (1:ℂ)))))
theorem strip_conn : IsPreconnected strip := by
  let S := {s : ℂ | 0 < s.re ∧ s.re < 4}
  let L := S ∩ {s : ℂ | s.re < 1}
  let R := S ∩ {s : ℂ | 1 < s.re}
  let P := S ∩ {s : ℂ | 0 < s.im}
  let N := S ∩ {s : ℂ | s.im < 0}
  have hc : Convex ℝ S := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 4)
  have hL : IsPreconnected L := (hc.inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hR : IsPreconnected R := (hc.inter (convex_halfSpace_re_gt 1)).isPreconnected
  have hP : IsPreconnected P := (hc.inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hN : IsPreconnected N := (hc.inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hu : IsPreconnected (L ∪ P) :=
    IsPreconnected.union (1/2+Complex.I) (by norm_num [L,S]) (by norm_num [P,S]) hL hP
  have hv : IsPreconnected (L ∪ P ∪ R) :=
    IsPreconnected.union (3/2+Complex.I) (Or.inr (by norm_num [P,S])) (by norm_num [R,S]) hu hR
  have hw : IsPreconnected (L ∪ P ∪ R ∪ N) :=
    IsPreconnected.union (1/2-Complex.I) (Or.inl (Or.inl (by norm_num [L,S])))
      (by norm_num [N,S]) hv hN
  have he : strip = L ∪ P ∪ R ∪ N := by
    ext s
    simp only [strip,L,R,P,N,S,mem_setOf_eq,mem_union,mem_inter_iff]
    constructor
    · rintro ⟨ha,hb,h⟩
      rcases lt_trichotomy s.re 1 with h₁|h₁|h₁
      · exact Or.inl (Or.inl (Or.inl ⟨⟨ha,hb⟩,h₁⟩))
      · rcases lt_trichotomy s.im 0 with h₂|h₂|h₂
        · exact Or.inr ⟨⟨ha,hb⟩,h₂⟩
        · exact (h (Complex.ext h₁ h₂)).elim
        exact Or.inl (Or.inl (Or.inr ⟨⟨ha,hb⟩,h₂⟩))
      exact Or.inl (Or.inr ⟨⟨ha,hb⟩,h₁⟩)
    rintro (((⟨⟨ha,hb⟩,h⟩|⟨⟨ha,hb⟩,h⟩)|⟨⟨ha,hb⟩,h⟩)|⟨⟨ha,hb⟩,h⟩)
      <;> exact ⟨ha,hb,by rintro rfl; simp at h⟩
  rw [he]
  exact hw
theorem identity {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F strip)
    (hG : DifferentiableOn ℂ G strip) (h : ∀ s : ℂ, 3 < s.re → s.re < 4 → F s = G s) :
    EqOn F G strip := by
  have h₀ : (7/2:ℂ) ∈ strip := by norm_num [strip]
  apply (hF.analyticOnNhd open_strip).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd open_strip) strip_conn h₀
  have hright : ∀ᶠ s : ℂ in 𝓝 (7/2:ℂ), 3 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hright,open_strip.mem_nhds h₀] with s hs ht using h s hs ht.2.1
variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
def ell (s : ℂ) := (Q:ℂ)^(s/2) * χ.completedLFunction s
theorem nonprincipal [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  exact ZMod.nontrivial_iff.mp (inferInstance : Nontrivial (ZMod Q))
    (hχ.symm.trans conductor_one)
theorem q_ne : (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
theorem q_power (u : ℂ) : (Q:ℂ)^u ≠ 0 := cpow_ne_zero_iff.mpr (.inl q_ne)
theorem gamma_ne {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with h|h <;> rw [h.gammaFactor_def]
  · exact Gammaℝ_ne_zero_of_re_pos hs
  exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
theorem gamma_inv : Differentiable ℂ (fun s => (χ.gammaFactor s)⁻¹) := by
  rcases χ.even_or_odd with h|h
  · simp_rw [h.gammaFactor_def]
    exact differentiable_Gammaℝ_inv
  simp_rw [h.gammaFactor_def]
  exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)
theorem ell_diff [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) : Differentiable ℂ (ell χ) :=
  ((differentiable_id.div_const (2:ℂ)).const_cpow (.inl q_ne)).mul
    (differentiable_completedLFunction (nonprincipal χ hχ))
theorem ell_eq {s : ℂ} (hs : 0 < s.re) :
    ell χ s = (Q:ℂ)^(s/2) * χ.gammaFactor s * χ.LFunction s := by
  have h : s ≠ 0 := by rintro rfl; simp at hs
  rw [ell,LFunction_eq_completed_div_gammaFactor _ _ (.inl h),mul_assoc,
    mul_div_cancel₀ _ (gamma_ne χ hs)]
theorem ell_ne_right [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : 1 ≤ s.re) : ell χ s ≠ 0 := by
  have h := zero_lt_one.trans_le hs
  rw [ell_eq χ h]
  exact mul_ne_zero (mul_ne_zero (q_power _) (gamma_ne χ h))
    (χ.LFunction_ne_zero_of_one_le_re (.inl (nonprincipal χ hχ)) hs)
theorem root_ne (hχ : χ.IsPrimitive) : χ.rootNumber ≠ 0 := by
  rw [← norm_pos_iff,norm_rootNumber hχ]
  exact zero_lt_one
theorem ell_reflect (hχ : χ.IsPrimitive) (s : ℂ) :
    ell χ s = χ.rootNumber * ell χ⁻¹ (1-s) := by
  have hh := hχ.completedLFunction_one_sub (1-s)
  rw [sub_sub_cancel] at hh
  rw [ell,ell,hh,← mul_assoc,← mul_assoc,← cpow_add _ _ q_ne,
    show s/2 + (1-s-1/2) = (1-s)/2 by ring]
  ring
theorem ell_ne_outside [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : s ∉ strip) : ell χ s ≠ 0 := by
  by_cases he : 1 ≤ s.re
  · exact ell_ne_right χ hχ he
  rw [ell_reflect χ hχ]
  refine mul_ne_zero (root_ne χ hχ) (ell_ne_right χ⁻¹ hχ.inv ?_)
  rw [sub_re,one_re]
  by_contra! h
  exact hs ⟨by linarith,by linarith,by intro hx; simp [hx] at he⟩
end GLPrime.Eisen.Zag
end
end

-- Zag.EllGrowth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Zag
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex Set
theorem real_gamma_major :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1/4 ≤ x → Real.Gamma x ≤ Real.exp (C+x^2) := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1/4) (5/4)) := by
    intro x hx
    exact (Real.differentiableAt_Gamma (fun n => ne_of_gt (by
      linarith [hx.1,Nat.cast_nonneg (α := ℝ) n]))).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  have base (x : ℝ) (hx : 1/4 ≤ x) (hy : x ≤ 5/4) :
      Real.Gamma x ≤ Real.exp (|C|+x^2) := by
    have he : Real.Gamma x ≤ C := hC ⟨x,⟨hx,hy⟩,rfl⟩
    linarith [le_abs_self C,sq_nonneg x,Real.add_one_le_exp (|C|+x^2)]
  have step (n : ℕ) (x : ℝ) (hx : 1/4 ≤ x) (hn : x ≤ n+5/4) :
      Real.Gamma x ≤ Real.exp (|C|+x^2) := by
    induction n generalizing x with
    | zero => exact base x hx (by simpa using hn)
    | succ n ih =>
      by_cases h : x ≤ 5/4
      · exact base x hx h
      have ht := ih (x-1) (by linarith) (by push_cast at hn; linarith)
      have he : x-1 ≤ Real.exp (2*x-1) := by linarith [Real.add_one_le_exp (2*x-1)]
      rw [← sub_add_cancel x 1,Real.Gamma_add_one (by linarith : x-1 ≠ 0),sub_add_cancel]
      refine (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ x-1)).trans ?_
      rw [show |C| + x^2 = (2*x-1)+(|C|+(x-1)^2) by ring,Real.exp_add (2*x-1)]
      exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  exact ⟨|C|,abs_nonneg _,fun x hx => step ⌈x⌉₊ x hx (by linarith [Nat.le_ceil x])⟩
theorem gammaR_le {s : ℂ} (hs : 0 < s.re) :
    ‖Gammaℝ s‖ ≤ Real.Gamma (s.re/2) := by
  rw [Gammaℝ_def,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  · simpa using CV.gammaReal (s/2) (by simp; exact hs)
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    (by simp; linarith)
theorem gamma_major :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : ℕ} (χ : DirichletCharacter ℂ Q) (s : ℂ), 1/2 ≤ s.re →
      ‖χ.gammaFactor s‖ ≤ Real.exp (C*(1+‖s‖)^2) := by
  obtain ⟨C,hC,hg⟩ := real_gamma_major
  refine ⟨C+1,by positivity,?_⟩
  intro Q χ s hs
  have ha (z : ℂ) (h₁ : 1/2 ≤ z.re) (h₂ : z.re ≤ 1+‖s‖) :
      ‖Gammaℝ z‖ ≤ Real.exp ((C+1)*(1+‖s‖)^2) := by
    refine (gammaR_le (by linarith : 0 < z.re)).trans
      ((hg _ (by linarith)).trans (Real.exp_le_exp.mpr ?_))
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right hC (one_le_pow₀ (by simp)))
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  rcases χ.even_or_odd with h|h <;> rw [h.gammaFactor_def]
  · exact ha _ hs (by linarith [re_le_norm s])
  exact ha _ (by simp; linarith) (by simp; linarith [re_le_norm s])
theorem modulus_order (Q : ℕ) [NeZero Q] (v : ℂ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ s, (v s).re ≤ B*(1+‖s‖)^2) :
    Rankin.Growth (fun s => (Q:ℂ)^(v s)) := by
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hL := Real.log_nonneg (by exact_mod_cast NeZero.pos Q : (1:ℝ) ≤ Q)
  refine ⟨Real.log Q * B,by positivity,fun s => ?_⟩
  rw [norm_natCast_cpow_of_pos (NeZero.pos Q),Real.rpow_def_of_pos hq,
    Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv s) hL
theorem reflected_bound {s : ℂ} : (1+‖1-s‖)^2 ≤ 4*(1+‖s‖)^2 := by
  have h := norm_sub_le (1:ℂ) s
  rw [norm_one] at h
  rw [show (4:ℝ) = 2^2 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg s]) 2
variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) [Nontrivial (ZMod Q)]
open ShimAbel.LargePrimeGaps in
theorem L_major (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ Real.exp ((2*((Q:ℝ)+1))*(1+‖s‖)^2) := by
  have h0 := nonprincipal χ hχ
  have h := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ Q+1)
    (fun u _ => discrepancy_character_bound h0 u) (show 0 < s.re by linarith)
  rw [regularSeries_character_eq h0 (show 0 < s.re by linarith),norm_zero,zero_add] at h
  have hi : ‖s‖ ≤ (1+‖s‖)^2 := by nlinarith [norm_nonneg s]
  have hh : ‖s‖ * (Q+1:ℝ) / s.re ≤ 2*((Q:ℝ)+1)*(1+‖s‖)^2 := by
    refine (div_le_div₀ (by positivity) (le_refl _) (by norm_num : (0:ℝ) < 1/2) hs).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (Q:ℝ)+1)]
  exact h.trans (hh.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
theorem ell_order (hχ : χ.IsPrimitive) : Rankin.Growth (ell χ) := by
  obtain ⟨A,hA,ha⟩ := gamma_major
  obtain ⟨B,hB,hb⟩ := modulus_order Q (fun s => s/2) 1 zero_le_one (fun s => by
    rw [div_ofNat_re]
    nlinarith [re_le_norm s,norm_nonneg s])
  let D := B + A + 2*((Q:ℝ)+1)
  have hD : 0 ≤ D := by unfold D; positivity
  have H (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive)
      (s : ℂ) (hs : 1/2 ≤ s.re) : ‖ell ψ s‖ ≤ Real.exp (D*(1+‖s‖)^2) := by
    rw [ell_eq ψ (by linarith : 0 < s.re),norm_mul,norm_mul]
    unfold D
    rw [add_mul,add_mul B A,Real.exp_add,Real.exp_add]
    exact mul_le_mul (mul_le_mul (hb s) (ha ψ s hs) (norm_nonneg _) (Real.exp_pos _).le)
      (L_major ψ hψ hs) (norm_nonneg _) (by positivity)
  refine ⟨D*4,by positivity,fun s => ?_⟩
  by_cases hs : 1/2 ≤ s.re
  · exact (H χ hχ s hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  rw [ell_reflect χ hχ,norm_mul,DirichletCharacter.norm_rootNumber hχ,one_mul,mul_assoc]
  exact (H χ⁻¹ hχ.inv (1-s) (by simp; linarith)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left reflected_bound hD))
end GLPrime.Eisen.Zag
end
end

-- Zag.Match
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Zag
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex OGP
open Rankin (sqCoef L2 rankinL archRank gammaR argR completed)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
def aux (Q : ℕ) := (2*Q)^2
instance : NeZero (aux Q) := ⟨by have := NeZero.pos Q;unfold aux;positivity⟩
omit [NeZero Q] in
lemma aux_dvd (Q : ℕ) : Q ∣ aux Q :=
  (dvd_mul_left Q 2).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
def large (χ : DirichletCharacter ℂ Q) := χ.changeLevel (aux_dvd Q)
def twist (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ Q) :=
  ξ.changeLevel h * χ⁻¹
lemma large_nonquad (hn : χ^2 ≠ 1) : (large χ)^2 ≠ 1 := by
  rw [large,← map_pow]
  exact mt (DirichletCharacter.changeLevel_eq_one_iff _).mp hn
def extra (χ : DirichletCharacter ℂ Q) (s : ℂ) :=
  ∏ p ∈ (aux Q).primeFactors, (1 - (χ^2) p * (p:ℂ)^(-(2*s)))
lemma extra_id (χ : DirichletCharacter ℂ Q) (hn : χ^2 ≠ 1) (s : ℂ) :
    L2 (large χ) s = L2 χ s * extra χ s := by
  unfold L2 large
  rw [← map_pow]
  exact DirichletCharacter.LFunction_changeLevel (aux_dvd Q) (χ^2) (Or.inl hn)
omit [NeZero Q] in
lemma extra_ne (χ : DirichletCharacter ℂ Q) (hs : 0 < s.re) : extra χ s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr (Ne.symm ?_)
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have hh : 1 < (p:ℝ) := by exact_mod_cast hp'.one_lt
  apply ne_of_apply_ne norm
  rw [norm_one,norm_mul,norm_natCast_cpow_of_pos hp'.pos,neg_re,Real.rpow_neg (by positivity)]
  have h₁ : 1 < (p:ℝ)^(2*s).re :=
    Real.one_lt_rpow hh (by simpa [two_mul] using add_pos hs hs)
  exact ne_of_lt <| (mul_le_of_le_one_left (by positivity) ((χ^2).norm_le_one _)).trans_lt
    (inv_lt_one_of_one_lt₀ h₁)
omit [NeZero Q] in
lemma extra_diff (χ : DirichletCharacter ℂ Q) : Differentiable ℂ (extra χ) := by
  unfold extra
  apply Differentiable.fun_finsetProd
  intro p hp
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
  fun_prop (disch := exact Or.inl h)
omit [NeZero Q] in
lemma parity (χ : DirichletCharacter ℂ Q) : ∃ j : ℕ, j ≤ 1 ∧ Strip.Correct χ j := by
  rcases χ.even_or_odd with h | h
  · exact ⟨0,zero_le_one,by rw [Strip.Correct,pow_zero];exact h⟩
  exact ⟨1,le_rfl,by rw [Strip.Correct,pow_one];exact h⟩
omit [NeZero Q] in
lemma twist_conj (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ Q)
    (x : ZMod Q) :
    conj (twist h ξ χ x) = ξ⁻¹ (ZMod.castHom h (ZMod N) x) * χ x := by
  rw [Rankin.char_conj,twist,mul_inv,inv_inv,mul_comm,← map_inv,Rankin.lift_mul,mul_comm]
omit [NeZero Q] in
lemma matched (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ Q)
    (l : ℕ) (g : ℕ → ℂ) :
    Strip.seq l g (twist h ξ χ) = sqCoef χ l g ξ := by
  funext n
  rw [Strip.seq,twist_conj,map_natCast (ZMod.castHom _ _),sqCoef,mul_assoc]
omit [NeZero Q] in
theorem compatible (h : N ∣ Q) (hj : j ≤ 1) :
    Fold.Compatible ξ (twist h ξ χ) (large χ) j := by
  refine ⟨hj,h.trans (aux_dvd Q),dvd_refl _,?_⟩
  intro d hd
  have hu : IsUnit (d:ZMod Q) := by
    simpa only [map_intCast] using hd.map (ZMod.castHom (aux_dvd Q) (ZMod Q))
  have hv : IsUnit (d:ZMod N) := by
    simpa only [map_intCast] using hu.map (ZMod.castHom h (ZMod N))
  rw [large,Rankin.lift_unit _ _ hd,map_intCast (ZMod.castHom (aux_dvd Q) (ZMod Q)),twist_conj,
    map_intCast (ZMod.castHom h (ZMod N)),← mul_assoc,Rankin.char_inv hv,one_mul]
end GLPrime.Eisen.Zag
end
end

-- Zag.Bridge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Zag
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex OGP
open Rankin (sqCoef L2 rankinL archRank gammaR argR completed)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
def core (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (s : ℂ) :=
  Strip.cont (large α) g (twist h ξ α) l (parity (twist h ξ α)).choose s / extra α s
def squareL (ξ : DirichletCharacter ℂ N) (s : ℂ) :=
  L2 α s * LSeries (sqCoef α l g ξ) s
variable (hg : Form N l ξ g)
include hg
omit [NeZero Q] in
lemma square_sum (h : N ∣ Q) (hs : 2 < s.re) :
    LSeriesSummable (sqCoef α l g ξ) s := by
  rw [← matched h]
  exact Strip.seq_sum hg _ hs
lemma rankin_factor (h : N ∣ Q) (hs : 2 < s.re) :
    rankinL α l g s = α.LFunction s * squareL α l g ξ s := by
  have h₁ : 1 < s.re := by linarith
  rw [rankinL,Rankin.convolution α l g hg h,LSeries_convolution'
    (α.LSeriesSummable_of_one_lt_re h₁) (square_sum α l g hg h hs),squareL,
    DirichletCharacter.LFunction_eq_LSeries α h₁]
  ring
lemma core_diff (h : N ∣ Q) (hn : α^2 ≠ 1) (hs : s ∈ strip) :
    DifferentiableAt ℂ (core α l g h ξ) s :=
  (Strip.cont_holo hg (parity _).choose_spec.1 _ (large_nonquad hn) ⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩).div
    (extra_diff α s) (extra_ne α hs.1)
lemma core_eq (h : N ∣ Q) (hn : α^2 ≠ 1) (h₁ : 3 < s.re) (h₂ : s.re < 4) :
    core α l g h ξ s = squareL α l g ξ s := by
  have hp := (parity (twist h ξ α)).choose_spec
  rw [core,Strip.cont_eq hg (compatible h hp.1) hp.2 (large_nonquad hn) h₁ h₂,
    matched,squareL]
  change L2 (large α) s * _ / extra α s = _
  rw [extra_id α hn]
  rw [div_eq_iff (extra_ne α (by linarith : 0 < s.re))]
  ring
end GLPrime.Eisen.Zag
end
end

-- Zag.Middle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Zag
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex OGP
open Rankin (sqCoef L2 rankinL archRank gammaR argR completed)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
def arch (s : ℂ) := archRank Q s * gammaR l s * ((Q:ℂ)^(s/2))⁻¹ * (α.gammaFactor s)⁻¹
def middle (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (s : ℂ) :=
  arch α l s * core α l g h ξ s
lemma gamma_holo (hs : 0 < s.re) : DifferentiableAt ℂ Gamma s :=
  differentiableAt_Gamma s (by
    intro n e
    rw [e,neg_re,natCast_re] at hs
    linarith [Nat.cast_nonneg (α:=ℝ) n])
lemma arg_pos (hl : 2 ≤ l) (hs : 0 < s.re) : 0 < (argR l s).re := by
  simp only [argR,sub_re,add_re,natCast_re,one_re]
  linarith [show (2:ℝ) ≤ l by exact_mod_cast hl]
lemma arch_diff (hl : 2 ≤ l) (hs : 0 < s.re) : DifferentiableAt ℂ (arch α l) s := by
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu : ((Q*Q:ℕ):ℂ) ≠ 0 := by rw [Nat.cast_mul];exact mul_ne_zero q_ne q_ne
  have h₁ : DifferentiableAt ℂ (archRank Q) s :=
    ((differentiableAt_id.neg.const_cpow (.inl hn)).mul
      (gamma_holo hs)).mul (differentiableAt_id.const_cpow (.inl hu))
  have hg : DifferentiableAt ℂ (argR l) s := by unfold argR;fun_prop
  have h₂ : DifferentiableAt ℂ (gammaR l) s :=
    ((hg.neg.const_cpow (.inl hn)).mul ((gamma_holo (arg_pos l hl hs)).comp s hg)).mul
      (hg.neg.const_cpow (.inl (by norm_num : (4:ℂ) ≠ 0)))
  have h₃ : DifferentiableAt ℂ (fun z => ((Q:ℂ)^(z/2))⁻¹) s :=
    ((differentiableAt_id.div_const _).const_cpow (.inl q_ne)).inv (q_power _)
  exact ((h₁.mul h₂).mul h₃).mul (gamma_inv α s)
variable (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q) 
  (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
include hg hn
lemma middle_diff (hs : s ∈ strip) : DifferentiableAt ℂ (middle α l g h ξ) s :=
  (arch_diff α l hg.weight hs.1).mul (core_diff α l g hg h hn hs)
include h₂ hα
theorem middle_id [Nontrivial (ZMod Q)] (hs : s ∈ strip) :
    completed α (ξ.changeLevel h) l g s = ell α s * middle α l g h ξ s := by
  have hd : DifferentiableOn ℂ (fun z => ell α z * middle α l g h ξ z) strip :=
    fun z hz => ((ell_diff α hα z).mul (middle_diff α l g hg h hn hz)).differentiableWithinAt
  refine identity (Rankin.entire α _ l g hg).differentiableOn hd ?_ hs
  intro z hz hz'
  have hp : 0 < z.re := by linarith
  have hq : (Q:ℂ)^(z/2) ≠ 0 := q_power _
  have hc := gamma_ne α hp
  rw [Rankin.series_eq α l g hg h h₂ hα (by linarith : 1 < z.re),
    rankin_factor α l g hg h (by linarith : 2 < z.re),middle,arch,
    core_eq α l g hg h hn hz hz',ell_eq α hp]
  field_simp
end GLPrime.Eisen.Zag
end
end

-- Zag.Three
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Zag
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex OGP
open Rankin (sqCoef L2 rankinL archRank gammaR argR completed)
variable [NeZero Q] {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
variable (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q) 
  (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
def three (s : ℂ) := if s ∈ strip then middle α l g h ξ s
  else completed α (ξ.changeLevel h) l g s / ell α s
def omega (ξ : DirichletCharacter ℂ N) := Rankin.root α (ξ.changeLevel h) / α.rootNumber
lemma norm_omega (ξ : DirichletCharacter ℂ N) (hα : α.IsPrimitive) :
    ‖omega α h ξ‖ = 1 := by
  rw [omega,norm_div,Rankin.root_norm hα,DirichletCharacter.norm_rootNumber hα,div_one]
omit [NeZero Q] in
lemma inv_nonquad (hn : α^2 ≠ 1) : α⁻¹^2 ≠ 1 := by
  rw [inv_pow,Ne,inv_eq_one]
  exact hn
variable [Nontrivial (ZMod Q)]
include hg h₂ hα hn
theorem three_eq (s : ℂ) :
    completed α (ξ.changeLevel h) l g s = ell α s * three (ξ:=ξ) α l g h s := by
  unfold three
  split
  · exact middle_id α l g hg h h₂ hα hn ‹_›
  exact (mul_div_cancel₀ _ (ell_ne_outside α hα ‹_›)).symm
theorem three_entire : Differentiable ℂ (three (ξ:=ξ) α l g h) := by
  intro s
  by_cases hs : s ∈ strip
  · refine (middle_diff α l g hg h hn hs).congr_of_eventuallyEq ?_
    filter_upwards [open_strip.mem_nhds hs] with t ht using ite_eq_left ht
  have hz := ell_ne_outside α hα hs
  refine ((Rankin.entire α (ξ.changeLevel h) l g hg s).div (ell_diff α hα s) hz).congr_of_eventuallyEq ?_
  filter_upwards [(ell_diff α hα s).continuousAt.eventually_ne hz] with t ht
  exact (eq_div_iff ht).mpr ((mul_comm _ _).trans (three_eq α l g hg h h₂ hα hn t).symm)
theorem three_growth : Rankin.Growth (three (ξ:=ξ) α l g h) :=
  (Rankin.growth α (ξ.changeLevel h) l g hg hα).quotient (ell_order α hα)
    (Rankin.entire α _ l g hg) (ell_diff α hα) (three_entire α l g hg h h₂ hα hn)
    (ell_ne_outside α hα (by simp [strip])) (three_eq α l g hg h h₂ hα hn)
theorem three_reflect (s : ℂ) :
    three (ξ:=ξ) α l g h s = omega α h ξ * three (ξ:=ξ) α⁻¹ l g h (1-s) := by
  have hd := three_entire α l g hg h h₂ hα hn
  have hd' : Differentiable ℂ (fun t => omega α h ξ * three (ξ:=ξ) α⁻¹ l g h (1-t)) :=
    ((three_entire α⁻¹ l g hg h h₂ hα.inv (inv_nonquad α hn)).comp
      (f:=fun t : ℂ => 1-t) ((differentiable_const _).sub differentiable_id)).const_mul _
  have hu : ∀ᶠ t : ℂ in 𝓝 (2:ℂ),
      three (ξ:=ξ) α l g h t = omega α h ξ * three (ξ:=ξ) α⁻¹ l g h (1-t) := by
    have ht : ∀ᶠ t : ℂ in 𝓝 (2:ℂ), 1 < t.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [ht] with t hτ
    apply mul_left_cancel₀ (ell_ne_right α hα hτ.le)
    rw [← three_eq α l g hg h h₂ hα hn,Rankin.symmetry α _ l g hα,
      three_eq α⁻¹ l g hg h h₂ hα.inv (inv_nonquad α hn),ell_reflect α hα,omega]
    have hr := root_ne α hα
    field_simp
  exact congrFun ((hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hd'.differentiableOn.analyticOnNhd isOpen_univ) (z₀:=(2:ℂ)) hu) s
end GLPrime.Eisen.Zag
end
end

end Ogp01AnglesTypicalProof
