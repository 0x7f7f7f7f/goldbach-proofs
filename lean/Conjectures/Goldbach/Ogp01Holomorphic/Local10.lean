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
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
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
-- Adjoint.Parity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩
theorem squareIndicator_apply {n : ℕ} (hn : n ≠ 0) :
    squareIndicator n = if IsSquare n then 1 else 0 := by
  simp [squareIndicator, hn]
theorem square_of_coprime {m n : ℕ} (h : m.Coprime n) (hs : IsSquare (m*n)) :
    IsSquare m := by
  obtain ⟨k,hk⟩ := hs
  have hu : IsUnit (GCDMonoid.gcd m n) := by
    change IsUnit (Nat.gcd m n)
    rw [h.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow hu (show m*n = k^2 by rwa [sq])
  exact ⟨a, by rwa [← sq]⟩
theorem squareIndicator_mul : IsMultiplicative squareIndicator := by
  refine ⟨by simp [squareIndicator], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have he : IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
    exact ⟨fun hs => ⟨square_of_coprime h hs, square_of_coprime h.symm (mul_comm m n ▸ hs)⟩,
      fun ⟨ha,hb⟩ => ha.mul hb⟩
  simp only [squareIndicator_apply (mul_ne_zero hm hn), squareIndicator_apply hm,
    squareIndicator_apply hn, he]
  split_ifs <;> simp_all
theorem square_power {p k : ℕ} (hp : p.Prime) : IsSquare (p^k) ↔ Even k := by
  constructor
  · intro hs
    simpa only [Nat.factorization_pow_self hp] using
      (Nat.isSquare_iff_even_factorization.mp hs p hp)
  · rintro ⟨j, rfl⟩
    exact ⟨p^j, pow_add p j j⟩
theorem alternating (k : ℕ) :
    ∑ j ∈ range (k+1), (-1:ℤ)^j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.even_add_one]
    rcases Nat.even_or_odd k with h | h
    · simp [h, pow_succ, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr h, pow_succ, h.neg_one_pow]
theorem liouville_zeta : liouville * zeta = squareIndicator := by
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [squareIndicator, liouville_apply_one]
  | prime_pow p k hp _ =>
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
        squareIndicator_apply (pow_ne_zero _ hp.ne_zero)]
    simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp,
      alternating, square_power hp]
  | coprime a b _ _ hab ha hb =>
    rw [IsMultiplicative.map_mul_of_coprime _ hab, ha, hb,
      squareIndicator_mul.map_mul_of_coprime hab]
    exact isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
end GLPrime.Eisen.Adjoint
end
end
-- Adjoint.Basic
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
def liu (n : ℕ) : ℂ := liouville n
def weights (n : ℕ) : ℂ := wt l g n
def A := LSeries.convolution (liu) (weights l g)
def mark (α : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (n : ℕ) := a n * α n
def chi (α : DirichletCharacter ℂ Q) (n : ℕ) := α n
lemma liu_norm (n : ℕ) : ‖liu n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [liu,hn]
  rw [liu,liouville_apply hn]
  simp
lemma mark_norm (f : ℕ → ℂ) (n : ℕ) : ‖mark α f n‖ ≤ ‖f n‖ := by
  rw [mark,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (α.norm_le_one _)
lemma mark_conv (f g : ℕ → ℂ) : mark α (LSeries.convolution (f) (g)) = LSeries.convolution (mark α f) (mark α g) := by
  funext n
  simp only [mark,LSeries.convolution_def,sum_mul]
  refine sum_congr rfl fun ⟨i,j⟩ h => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp h).1
  change i*j = n at he
  rw [← he,Nat.cast_mul,map_mul]
  ring
lemma liu_twist : LSeries.convolution (mark α liu) (chi α) =
    fun n => (squareIndicator n:ℂ) * α n := by
  funext n
  simp only [LSeries.convolution_def,← liouville_zeta,coe_mul_zeta_apply,Int.cast_sum,sum_mul]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => mark α liu i * chi α j)]
  refine sum_congr rfl fun i hi => ?_
  rw [mark,liu,chi,mul_assoc,← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)]
lemma mark_zero (l : ℕ) (g : ℕ → ℂ) : mark α (A l g) 0 = 0 := by
  rw [mark,A,LSeries.convolution_map_zero,zero_mul]
lemma liu_sum (hs : 1 < s.re) : LSeriesSummable (mark α liu) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  exact fun n _ => (mark_norm α _ n).trans (liu_norm n)
lemma A_sum (hg : Form N l ξ g) (hs : 1 < s.re) :
    LSeriesSummable (mark α (A l g)) s := by
  rw [A,mark_conv]
  exact (liu_sum α hs).convolution (Rankin.coef_sum α l g hg hs)
end GLPrime.Eisen.Adjoint
end
end
-- Adjoint.Dirichlet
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
open Rankin (L2 rankinL)
variable [NeZero Q]
lemma sq_series (hs : 1 < s.re) :
    LSeries (fun n => (squareIndicator n:ℂ) * α n) s = L2 α s := by
  let f : ℕ → ℂ := fun n => (squareIndicator n:ℂ) * α n
  have hi : Function.Injective (fun n : ℕ => n^2) := fun _ _ he =>
    (pow_left_inj₀ (by omega) (by omega) (by decide : 2 ≠ 0)).mp he
  have hh : Function.support (LSeries.term f s) ⊆ Set.range (fun n : ℕ => n^2) := by
    intro n hn
    by_cases hz : n = 0
    · exact ⟨0,by simp [hz]⟩
    by_cases hp : IsSquare n
    · obtain ⟨m,rfl⟩ := hp
      exact ⟨m,sq m⟩
    exact (hn (by simp [f,LSeries.term_of_ne_zero hz,squareIndicator_apply hz,hp])).elim
  have ht : 1 < (2*s).re := by simp;linarith
  rw [LSeries,← hi.tsum_eq hh,L2,DirichletCharacter.LFunction_eq_LSeries _ ht,LSeries]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  have he : (↑(n^2:ℕ):ℂ)^s = (n:ℂ)^(2*s) := by
    rw [Nat.cast_pow,sq,two_mul,Complex.cpow_add _ _ (by exact_mod_cast hn)]
    simpa using Fold.num_cpow (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < n) (n:ℂ) s
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hn),LSeries.term_of_ne_zero hn,he]
  simp only [f,squareIndicator_apply (pow_ne_zero _ hn),
    ite_eq_left (show IsSquare (n^2) from ⟨n,sq n⟩),Int.cast_one,one_mul,Nat.cast_pow,map_pow,
    MulChar.pow_apply' _ two_ne_zero]
lemma liu_L (hs : 1 < s.re) :
    LSeries (mark α liu) s * α.LFunction s = L2 α s := by
  rw [DirichletCharacter.LFunction_eq_LSeries α hs,
    ← LSeries_convolution' (liu_sum α hs) (α.LSeriesSummable_of_one_lt_re hs)]
  change LSeries (LSeries.convolution (mark α liu) (chi α)) s = _
  rw [liu_twist,sq_series α hs]
lemma rankin (hg : Form N l ξ g) (hs : 1 < s.re) :
    rankinL α l g s = α.LFunction s * LSeries (mark α (A l g)) s := by
  rw [rankinL,← liu_L α hs,A,mark_conv,
    LSeries_convolution' (liu_sum α hs) (show LSeriesSummable (mark α (weights l g)) s from
      Rankin.coef_sum α l g hg hs)]
  change _ = α.LFunction s * (LSeries (mark α liu) s * LSeries (Rankin.coefR α l g) s)
  ring
open Zag
theorem three_series [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q)
    (h₂ : N^2 ∣ Q)  (hα : α.IsPrimitive) (hn : α^2 ≠ 1) (hs : 1 < s.re) :
    three (ξ:=ξ) α l g h s = arch α l s * LSeries (mark α (A l g)) s := by
  have hp : 0 < s.re := by linarith
  have hq : (Q:ℂ)^(s/2) ≠ 0 := q_power _
  have hc := gamma_ne α hp
  apply mul_left_cancel₀ (ell_ne_right α hα hs.le)
  rw [← three_eq α l g hg h h₂ hα hn,
    Rankin.series_eq α l g hg h h₂ hα hs,rankin α l g hg hs,ell_eq α hp,arch]
  field_simp
end GLPrime.Eisen.Adjoint
end
end
-- Smooth.MellinKernel
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def bump (x t : ℝ) (z : ℂ) : ℂ := cexp (z^2/2 + (z+t*I)*x)
def packet (F : ℂ → ℂ) (x t : ℝ) (z : ℂ) := bump x t z * F (z+t*I)
def kernel (F : ℂ → ℂ) (x t : ℝ) := verticalInt (packet F x t) 0
theorem bump_diff (x t : ℝ) : Differentiable ℂ (bump x t) := by unfold bump; fun_prop
theorem bump_norm (x t : ℝ) (z : ℂ) :
    ‖bump x t z‖ = Real.exp (z.re^2/2+z.re*x) * gauss z.im := by
  rw [bump,norm_exp,gauss,← Real.exp_add]
  simp only [sq,add_re,mul_re,div_ofNat_re,I_re,ofReal_re,ofReal_im]
  congr 1
  ring
def PolyAt (F : ℂ → ℂ) (A : ℝ) (k : ℕ) (σ : ℝ) :=
  ∀ z : ℂ, z.re = σ → ‖F z‖ ≤ A*(1+|z.im|)^k
structure Strip (F : ℂ → ℂ) : Prop where
  diff : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 1 → DifferentiableAt ℂ F z
  growth : ∃ A k, 0 ≤ A ∧ ∀ σ ∈ Icc (0:ℝ) 1, PolyAt F A k σ
variable {F : ℂ → ℂ} {A x t σ : ℝ} {k : ℕ}
theorem line_bound (ha : 0 ≤ A) (hb : PolyAt F A k σ) (x t : ℝ) {z : ℂ} (hz : z.re = σ) :
    ‖packet F x t z‖ ≤ Real.exp (σ^2/2+σ*x) * (A*(1+|t|)^k) * majorant k z.im := by
  have hh : 1 + |(z+t*I).im| ≤ (1+|t|)*(1+|z.im|) := by
    simp only [add_im,mul_im,ofReal_re,ofReal_im,I_im,I_re,zero_mul,add_zero,mul_one]
    nlinarith [abs_add_le z.im t,mul_nonneg (abs_nonneg t) (abs_nonneg z.im)]
  rw [packet,norm_mul,bump_norm,hz]
  apply (mul_le_mul_of_nonneg_left (hb (z+t*I) (by simp [hz]))
    (mul_nonneg (Real.exp_pos _).le (gauss_pos _).le)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh k) ha)
    (mul_nonneg (Real.exp_pos _).le (gauss_pos _).le)).trans
  rw [mul_pow,majorant]
  exact le_of_eq (by ring)
theorem Strip.packet_diff (h : Strip F) (x t : ℝ) {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℂ (packet F x t) z :=
  (bump_diff x t z).mul ((h.diff _ (by simpa)).comp z (differentiableAt_id.add_const _))
theorem Strip.shift (h : Strip F) (x t : ℝ) :
    kernel F x t = verticalInt (packet F x t) 1 := by
  obtain ⟨A,k,ha,hb⟩ := h.growth
  apply contour (C := Real.exp (1+|x|)*(A*(1+|t|)^k)) (k := k)
  · intro z hz
    exact h.packet_diff x t (by simpa using hz)
  intro z hz
  have hh : z.re ∈ Icc (0:ℝ) 1 := by simpa using hz
  apply (line_bound ha (hb _ hh) x t rfl).trans
  apply mul_le_mul_of_nonneg_right _ (majorant_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [hh.1,hh.2,mul_le_mul_of_nonneg_left (le_abs_self x) hh.1,abs_nonneg x]
theorem Strip.integrable (h : Strip F) (x t : ℝ) (hs : σ ∈ Icc (0:ℝ) 1) :
    Integrable (fun u => packet F x t (line σ u)) := by
  obtain ⟨A,k,ha,hb⟩ := h.growth
  have hc : Continuous (fun u => packet F x t (line σ u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (h.packet_diff x t (z := line σ u) (by simpa)).continuousAt.comp (line_cont σ).continuousAt
  apply ((majorant_int k).const_mul (Real.exp (σ^2/2+σ*x)*(A*(1+|t|)^k))).mono'
    hc.aestronglyMeasurable
  filter_upwards with u
  simpa only [line_im] using line_bound ha (hb _ hs) x t (line_re σ u)
def momentCost (k : ℕ) := ∫ u : ℝ, majorant k u
theorem momentCost_nn (k : ℕ) : 0 ≤ momentCost k := integral_nonneg (majorant_nonneg k)
theorem verticalInt_bound (ha : 0 ≤ A) (hb : PolyAt F A k σ) (x t : ℝ) :
    ‖verticalInt (packet F x t) σ‖ ≤
      Real.exp (σ^2/2+σ*x) * (A*(1+|t|)^k) * momentCost k := by
  rw [verticalInt,momentCost,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((majorant_int k).const_mul _)
  filter_upwards with u
  simpa only [line_im] using line_bound ha hb x t (line_re σ u)
end
end GLPrime.Smooth.Smoothed
end
-- Smooth.MellinSeries
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def raw (n : ℕ) : ℂ := cexp (-(Real.log n:ℂ)/2)
def sample (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) :=
  raw n * kernel F (x-Real.log n) t
def sumAt (F : ℂ → ℂ) (a : ℕ → ℂ) (x t : ℝ) :=
  ∑' n, a n * sample F x t n
theorem one_strip : Strip (fun _ => 1) := by
  refine ⟨fun _ _ => differentiableAt_const _,1,0,le_rfl.trans zero_le_one,?_⟩
  intro σ _ z _
  simp
theorem sample_one (x t : ℝ) (n : ℕ) :
    sample (fun _ => 1) x t n =
      raw n * (mass * gauss (x-Real.log n) * wave (x-Real.log n) t) := by
  let y := x-Real.log n
  rw [sample,kernel,verticalInt,← gauss_transform,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  simp only [packet,line,bump,wave,gauss,mul_one,ofReal_exp,ofReal_mul,ofReal_div,ofReal_zero,
    ofReal_neg,ofReal_one,ofReal_ofNat,ofReal_pow,← exp_add]
  congr 1
  ring_nf
  simp [I_sq]
  ring
variable {F : ℂ → ℂ} {a : ℕ → ℂ} {x t : ℝ}
def item (F : ℂ → ℂ) (a : ℕ → ℂ) (x t : ℝ) (n : ℕ) (u : ℝ) :=
  packet F x t (line 1 u) * LSeries.term a (1/2+(line 1 u+t*I)) n
theorem item_eq (ha : a 0 = 0) (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) (u : ℝ) :
    item F a x t n u = (a n * raw n) * packet F (x-Real.log n) t (line 1 u) := by
  by_cases hn : n = 0
  · simp [item,hn,ha]
  have he : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hl : log (n:ℂ) = ↑(Real.log n) := by
    rw [← ofReal_natCast,ofReal_log (by positivity)]
  rw [item,LSeries.term_of_ne_zero hn,packet,packet,raw,bump,bump,
    cpow_def_of_ne_zero he,hl,div_eq_mul_inv (a n),← exp_neg,ofReal_sub]
  let z := line 1 u
  have hh : cexp (z^2/2+(z+t*I)*x) * cexp (-(↑(Real.log n)*(1/2+(z+t*I)))) =
      cexp (-(↑(Real.log n))/2) * cexp (z^2/2+(z+t*I)*(x-↑(Real.log n))) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  unfold z at hh
  linear_combination a n * F (line 1 u + t*I) * hh
theorem item_norm (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) (u : ℝ) :
    ‖item F a x t n u‖ = ‖packet F x t (line 1 u)‖ * ‖LSeries.term a (3/2) n‖ := by
  rw [item,norm_mul]
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  rw [show (1/2+(line 1 u+t*I)).re = (3/2:ℂ).re by simp; norm_num]
theorem item_int (h : Strip F) (ha : a 0 = 0) (x t : ℝ) (n : ℕ) :
    Integrable (item F a x t n) := by
  rw [funext (item_eq ha F x t n)]
  exact (h.integrable _ _ (right_mem_Icc.mpr zero_le_one)).const_mul _
theorem item_summable (_h : Strip F) (hs : LSeriesSummable a (3/2)) (x t : ℝ) :
    Summable (fun n => ∫ u : ℝ, ‖item F a x t n u‖) := by
  simp_rw [item_norm,integral_mul_const]
  exact hs.norm.mul_left _
theorem item_integral (h : Strip F) (ha : a 0 = 0) (x t : ℝ) (n : ℕ) :
    (∫ u : ℝ, item F a x t n u) = a n * sample F x t n := by
  simp_rw [item_eq ha,integral_const_mul,sample,h.shift,verticalInt,mul_assoc]
theorem sumAt_summable (h : Strip F) (ha : a 0 = 0) (hs : LSeriesSummable a (3/2)) (x t : ℝ) :
    Summable (fun n => a n * sample F x t n) := by
  apply Summable.of_norm_bounded (item_summable h hs x t)
  intro n
  rw [← item_integral h ha]
  exact norm_integral_le_integral_norm _
theorem sumAt_eq (h : Strip F) (ha : a 0 = 0) (hs : LSeriesSummable a (3/2)) (x t : ℝ) :
    sumAt F a x t = ∫ u : ℝ, packet F x t (line 1 u) * LSeries a (1/2+(line 1 u+t*I)) := by
  unfold sumAt
  simp_rw [← item_integral h ha x t]
  rw [integral_tsum_of_summable_integral_norm (item_int h ha x t) (item_summable h hs x t)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [item,LSeries,tsum_mul_left]
end
end GLPrime.Smooth.Smoothed
end
-- Smooth.ReflectedSeries
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section
def dual (F : ℂ → ℂ) (d : ℝ) (w : ℂ) (z : ℂ) :=
  w * cexp (d*z) * F z
structure Reflection (a b : ℕ → ℂ) (H : ℂ → ℂ) (d : ℝ) (w : ℂ) (L : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ L
  growth : ∃ A k, 0 ≤ A ∧ ∀ σ ∈ Icc (-1:ℝ) 1, PolyAt L A k σ
  right : ∀ z : ℂ, z.re = 1 → L z = LSeries a (1/2+z)
  left : ∀ z : ℂ, z.re = 1 → L (-z) = dual H d w z * LSeries b (1/2+z)
variable {a b : ℕ → ℂ} {H L : ℂ → ℂ} {d : ℝ} {w : ℂ}
theorem Reflection.cross (h : Reflection a b H d w L) (x t : ℝ) :
    verticalInt (packet L x t) (-1) = verticalInt (packet L x t) 1 := by
  obtain ⟨A,k,ha,hb⟩ := h.growth
  apply contour (C := Real.exp (1+|x|)*(A*(1+|t|)^k)) (k:=k)
  · exact fun z _ => ((bump_diff x t).mul (h.diff.comp (differentiable_id.add_const _))) z
  intro z hz
  have hh : z.re ∈ Icc (-1:ℝ) 1 := by simpa using hz
  apply (line_bound ha (hb _ hh) x t rfl).trans
  apply mul_le_mul_of_nonneg_right _ (majorant_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  have ht : z.re*x ≤ |x| := (le_abs_self (z.re*x)).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hh))
  nlinarith [hh.1,hh.2]
theorem bump_swap (x t d : ℝ) (z : ℂ) :
    bump x t (-z) * cexp (d*(z+↑(-t)*I)) = bump (d-x) (-t) z := by
  rw [bump,bump,← exp_add,ofReal_sub,ofReal_neg]
  congr 1
  ring
theorem Reflection.mirror (h : Reflection a b H d w L) (x t u : ℝ) :
    packet L x t (line (-1) (-u)) =
      w * (packet H (d-x) (-t) (line 1 u) * LSeries b (1/2+(line 1 u+↑(-t)*I))) := by
  have he : line (-1) (-u) = -(line 1 u) := by simp [line,neg_add_rev,add_comm]
  have hn : -(line 1 u)+t*I = -(line 1 u + ↑(-t)*I) := by rw [ofReal_neg]; ring
  rw [he,packet,hn,h.left _ (by simp),dual,packet,← bump_swap]
  ring
theorem Reflection.summation (h : Reflection a b H d w L) (hk : Strip H)
    (ha : a 0 = 0) (hb : b 0 = 0) (hs : LSeriesSummable a (3/2))
    (ht : LSeriesSummable b (3/2)) (x t : ℝ) :
    sumAt (fun _ => 1) a x t = w * sumAt H b (d-x) (-t) := by
  have h₁ : sumAt (fun _ => 1) a x t = verticalInt (packet L x t) 1 := by
    rw [sumAt_eq one_strip ha hs,verticalInt]
    apply integral_congr_ae
    filter_upwards with u
    rw [packet,packet,h.right _ (by simp),mul_one]
  rw [h₁,← h.cross,verticalInt,← integral_neg_eq_self,
    sumAt_eq hk hb ht,← integral_const_mul]
  exact integral_congr_ae (.of_forall (h.mirror x t))
end
end GLPrime.Smooth.Smoothed
end
-- Smooth.VerticalMaximum
section
namespace GLPrime.Smooth.Edge
open Complex Filter Set Asymptotics
open scoped Topology
def FiniteGrowth (F : ℂ → ℂ) : Prop :=
  ∃ (B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ z : ℂ, ‖F z‖ ≤ Real.exp (B*(1+‖z‖)^k)
theorem slope_size {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) : 1 ≤ ‖z+2‖ :=
  le_trans (by rw [add_re,show (2:ℂ).re = 2 by norm_num]; linarith : 1 ≤ (z+2).re)
    (re_le_norm _)
theorem pl_growth {F : ℂ → ℂ} (h : FiniteGrowth F) (d : ℕ) :
    ∃ B : ℝ, (fun z => F z / (z+2)^d) =O[
        comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-(1/2:ℝ)) (3/2))]
      fun z => Real.exp (B * Real.exp (1 * |z.im|)) := by
  obtain ⟨B,k,hB,h⟩ := h
  refine ⟨B*(4:ℝ)^k*k.factorial,IsBigO.of_bound 1 ?_⟩
  have hh : Tendsto (abs ∘ im) (comap (abs ∘ im) atTop ⊓
      𝓟 (re ⁻¹' Ioo (-(1/2:ℝ)) (3/2))) atTop := tendsto_comap.mono_left inf_le_left
  have hu : ∀ᶠ z : ℂ in comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-(1/2:ℝ)) (3/2)),
      z ∈ re ⁻¹' Ioo (-(1/2:ℝ)) (3/2) :=
    (eventually_principal.mpr fun z hz => hz).filter_mono inf_le_right
  filter_upwards [hh.eventually_ge_atTop 1,hu] with z hz hu
  change 1 ≤ |z.im| at hz
  change -(1/2:ℝ) < z.re ∧ z.re < 3/2 at hu
  rw [norm_div,norm_pow,one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  apply (div_le_self (norm_nonneg _) (one_le_pow₀ (slope_size hu.1.le))).trans
  apply (h z).trans
  rw [Real.exp_le_exp]
  have hr : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hn : 1+‖z‖ ≤ 4 * |z.im| := by linarith [norm_le_abs_re_add_abs_im z]
  have hpow := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp |z.im| (abs_nonneg _) k)
  calc
    _ ≤ B*(4* |z.im|)^k := by gcongr
    _ = B*4^k* |z.im|^k := by rw [mul_pow,mul_assoc]
    _ ≤ B*4^k*(Real.exp |z.im| * k.factorial) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring
theorem maximum {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hg : FiniteGrowth F) (d : ℕ)
    {A : ℝ} (h₁ : ∀ z : ℂ, z.re = -(1/2:ℝ) → ‖F z‖ ≤ A*‖z+2‖^d)
    (h₂ : ∀ z : ℂ, z.re = 3/2 → ‖F z‖ ≤ A*‖z+2‖^d)
    {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) (hz' : z.re ≤ 3/2) : ‖F z‖ ≤ A*‖z+2‖^d := by
  have hn (s : ℂ) (hs : -(1/2:ℝ) ≤ s.re) : 0 < ‖s+2‖ := lt_of_lt_of_le zero_lt_one (slope_size hs)
  rw [← div_le_iff₀ (pow_pos (hn z hz) d),← norm_pow,← norm_div]
  apply PhragmenLindelof.vertical_strip (a := -(1/2:ℝ)) (b := 3/2)
    (f := fun s => F s / (s+2)^d) _ _ _ _ hz hz'
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    have hs' : s ∈ re ⁻¹' Ici (-(1/2:ℝ)) :=
      closure_minimal (fun w (hw : w ∈ re ⁻¹' Ioo (-(1/2:ℝ)) (3/2)) => hw.1.le)
        (isClosed_Ici.preimage continuous_re) hs
    have hv := norm_pos_iff.mp (hn s hs')
    exact ((hd s).div ((differentiableAt_id.add_const (2:ℂ)).pow d)
      (pow_ne_zero _ hv)).differentiableWithinAt
  · exact ⟨1,by linarith [Real.pi_gt_three],pl_growth hg d⟩
  · intro s hs
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hn s hs.ge) d)]
    exact h₁ s hs
  intro s hs
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hn s (by linarith)) d)]
  exact h₂ s hs
end GLPrime.Smooth.Edge
end
-- Smooth.Archimedean
section
namespace GLPrime.Smooth.Edge
open Complex Finset
open scoped ComplexConjugate
noncomputable section
def factor {d : ℕ} (a : Fin d → ℕ) (s : ℂ) := ∏ i, Gammaℝ (s+a i/2)
variable {d : ℕ} (a : Fin d → ℕ) {s : ℂ}
theorem factor_ne (hs : 0 < s.re) : factor a s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply Gammaℝ_ne_zero_of_re_pos
  rw [add_re,div_ofNat_re,natCast_re]
  positivity
theorem gamma_ratio {z : ℂ} (hz : z ≠ 0) :
    ‖Gammaℝ (z+2)‖ ≤ ‖Gammaℝ z‖ * ‖z‖ := by
  rw [Gammaℝ_add_two hz,norm_div,norm_div,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
    (div_le_self (by positivity) (by norm_num))
theorem factor_conj (s : ℂ) : factor a (conj s) = conj (factor a s) := by
  simp only [factor,map_prod,← Gammaℝ_conj,map_add,map_div₀,map_natCast,map_ofNat]
end
end GLPrime.Smooth.Edge
end
-- Smooth.Completion
section
namespace GLPrime.Smooth.Edge
open Complex Finset Filter
open scoped ComplexConjugate
noncomputable section
theorem FiniteGrowth.mul {f g : ℂ → ℂ} (hf : FiniteGrowth f) (hg : FiniteGrowth g) :
    FiniteGrowth (fun s => f s * g s) := by
  obtain ⟨A,a,hA,ha⟩ := hf
  obtain ⟨B,b,hB,hb⟩ := hg
  refine ⟨A+B,a+b,by positivity,fun z => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add]
  apply (mul_le_mul (ha z) (hb z) (norm_nonneg _) (Real.exp_pos _).le).trans
  have hh : 1 ≤ 1+‖z‖ := by simp
  gcongr <;> omega
theorem FiniteGrowth.prod {ι : Type} (S : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i, FiniteGrowth (g i)) : FiniteGrowth (fun s => ∏ i ∈ S, g i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,0,le_rfl,?_⟩
    simp
  | @insert i S hi ih =>
    simpa only [prod_insert hi] using (hg i).mul ih
theorem inv_gamma_growth (n : ℕ) :
    FiniteGrowth (fun s : ℂ => (Gammaℝ (s+n/2))⁻¹) := by
  refine ⟨4*(1+(n:ℝ))^2,2,by positivity,fun s => (Shim08.gammaR_estimate _).trans ?_⟩
  have hn := norm_add_le s ((n:ℂ)/2)
  rw [norm_div,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num] at hn
  have hb : 1+‖s+n/2‖ ≤ (1+(n:ℝ))*(1+‖s‖) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (norm_nonneg s)]
  rw [Real.exp_le_exp,mul_assoc,← mul_pow]
  gcongr
theorem inv_factor_growth {d : ℕ} (a : Fin d → ℕ) :
    FiniteGrowth (fun z => (factor a z)⁻¹) := by
  simpa only [factor,prod_inv_distrib] using
    FiniteGrowth.prod univ (fun i (z : ℂ) => (Gammaℝ (z+a i/2))⁻¹)
      (fun i => inv_gamma_growth _)
theorem inv_factor_diff {d : ℕ} (a : Fin d → ℕ) :
    Differentiable ℂ (fun z => (factor a z)⁻¹) := by
  simp only [factor,← prod_inv_distrib]
  exact Differentiable.fun_finsetProd (fun i _ =>
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _))
end
end GLPrime.Smooth.Edge
end
-- Smooth.OrderedGamma
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set Finset
open scoped Topology Real
noncomputable section
theorem plane_ratio {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) : z.re * ‖u‖ ≤ u.re * ‖z‖ := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le he 2) (sq_nonneg z.im)
  have h : (z.re * ‖u‖)^2 ≤ (u.re * ‖z‖)^2 := by
    rw [mul_pow,mul_pow,← sub_add_cancel (‖z‖^2) (z.re^2),sq_norm_sub_sq_re,
      ← sub_add_cancel (‖u‖^2) (u.re^2),sq_norm_sub_sq_re,← him]
    linarith
  exact le_of_sq_le_sq h (mul_nonneg (hz.le.trans he) (norm_nonneg _))
def denominator (z : ℂ) (n : ℕ) : ℝ := ∏ j ∈ range (n+1), ‖z+j‖
theorem denom_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : 0 < denominator z n := by
  apply prod_pos
  intro j _
  exact lt_of_lt_of_le (by simp; linarith [Nat.cast_nonneg (α:=ℝ) j]) (re_le_norm _)
theorem denom_order {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) (n : ℕ) :
    denominator z.re n * denominator u n ≤ denominator u.re n * denominator z n := by
  simp only [denominator,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro j _
  rw [← ofReal_natCast,← ofReal_add,← ofReal_add u.re,
    Complex.norm_of_nonneg (by positivity),Complex.norm_of_nonneg (by
      linarith [Nat.cast_nonneg (α:=ℝ) j])]
  have h := plane_ratio (z:=z+j) (u:=u+j) (by simp; linarith [Nat.cast_nonneg (α:=ℝ) j])
    (by simpa using he) (by simpa using him)
  simpa using h
theorem seq_norm (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq z n‖ = (n:ℝ)^z.re * n.factorial / denominator z n := by
  rw [GammaSeq,norm_div,norm_mul,norm_natCast_cpow_of_pos hn,norm_natCast,norm_prod]; rfl
theorem gamma_order {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) :
    ‖Gamma z‖ * ‖Gamma u.re‖ ≤ ‖Gamma u‖ * ‖Gamma z.re‖ := by
  apply le_of_tendsto_of_tendsto
    ((GammaSeq_tendsto_Gamma z).norm.mul (GammaSeq_tendsto_Gamma u.re).norm)
    ((GammaSeq_tendsto_Gamma u).norm.mul (GammaSeq_tendsto_Gamma z.re).norm)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [seq_norm _ hn,ofReal_re,div_mul_div_comm]
  rw [mul_comm ((n:ℝ)^u.re * n.factorial),mul_comm (denominator u n)]
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (denom_pos (by simpa) _) (denom_pos (hz.trans_le he) _))
    ((denom_order hz he him n).trans_eq (mul_comm _ _))
theorem gammaR_order {z u : ℂ} (hz : 0 < z.re) (he : z.re ≤ u.re)
    (him : z.im^2 = u.im^2) :
    ‖Gammaℝ z‖ * ‖Gammaℝ u.re‖ ≤ ‖Gammaℝ u‖ * ‖Gammaℝ z.re‖ := by
  simp only [Gammaℝ_def,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    div_ofNat_re,neg_re,ofReal_re]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (π^(-u.re/2)),mul_comm (π^(-u.re/2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := gamma_order (z:=z/2) (u:=u/2) (by simp; exact hz)
    (by simp only [div_ofNat_re]; gcongr) (by simp only [div_ofNat_im,div_pow,him])
  simpa using h
end
end GLPrime.Smooth.Smoothed
end
-- Smooth.GammaStrip
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set Finset Edge
open scoped Topology Real ComplexConjugate
noncomputable section
variable {d : ℕ} (a : Fin d → ℕ)
theorem factor_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (factor a) s := by
  have h := (inv_factor_diff a s).inv (inv_ne_zero (factor_ne a hs))
  change DifferentiableAt ℂ ((factor a)⁻¹)⁻¹ s at h
  rwa [inv_inv] at h
theorem factor_order {s w : ℂ} (hs : 0 < s.re) (he : s.re ≤ w.re)
    (him : s.im^2 = w.im^2) :
    ‖factor a s‖ * ‖factor a w.re‖ ≤ ‖factor a w‖ * ‖factor a s.re‖ := by
  simp only [factor,norm_prod,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i _
  have h := gammaR_order (z := s + a i/2) (u := w + a i/2)
    (by simp; linarith [Nat.cast_nonneg (α:=ℝ) (a i)]) (by simpa using he) (by simpa using him)
  simpa using h
theorem factor_div_price :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s w : ℂ, 1/2 ≤ s.re → s.re ≤ w.re → w.re ≤ 3 →
      s.im^2 = w.im^2 → ‖factor a s‖ ≤ A * ‖factor a w‖ := by
  let S := Icc (1/2:ℝ) 3
  have hc : ContinuousOn (fun x : ℝ => factor a x) S := by
    intro x hx
    exact ((factor_diff a (s := x) (by simp; linarith [hx.1])).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 3)).exists_bound_of_continuousOn
    (((inv_factor_diff a).continuous.comp continuous_ofReal).continuousOn)
  refine ⟨|B| * |C|,by positivity,fun s w hs he hw him => ?_⟩
  have h₁ : ‖factor a s.re‖ ≤ |B| := (hB _ ⟨hs,he.trans hw⟩).trans (le_abs_self _)
  have h₂ : ‖(factor a w.re)⁻¹‖ ≤ |C| := (hC _ ⟨hs.trans he,hw⟩).trans (le_abs_self _)
  have hn := factor_ne a (s := w.re) (by simp; linarith)
  have h := mul_le_mul_of_nonneg_right (factor_order a (by linarith) he him)
    (norm_nonneg ((factor a w.re)⁻¹))
  rw [mul_assoc,← norm_mul,mul_inv_cancel₀ hn,norm_one,mul_one,
    mul_assoc] at h
  rw [mul_comm (|B| * |C|)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _))
def transform (a : Fin d → ℕ) (z : ℂ) :=
  factor a (1/2+z) * (factor a (1/2-z))⁻¹
theorem transform_mid : PolyAt (transform a) 1 0 0 := by
  intro z hz
  have h : 1/2-z = conj (1/2+z) := by apply Complex.ext <;> simp [hz]
  rw [transform,norm_mul,norm_inv,h,factor_conj,RCLike.norm_conj,pow_zero,mul_one]
  exact le_of_eq (mul_inv_cancel₀ (norm_ne_zero_iff.mpr (factor_ne _
    (by simp [hz]))))
theorem transform_diff {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableAt ℂ (transform a) z := by
  exact ((factor_diff a (s:=1/2+z) (by simp; linarith)).comp z
    (differentiableAt_const _ |>.add differentiableAt_id)).mul
      ((inv_factor_diff a).differentiableAt.comp z ((differentiableAt_const _).sub differentiableAt_id))
end
end GLPrime.Smooth.Smoothed
end
-- Smooth.GammaTransform
section
namespace GLPrime.Smooth.Smoothed
open Complex MeasureTheory Filter Set Finset Edge
open scoped Topology Real ComplexConjugate
noncomputable section
variable {d D : ℕ} (a : Fin d → ℕ)
theorem factor_shift {s : ℂ} (ha : ∀ i, a i ≤ 24*D) (hs : |s.re| ≤ 1/2)
    (hn : factor a s ≠ 0) :
    ‖factor a (s+2)‖ ≤ ‖factor a s‖ * ((12*D+1)*(1+|s.im|))^d := by
  have h (i : Fin d) : ‖Gammaℝ (s+2+a i/2)‖ ≤
      ‖Gammaℝ (s+a i/2)‖ * ((12*D+1)*(1+|s.im|)) := by
    have hh : (s+(a i:ℂ)/2) ≠ 0 := by
      intro he
      apply hn
      apply prod_eq_zero (mem_univ i)
      rw [he]
      exact Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
    rw [add_right_comm]
    apply (gamma_ratio hh).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h₁ : (a i:ℝ) ≤ 24*D := by exact_mod_cast ha i
    have h₂ := norm_add_le s ((a i:ℂ)/2)
    rw [norm_div,norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num] at h₂
    nlinarith [norm_le_abs_re_add_abs_im s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) D)
      (abs_nonneg s.im)]
  rw [factor,factor,norm_prod,norm_prod]
  apply (prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
theorem transform_growth (ha : ∀ i, a i ≤ 24*D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc (0:ℝ) 1, PolyAt (transform a) B d σ := by
  obtain ⟨A,hA,h⟩ := factor_div_price a
  refine ⟨A*(12*D+1)^d,by positivity,fun σ hs z hz => ?_⟩
  rw [transform]
  by_cases hn : factor a (1/2-z) = 0
  · rw [hn,inv_zero,mul_zero,norm_zero]; positivity
  have h₁ : |(1/2-z).re| ≤ 1/2 := by
    rw [sub_re,div_ofNat_re,one_re,hz,abs_le]
    constructor <;> linarith [hs.1,hs.2]
  have h₂ := h (1/2+z) (1/2-z+2) (by simp; linarith [hs.1])
    (by simp; linarith [hs.2]) (by simp; linarith [hs.1]) (by simp)
  have h₃ := (h₂.trans (mul_le_mul_of_nonneg_left (factor_shift a ha h₁ hn) hA))
  rw [sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg,mul_pow] at h₃
  rw [← div_eq_mul_inv,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  exact h₃.trans_eq (by ring)
theorem strip_transform (ha : ∀ i, a i ≤ 24*D) : Strip (transform a) := by
  obtain ⟨B,hB,h⟩ := transform_growth a ha
  exact ⟨fun _ hz => transform_diff a hz.1,B,d,hB,h⟩
theorem kernel_mid (x t : ℝ) : ‖kernel (transform a) x t‖ ≤ momentCost 0 := by
  simpa [kernel] using verticalInt_bound zero_le_one (transform_mid a) x t
theorem kernel_right (ha : ∀ i, a i ≤ 24*D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ, ‖kernel (transform a) x t‖ ≤
      C * Real.exp x * (1+|t|)^d := by
  obtain ⟨B,hB,h⟩ := transform_growth a ha
  have := momentCost_nn d
  refine ⟨Real.exp (1/2)*B*momentCost d,by positivity,fun x t => ?_⟩
  rw [(strip_transform a ha).shift]
  apply (verticalInt_bound hB (h _ (right_mem_Icc.mpr zero_le_one)) x t).trans
  rw [one_pow,one_mul,Real.exp_add]
  exact le_of_eq (by ring)
end
end GLPrime.Smooth.Smoothed
end
-- Adjoint.Arch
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
def params (l : ℕ) (u : Bool) : Fin 3 → ℕ := ![if u then 2 else 0,2*(l-1),2*l]
def parity (α : DirichletCharacter ℂ Q) : Bool := decide α.Even
lemma parity_inv : parity α⁻¹ = parity α := by
  apply decide_eq_decide.mpr
  simp only [DirichletCharacter.Even,Rankin.inv_neg]
lemma params_bound (u : Bool) (i : Fin 3) : params l u i ≤ 24 * (l+1) := by
  cases u <;> fin_cases i <;> simp [params] <;> omega
lemma twos (hl : 2 ≤ l) (s : ℂ) :
    (2:ℂ)^(l+1:ℕ) * (4:ℂ)^(-argR l s) =
    4 * (2:ℂ)^(-s) * (2:ℂ)^(-argR l s) := by
  have h := natCast_mul_natCast_cpow 2 2 (argR l s)
  norm_num at h
  have he : (2:ℂ)^(argR l s) = (2:ℂ)^s * 2^(l-1:ℕ) := by
    rw [argR,add_sub_assoc,cpow_add _ _ (by norm_num),← cpow_natCast (2:ℂ) (l-1:ℕ),
      Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
  have ht : (2:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [cpow_neg,h,mul_inv,cpow_neg,cpow_neg,he,show l+1=l-1+2 by omega,pow_add]
  field_simp
  norm_num
lemma gammas (hl : 2 ≤ l) (s : ℂ) :
    (2:ℂ)^(l+1:ℕ) * ((π:ℂ)^(-s) * Gamma s) * gammaR l s =
    Gammaℂ s * Gammaℂ (argR l s) := by
  rw [gammaR,DeltaRankin.twopi,DeltaRankin.twopi]
  linear_combination ((π:ℂ)^(-s)*Gamma s*(π:ℂ)^(-argR l s)*Gamma (argR l s)) * twos l hl s
lemma param_factor (hl : 2 ≤ l) (s : ℂ) :
    Gammaℂ s * Gammaℂ (argR l s) =
    α.gammaFactor s * factor (params l (parity α)) s := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one,← Gammaℝ_mul_Gammaℝ_add_one (argR l s),
    Edge.factor,Fin.prod_univ_three]
  have he : s + ((↑(2*(l-1):ℕ)):ℂ)/2 = argR l s := by
    rw [argR,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one,Nat.cast_ofNat]
    ring
  have ht : s + ((↑(2*l:ℕ)):ℂ)/2 = argR l s+1 := by
    rw [argR,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [show params l (parity α) 2 = 2*l by rfl,show params l (parity α) 1 = 2*(l-1) by rfl,he,ht]
  rcases α.even_or_odd with h|h
  · rw [h.gammaFactor_def]
    simp only [parity,h,decide_true,params,Matrix.cons_val_zero,ite_true,Nat.cast_ofNat,div_self (two_ne_zero : (2:ℂ) ≠ 0)]
    ring
  · rw [h.gammaFactor_def]
    simp only [parity,h.not_even,decide_false,params,Matrix.cons_val_zero,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_div,add_zero]
    ring
end GLPrime.Eisen.Adjoint
end
end
-- Adjoint.Direct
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
def cost (Q : ℕ) (s : ℂ) := (Q:ℂ)^(-(3*s/2))
lemma cost_arch (s : ℂ) : cost Q s * ((Q*Q:ℕ):ℂ)^s * ((Q:ℂ)^(s/2))⁻¹ = 1 := by
  have hq : (Q:ℂ) ≠ 0 := Zag.q_ne
  rw [cost,Nat.cast_mul,natCast_mul_natCast_cpow,← cpow_add _ _ hq,← cpow_add _ _ hq,
    show -(3*s/2)+(s+s)=s/2 by ring,mul_inv_cancel₀ (Zag.q_power _)]
lemma arch_normalize (hl : 2 ≤ l) (hs : 0 < s.re) :
    (2:ℂ)^(l+1:ℕ) * cost Q s * arch α l s = factor (params l (parity α)) s := by
  have hh := (gammas l hl s).trans (param_factor α l hl s)
  calc
    _ = (cost Q s * ((Q*Q:ℕ):ℂ)^s * ((Q:ℂ)^(s/2))⁻¹) *
      ((2:ℂ)^(l+1:ℕ) * ((π:ℂ)^(-s) * Gamma s) * gammaR l s) * (α.gammaFactor s)⁻¹ := by
      rw [arch,archRank];ring
    _ = _ := by rw [cost_arch,one_mul,hh,mul_right_comm,mul_inv_cancel₀ (Zag.gamma_ne α hs),one_mul]
def J (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (s : ℂ) :=
  (2:ℂ)^(l+1:ℕ) * cost Q s * three (ξ:=ξ) α l g h s
def freeL (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (s : ℂ) :=
  J α l g h ξ s * (factor (params l (parity α)) s)⁻¹
def conductor (Q : ℕ) : ℝ := 3*Real.log Q
lemma cost_flip (z : ℂ) :
    cost Q (1/2-z) = cexp (conductor Q * z) * cost Q (1/2+z) := by
  have he : cexp (conductor Q * z) = (Q:ℂ)^(3*z) := by
    rw [cpow_def_of_ne_zero Zag.q_ne,conductor,← ofReal_natCast Q,← ofReal_log (by positivity)]
    push_cast
    congr 1;ring
  rw [he,cost,cost,← cpow_add _ _ Zag.q_ne]
  congr 1
  ring
variable [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
   (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
include hg h₂ hα hn
theorem J_eq (hs : 1 < s.re) :
    J α l g h ξ s = factor (params l (parity α)) s * LSeries (mark α (A l g)) s := by
  rw [J,three_series α l g hg h h₂ hα hn hs,← mul_assoc,arch_normalize α l hg.weight
    (zero_lt_one.trans hs)]
theorem L_eq (hs : 1 < s.re) :
    freeL α l g h ξ s = LSeries (mark α (A l g)) s := by
  rw [freeL,J_eq α l g hg h h₂ hα hn hs,mul_right_comm,
    mul_inv_cancel₀ (factor_ne _ (zero_lt_one.trans hs)),one_mul]
theorem J_fe (z : ℂ) :
    J α l g h ξ (1/2-z) = omega α h ξ * cexp (conductor Q * z) * J α⁻¹ l g h ξ (1/2+z) := by
  rw [J,J,Zag.three_reflect α l g hg h h₂ hα hn,show 1-(1/2-z) = 1/2+z by ring,cost_flip]
  ring
theorem L_fe (z : ℂ) (hz : z.re = 1) :
    freeL α l g h ξ (1/2-z) = dual (transform (params l (parity α)))
      (conductor Q) (omega α h ξ) z * LSeries (mark α⁻¹ (A l g)) (1/2+z) := by
  rw [freeL,J_fe α l g hg h h₂ hα hn,
    J_eq α⁻¹ l g hg h h₂ hα.inv (Zag.inv_nonquad α hn)
      (by simp [hz] : 1 < (1/2+z).re),parity_inv,dual,transform]
  ring
end GLPrime.Eisen.Adjoint
end
end
-- Adjoint.Vertical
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
lemma cost_diff (Q : ℕ) [NeZero Q] : Differentiable ℂ (cost Q) := by
  unfold cost
  simp_rw [cpow_def_of_ne_zero Zag.q_ne]
  fun_prop
lemma cost_growth (Q : ℕ) [NeZero Q] : Rankin.Growth (cost Q) := by
  apply Zag.modulus_order Q (fun s => -(3*s/2)) 2 (by norm_num)
  intro s
  norm_num [mul_re]
  nlinarith [neg_le_abs s.re,abs_re_le_norm s,norm_nonneg s]
lemma bound_series (v : ℕ → ℂ) (hv : LSeriesSummable v (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = 3/2 → ‖LSeries v z‖ ≤ C := by
  refine ⟨∑' n, ‖LSeries.term v (3/2) n‖, tsum_nonneg (fun n => norm_nonneg _),fun z hz => ?_⟩
  apply tsum_of_norm_bounded hv.norm.hasSum
  intro n
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq,hz,div_ofNat_re]
  norm_num
variable [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
   (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
include hg h₂ hα hn
theorem free_diff : Differentiable ℂ (freeL α l g h ξ) :=
  (((differentiable_const _).mul (cost_diff Q)).mul
    (Zag.three_entire α l g hg h h₂ hα hn)).mul (inv_factor_diff _)
theorem free_growth : FiniteGrowth (freeL α l g h ξ) := by
  obtain ⟨B,hB,hb⟩ := ((Rankin.growth_const ((2:ℂ)^(l+1:ℕ))).mul (cost_growth Q)).mul
    (Zag.three_growth α l g hg h h₂ hα hn)
  have hf : FiniteGrowth (J α l g h ξ) := ⟨B,2,hB,hb⟩
  exact hf.mul (inv_factor_growth _)
theorem lower_edge : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = -(1/2:ℝ) →
    ‖freeL α l g h ξ z‖ ≤ C * ‖z+2‖^3 := by
  obtain ⟨B,hB,hb⟩ := bound_series _ (A_sum α⁻¹ l g hg (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hD,hd⟩ := transform_growth _ (params_bound l (parity α))
  refine ⟨Real.exp (conductor Q) * D * 2^3 * B,by positivity,fun z hz => ?_⟩
  let v := 1/2-z
  have hv : v.re = 1 := by simp [v,hz];norm_num
  have hm := L_fe α l g hg h h₂ hα hn v hv
  rw [show 1/2-v = z by dsimp [v];ring] at hm
  rw [hm,dual,norm_mul,norm_mul,norm_mul,Zag.norm_omega α h ξ hα,one_mul,norm_exp,
    re_ofReal_mul,hv,mul_one]
  have h₁ : 1+|v.im| ≤ 2 * ‖z+2‖ := by
    have hh := abs_im_le_norm (z+2)
    simp only [v,sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg]
    simp at hh
    linarith [slope_size hz.ge]
  have h₂' := hd 1 (by simp) v hv
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₂'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3) hD)) (Real.exp_pos _).le)
    (hb _ (show (1/2+v).re = 3/2 by simp [hv];norm_num)) (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)
end GLPrime.Eisen.Adjoint
end
end
