import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book022Rankin
import Conjectures.Goldbach.Ogp01AnglesTypical.Book024General
import Conjectures.Goldbach.Ogp01AnglesTypical.Book029General
import Conjectures.Goldbach.Ogp01AnglesTypical.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesTypical.Book037Square
import Conjectures.Goldbach.Ogp01AnglesTypical.Book052Proportion
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Residual.Xi
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
def first (s : ℂ) := if χ = 1 then s else 1
def poles (s : ℂ) := first χ s * poleAt χ s
omit [NeZero Q] in
lemma poles_symm (s : ℂ) : poles χ⁻¹ (1-s) = poles χ s := by
  by_cases h : χ = 1 <;> simp [poles,first,poleAt,h]
  ring
omit [NeZero Q] in
lemma poles_diff : Differentiable ℂ (poles χ) := by
  unfold poles first poleAt
  by_cases h : χ = 1 <;> simp [h]
omit [NeZero Q] in
lemma poles_growth : Rankin.Growth (poles χ) := by
  have hi : Rankin.Growth (fun z : ℂ => z) :=
    ⟨1,zero_le_one,fun z => by nlinarith [norm_nonneg z,Real.add_one_le_exp (1 * (1+‖z‖)^2)]⟩
  unfold poles first poleAt
  by_cases h : χ = 1
  · simp only [h,ite_true,sub_eq_add_neg]
    exact hi.mul (hi.add (Rankin.growth_const (-1)))
  simpa [h] using Rankin.growth_const 1
def positive (s : ℂ) :=
  (Q:ℂ)^(s/2) * χ.gammaFactor s * (first χ s * regularizedL χ s)
lemma positive_eq (hs : 0 < s.re) (ht : s ≠ 1) :
    positive χ s = poles χ s * Zag.ell χ s := by
  rw [positive,reg_ident χ ht,Zag.ell_eq χ hs,poles]
  ring
lemma positive_ne (hs : 1/2 < s.re) : positive χ s ≠ 0 := by
  have hf : first χ s ≠ 0 := by
    have hn : s ≠ 0 := by rintro rfl; norm_num at hs
    by_cases h : χ = 1 <;> simp [first,h,hn]
  exact mul_ne_zero (mul_ne_zero (Zag.q_power _) (Zag.gamma_ne χ (by linarith)))
    (mul_ne_zero hf (nonzero χ hs))
lemma positive_diff (hs : 0 < s.re) : DifferentiableAt ℂ (positive χ) s := by
  have hg := (Zag.gamma_inv χ s).inv (inv_ne_zero (Zag.gamma_ne χ hs))
  simp only [Pi.inv_def,inv_inv] at hg
  have hf : Differentiable ℂ (first χ) := by
    unfold first
    by_cases h : χ = 1 <;> simp [h] <;> fun_prop
  have hd : Differentiable ℂ (fun z : ℂ => (Q:ℂ)^(z/2)) := by
    simp_rw [cpow_def_of_ne_zero Zag.q_ne]
    fun_prop
  exact ((hd s).mul hg).mul ((hf s).mul (analytic_regularizedL χ s trivial).differentiableAt)
def Xi (s : ℂ) := if 0 < s.re then positive χ s else χ.rootNumber * positive χ⁻¹ (1-s)
lemma Xi_right (hs : 0 < s.re) : Xi χ s = positive χ s := ite_eq_left hs
variable (hp : χ.IsPrimitive)
include hp
lemma Xi_left (hs : s.re < 1) : Xi χ s = χ.rootNumber * positive χ⁻¹ (1-s) := by
  by_cases ht : 0 < s.re
  · rw [Xi_right χ ht,positive_eq χ ht (by rintro rfl; simp at hs),
      positive_eq χ⁻¹ (by simp; linarith) (by intro he; have := congrArg re he; simp at this; linarith),
      poles_symm,Zag.ell_reflect χ hp]
    ring
  exact ite_eq_right ht
lemma Xi_diff : Differentiable ℂ (Xi χ) := by
  intro s
  by_cases hs : 0 < s.re
  · apply (positive_diff χ hs).congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with t ht
    exact Xi_right _ ht
  have ht : s.re < 1 := by linarith
  apply (((positive_diff χ⁻¹ (by simp; linarith : 0 < (1-s).re)).comp s
    (show DifferentiableAt ℂ (fun x : ℂ => 1-x) s by fun_prop)).const_mul χ.rootNumber).congr_of_eventuallyEq
  filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds ht)] with t hh
  exact Xi_left χ hp hh
lemma Xi_ne (hs : s.re ≤ 0) : Xi χ s ≠ 0 := by
  rw [Xi_left χ hp (by linarith)]
  exact mul_ne_zero (Zag.root_ne χ hp) (positive_ne χ⁻¹ (by simp;linarith))
end GLPrime.Eisen.Residual
end
end

-- Residual.Order
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
lemma regular_bound (hs : 1/2 ≤ s.re) :
    ‖regularizedL χ s‖ ≤ Real.exp (25*Q*(1+‖s‖)^2) := by
  have hi := GoldbachGrhGrowth.norm_regularizedLFunction_le χ (by linarith : 1/8 ≤ s.re)
  have hu : ‖regularizedL χ s‖ ≤ 25*Q*(1+‖s‖)^2 := by
    by_cases he : χ = 1 <;> simpa [regularizedL,he] using hi
  exact hu.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
lemma first_bound (s : ℂ) : ‖first χ s‖ ≤ Real.exp ((1+‖s‖)^2) := by
  apply le_trans _ (Real.add_one_le_exp _)
  by_cases h : χ = 1 <;> simp [first,h] <;> nlinarith [norm_nonneg s]
lemma Xi_growth (hp : χ.IsPrimitive) : Rankin.Growth (Xi χ) := by
  obtain ⟨A,hA,ha⟩ := Zag.gamma_major
  obtain ⟨B,hB,hb⟩ := Zag.modulus_order Q (fun s => s/2) 1 zero_le_one (fun s => by
    rw [div_ofNat_re]
    nlinarith [re_le_norm s,norm_nonneg s])
  let D := B + A + (1+25*(Q:ℝ))
  have hD : 0 ≤ D := by unfold D; positivity
  have H (ψ : DirichletCharacter ℂ Q)
      (s : ℂ) (hs : 1/2 ≤ s.re) : ‖positive ψ s‖ ≤ Real.exp (D*(1+‖s‖)^2) := by
    rw [positive,norm_mul,norm_mul,norm_mul]
    unfold D
    rw [add_mul,add_mul B A,add_mul 1,one_mul,Real.exp_add,Real.exp_add,Real.exp_add]
    exact mul_le_mul (mul_le_mul (hb s) (ha ψ s hs) (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul (first_bound ψ s) (regular_bound ψ hs) (norm_nonneg _) (Real.exp_pos _).le)
      (by positivity) (by positivity)
  refine ⟨D*4,by positivity,fun s => ?_⟩
  by_cases hs : 1/2 ≤ s.re
  · rw [Xi_right χ (by linarith)]
    exact (H χ s hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  rw [Xi_left χ hp (by linarith),norm_mul,norm_rootNumber hp,one_mul,mul_assoc]
  exact (H χ⁻¹ (1-s) (by simp;linarith)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left Zag.reflected_bound hD))
end GLPrime.Eisen.Residual
end
end

-- Residual.Quotient
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
def regular (H : ℂ → ℂ) := ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ H s
lemma agree (hF : regular F) (hH : regular H)
    (he : ∀ s : ℂ, 1 < s.re → F s = H s) (hs : 0 < s.re) : F s = H s := by
  let S := {z : ℂ | 0 < z.re}
  have ho : IsOpen S := isOpen_lt continuous_const continuous_re
  have h₁ : DifferentiableOn ℂ F S := fun _ h => (hF _ h).differentiableWithinAt
  have h₂ : DifferentiableOn ℂ H S := fun _ h => (hH _ h).differentiableWithinAt
  have hin : (2:ℂ) ∈ S := by norm_num [S]
  suffices Set.EqOn F H S from this (show s ∈ S from hs)
  apply (h₁.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (h₂.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected hin
  have hright : ∀ᶠ s : ℂ in 𝓝 (2:ℂ), 1 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hright] with s hs using he s hs
lemma divide (hχ : χ.IsPrimitive) (hf : Differentiable ℂ F) (hg : Growth F)
    (hh : regular H) (he : ∀ s : ℂ, 1 < s.re → F s = Xi χ s * H s) :
    ∃ J : ℂ → ℂ, Differentiable ℂ J ∧ Growth J ∧ (∀ s, F s = Xi χ s * J s) ∧
      ∀ s : ℂ, 0 < s.re → J s = H s := by
  let J := fun s : ℂ => if 0 < s.re then H s else F s / Xi χ s
  have hi (s : ℂ) : F s = Xi χ s * J s := by
    dsimp only [J]
    split
    · exact agree (fun t _ => hf t) (H:=fun t => Xi χ t * H t)
        (fun t ht => (Xi_diff χ hχ t).mul (hh t ht)) he ‹_›
    exact (mul_div_cancel₀ _ (Xi_ne χ hχ (le_of_not_gt ‹_›))).symm
  have hd : Differentiable ℂ J := by
    intro s
    by_cases hs : 0 < s.re
    · apply (hh s hs).congr_of_eventuallyEq
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with t ht using ite_eq_left ht
    have hz := Xi_ne χ hχ (le_of_not_gt hs)
    apply ((hf s).div (Xi_diff χ hχ s) hz).congr_of_eventuallyEq
    filter_upwards [(Xi_diff χ hχ s).continuousAt.eventually_ne hz] with t ht
    exact (eq_div_iff ht).mpr ((mul_comm _ _).trans (hi t).symm)
  exact ⟨J,hd,hg.quotient (Xi_growth χ hχ) hf (Xi_diff χ hχ) hd
    (Xi_ne χ hχ (by simp)) hi,hi,fun _ hs => ite_eq_left hs⟩
def ordinary (d : ℝ) (s : ℂ) := cexp (d*s)
lemma ordinary_diff (d : ℝ) : Differentiable ℂ (ordinary d) := by
  unfold ordinary
  fun_prop
lemma ordinary_growth (d : ℝ) : Growth (ordinary d) := by
  refine ⟨|d|,abs_nonneg _,fun s => ?_⟩
  rw [ordinary,norm_exp,Real.exp_le_exp,re_ofReal_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans
    (by nlinarith [norm_nonneg s])) (abs_nonneg d)
end GLPrime.Eisen.Residual
end
end

-- Residual.Normalize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
def rate (X U Q : ℕ) := Real.log X - Real.log U - Real.log Q / 2
def cost (X U Q : ℕ) := 2 * rate X U Q + Real.log U
lemma power (X : ℕ) [NeZero X] (s : ℂ) :
    (X:ℂ)^s = cexp (↑(Real.log X)*s) := by
  rw [cpow_def_of_ne_zero Zag.q_ne,ofReal_log (by positivity),ofReal_natCast]
lemma flip (X U Q : ℕ) (z : ℂ) :
    ordinary (-(rate X U Q)) (1/2-z) * ordinary (rate X U Q + Real.log U) (1/2+z)
      = ↑(Real.exp (Real.log U / 2)) * ordinary (cost X U Q) z := by
  rw [ordinary,ordinary,ordinary,← exp_add,ofReal_exp,← exp_add]
  unfold cost
  push_cast
  congr 1
  ring
variable [NeZero X] [NeZero U]
lemma power_ratio (X U : ℕ) [NeZero X] [NeZero U] (s : ℂ) :
    (X:ℂ)^s / (U:ℂ)^s = (Q:ℂ)^(s/2) * ordinary (rate X U Q) s := by
  rw [power,power,power,ordinary,← exp_sub,← exp_add]
  unfold rate
  push_cast
  congr 1
  ring
lemma power_back (X U : ℕ) [NeZero X] (s : ℂ) :
    (X:ℂ)^s = (Q:ℂ)^(s/2) * ordinary (rate X U Q + Real.log U) s := by
  rw [power,power,ordinary,← exp_add]
  unfold rate
  push_cast
  congr 1
  ring
def leveled (k : ℕ) (v : ℝ) (a : ℂ) (s : ℂ) :=
  ordinary v s * factor (params k (parity χ)) s * a
lemma arch_eq (hk : 2 ≤ k) (hs : 1 < s.re) (X : ℕ) (v : ℝ) (b a : ℂ)
    (he : (X:ℂ)^s * b = (Q:ℂ)^(s/2) * ordinary v s) :
    (2:ℂ)^(k+1:ℕ) * (poles χ s *
      (General.archD X k s * (b * χ.LFunction s * a))) =
    Xi χ s * leveled χ k v a s := by
  have h₀ : 0 < s.re := zero_lt_one.trans hs
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  rw [Xi_right χ h₀,positive_eq _ h₀ h₁,Zag.ell_eq χ h₀,General.archD,General.arch,leveled]
  calc
    _ = ((X:ℂ)^s * b) * ((2:ℂ)^(k+1:ℕ) * ((π:ℂ)^(-s) * Gamma s) * Rankin.gammaR k s) *
        poles χ s * χ.LFunction s * a := by ring
    _ = _ := by rw [he,Adjoint.gammas k hk,Adjoint.param_factor χ k hk];ring
lemma forward (hk : 2 ≤ k) (hs : 1 < s.re)
    (h : D s = ((U:ℂ)^s)⁻¹ * χ.LFunction s * L s) :
    (2:ℂ)^(k+1:ℕ) * (poles χ s * (General.archD X k s * D s)) =
    Xi χ s * leveled χ k (rate X U Q) (L s) s := by
  rw [h]
  exact arch_eq χ hk hs _ _ _ _ (by rw [← div_eq_mul_inv,power_ratio (Q:=Q)])
omit [NeZero U] in
lemma backward (hk : 2 ≤ k) (hs : 1 < s.re)
    (h : E s = (χ⁻¹).LFunction s * H s) :
    (2:ℂ)^(k+1:ℕ) * (poles χ s * (ω * General.archD X k s * E s)) =
    ω * (Xi χ⁻¹ s * leveled χ⁻¹ k (rate X U Q + Real.log U) (H s) s) := by
  have hh : poles χ s = poles χ⁻¹ s := by
    by_cases h : χ = 1 <;> simp [poles,first,poleAt,h]
  rw [h,hh,← arch_eq χ⁻¹ hk hs X _ 1 _ (by rw [mul_one,power_back (Q:=Q) X U s])]
  ring
end GLPrime.Eisen.Residual
end
end

-- Residual.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
variable [NeZero X] [NeZero U] {a₀ b₀ : ℕ → ℂ}
omit [NeZero Q] in
lemma leveled_reg (hL : regular L) (v : ℝ) :
    regular (fun s => leveled χ k v (L s) s) :=
  fun s hs => (((ordinary_diff v) s).mul (factor_diff _ hs)).mul (hL s hs)
def ready (X U k : ℕ) (L H J : ℂ → ℂ) (η : ℂ) : Prop :=
  Differentiable ℂ J ∧ Growth J ∧ ‖η‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → J s = leveled χ k (rate X U Q) (L s) s) ∧
    ∀ s : ℂ, 1 < s.re → J (1-s) = η * leveled χ k (rate X U Q + Real.log U) (H s) s
lemma Xi_symm (hp : χ.IsPrimitive) (hs : 1 < s.re) :
    Xi χ (1-s) = χ.rootNumber * Xi χ⁻¹ s := by
  rw [Xi_left χ hp (by simp; linarith),sub_sub_cancel,Xi_right _ (by linarith)]
lemma split (hp : χ.IsPrimitive) (hk : 2 ≤ k) (hL : regular L)
    (hR : General.Reflect X k D E)
    (hi : ∀ s : ℂ, 1 < s.re → D s = ((U:ℂ)^s)⁻¹ * χ.LFunction s * L s)
    (hj : ∀ s : ℂ, 1 < s.re → E s = (χ⁻¹).LFunction s * H s) :
    ∃ J η, ready χ X U k L H J η := by
  obtain ⟨F,ω,hf,hg,hw,he⟩ := hR
  let F₀ := fun s : ℂ => (2:ℂ)^(k+1:ℕ) * (poles χ s * F s)
  have hd : Differentiable ℂ F₀ := ((poles_diff _).mul hf).const_mul _
  have ho : Growth F₀ := (Rankin.growth_const _).mul ((poles_growth _).mul hg)
  have ha (s : ℂ) (hs : 1 < s.re) :
      F₀ s = Xi χ s * leveled χ k (rate X U Q) (L s) s := by
    unfold F₀
    rw [(he s hs).1,forward χ hk hs (hi s hs)]
  obtain ⟨J,hdJ,hgJ,hJ,hJ'⟩ := divide χ hp hd ho (leveled_reg χ hL _) ha
  refine ⟨J,ω/χ.rootNumber,hdJ,hgJ,by rw [norm_div,hw,norm_rootNumber hp,div_one],hJ',
    fun s hs => ?_⟩
  have hu := hJ (1-s)
  have hpole : poles χ (1-s) = poles χ s := by
    by_cases h : χ = 1 <;> simp [poles,first,poleAt,h]
    ring
  dsimp only [F₀] at hu
  rw [hpole,(he s hs).2,backward (U:=U) χ hk hs (hj s hs),
    Xi_symm χ hp hs,leveled,Adjoint.parity_inv] at hu
  have hz : Xi χ⁻¹ s ≠ 0 := by
    rw [Xi_right _ (by linarith)]
    exact positive_ne _ (by linarith)
  apply mul_left_cancel₀ (mul_ne_zero (Zag.root_ne χ hp) hz)
  rw [← hu,leveled]
  have := Zag.root_ne χ hp
  field_simp
end GLPrime.Eisen.Residual
end
end

-- Residual.Balance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
variable {a₀ b₀ : ℕ → ℂ} {J : ℂ → ℂ} {η : ℂ} {d₀ : ℝ} {c : Bool}
structure Balanced (k : ℕ) (c : Bool) (d : ℝ) (w : ℂ) (a b : ℕ → ℂ) (J : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ J
  grow : FiniteGrowth J
  right : ∀ z : ℂ, z.re = 3/2 → J z = LSeries a z
  left : ∀ z : ℂ, z.re = 1 →
    J (1/2-z) = dual (transform (params k c)) d w z * LSeries b (1/2+z)
omit [NeZero Q] in
lemma balance (h : ready χ X U k L (LSeries b₀) J η)
    (he : ∀ s : ℂ, 1 < s.re → L s = LSeries a₀ s) :
    ∃ W, Balanced k (parity χ) (cost X U Q) (η * ↑(Real.exp (Real.log U / 2))) a₀ b₀ W := by
  obtain ⟨hd,hg,_,h₁,h₂⟩ := h
  let W := fun s => ordinary (-(rate X U Q)) s * J s * (factor (params k (parity χ)) s)⁻¹
  refine ⟨W,((ordinary_diff _).mul hd).mul (inv_factor_diff _),?_,fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨B,hB,hb⟩ := (ordinary_growth (-(rate X U Q))).mul hg
    have hh : FiniteGrowth (fun s => ordinary (-(rate X U Q)) s * J s) :=
      ⟨B,2,hB,hb⟩
    exact hh.mul (inv_factor_growth _)
  · have hp : 0 < z.re := by linarith
    have h₀ : ordinary (-(rate X U Q)) z * ordinary (rate X U Q) z = 1 := by
      rw [ordinary,ordinary,← exp_add,ofReal_neg,neg_mul,neg_add_cancel,exp_zero]
    unfold W
    rw [h₁ z hp,leveled,he _ (by linarith)]
    calc
      _ = (ordinary (-(rate X U Q)) z * ordinary (rate X U Q) z) *
        (factor (params k (parity χ)) z * (factor (params k (parity χ)) z)⁻¹) *
          LSeries a₀ z := by ring
      _ = _ := by rw [h₀,mul_inv_cancel₀ (factor_ne _ hp),one_mul,one_mul]
  have hv := h₂ (1/2+z) (by simp [hz])
  rw [show 1-(1/2+z) = 1/2-z by ring] at hv
  unfold W
  rw [hv,leveled,dual,transform]
  calc
    _ = η * (ordinary (-(rate X U Q)) (1/2-z) * ordinary (rate X U Q + Real.log U) (1/2+z)) *
        factor (params k (parity χ)) (1/2+z) * (factor (params k (parity χ)) (1/2-z))⁻¹ *
          LSeries b₀ (1/2+z) := by ring
    _ = _ := by rw [flip,ordinary];ring
end GLPrime.Eisen.Residual
end
end

-- Residual.Smoothed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
variable {a₀ b₀ : ℕ → ℂ} {J : ℂ → ℂ} {η : ℂ} {d₀ : ℝ} {c : Bool}
variable (h : Balanced k c d₀ η a₀ b₀ J) (ha₀ : LSeriesSummable a₀ (3/2)) (hb₀ : LSeriesSummable b₀ (3/2))
include h hb₀
lemma Balanced.lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = -(1/2:ℝ) →
    ‖J z‖ ≤ C * ‖z+2‖^3 := by
  obtain ⟨B,hB,hb⟩ := Adjoint.bound_series _ hb₀
  obtain ⟨D,hD,hd⟩ := transform_growth _ (Adjoint.params_bound k c)
  refine ⟨‖η‖ * Real.exp d₀ * D * 2^3 * B,by positivity,fun z hz => ?_⟩
  let v := 1/2-z
  have hv : v.re = 1 := by simp [v,hz];norm_num
  have hm := h.left v hv
  rw [show 1/2-v = z by dsimp [v];ring] at hm
  rw [hm,dual,norm_mul,norm_mul,norm_mul,norm_exp,
    re_ofReal_mul,hv,mul_one]
  have h₁ : 1+|v.im| ≤ 2 * ‖z+2‖ := by
    have hh := abs_im_le_norm (z+2)
    simp only [v,sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg]
    simp at hh
    linarith [slope_size hz.ge]
  have h₂' := hd 1 (by simp) v hv
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₂'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3) hD)) (mul_nonneg (norm_nonneg η) (Real.exp_pos _).le))
    (hb _ (show (1/2+v).re = 3/2 by simp [hv];norm_num)) (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)
include ha₀
lemma Balanced.middle : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc (-1:ℝ) 1,
    PolyAt (fun z => J (1/2+z)) C 3 σ := by
  obtain ⟨B,hB,hb⟩ := Adjoint.bound_series _ ha₀
  obtain ⟨D,hD,hd⟩ := h.lower hb₀
  let C := max D B
  have hc : 0 ≤ C := hD.trans (le_max_left _ _)
  have h₁ (z : ℂ) (hz : z.re = -(1/2:ℝ)) :
      ‖J z‖ ≤ C * ‖z+2‖^3 :=
    (hd z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h₂' (z : ℂ) (hz : z.re = 3/2) :
      ‖J z‖ ≤ C * ‖z+2‖^3 := by
    rw [h.right z hz]
    exact ((hb z hz).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hc (one_le_pow₀ (slope_size (by linarith))))
  refine ⟨C*4^3,by positivity,fun σ hs z hz => ?_⟩
  have hl : -(1/2:ℝ) ≤ (1/2+z).re := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.1]
  have hr : (1/2+z).re ≤ 3/2 := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.2]
  have h₀ := Edge.maximum h.diff h.grow 3 h₁ h₂' hl hr
  have hv : ‖1/2+z+2‖ ≤ 4*(1+|z.im|) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    have h₂'' : (1/2+z+2).re ≤ 4 := by rw [add_re];norm_num;linarith [hs.2]
    have h₃ : 0 ≤ (1/2+z+2).re := by rw [add_re];norm_num;linarith [hs.1]
    rw [abs_of_nonneg h₃,show (1/2+z+2).im = z.im by simp]
    linarith [abs_nonneg z.im]
  refine h₀.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 3) hc
theorem Balanced.reflection :
    Reflection a₀ b₀ (transform (params k c)) d₀ η (fun z => J (1/2+z)) := by
  refine ⟨h.diff.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 1/2+z)),
    ?_,fun z hz => h.right _ (by simp [hz];norm_num),fun z hz => ?_⟩
  · obtain ⟨C,hC,hc⟩ := h.middle ha₀ hb₀
    exact ⟨C,3,hC,hc⟩
  · rw [← sub_eq_add_neg]
    exact h.left z hz
theorem Balanced.sum (ha : a₀ 0 = 0) (hb : b₀ 0 = 0) (x t : ℝ) :
    sumAt (fun _ => 1) a₀ x t =
      η * sumAt (transform (params k c)) b₀ (d₀ - x) (-t) :=
  (h.reflection ha₀ hb₀).summation (strip_transform _ (Adjoint.params_bound k _)) ha hb ha₀ hb₀ x t
end GLPrime.Eisen.Residual
end
end

-- Residual.Correction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open Adjoint (mark A parity params)
variable [NeZero q] [NeZero Q] [NeZero M] [NeZero r]
  {h₀ h₁ : ℕ → ℂ}
def losses (P : ℕ) (χ : DirichletCharacter ℂ Q) (s : ℂ) :=
  ∏ p ∈ P.primeFactors, (1 - χ p * p ^ (-s))
omit [NeZero Q] in
lemma losses_diff (P : ℕ) (χ : DirichletCharacter ℂ Q) :
    Differentiable ℂ (losses P χ) := by
  refine Differentiable.fun_finsetProd fun p hp => ?_
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  simp_rw [cpow_def_of_ne_zero hn]
  fun_prop
variable (hc : Form N k ξ f) (h : Matches ψ M r k f h₀ α) (ht : Tiny h₀)
include hc h
include ht
end GLPrime.Eisen.Residual
end
end

-- Residual.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open Adjoint (mark A parity params)
variable [NeZero q] [NeZero Q] [NeZero M] [NeZero r]
  {h₀ h₁ : ℕ → ℂ}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
def archChoice (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) :=
  parity (combine (α,ψ.primitiveCharacter))
end GLPrime.Eisen.Residual
end
end

-- Residual.Dyadic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
def ladder (n : ℕ) : ℂ := if ∃ j : ℕ, n=4^(j+1) then -1 else 0
lemma ladder_tiny : Tiny ladder := by
  refine Tiny.of_bdd (A:=1) (fun n _ => ?_)
  unfold ladder
  split <;> simp
lemma cpow_four (s : ℂ) : (2:ℂ)^(2*s) = (4:ℂ)^s := by
  have h := natCast_mul_natCast_cpow 2 2 s
  norm_num at h
  rw [two_mul,cpow_add _ _ two_ne_zero]
  exact h.symm
lemma back_reg (hr : r ≠ 1) (s : ℂ) :
    regularizer r (1-s) = 1-(4:ℂ)^s := by
  rw [regularizer,ite_eq_right hr,cpow_four,cpow_sub _ _ (by norm_num),cpow_one]
  congr 1
  field_simp
lemma pow_four (s : ℂ) (j : ℕ) :
    (↑(4^j:ℕ):ℂ)^s = ((4:ℂ)^s)^j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_mul,natCast_mul_natCast_cpow,ih,Nat.cast_ofNat]
lemma ladder_L (hs : 1 < s.re) : (1-(4:ℂ)^s) * LSeries ladder s = 1 := by
  let t := LSeries.term ladder s
  have hi : Function.Injective (fun j : ℕ => (4:ℕ)^(j+1)) :=
    fun i j h => Nat.succ.inj ((pow_right_strictMono₀ (by decide : (1:ℕ) < 4)).injective h)
  have hh : Function.support t ⊆ Set.range (fun j : ℕ => (4:ℕ)^(j+1)) := by
    intro n hn
    by_contra hc
    apply hn
    have h₀ : ¬ ∃ j : ℕ, n = (4:ℕ)^(j+1) := fun ⟨j,hj⟩ => hc ⟨j,hj.symm⟩
    simp [t,LSeries.term,ladder,h₀]
  have ht : Summable (fun j : ℕ => t (4^(j+1))) :=
    (show Summable t from ladder_tiny.sum hs).comp_injective hi
  have he : LSeries ladder s = ∑' j : ℕ, t (4^(j+1)) := (hi.tsum_eq hh).symm
  let u := (4:ℂ)^s
  have hu : u ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hv (j : ℕ) : t (4^(j+1)) = -1 / u^(j+1) := by
    rw [show t _ = _ from LSeries.term_of_ne_zero (f:=ladder) (s:=s)
      (pow_ne_zero _ (by decide : (4:ℕ) ≠ 0)),pow_four,ladder,ite_eq_left ⟨j,rfl⟩]
  have hstep : u * LSeries ladder s = -1 + LSeries ladder s := by
    rw [he,← tsum_mul_left,(ht.mul_left u).tsum_eq_zero_add]
    congr 1
    · rw [hv]
      field_simp
      simp
    apply tsum_congr
    intro n
    rw [hv,hv,pow_succ _ (n+1)]
    field_simp
  change (1-u)*_ = _
  rw [sub_mul,one_mul,hstep]
  ring
def adjust (r : ℕ) (g : ℕ → ℂ) := if r = 1 then g else LSeries.convolution (g) (ladder)
lemma adjust_tiny (r : ℕ) (hg : Tiny g) : Tiny (adjust r g) := by
  unfold adjust
  split
  · exact hg
  exact hg.conv ladder_tiny
lemma adjust_zero (r : ℕ) (hg : g 0 = 0) : adjust r g 0 = 0 := by
  unfold adjust
  split
  · exact hg
  exact LSeries.convolution_map_zero ..
lemma adjust_L (h : Enabled Q M r) (hg : Tiny g) (α : DirichletCharacter ℂ Q)
    (hs : 1 < s.re) :
    regularizer r (1-s) * LSeries (tw α (adjust r g)) s = LSeries (tw α g) s := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_,rfl⟩
  · simp [regularizer,adjust]
  have ht (a : ℕ → ℂ) : tw α a = a := by
    funext n
    rw [tw,show (n : ZMod 1) = 1 from Subsingleton.elim _ _,map_one,one_mul]
  rw [back_reg (by decide : (2:ℕ) ≠ 1),ht,ht,adjust,
    ite_eq_right (by decide : (2:ℕ) ≠ 1),
    LSeries_convolution' (hg.sum hs) (ladder_tiny.sum hs),mul_left_comm,ladder_L hs,mul_one]
end GLPrime.Eisen.Residual
end
end

-- Residual.Strip
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
open General (regularizer Enabled)
variable {J : ℂ → ℂ} {η : ℂ}
lemma reg_growth (r : ℕ) : Growth (regularizer r) := by
  by_cases h : r = 1
  · rw [show regularizer r = fun _ => 1 by funext; simp [regularizer,h]]
    exact Rankin.growth_const 1
  have he : regularizer r = fun s => 1 + (-4:ℂ) * (↑(4:ℕ):ℂ)^(-s) := by
    funext s
    rw [regularizer,ite_eq_right h,cpow_four,cpow_neg,Nat.cast_ofNat]
    ring
  rw [he]
  refine (Rankin.growth_const _).add ((Rankin.growth_const _).mul
    (Zag.modulus_order 4 (fun s => -s) 1 zero_le_one ?_))
  intro s
  rw [neg_re]
  nlinarith [neg_le_abs s.re,abs_re_le_norm s,norm_nonneg s]
lemma remove_reg (r : ℕ) (hf : Differentiable ℂ F) (hg : Growth F)
    (hh : regular H) (he : ∀ s : ℂ, 0 < s.re → F s = regularizer r s * H s) :
    ∃ J : ℂ → ℂ, Differentiable ℂ J ∧ Growth J ∧ (∀ s, F s = regularizer r s * J s) ∧
      ∀ s : ℂ, 0 < s.re → J s = H s := by
  let J := fun s : ℂ => if 0 < s.re then H s else F s / regularizer r s
  have hr : Differentiable ℂ (regularizer r) := fun z =>
    (Hybrid.regularizer_analytic r z).differentiableAt
  have hi (s : ℂ) : F s = regularizer r s * J s := by
    dsimp only [J]
    split
    · exact he s ‹_›
    exact (mul_div_cancel₀ _ (Hybrid.regularizer_ne r (by linarith : s.re < 1))).symm
  have hd : Differentiable ℂ J := by
    intro s
    by_cases hs : 0 < s.re
    · apply (hh s hs).congr_of_eventuallyEq
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with t ht using ite_eq_left ht
    have hz := Hybrid.regularizer_ne r (by linarith : s.re < 1)
    apply ((hf s).div (hr s) hz).congr_of_eventuallyEq
    filter_upwards [(hr s).continuousAt.eventually_ne hz] with t ht
    exact (eq_div_iff ht).mpr ((mul_comm _ _).trans (hi t).symm)
  exact ⟨J,hd,hg.quotient (reg_growth r) hf hr hd
    (Hybrid.regularizer_ne r (by simp)) hi,hi,fun _ hs => ite_eq_left hs⟩
omit [NeZero Q] in
lemma reduce_ready (hL : regular L)
    (h : ready χ X U k (regularizer r * L) E J η)
    (hj : ∀ s : ℂ, 1 < s.re → regularizer r (1-s) * H s = E s) :
    ∃ W, ready χ X U k L H W η := by
  obtain ⟨hd,hg,hη,h₁,h₂⟩ := h
  obtain ⟨W,hdW,hgW,hw,he⟩ := remove_reg r hd hg
    (leveled_reg (k:=k) χ hL (rate X U Q)) (by
      intro s hs
      rw [h₁ s hs,Pi.mul_apply,leveled,leveled];ring)
  refine ⟨W,hdW,hgW,hη,he,fun s hs => ?_⟩
  apply mul_left_cancel₀ (Hybrid.regularizer_ne r (by simp; linarith : (1-s).re < 1))
  rw [← hw,h₂ s hs,← hj _ hs,leveled,leveled]
  ring
end GLPrime.Eisen.Residual
end
end

-- Residual.Reduced
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open scoped ArithmeticFunction.Moebius
variable {β : DirichletCharacter ℂ P} {φ : DirichletCharacter ℂ B}
def reduced (β : DirichletCharacter ℂ P) (φ : DirichletCharacter ℂ B) (k : ℕ)
    (f : ℕ → ℂ) := remove φ (LSeries.convolution ((fun v : ℕ => (β v : ℂ))) (mark β (A k f)))
lemma reduced_zero (β : DirichletCharacter ℂ P) (φ : DirichletCharacter ℂ B) (k : ℕ)
    (f : ℕ → ℂ) : reduced β φ k f 0 = 0 :=
  LSeries.convolution_map_zero ..
lemma twist_mu (φ : DirichletCharacter ℂ B) (hs : 1 < s.re) :
    LSeriesSummable (tw φ (fun v : ℕ => (μ v : ℂ))) s := (mu_tiny.twist φ).sum hs
lemma reduced_sum (β : DirichletCharacter ℂ P) (φ : DirichletCharacter ℂ B)
    (hc : Form N k ξ f) (hs : 1 < s.re) :
    LSeriesSummable (reduced β φ k f) s :=
  ((β.LSeriesSummable_of_one_lt_re hs).convolution
    (Adjoint.A_sum β k f hc hs)).convolution (twist_mu φ hs)
lemma reduced_value [NeZero P] [NeZero B] (β : DirichletCharacter ℂ P)
    (φ : DirichletCharacter ℂ B) (hc : Form N k ξ f) (hs : 1 < s.re) :
    φ.LFunction s * LSeries (reduced β φ k f) s = rankinL β k f s := by
  have ha := Adjoint.A_sum β k f hc hs
  have hb := β.LSeriesSummable_of_one_lt_re hs
  rw [reduced,remove,LSeries_convolution' (hb.convolution ha) (twist_mu φ hs),
    LSeries_convolution' hb ha,mul_left_comm]
  have hu : φ.LFunction s * LSeries (tw φ (fun v : ℕ => (μ v : ℂ))) s = 1 := by
    rw [LFunction_eq_LSeries _ hs]
    exact LSeries.mul_mu_eq_one φ hs
  rw [hu,mul_one,← LFunction_eq_LSeries _ hs,Adjoint.rankin β k f hc hs]
lemma reduced_poly [NeZero P] [NeZero B] (l : B ∣ P)
    (φ : DirichletCharacter ℂ B) (hc : Form N k ξ f) (hs : 1 < s.re) :
    LSeries (reduced (φ.changeLevel l) φ k f) s =
      losses P φ s * LSeries (mark (φ.changeLevel l) (A k f)) s := by
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  apply mul_left_cancel₀ (φ.LFunction_ne_zero_of_one_le_re (.inr h₁) hs.le)
  rw [reduced_value _ _ hc hs,Adjoint.rankin _ _ _ hc hs,LFunction_changeLevel l _ (.inr h₁),
    losses,mul_assoc]
lemma regular_reduced [NeZero P] [NeZero B] (l : B ∣ P) (he : φ.changeLevel l = β)
    (hc : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hd : N ∣ P) :
    ∃ G : ℂ → ℂ, regular G ∧ ∀ s : ℂ, 1 < s.re → G s = LSeries (reduced β φ k f) s := by
  subst β
  obtain ⟨H,hh,he'⟩ := Scattering.all_twists (φ.changeLevel l) hc hn hd
  refine ⟨losses P φ * H,fun s hs => (losses_diff _ _ s).mul (hh s hs),fun s hs => ?_⟩
  rw [Pi.mul_apply,he' _ hs,reduced_poly l φ hc hs]
end GLPrime.Eisen.Residual
end
end

-- Residual.Mirror
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open scoped ArithmeticFunction.Moebius
variable {β : DirichletCharacter ℂ P} {φ : DirichletCharacter ℂ B}
variable [NeZero q] [NeZero Q] [NeZero M] [NeZero r]
  {h₀ h₁ : ℕ → ℂ}
def multiplier (α : DirichletCharacter ℂ Q) (M r : ℕ) [NeZero M] [NeZero r] :=
  (width M r:ℂ) * α (M*r:ℕ)
lemma mult_norm (α : DirichletCharacter ℂ Q) (h : Q.Coprime (M*r)) :
    ‖multiplier α M r‖ = (width M r:ℝ) := by
  have h₀ : ‖α (M*r:ℕ)‖ = 1 := α.unit_norm_eq_one (ZMod.unitOfCoprime (M*r) h.symm)
  rw [multiplier,norm_mul,h₀,mul_one,norm_natCast]
def rev (ψ : DirichletCharacter ℂ q) (r : ℕ) (g : ℕ → ℂ) :=
  adjust r (remove ψ.primitiveCharacter⁻¹ g)
lemma rev_norm (ψ : DirichletCharacter ℂ q) (r : ℕ) (hg : Tiny g) :
    Tiny (rev ψ r g) := adjust_tiny r (remove_tiny _ hg)
lemma rev_zero (ψ : DirichletCharacter ℂ q) (r : ℕ) (g : ℕ → ℂ) :
    rev ψ r g 0 = 0 := adjust_zero r (LSeries.convolution_map_zero ..)
def input (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) (k : ℕ) (f : ℕ → ℂ) :=
  reduced (combine (α,ψ)) (combine (α,ψ.primitiveCharacter)) k f
theorem reduced_balanced (hc : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hN : N ∣ Q*q)
    (ht : Tiny h₁) (ha : α.IsPrimitive) (hQ : Q.Coprime q) (hv : Enabled Q M r)
    (h : Matches ψ M r k f h₀ α) (hm : Mirror k Q (M*r) α h₀ h₁) :
    ∃ (η : ℂ) (W : ℂ → ℂ), ‖η‖ = 1 ∧
      Balanced k (archChoice α ψ) (cost ((Q*(M*r))^2) (M*r) (Q*ψ.conductor))
        (η * ↑(Real.exp (Real.log (M*r:ℕ) / 2))) (multiplier α M r • input α ψ k f)
        (tw α⁻¹ (rev ψ r h₁)) W := by
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  obtain ⟨G,hG,he⟩ := regular_reduced _ (combine_level α ψ) hc hn hN
  have hp := primitive_prod (hQ.of_dvd_right ψ.conductor_dvd_level) ha ψ.primitiveCharacter_isPrimitive
  let φ := combine (α,ψ.primitiveCharacter)
  let H := LSeries (tw α⁻¹ (remove ψ.primitiveCharacter⁻¹ h₁))
  let T := fun s => multiplier α M r * G s
  have hT : regular T := fun s hs => (hG _ hs).const_mul _
  have hr : regular (regularizer r * T) :=
    fun s hs => (Hybrid.regularizer_analytic r s).differentiableAt.mul (hT s hs)
  have hi (s : ℂ) (hs : 1 < s.re) :
      LSeries (tw α h₀) s = ((↑(M*r:ℕ):ℂ)^s)⁻¹ * φ.LFunction s * (regularizer r * T) s := by
    rw [h s hs,Pi.mul_apply]
    unfold T multiplier φ
    rw [he _ hs,← reduced_value (combine (α,ψ)) (combine (α,ψ.primitiveCharacter)) hc hs]
    ring
  have hj (s : ℂ) (hs : 1 < s.re) : LSeries (tw α⁻¹ h₁) s = (φ⁻¹).LFunction s * H s := by
    unfold φ
    rw [combine_inv]
    exact restore α⁻¹ _ ht hs
  obtain ⟨J,ω,hJ⟩ := split φ hp hc.weight hr hm hi hj
  obtain ⟨V,hV⟩ := reduce_ready φ (H:=LSeries (tw α⁻¹ (rev ψ r h₁))) hT hJ
    (fun s hs => adjust_L hv (remove_tiny _ ht) _ hs)
  obtain ⟨W,hW⟩ := balance φ (a₀:=multiplier α M r • input α ψ k f) hV
    (fun s hs => by unfold T input; rw [LSeries_smul,he s hs])
  exact ⟨ω,W,hJ.2.2.1,hW⟩
end GLPrime.Eisen.Residual
end
end

-- Residual.Clean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open scoped ArithmeticFunction.Moebius
variable {β : DirichletCharacter ℂ P} {φ : DirichletCharacter ℂ B}
variable [NeZero q] [NeZero Q] [NeZero M] [NeZero r]
  {h₀ h₁ : ℕ → ℂ}
lemma scale_sum (F : ℂ → ℂ) (g : ℕ → ℂ) (z : ℂ) (x t : ℝ) :
    sumAt F (z • g) x t = z * sumAt F g x t := by
  rw [sumAt,sumAt,← tsum_mul_left]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
lemma exact_cost (Q U B : ℕ) [NeZero Q] [NeZero U] [NeZero B] :
    cost ((Q*U)^2) U (Q*B) = 3*Real.log Q + 3*Real.log U - Real.log B := by
  have hQ : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hU : (U:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hB : (B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [cost,rate,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,
    Real.log_pow,Real.log_mul hQ hU,Real.log_mul hQ hB]
  push_cast
  ring
def charge (M r : ℕ) [NeZero M] [NeZero r] :=
  Real.exp (Real.log (M*r:ℕ) / 2) / (width M r:ℝ)
def Duality (ψ : DirichletCharacter ℂ q) (k M r : ℕ) [NeZero M] [NeZero r]
    (f g : ℕ → ℂ) (α : DirichletCharacter ℂ Q) :=
  ∃ ω : ℂ, ‖ω‖ = charge M r ∧ ∀ x t : ℝ,
    sumAt (fun _ => 1) (input α ψ k f) x t =
      ω * sumAt (transform (params k (archChoice α ψ))) (tw α⁻¹ g)
        (3*Real.log Q + 3*Real.log (M*r:ℕ) - Real.log ψ.conductor - x) (-t)
theorem clean (hc : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hN : N ∣ Q*q)
    (ht : Tiny h₁) (ha : α.IsPrimitive) (hQ : Q.Coprime q) (hv : Enabled Q M r)
    (hu : Q.Coprime (M*r))
    (h : Matches ψ M r k f h₀ α) (hm : Mirror k Q (M*r) α h₀ h₁) :
    Duality ψ k M r f (rev ψ r h₁) α := by
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  obtain ⟨η,W,hη,hW⟩ := reduced_balanced hc hn hN ht ha hQ hv h hm
  rw [exact_cost] at hW
  let m := multiplier α M r
  have hn₀ : m ≠ 0 := norm_ne_zero_iff.mp
    ((mult_norm α hu).trans_ne (Nat.cast_ne_zero.mpr (width_pos M r).ne'))
  refine ⟨η * ↑(Real.exp (Real.log (M*r:ℕ) / 2)) / m,?_,fun x t => ?_⟩
  · rw [norm_div,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      show ‖m‖ = (width M r:ℝ) from mult_norm _ hu]
    rfl
  have hs : 1 < (3/2:ℂ).re := by norm_num
  have he := hW.sum ((reduced_sum _ _ hc hs).smul _)
    (((rev_norm ψ r ht).twist _).sum hs)
    (by simp [input,reduced_zero]) (by rw [tw,rev_zero,mul_zero]) x t
  rw [scale_sum] at he
  apply mul_left_cancel₀ hn₀
  rw [← mul_assoc (a:=m) (b:=_ / m),mul_div_cancel₀ _ hn₀]
  exact he
end GLPrime.Eisen.Residual
end
end

-- Residual.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
variable {K : ℕ} {ν₀ : DirichletCharacter ℂ K} [NeZero N] [NeZero q] [NeZero M] [NeZero r]
   (ψ : DirichletCharacter ℂ q)
theorem reciprocity (hK : K*q^2 ∣ M) (h' : M ∣ q^j) (hd : K ∣ q)
    (hnm : N.Coprime (M*r)) (hc : Form (N*K) k (combine (ξ,ν₀)) f)
    (hn : ¬HolShift.HasCM f) (u : (ZMod (M*r))ˣ) :
    ∃ b : ℕ → ℂ, Tiny b ∧ b 0 = 0 ∧
      ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (M*r)),
        N^2 ∣ Q → Enabled Q M r → ZMod.unitOfCoprime Q h = u → α.IsPrimitive →
        Duality ψ k M r f b α := by
  obtain ⟨a,b,ha,hb,he⟩ := fixed ψ hK h' hnm hc u
  refine ⟨rev ψ r b,rev_norm ψ r hb,rev_zero ..,?_⟩
  intro Q hQ α h hN hv hu hp
  obtain ⟨hm,ht⟩ := he Q α h hN hv hu hp
  have h₁ : Q.Coprime q := h.of_dvd_right (dvd_trans
    (dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) K) hK)
    (dvd_mul_right _ _))
  have h₂ : N*K ∣ Q*q := Nat.mul_dvd_mul
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hN) hd
  exact clean hc hn h₂ hb hp h₁ hv h ht hm
end GLPrime.Eisen.Residual
end
end

-- Residual.Smooth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Residual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
def fade (η : ℝ) (n : ℕ) := Real.exp (-η * Real.log n)
abbrev Smooth (f : ℕ) := ↥(Nat.factoredNumbers f.primeFactors)
variable {f : ℕ}
theorem smooth_ne (h : Smooth f) : h.val ≠ 0 :=
  Nat.ne_zero_of_mem_factoredNumbers h.property
theorem smooth_unit (h : Smooth f) {k : ℕ} (hk : k.Coprime f) : k.Coprime h.val := by
  apply Nat.coprime_of_dvd
  intro p hp hp' hh
  exact hp.coprime_iff_not_dvd.mp (hk.of_dvd_left hp')
    (Nat.mem_primeFactors.mp (Nat.mem_factoredNumbers'.mp h.property p hp hh)).2.1
theorem smooth_sum (f : ℕ) {η : ℝ} (he : 0 < η) :
    Summable (fun h : Smooth f => fade η h.val) := by
  let F (m : ℕ) := (m:ℝ)^(-η)
  have hm {m n : ℕ} (_ : m.Coprime n) : F (m*n) = F m * F n := by
    simp only [F,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hs {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖F (p^n)‖) := by
    have ht : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hx := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos he) ht)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hx).congr fun n => ?_
    have hp' := hp.pos
    dsimp only [F]
    rw [Real.norm_of_nonneg (by positivity),Real.rpow_def_of_pos (by positivity),
      Nat.cast_pow,Real.log_pow,← Real.exp_nat_mul]
    ring_nf
  have hv := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f:=F) (by simp [F]) hm hs f.primeFactors
  exact hv.2.summable.congr fun h => by
    dsimp only [F]
    rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (smooth_ne h)),fade,mul_comm]
variable {f g : ℕ} [NeZero f]
def Exact (g : ℕ) (h : Smooth f) := h.val ∣ g ∧ (g/h.val).Coprime f
theorem factor_exists (f : ℕ) [NeZero f] (hg : g ≠ 0) :
    ∃ h : Smooth f, Exact g h := by
  let S := g.divisors.filter fun d => d ∈ Nat.factoredNumbers f.primeFactors
  have hf : f ∈ Nat.factoredNumbers f.primeFactors :=
    Nat.mem_factoredNumbers'.mpr (fun p hp hd => Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩)
  have h1 : 1 ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hg⟩,
    Nat.mem_factoredNumbers_of_dvd hf (one_dvd _)⟩
  obtain ⟨d,hd,hmax⟩ := S.exists_max_image id ⟨1,h1⟩
  obtain ⟨hd,hu⟩ := mem_filter.mp hd
  have hd' := Nat.dvd_of_mem_divisors hd
  refine ⟨⟨d,hu⟩,hd',?_⟩
  let k := (g/d).gcd f
  have hk : k ∣ f := Nat.gcd_dvd_right _ _
  have hk' : d*k ∣ g := (Nat.dvd_div_iff_mul_dvd hd').mp (Nat.gcd_dvd_left _ _)
  have hh : d*k ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk',hg⟩,
    Nat.mul_mem_factoredNumbers hu (Nat.mem_factoredNumbers_of_dvd hf hk)⟩
  have hle : d*k ≤ d := hmax _ hh
  have hk₁ : k ≤ 1 := (Nat.le_of_mul_le_mul_left (by simpa using hle : d*k ≤ d*1)
    (Nat.pos_of_mem_divisors hd))
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.le_antisymm hk₁
    (Nat.pos_of_dvd_of_pos hk (NeZero.pos _)))
theorem Exact.divides {h : Smooth f} (hh : Exact g h) (k : Smooth f)
    (hk : k.val ∣ g) : k.val ∣ h.val := by
  have hu := (smooth_unit k hh.2).symm
  exact hu.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' hh.1])
theorem Exact.unique {h k : Smooth f} (hh : Exact g h) (hk : Exact g k) : h = k :=
  Subtype.ext (Nat.dvd_antisymm (hk.divides _ hh.1) (hh.divides _ hk.1))
theorem Exact.coprime_divisor {h : Smooth f} (hh : Exact g h) {j : ℕ} (hj : j.Coprime f) :
    j ∣ g ↔ j ∣ g/h.val := by
  constructor
  · intro hd
    exact (smooth_unit h hj).dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hh.1])
  exact fun hd => hd.trans (Nat.div_dvd_of_dvd hh.1)
end GLPrime.Eisen.Residual
end
end

-- SmoothedMass.Mass
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
def volumeAt (x : ℝ) := ∑' n, bead D ψ x n
def limitAt := (Real.exp (-(1/4)):ℂ) * Square.mainTerm D ψ 0
def positiveAt (b : ℕ) (x : ℝ) := ∑' n, cleanTerm D b x n
def positiveLimit (b : ℕ) := ‖limitAt D (1 : DirichletCharacter ℂ b)‖
lemma volume_le (x : ℝ) : ‖volumeAt D ψ x‖ ≤ positiveAt D b x := by
  refine (norm_tsum_le_tsum_norm (bead_sum D ψ x).norm).trans_eq ?_
  exact tsum_congr (bead_norm D ψ x)
lemma positive_eq (b : ℕ) (x : ℝ) :
    volumeAt D (1 : DirichletCharacter ℂ b) x = (positiveAt D b x:ℂ) := by
  rw [volumeAt,positiveAt,ofReal_tsum]
  exact tsum_congr (bead_one D b x)
lemma positive_nn (b : ℕ) (x : ℝ) : 0 ≤ positiveAt D b x :=
  tsum_nonneg (clean_nn D b x)
lemma positive_norm (b : ℕ) (x : ℝ) :
    ‖volumeAt D (1 : DirichletCharacter ℂ b) x‖ = positiveAt D b x := by
  rw [positive_eq,norm_real,Real.norm_eq_abs,abs_of_nonneg (positive_nn D _ _)]
lemma volume_limit [NeZero b] (hi : Select.Suitable D b) :
    Tendsto (volumeAt D ψ) atTop (𝓝 (limitAt D ψ)) := by
  obtain ⟨A,hA,h⟩ := Outer.moment_limit D
  obtain ⟨z,hz⟩ := h ψ hi 0 0
  have hv : Tendsto (fun x => Outer.mean ψ D x 0 0) atTop (𝓝 z) := by
    let C := A*b^105*Outer.bandwidth 0 0^102
    have hl : Tendsto (fun x : ℝ => C*Real.exp (-Outer.rate*x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Outer.rate_pos))).const_mul C
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun x => norm_nonneg _) ((eventually_ge_atTop _).mono hz) hl)
  have h₁ : Tendsto (fun x : ℝ => x-1/2) atTop atTop :=
    by simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-(1/2:ℝ)) tendsto_id
  rw [limitAt,Square.main_unique D ψ 0 hz]
  exact ((hv.comp h₁).const_mul _).congr' (.of_forall fun x => (bead_total D ψ x).symm)
lemma positive_limit [NeZero b] (hi : Select.Suitable D b) :
    Tendsto (positiveAt D b) atTop (𝓝 (positiveLimit D b)) :=
  (volume_limit D (1 : DirichletCharacter ℂ b) hi).norm.congr' (.of_forall (positive_norm D b))
lemma limit_ne (hz : Square.regular D ψ 1 ≠ 0) : limitAt D ψ ≠ 0 := by
  refine mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne') (fun he => hz ?_)
  rw [Square.regular,ite_eq_left (by norm_num : (1:ℂ).re < 5/2),
    Square.continuation,Square.lifted,he]
  simp
lemma pos_limit_pos [NeZero b] (hi : Select.Suitable D b) :
    0 < positiveLimit D b :=
  norm_pos_iff.mpr (limit_ne D _ (Rise.principal_nonzero D hi))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Factor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
lemma grain_eq (hn : n ≠ 0) : grain D n = ‖coeff D n‖^2 * (n:ℝ)⁻¹ := by
  rw [grain,norm_mul,mul_pow,Quartic.Lattice.norm_raw_sq (Nat.pos_of_ne_zero hn)]
lemma grain_mul (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    grain D (m*n) = grain D m * grain D n := by
  rw [grain_eq D (mul_ne_zero hm hn),grain_eq D hm,grain_eq D hn,
    (coeff_mul D).map_mul_of_coprime h,norm_mul,mul_pow,Nat.cast_mul,mul_inv]
  ring
lemma round_shift (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) (x : ℝ) :
    roundTerm D x (m*n) = grain D m * roundTerm D (x-Real.log m) n := by
  rw [roundTerm,roundTerm,grain_mul D hm hn h,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn),sub_add_eq_sub_sub,mul_assoc]
lemma inflated_at (r n : ℕ) :
    inflated r ψ n = if n.Coprime r then ψ n else 0 := by
  by_cases h : n.Coprime (r*b)
  · rw [ite_eq_left (h.of_dvd_right (dvd_mul_right r b))]
    exact GLPrime.Line.Series.base_unit h ψ
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  by_cases he : n.Coprime r
  · have h₀ : ¬n.Coprime b := fun hb => h (he.mul_right hb)
    rw [ite_eq_left he,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h₀)]
  rw [ite_eq_right he]
def localGrain (n : ℕ) : ℂ := ψ n * (grain D n:ℂ)
lemma bead_mul (s : Residual.Smooth r) (hn : n ≠ 0) (hu : n.Coprime r) (x : ℝ) :
    bead D ψ x (s.val*n) =
      localGrain D ψ s.val * bead D (inflated r ψ) (x-Real.log s.val) n := by
  rw [bead_eq,bead_eq,round_shift D (smooth_ne s) hn (smooth_unit s hu).symm,
    localGrain,ofReal_mul,inflated_at ψ,ite_eq_left hu,Nat.cast_mul,map_mul]
  ring
lemma bead_zero (x : ℝ) : bead D ψ x 0 = 0 := by simp [bead_eq,roundTerm,grain]
lemma bead_inflated (r n : ℕ) (x : ℝ) :
    bead D (inflated r ψ) x n = if n.Coprime r then bead D ψ x n else 0 := by
  rw [bead_eq,bead_eq,inflated_at]
  split <;> simp
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Unique
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
abbrev Rest (r : ℕ) := {n : ℕ // n ≠ 0 ∧ n.Coprime r}
def joined (r : ℕ) (u : Residual.Smooth r × Rest r) := u.1.val * u.2.val
lemma joined_exact (s : Residual.Smooth r) (n : Rest r) :
    Residual.Exact (joined r (s,n)) s := by
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [joined,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (smooth_ne s))]
  exact n.property.2
lemma joined_inj (r : ℕ) [NeZero r] : Function.Injective (joined r) := by
  rintro ⟨s,n⟩ ⟨t,m⟩ h
  have h₁ := joined_exact s n
  rw [h] at h₁
  have he := h₁.unique (joined_exact t m)
  subst t
  have hn : n=m := Subtype.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (smooth_ne s)) h)
  rw [hn]
lemma joined_range (r : ℕ) [NeZero r] (hn : n ≠ 0) : n ∈ Set.range (joined r) := by
  obtain ⟨s,hs⟩ := Residual.factor_exists r hn
  have ht : n / s.val ≠ 0 := by
    intro h
    exact hn (by simpa [h] using (Nat.mul_div_cancel' hs.1).symm)
  exact ⟨(s,⟨n/s.val,ht,hs.2⟩),Nat.mul_div_cancel' hs.1⟩
lemma bead_rest (r : ℕ) (x : ℝ) :
    HasSum (fun n : Rest r => bead D (inflated r ψ) x n.val)
      (volumeAt D (inflated r ψ) x) := by
  apply (Subtype.val_injective.hasSum_iff _).mpr
  · exact (bead_sum D _ x).hasSum
  intro n h
  by_cases hn : n=0
  · subst n; exact bead_zero _ _ _
  have hc : ¬n.Coprime r := fun he => h ⟨⟨n,hn,he⟩,rfl⟩
  change bead D (inflated r ψ) x n = 0
  rw [bead_inflated,ite_eq_right hc]
theorem mass_factor (r : ℕ) [NeZero r] (x : ℝ) :
    HasSum (fun s : Residual.Smooth r =>
      localGrain D ψ s.val * volumeAt D (inflated r ψ) (x-Real.log s.val)) (volumeAt D ψ x) := by
  have hh : HasSum (fun u => bead D ψ x (joined r u)) (volumeAt D ψ x) := by
    apply ((joined_inj r).hasSum_iff _).mpr
    · exact (bead_sum _ _ _).hasSum
    intro n h
    have hn : n=0 := Classical.byContradiction fun h' => h (joined_range r h')
    subst n
    exact bead_zero _ _ _
  refine hh.prod_fiberwise fun s => ?_
  refine ((bead_rest D ψ r _).mul_left _).congr_fun fun n => ?_
  exact bead_mul D ψ s n.property.1 n.property.2 x
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Summable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
lemma grain_small :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      grain D n ≤ C * Residual.fade (1/2) n := by
  obtain ⟨A,hA,h⟩ := div_price (by norm_num : (0:ℝ)<1/8)
  refine ⟨A^4,by positivity,fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc := (coeff_bound D n).trans (pow_le_pow_left₀ (tauD_nn _) (h _) 2)
  rw [grain_eq D hn]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2)
    (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
  rw [← pow_mul,show 2*2=4 from rfl,mul_pow,← Real.rpow_mul_natCast hp.le,
    mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hp,Real.rpow_def_of_pos hp,Residual.fade]
  push_cast
  ring_nf
lemma grain_sum (r : ℕ) : Summable (fun s : Residual.Smooth r => grain D s.val) := by
  obtain ⟨C,_,h⟩ := grain_small D
  exact Summable.of_nonneg_of_le (fun _ => grain_nn D _) (fun s => h _ (smooth_ne s))
    ((Residual.smooth_sum r (by norm_num : (0:ℝ) < 1/2)).mul_left C)
lemma localGrain_le (n : ℕ) : ‖localGrain D ψ n‖ ≤ grain D n := by
  rw [localGrain,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (grain_nn D _)]
  exact mul_le_of_le_one_left (grain_nn _ _) (ψ.norm_le_one _)
lemma localGrain_sum (r : ℕ) :
    Summable (fun s : Residual.Smooth r => localGrain D ψ s.val) :=
  Summable.of_norm_bounded (grain_sum D r) (fun _ => localGrain_le _ _ _)
def localMass (r : ℕ) := ∑' s : Residual.Smooth r, localGrain D ψ s.val
lemma mass_at_one (n : ℕ) :
    localGrain D (1 : DirichletCharacter ℂ b) n = (‖localGrain D ψ n‖:ℂ) := by
  rw [localGrain,localGrain,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (grain_nn _ _)]
  by_cases h : n.Coprime b
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),unit_at ψ h,
      one_mul,one_mul]
  have hn := mt (ZMod.isUnit_iff_coprime _ _).mp h
  rw [MulChar.map_nonunit _ hn,MulChar.map_nonunit _ hn,norm_zero,zero_mul,zero_mul,ofReal_zero]
lemma localMass_le (r : ℕ) :
    ‖localMass D ψ r‖ ≤ ‖localMass D (1 : DirichletCharacter ℂ b) r‖ := by
  have he : localMass D (1 : DirichletCharacter ℂ b) r =
      ((∑' s : Residual.Smooth r, ‖localGrain D ψ s.val‖:ℝ):ℂ) := by
    rw [localMass,ofReal_tsum]
    exact tsum_congr fun s => mass_at_one D ψ s.val
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  exact norm_tsum_le_tsum_norm (localGrain_sum D ψ r).norm
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Ratio
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
theorem limiting_factor [NeZero b] (hi : Select.Suitable D b) (r : ℕ) [NeZero r] :
    limitAt D ψ = localMass D ψ r * limitAt D (inflated r ψ) := by
  have hu := hi.enlarged D (dvd_mul_left b r)
  obtain ⟨C,hC,h⟩ := clean_bound D hu
  let f (x : ℝ) (s : Residual.Smooth r) :=
    localGrain D ψ s.val * volumeAt D (inflated r ψ) (x-Real.log s.val)
  let g (s : Residual.Smooth r) := localGrain D ψ s.val * limitAt D (inflated r ψ)
  have hl (s : Residual.Smooth r) : Tendsto (fun x => f x s) atTop (𝓝 (g s)) := by
    have ht : Tendsto (fun x : ℝ => x-Real.log s.val) atTop atTop := by
      simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop
        (-(Real.log s.val)) tendsto_id
    exact ((volume_limit D (inflated r ψ) hu).comp ht).const_mul _
  have hb (x : ℝ) (s : Residual.Smooth r) : ‖f x s‖ ≤ grain D s.val * C := by
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_mul (localGrain_le D ψ _) ((volume_le D (inflated r ψ) _).trans (h _))
      (norm_nonneg _) (grain_nn D _)
  have ht := tendsto_tsum_of_dominated_convergence ((grain_sum D r).mul_right C) hl
    (Eventually.of_forall hb)
  have hs (x : ℝ) : ∑' s, f x s = volumeAt D ψ x := (mass_factor D ψ r x).tsum_eq
  simp only [hs,g,tsum_mul_right] at ht
  exact tendsto_nhds_unique (volume_limit D ψ hi) ht
def Lower (b : ℕ) (ψ : DirichletCharacter ℂ b) (δ : ℝ) :=
  δ * positiveLimit D b ≤ ‖limitAt D ψ‖
lemma lower_enlarged [NeZero b] (hi : Select.Suitable D b) (r : ℕ) [NeZero r]
    {δ : ℝ} (h : Lower D b ψ δ) :
    Lower D (r*b) (inflated r ψ) δ := by
  have hz := limiting_factor D (1 : DirichletCharacter ℂ b) hi r
  rw [show inflated r (1 : DirichletCharacter ℂ b) = 1 from map_one _] at hz
  have h₁ : localMass D (1 : DirichletCharacter ℂ b) r ≠ 0 := by
    intro he
    rw [he,zero_mul] at hz
    exact limit_ne D _ (Rise.principal_nonzero D hi) hz
  unfold Lower positiveLimit at *
  rw [hz,norm_mul,limiting_factor D ψ hi r,norm_mul,mul_left_comm] at h
  exact le_of_mul_le_mul_left (h.trans
    (mul_le_mul_of_nonneg_right (localMass_le D ψ r) (norm_nonneg _))) (norm_pos_iff.mpr h₁)
lemma lower_exists [NeZero b] (hi : Select.Suitable D b) (hz : Square.regular D ψ 1 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ Lower D b ψ δ := by
  have hp := pos_limit_pos D hi
  refine ⟨‖limitAt D ψ‖/positiveLimit D b,div_pos (norm_pos_iff.mpr (limit_ne D ψ hz)) hp,?_⟩
  exact (div_mul_cancel₀ _ hp.ne').le
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
def smoothPrime (hp' : p.Prime) : ℕ ≃ Residual.Smooth p where
  toFun i := ⟨p^i,Nat.mem_factoredNumbers_of_primeFactors_subset (pow_ne_zero _ hp'.ne_zero)
    (by cases i with
        | zero => simp
        | succ i => rw [Nat.primeFactors_pow_succ])⟩
  invFun s := s.val.factorization p
  left_inv i := by simp [hp'.factorization_pow]
  right_inv s := by
    apply Subtype.ext
    change p^(s.val.factorization p) = s.val
    have hh := Nat.primeFactors_subset_of_mem_factoredNumbers s.property
    have hh : s.val.primeFactors ⊆ {p} := hh.trans (le_of_eq hp'.primeFactors)
    have he := prod_subset hh (f:=fun t => t ^ s.val.factorization t)
      (fun p hp hn => by
        rw [Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hn (Nat.mem_primeFactors.mpr ⟨mem_singleton.mp hp ▸ hp',hd,smooth_ne s⟩)),pow_zero])
    rw [prod_singleton] at he
    exact he.symm.trans (Nat.prod_primeFactors_pow_factorization (smooth_ne s)).symm
lemma power_price (hp' : p.Prime) (j : ℕ) :
    grain D (p^j) ≤ (16 / (p:ℝ))^j := by
  have hb : ‖coeff D (p^j)‖^2 ≤ (16:ℝ)^j := by
    have h : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast Nat.lt_pow_self (n:=j) (by decide : 1 < 2)
    rw [coeff_eq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (coeff_power D hp' j) 2).trans ?_
    refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) h 2) 2).trans_eq ?_
    rw [← pow_mul,← pow_mul,mul_comm j,pow_mul]
    norm_num
  rw [grain_eq D (pow_ne_zero _ hp'.ne_zero),Nat.cast_pow,div_pow,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hb (by positivity)
lemma geometric_price (hp' : p.Prime) (hp : 32 ≤ p) :
    Summable (fun j : ℕ => grain D (p^(j+1))) ∧
      ∑' j : ℕ, grain D (p^(j+1)) ≤ 32 / (p:ℝ) := by
  have hh : (32:ℝ) ≤ p := by exact_mod_cast hp
  have hu : (0:ℝ) < p := by linarith
  have h : 16/(p:ℝ) < 1 := (div_lt_iff₀ hu).mpr (by linarith)
  have hs := summable_geometric_of_lt_one (by positivity) h
  have ht := (summable_nat_add_iff 1).mpr hs
  have hb := Summable.of_nonneg_of_le (fun _ => grain_nn D _) (fun i => power_price D hp' (i+1)) ht
  refine ⟨hb,(hb.tsum_le_tsum (fun i => power_price D hp' (i+1)) ht).trans ?_⟩
  simp only [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one (by positivity) h]
  rw [inv_mul_le_iff₀ (by linarith : 0 < 1 - 16/(p:ℝ))]
  field_simp
  linarith
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Removal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
lemma localGrain_one : localGrain D ψ 1 = 1 := by
  simp [localGrain,grain_eq D one_ne_zero,(coeff_mul D).map_one]
lemma local_tail (hp' : p.Prime) (hp : 32 ≤ p) (B : Residual.Smooth p → ℂ)
    (hC : 0 ≤ C) (hb : ∀ s, ‖B s‖ ≤ C)
    (hs : HasSum (fun s : Residual.Smooth p => localGrain D ψ s.val * B s) Z) :
    ‖Z - B (smoothPrime hp' 0)‖ ≤ (32/(p:ℝ))*C := by
  have he : HasSum (fun j => localGrain D ψ (p^j) * B (smoothPrime hp' j)) Z :=
    (smoothPrime hp').hasSum_iff.mpr hs
  rw [← hasSum_nat_add_iff' 1,sum_range_one,pow_zero,localGrain_one,one_mul] at he
  obtain ⟨hg,ht⟩ := geometric_price D hp' hp
  rw [← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  refine (he.summable.norm.tsum_le_tsum ?_ (hg.mul_right C)).trans ?_
  · intro j
    rw [norm_mul]
    exact mul_le_mul (localGrain_le _ _ _) (hb _) (norm_nonneg _) (grain_nn _ _)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right ht hC
lemma clean_mono (hb : b ∣ l) (x : ℝ) (n : ℕ) :
    cleanTerm D l x n ≤ cleanTerm D b x n := by
  by_cases h : n.Coprime l
  · rw [cleanTerm,cleanTerm,ite_eq_left h,ite_eq_left (h.of_dvd_right hb)]
  rw [cleanTerm,ite_eq_right h]
  exact clean_nn _ _ _ _
lemma positive_mono (hb : b ∣ l) (x : ℝ) :
    positiveAt D l x ≤ positiveAt D b x :=
  (clean_sum _ _ _).tsum_le_tsum (clean_mono D hb x) (clean_sum _ _ _)
lemma limits_mono [NeZero b] [NeZero l] (hi : Select.Suitable D b) (hb : b ∣ l) :
    positiveLimit D l ≤ positiveLimit D b :=
  le_of_tendsto_of_tendsto (positive_limit D (hi.enlarged D hb)) (positive_limit D hi)
    (.of_forall (positive_mono D hb))
lemma remove_center (b : ℕ) (hg : GaussianBound D b C) (hp' : p.Prime) (hp : 32 ≤ p) (x : ℝ) :
    positiveAt D b x - positiveAt D (p*b) x ≤ (32/(p:ℝ))*C := by
  let _ : NeZero p := ⟨hp'.ne_zero⟩
  have hs := mass_factor D (1 : DirichletCharacter ℂ b) p x
  rw [show inflated p (1 : DirichletCharacter ℂ b) = 1 from map_one _] at hs
  have hh := local_tail D (1 : DirichletCharacter ℂ b) hp' hp _ hg.1 (fun s => by
    rw [positive_norm]
    exact (positive_mono D (dvd_mul_left b p) _).trans (hg.2 _)) hs
  have h0 : (smoothPrime hp' 0).val = 1 := pow_zero _
  rw [h0,Nat.cast_one,Real.log_one,sub_zero] at hh
  rw [← positive_norm D b,← positive_norm D (p*b)]
  exact (norm_sub_norm_le _ _).trans hh
lemma remove_limit [NeZero b] (hi : Select.Suitable D b) (hp' : p.Prime) (hp : 32 ≤ p) :
    positiveLimit D b - positiveLimit D (p*b) ≤ (32/(p:ℝ))*positiveLimit D b := by
  let _ : NeZero p := ⟨hp'.ne_zero⟩
  have hs := limiting_factor D (1 : DirichletCharacter ℂ b) hi p
  rw [show inflated p (1 : DirichletCharacter ℂ b) = 1 from map_one _] at hs
  have hb := (localGrain_sum D (1 : DirichletCharacter ℂ b) p).hasSum.mul_right
    (limitAt D (1 : DirichletCharacter ℂ (p*b)))
  have hh := local_tail D (1 : DirichletCharacter ℂ b) hp' hp (fun _ =>
    limitAt D (1 : DirichletCharacter ℂ (p*b))) (pos_limit_pos D hi).le
    (fun _ => limits_mono D hi (dvd_mul_left b p)) hb
  refine (norm_sub_norm_le _ _).trans ?_
  rw [hs]
  exact hh
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Damage
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
def damage (b M : ℕ) (x : ℝ) (d : ℕ) :=
  if M < d ∧ d.Prime then positiveAt D b x - positiveAt D (d*b) x else 0
def lateDamage (b M d : ℕ) :=
  if M < d ∧ d.Prime then positiveLimit D b - positiveLimit D (d*b) else 0
lemma damage_nn (b M : ℕ) (x : ℝ) (d : ℕ) : 0 ≤ damage D b M x d :=
  ite_nonneg (sub_nonneg.mpr (positive_mono D (dvd_mul_left _ _) x)) le_rfl
lemma phi_price (hd : M < d) (hC : 0 ≤ C) :
    32 / (d:ℝ) * C ≤ (32*C) * penaltyAt M d := by
  have h : 0 < d := by omega
  have hp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr h
  rw [penaltyAt,ite_eq_left hd,div_eq_mul_inv,mul_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [one_div] using one_div_le_one_div_of_le hp (Nat.cast_le.mpr (Nat.totient_le d))
lemma damage_bound (hg : GaussianBound D b C) (hM : 32 ≤ M) (x : ℝ) (d : ℕ) :
    damage D b M x d ≤ (32*C)*penaltyAt M d := by
  rw [damage]
  have hn := hg.1
  split
  next h => exact (remove_center D b hg h.2 (hM.trans h.1.le) x).trans (phi_price h.1 hn)
  exact mul_nonneg (by positivity) (penaltyAt_nn _ _)
lemma damage_sum (hg : GaussianBound D b C) (hM : 32 ≤ M) (x : ℝ) :
    Summable (fun d => damage D b M x d / d) := by
  refine Summable.of_nonneg_of_le (fun d => div_nonneg (damage_nn _ _ _ _ _) (by positivity))
    (fun d => ?_) ((penalty_sum M).mul_left (32*C))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (damage_bound D hg hM x d) (by positivity)
lemma late_nn [NeZero b] (hi : Select.Suitable D b) (M d : ℕ) : 0 ≤ lateDamage D b M d := by
  rw [lateDamage]
  split
  next h =>
    let _ : NeZero d := ⟨h.2.ne_zero⟩
    exact sub_nonneg.mpr (limits_mono D hi (dvd_mul_left b d))
  exact le_rfl
lemma late_le [NeZero b] (hi : Select.Suitable D b) (hM : 32 ≤ M) (d : ℕ) :
    lateDamage D b M d ≤ (32*positiveLimit D b)*penaltyAt M d := by
  rw [lateDamage]
  have hn := pos_limit_pos D hi
  split
  next h => exact (remove_limit D hi h.2 (hM.trans h.1.le)).trans (phi_price h.1 hn.le)
  exact mul_nonneg (by positivity) (penaltyAt_nn _ _)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Late
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
def debit (b M : ℕ) (x : ℝ) := ∑' d : ℕ, damage D b M x d / d
def lateDebit (b M : ℕ) := ∑' d : ℕ, lateDamage D b M d / d
lemma lateDebit_bound [NeZero b] (hi : Select.Suitable D b) (hM : 32 ≤ M) :
    lateDebit D b M ≤ 32 * positiveLimit D b * shortage M := by
  have hb (d : ℕ) : lateDamage D b M d / d ≤ 32 * positiveLimit D b * (penaltyAt M d/d) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (late_le D hi hM d) (by positivity)
  have hs := (penalty_sum M).mul_left (32 * positiveLimit D b)
  have hm := Summable.of_nonneg_of_le (fun d => div_nonneg (late_nn D hi M d)
    (Nat.cast_nonneg _)) hb hs
  exact (hm.tsum_le_tsum hb hs).trans_eq (tsum_mul_left)
lemma damage_tends [NeZero b] (hi : Select.Suitable D b) (M d : ℕ) :
    Tendsto (fun x => damage D b M x d / d) atTop (𝓝 (lateDamage D b M d/d)) := by
  unfold damage lateDamage
  by_cases hd : M < d ∧ d.Prime
  · let _ : NeZero d := ⟨hd.2.ne_zero⟩
    simp only [ite_eq_left hd]
    exact ((positive_limit D hi).sub
      (positive_limit D (hi.enlarged D (dvd_mul_left b d)))).div_const _
  simp only [ite_eq_right hd]
  exact tendsto_const_nhds
lemma debit_tends [NeZero b] (hi : Select.Suitable D b) (hM : 32 ≤ M) :
    Tendsto (debit D b M) atTop (𝓝 (lateDebit D b M)) := by
  obtain ⟨C,hC⟩ := bounded_gaussian D hi
  refine tendsto_tsum_of_dominated_convergence ((penalty_sum M).mul_left (32*C))
    (damage_tends D hi M) (.of_forall fun x d => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (damage_nn D b M x d) (Nat.cast_nonneg _)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (damage_bound D hC hM x d) (by positivity)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Union
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
def chip (b M : ℕ) (x : ℝ) (d n : ℕ) :=
  if M < d ∧ d.Prime then cleanTerm D b x n - cleanTerm D (d*b) x n else 0
lemma chip_nn (b M : ℕ) (x : ℝ) (d n : ℕ) : 0 ≤ chip D b M x d n :=
  ite_nonneg (sub_nonneg.mpr (clean_mono D (dvd_mul_left _ _) x n)) le_rfl
lemma chip_sum (b M : ℕ) (x : ℝ) (d : ℕ) :
    HasSum (chip D b M x d) (damage D b M x d) := by
  unfold chip
  by_cases h : M < d ∧ d.Prime
  · simpa only [damage,ite_eq_left h,positiveAt] using
      ((clean_sum D b x).hasSum.sub (clean_sum D (d*b) x).hasSum)
  simp [damage,h]
lemma chip_le (hb : Covers b M) (hv : 0 < v) (x : ℝ) (n : ℕ) :
    ‖(if n.Coprime v then bead D ψ x n else 0) - bead D ψ x n‖ ≤
      ∑ d ∈ v.divisors, chip D b M x d n := by
  have hn : 0 ≤ ∑ d ∈ v.divisors, chip D b M x d n :=
    sum_nonneg fun d _ => chip_nn D b M x d n
  by_cases h : n.Coprime v
  · simpa only [ite_eq_left h,sub_self,norm_zero] using hn
  rw [ite_eq_right h,zero_sub,norm_neg,bead_norm]
  by_cases hu : n.Coprime b
  · obtain ⟨d,hd,hdn,hdv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hm : M < d := lt_of_not_ge fun hj => hd.not_dvd_one (by
      simpa [hu.gcd_eq_one] using Nat.dvd_gcd hdn (hb d hd.pos hj))
    have hc : ¬n.Coprime (d*b) :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨d,hd,hdn,dvd_mul_right _ _⟩
    refine le_trans ?_ (single_le_sum (f:=fun d => chip D b M x d n)
      (fun d _ => chip_nn _ _ _ _ _ _) (Nat.mem_divisors.mpr ⟨hdv,hv.ne'⟩))
    rw [chip,ite_eq_left ⟨hm,hd⟩,show cleanTerm D (d*b) x n = 0 by rw [cleanTerm,ite_eq_right hc],
      sub_zero]
  rw [cleanTerm,ite_eq_right hu]
  exact hn
lemma sieve_damage (hb : Covers b M) (hv : 0 < v) (x : ℝ) :
    ‖sieve D ψ v x - volumeAt D ψ x‖ ≤ ∑ d ∈ v.divisors, damage D b M x d := by
  have hs := (sieve_sum D ψ v x).hasSum.sub (bead_sum D ψ x).hasSum
  have ht := hasSum_sum (s:=v.divisors) fun d _ => chip_sum D b M x d
  exact le_of_tendsto_of_tendsto hs.norm ht (Eventually.of_forall fun S =>
    (norm_sum_le _ _).trans (sum_le_sum fun n _ => chip_le D ψ hb hv x n))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

end Ogp01AnglesTypicalProof
