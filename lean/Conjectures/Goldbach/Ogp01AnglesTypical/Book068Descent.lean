import Conjectures.Goldbach.Ogp01AnglesTypical.Book025Delta
import Conjectures.Goldbach.Ogp01AnglesTypical.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesTypical.Book053Residual
import Conjectures.Goldbach.Ogp01AnglesTypical.Book055Vector
import Conjectures.Goldbach.Ogp01AnglesTypical.Book067Trace
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Descent.Integrate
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
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (z₀ : ℍ)
open Scattering (multiplier multiplier_diff low_diff high_diff removed_diff recovered)
lemma recovered_edge (h₂ : 2 ∣ Q) (hw : w.re = 0) :
    Vertical w (recovered χ k j z₀) := by
  have hm := Tame.of_cont (w:=w) (multiplier_diff χ k j z₀ w).continuousAt
  have hk := known_edge χ k j h₂ hw
  have hh := Tame.of_cont (w:=w) (low_diff χ k j z₀ w).continuousAt
  have hd := Tame.of_cont (w:=w) (high_diff χ k j z₀ w).continuousAt
  have hr := Tame.of_cont (w:=w) (removed_diff Q w).continuousAt
  have hc : Tame w (fun s => 2*s - 1) := .of_cont (by fun_prop)
  have hu := (hc.mul ((hm.mul (hk.eval (Scattering.shear Q • z₀))).sub (hk.eval z₀))).add
    ((hm.sub (.const 1)).mul hr)
  exact ((Vertical.scalar hh).add (Vertical.product hu (trend_edge hw))).add (Vertical.product hd hk)
lemma integrate (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hw : w.re = 0) (G : SL) {H : ℂ → ℍ → ℂ} (hh : Vertical w H) :
    Tame w (fun s => ∫ τ in ModularGroup.fdo,
      weight f ψ k j s (G • τ) * H s (G • τ)) := by
  obtain ⟨D,hD,hd⟩ := control hf G 23
  obtain ⟨B,hB,hb⟩ := hh
  have hθ := Unary.Ctheta_nn
  refine ⟨D * Unary.Ctheta * B * volume.real ModularGroup.fdo,by positivity,?_⟩
  filter_upwards [hb,in_domain hw] with s hs hu
  apply norm_setIntegral_le_of_norm_le_const DM.fdo_fin
  intro τ hτ
  rw [norm_mul]
  have h₁ := weight_bound f ψ k hj hu (G • τ)
  refine (mul_le_mul h₁ (hs (G • τ)) (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd τ hτ) hθ) hB)
  exact le_of_eq (by ring)
lemma main_edge (h₂ : 2 ∣ Q) (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hw : w.re = 0) :
    Tame w (Scattering.whole χ z₀ f ψ k j) := by
  refine (Tame.sum univ (fun g : Label Q => Scattering.tile χ z₀ f ψ k j (lift g))
    (fun g _ => ?_)).div_const (mult Q)
  exact integrate hf ψ hj hw _ (recovered_edge χ z₀ h₂ hw)
lemma simple_edge (h₂ : 2 ∣ Q) (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hw : w.re = 0) (hn : χ^2 ≠ 1) :
    Tame w (whole χ f ψ k j) := by
  refine (Tame.sum univ (fun g : Label Q => tile χ f ψ k j (lift g))
    (fun g _ => ?_)).div_const (mult Q)
  unfold tile Fold.part
  exact integrate (H:=fun s τ => bridge χ k j τ s) hf ψ hj hw (lift g) (bridge_edge χ k j h₂ hw hn)
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.DivideArch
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
variable [NeZero Q] (χ : DirichletCharacter ℂ Q) (z₀ : ℍ)
open GLPrime.Eisen.Strip (archFactor gammaArg constant)
lemma arg_pos_edge (hk : 2 ≤ k) (j : ℕ) (hs : 0 ≤ s.re) : 0 < (gammaArg k j s).re := by
  rw [gammaArg,sub_re,one_re,Fold.ell_re,Fold.beta]
  linarith [Nat.cast_nonneg (α:=ℝ) j,show (2:ℝ) ≤ k by exact_mod_cast hk]
lemma arch_ne_edge (hk : 2 ≤ k) (j : ℕ) (hs : 0 ≤ s.re) : archFactor k j s ≠ 0 := by
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hn))
    (Gamma_ne_zero_of_re_pos (arg_pos_edge hk _ hs))) (mul_ne_zero two_ne_zero
      (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
lemma arch_diff_edge (hk : 2 ≤ k) (j : ℕ) (hs : 0 ≤ s.re) : DifferentiableAt ℂ (archFactor k j) s := by
  have hg : DifferentiableAt ℂ (gammaArg k j) s := by unfold gammaArg ell;fun_prop
  have ht := arg_pos_edge hk j hs
  have hh := differentiableAt_Gamma (gammaArg k j s) (by
    intro m he
    rw [he,neg_re,natCast_re] at ht
    linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact ((hg.neg.const_cpow (Or.inl hn)).mul (hh.comp s hg)).mul
    ((hg.neg.const_cpow (Or.inl (by norm_num : (4:ℂ) ≠ 0))).const_mul _)
lemma regular_edge (h₂ : 2 ∣ Q) (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hw : w.re = 0) :
    Tame w (Scattering.regular χ z₀ f ψ k j) := by
  let U := Scattering.whole χ z₀ f ψ k j
  have he : w ≠ 1/2 := by rintro rfl;norm_num at hw
  have hh := main_edge χ z₀ h₂ hf ψ hj hw
  have hg : Tame w (dslope U (1/2)) := by
    have ht : ContinuousAt (fun s : ℂ => s-1/2) w := by fun_prop
    apply ((hh.sub (Tame.const (U (1/2)))).div ht (sub_ne_zero.mpr he)).congr
    filter_upwards [(eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds] with s hs
    rw [dslope_of_ne _ hs,slope_def_field]
  exact hg.div ((arch_diff_edge hf.weight j hw.ge).continuousAt.const_mul (2:ℂ))
    (mul_ne_zero two_ne_zero (arch_ne_edge hf.weight j hw.ge))
lemma cont_edge (h₂ : 2 ∣ Q) (hf : OGP.Form N k ξ f) (ψ : DirichletCharacter ℂ M)
    (hj : j ≤ 1) (hw : w.re = 0) (hn : χ^2 ≠ 1) :
    Tame w (Strip.cont χ f ψ k j) :=
  (simple_edge χ h₂ hf ψ hj hw hn).div (arch_diff_edge hf.weight j hw.ge).continuousAt
    (arch_ne_edge hf.weight j hw.ge)
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Link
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
open Zag (large extra strip squareL)
open Adjoint (A mark)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open Scattering
lemma extra_ne_edge (heven : 2 ∣ Q) (s : ℂ) : extra χ s ≠ 0 := by
  unfold extra
  apply prod_ne_zero_iff.mpr
  intro p hp
  obtain ⟨ha,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hf : p ∣ Q := (ha.dvd_mul.mp (ha.dvd_of_dvd_pow hd)).elim
    (fun h => h.trans heven) id
  have hx : (χ^2) p = 0 :=
    MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p Q).mp
      (mt ha.coprime_iff_not_dvd.mp (not_not.mpr hf)))
  rw [hx,zero_mul,sub_zero]
  exact one_ne_zero
theorem linked_edge (heven : 2 ∣ Q) (hf : OGP.Form N k ξ f) (h : N ∣ Q) :
    ∃ U V : ℂ → ℂ, Linked (mark χ (A k f)) U V ∧ ∀ w : ℂ, w.re = 0 → Tame w U := by
  have hzq : 2 ∣ Zag.aux Q := heven.trans (Zag.aux_dvd _)
  by_cases hn : χ^2 = 1
  · let ψ := Zag.twist h ξ χ
    obtain ⟨j,hj,hp⟩ := Zag.parity ψ
    obtain ⟨z₀,hz,hw,hy⟩ := anchor hf hj hp
    have hc : Fold.Compatible ξ ψ (large χ) j := Zag.compatible h hj
    have hx : Point f ψ k j z₀ := ⟨hz,hw,hy⟩
    have he : large χ ^ 2 = 1 := by rw [large,← map_pow,hn,map_one]
    refine ⟨fun s => regular (large χ) z₀ f ψ k j s / extra χ s,det (large χ) k j z₀,
      ⟨det_diff _ _ _ _,fun _ hs => det_ne _ _ _ hz hs,fun w hu => ?_,fun w h₁ h₂ => ?_⟩,fun w ha => ?_⟩
    · exact (regular_diff _ _ hf ψ hj ⟨⟨hu.1,hu.2.1⟩,hu.2.2⟩).div (Zag.extra_diff χ _)
        (Zag.extra_ne χ hu.1)
    · dsimp only
      rw [regular_eq hc hf hp hx he h₁ h₂,← square_eq χ hf h (by linarith : 2 < w.re),
        squareL,div_eq_iff (Zag.extra_ne χ (by linarith : 0 < w.re))]
      change det _ _ _ _ _ * (Rankin.L2 (large χ) w * LSeries (GLPrime.Eisen.Strip.seq k f (Zag.twist h ξ χ)) w) = _
      rw [Zag.matched,extra_of_right χ (by linarith : 1 < w.re)]
      ring
    exact (regular_edge (large χ) z₀ hzq hf ψ hj ha).div (Zag.extra_diff χ _).continuousAt
      (extra_ne_edge χ heven _)
  refine ⟨Zag.core χ k f h ξ,fun _ => 1,⟨differentiable_const _,fun _ _ => one_ne_zero,
    fun _ hs => Zag.core_diff χ k f hf h hn hs,fun s h₁ h₂ => ?_⟩,fun w ha => ?_⟩
  · rw [one_mul,Zag.core_eq χ k f hf h hn (by linarith : 3 < s.re) h₂,
      square_eq χ hf h (by linarith : 2 < s.re)]
  exact (cont_edge (large χ) hzq hf (Zag.twist h ξ χ) (Zag.parity _).choose_spec.1 ha
    (Zag.large_nonquad hn)).div (Zag.extra_diff χ _).continuousAt (extra_ne_edge χ heven _)
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Main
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
open Zag (large extra strip squareL)
open Adjoint (A mark)
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open Scattering
theorem bounded_edge (heven : 2 ∣ Q) (hf : OGP.Form N k ξ f) (h : N ∣ Q)
    {F : ℂ → ℂ} (hF : Residual.regular F)
    (eF : ∀ s : ℂ, 1 < s.re → F s = LSeries (mark χ (A k f)) s) (hw : w.re = 0) :
    Tame w F := by
  obtain ⟨U,V,hU,hu⟩ := linked_edge χ heven hf h
  have he : Set.EqOn U (V * F) strip := by
    apply Zag.identity
    · exact fun s hs => (hU.2.2.1 s hs).differentiableWithinAt
    · exact fun s hs => ((hU.1 s).mul (hF s hs.1)).differentiableWithinAt
    intro s hs hs'
    have hs₁ : 1 < s.re := by linarith
    rw [Pi.mul_apply,eF s hs₁,hU.over (fun t ht => Adjoint.A_sum χ k f hf ht)
      (show s ∈ overlap from ⟨hs₁,hs'⟩)]
  have hv := hU.2.1 w (by linarith)
  refine ((hu w hw).div (hU.1 w).continuousAt hv).congr ?_
  have h₀ : ∀ᶠ s in right w, V s ≠ 0 :=
    ((hU.1 w).continuousAt.eventually_ne hv).filter_mono nhdsWithin_le_nhds
  filter_upwards [in_domain hw,h₀] with s hs ht
  have h₁ : s ∈ strip := ⟨hs.1.1,hs.1.2,hs.2⟩
  rw [he h₁,Pi.mul_apply,mul_div_cancel_left₀ _ ht]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Removable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {F G J : ℂ → ℂ}
lemma approach (hw : w.re = 0) : (right w).NeBot := by
  refine nhdsWithin_neBot.mpr ?_
  intro A ha
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨w+(r/2:ℝ),he ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ r/2 by positivity)]
    exact half_lt_self hr
  simp [hw,hr]
lemma edge_nonnegative (hw : w.re = 0) (h : Tame w F) : 0 ≤ meromorphicOrderAt F w := by
  have : (right w).NeBot := approach hw
  obtain ⟨C,_,hb⟩ := h
  by_contra! hn
  have he := tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hn)
  have hd : right w ≤ 𝓝[≠] w := by
    refine nhdsWithin_mono _ (fun z hz h => ?_)
    change z = w at h
    subst z
    exact (ne_of_gt (show 0 < w.re from hz)) hw
  obtain ⟨z,hz,ht⟩ := (hb.and ((he.eventually (eventually_gt_atTop C)).filter_mono hd)).exists
  exact (not_lt_of_ge hz) ht
lemma without_poles (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hn : ∀ s : ℂ, s.re ≠ 0 → G s ≠ 0)
    (hb : ∀ s : ℂ, s.re = 0 → Tame s (F/G)) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ s, F s = G s * H s := by
  let H := toMeromorphicNFOn (F/G) Set.univ
  have hm : MeromorphicOn (F/G) Set.univ := fun z _ =>
    (hF.analyticAt z).meromorphicAt.div (hG.analyticAt z).meromorphicAt
  have hH (z : ℂ) : AnalyticAt ℂ H z := by
    refine ((meromorphicNFOn_toMeromorphicNFOn (F/G) Set.univ (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt).mp ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hm (Set.mem_univ z)]
    by_cases ht : z.re = 0
    · exact edge_nonnegative ht (hb _ ht)
    exact ((hF.analyticAt z).div (hG.analyticAt z) (hn z ht)).meromorphicOrderAt_nonneg
  have hd : Differentiable ℂ H := fun s => (hH s).differentiableAt
  refine ⟨H,hd,?_⟩
  have he : F = G * H := by
    apply (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      ((hG.mul hd).differentiableOn.analyticOnNhd isOpen_univ) (z₀:=(1:ℂ))
    have hh := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (1:ℂ))
    have h₁ := hn 1 (by simp)
    have hv := ((hH 1).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ((hF.analyticAt 1).div (hG.analyticAt 1) h₁).meromorphicNFAt).mp hh
    filter_upwards [hv,(hG 1).continuousAt.eventually_ne h₁] with z hz ht
    rw [Pi.mul_apply,hz,Pi.div_apply,mul_div_cancel₀ _ ht]
  exact fun z => congrFun he z
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Loss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Residual Rankin
open Complex
variable {F G J : ℂ → ℂ}
  {f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  [NeZero Q] (χ : DirichletCharacter ℂ Q)
omit [NeZero Q] in
lemma loss_unit (hp : p.Prime) (hu : IsUnit (p:ZMod Q)) (s : ℂ) :
    ‖χ p * (p:ℂ)^(-s)‖ = (p:ℝ)^(-s.re) := by
  have hx : ‖χ p‖ = 1 := χ.unit_norm_eq_one hu.unit
  rw [norm_mul,hx,one_mul,norm_natCast_cpow_of_pos hp.pos,neg_re]
omit [NeZero Q] in
lemma loss_valid (hs : s.re ≠ 0) (P : ℕ) : losses P χ s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  by_cases hu : IsUnit (p:ZMod Q)
  · have hh : (1:ℝ) < p := by exact_mod_cast hp'.one_lt
    apply sub_ne_zero.mpr
    apply ne_of_apply_ne norm
    rw [norm_one,loss_unit χ hp' hu s]
    rcases hs.lt_or_gt with h|h
    · exact ne_of_lt (Real.one_lt_rpow hh (by linarith))
    exact ne_of_gt (Real.rpow_lt_one_of_one_lt_of_neg hh (by linarith))
  rw [MulChar.map_nonunit _ hu,zero_mul,sub_zero]
  exact one_ne_zero
omit [NeZero Q] in
lemma loss_lower (hs : s.re ≤ -1/2) (hp : p.Prime) :
    1/4 ≤ ‖1 - χ p * (p:ℂ)^(-s)‖ := by
  by_cases hu : IsUnit (p:ZMod Q)
  · rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one,loss_unit χ hp hu s]
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hh : (2:ℝ)^(1/2:ℝ) ≤ (p:ℝ)^(-s.re) :=
      (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) h (by norm_num : (0:ℝ) ≤ 1/2)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    rw [← Real.sqrt_eq_rpow] at hh
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  rw [MulChar.map_nonunit _ hu,zero_mul,sub_zero,norm_one]
  norm_num
omit [NeZero Q] in
lemma losses_inv (hs : s.re ≤ -1/2) (hP : 0 < P) :
    ‖(losses P χ s)⁻¹‖ ≤ 256*(P:ℝ) := by
  rw [losses,← prod_inv_distrib,norm_prod]
  have hx := Shim.prodK (by norm_num : (1:ℝ) ≤ 4) hP
  norm_num at hx
  refine le_trans (prod_le_prod₀ (g:=fun _ => (4:ℝ)) (fun _ _ => norm_nonneg _) ?_) ?_
  · intro p hp
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) (loss_lower χ hs (Nat.prime_of_mem_primeFactors hp))).trans_eq
      (by norm_num)
  simpa using hx
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Order
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Rankin Residual
open GLPrime.Smooth GLPrime.Smooth.Edge
open Complex
variable {F G H : ℂ → ℂ}
theorem prod_growth {ι : Type} (S : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i, Growth (g i)) : Growth (fun s => ∏ i ∈ S, g i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,?_⟩
    simp
  | @insert i S hi ih =>
    simpa only [prod_insert hi] using (hg i).mul ih
theorem inv_gamma_order (n : ℕ) :
    Growth (fun s : ℂ => (Gammaℝ (s+n/2))⁻¹) := by
  refine ⟨4*(1+(n:ℝ))^2,by positivity,fun s => (Shim08.gammaR_estimate _).trans ?_⟩
  have hn := norm_add_le s ((n:ℂ)/2)
  rw [norm_div,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num] at hn
  have hb : 1+‖s+n/2‖ ≤ (1+(n:ℝ))*(1+‖s‖) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (norm_nonneg s)]
  rw [Real.exp_le_exp,mul_assoc,← mul_pow]
  gcongr
theorem inv_factor_order {d : ℕ} (a : Fin d → ℕ) :
    Growth (fun z => (factor a z)⁻¹) := by
  simpa only [Edge.factor,prod_inv_distrib] using
    prod_growth univ (fun i (z : ℂ) => (Gammaℝ (z+a i/2))⁻¹)
      (fun i => inv_gamma_order _)
lemma translate_growth (h : Growth F) (a : ℂ) : Growth (fun s => F (s+a)) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B*(1+‖a‖)^2,by positivity,fun z => (h _).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [mul_assoc,← mul_pow]
  gcongr
  nlinarith [norm_add_le z a,norm_nonneg z,norm_nonneg a]
lemma quotient_growth (h : Growth F) (hg : Growth G) (hf : Differentiable ℂ F)
    (dg : Differentiable ℂ G) (dh : Differentiable ℂ H) (hn : G 1 ≠ 0)
    (he : ∀ z, F z = G z * H z) : Growth H := by
  have hh := (translate_growth h 1).quotient (translate_growth hg 1)
    (H:=fun s => G (s+1)) (G:=fun s => H (s+1))
    (hf.comp (differentiable_id.add_const 1)) (dg.comp (differentiable_id.add_const 1))
    (dh.comp (differentiable_id.add_const 1)) (by simp [hn]) (fun z => he _)
  simpa using translate_growth hh (-1)
lemma loss_order (P : ℕ) (χ : DirichletCharacter ℂ Q) : Growth (losses P χ) := by
  classical
  suffices ∀ S : Finset ℕ, S ⊆ P.primeFactors →
      Growth (fun s => ∏ p ∈ S, (1 - χ p * (p:ℂ)^(-s))) from this _ Subset.rfl
  intro S h
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty];exact growth_const _
  | @insert p S hp ih =>
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors (insert_subset_iff.mp h).1).ne_zero⟩
    have ht := Zag.modulus_order p (fun s => -s) 1 zero_le_one (by
      intro s
      rw [neg_re]
      nlinarith [neg_le_abs s.re,abs_re_le_norm s,norm_nonneg s])
    simp only [prod_insert hp,sub_eq_add_neg,← neg_mul]
    exact ((growth_const _).add ((growth_const _).mul ht)).mul
      (by simpa only [sub_eq_add_neg,← neg_mul] using ih (insert_subset_iff.mp h).2)
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Strengthen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Residual
section
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
variable {a₀ b₀ : ℕ → ℂ} {J : ℂ → ℂ} {η : ℂ} {d₀ : ℝ} {c : Bool}
structure Extended (k : ℕ) (c : Bool) (d : ℝ) (w : ℂ) (a b : ℕ → ℂ) (J : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ J
  grow : Growth J
  right : ∀ z : ℂ, 1 < z.re → J z = LSeries a z
  left : ∀ z : ℂ, z.re = 1 →
    J (1/2-z) = dual (transform (params k c)) d w z * LSeries b (1/2+z)
omit [NeZero Q] in
lemma extend_balance (h : ready χ X U k L (LSeries b₀) J η)
    (he : ∀ s : ℂ, 1 < s.re → L s = LSeries a₀ s) :
    ∃ W, Extended k (parity χ) (Residual.cost X U Q) (η * ↑(Real.exp (Real.log U / 2))) a₀ b₀ W := by
  obtain ⟨hd,hg,_,h₁,h₂⟩ := h
  let W := fun s => ordinary (-(rate X U Q)) s * J s * (factor (params k (parity χ)) s)⁻¹
  refine ⟨W,((ordinary_diff _).mul hd).mul (inv_factor_diff _),?_,fun z hz => ?_,fun z hz => ?_⟩
  · exact ((ordinary_growth _).mul hg).mul (inv_factor_order _)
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
    _ = _ := by rw [Residual.flip,ordinary];ring
end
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
theorem extended_eq (hc : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hN : N ∣ Q*q)
    (ht : Tiny h₁) (ha : α.IsPrimitive) (hQ : Q.Coprime q) (hv : Enabled Q M r)
    (h : Matches ψ M r k f h₀ α) (hm : Mirror k Q (M*r) α h₀ h₁) :
    ∃ (η : ℂ) (W : ℂ → ℂ), ‖η‖ = 1 ∧
      Extended k (archChoice α ψ) (Residual.cost ((Q*(M*r))^2) (M*r) (Q*ψ.conductor))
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
  obtain ⟨W,hW⟩ := extend_balance φ (a₀:=multiplier α M r • input α ψ k f) hV
    (fun s hs => by unfold T input; rw [LSeries_smul,he s hs])
  exact ⟨ω,W,hJ.2.2.1,hW⟩
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Entire
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Residual Rankin
open Complex
variable {F G J : ℂ → ℂ}
  {f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  [NeZero Q] (χ : DirichletCharacter ℂ Q)
open Adjoint (A mark)
variable [NeZero P] (β : DirichletCharacter ℂ P)
omit [NeZero P] in
lemma remove_losses (heven : 2 ∣ Q) (hf : OGP.Form N k ξ f) (hn : ¬HolShift.HasCM f)
    (h : N ∣ Q) (hg : Growth G) (hd : Differentiable ℂ G)
    (he : ∀ s : ℂ, 1 < s.re → G s = losses Q β s * LSeries (mark χ (A k f)) s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Growth F ∧
      (∀ s, G s = losses Q β s * F s) ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries (mark χ (A k f)) s := by
  obtain ⟨H,hH,hh⟩ := Scattering.all_twists χ hf hn h
  have ht (s : ℂ) (hs : 0 < s.re) : (G / losses Q β) s = H s := by
    have ht := agree (F:=G) (fun z _ => hd z) (H:=fun z => losses Q β z * H z)
      (fun z hz => (losses_diff _ _ z).mul (hH z hz)) (fun z hz => by rw [he z hz,hh z hz]) hs
    rw [Pi.div_apply,ht,mul_div_cancel_left₀ _ (loss_valid β hs.ne' Q)]
  have hb (s : ℂ) (hs : s.re = 0) : Tame s (G / losses Q β) :=
    (bounded_edge χ heven hf h hH hh hs).congr
      ((show ∀ᶠ z in right s, 0 < z.re from self_mem_nhdsWithin).mono fun _ hz => (ht _ hz).symm)
  obtain ⟨W,hW,hw⟩ := without_poles hd (losses_diff Q β) (fun _ hz => loss_valid β hz Q) hb
  refine ⟨W,hW,quotient_growth hg (loss_order _ _) hd (losses_diff _ _) hW
    (loss_valid β (by simp : (1:ℂ).re ≠ 0) _) hw,hw,fun s hs => ?_⟩
  exact mul_left_cancel₀ (loss_valid β (by linarith : s.re ≠ 0) Q) ((hw s).symm.trans (he s hs))
theorem extend (heven : 2 ∣ Q) (hf : OGP.Form N k ξ f) (hn : ¬HolShift.HasCM f)
    (h : N ∣ Q) (l : P ∣ Q) (hl : β.changeLevel l = χ)
    (hg : Growth G) (hd : Differentiable ℂ G) {a : ℂ} (ha : a ≠ 0)
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries (a • reduced χ β k f) s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Growth F ∧
      (∀ s, G s / a = losses Q β s * F s) ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries (mark χ (A k f)) s := by
  subst χ
  refine remove_losses _ β heven hf hn h (hg.scale a) (hd.div_const _) ?_
  intro s hs
  rw [he _ hs,LSeries_smul,reduced_poly l _ hf hs,mul_div_cancel_left₀ _ ha]
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Reverse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open Residual
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
abbrev trivialMark : DirichletCharacter ℂ 1 := 1
abbrev big (q : ℕ) := q^3*2
def reverse (k : ℕ) (f : ℕ → ℂ) :=
  let ρ := (ψ.changeLevel (dvd_pow_self _ (by decide : 3 ≠ 0)))^2
  let h := Nat.coprime_one_left (big q)
  General.seq h k (waveFun f) (waveFun (DM.twist f ψ))
    (General.dual (ZMod.unitOfCoprime 1 h) (pickTest ρ 2))
def Chosen (k : ℕ) (f : ℕ → ℂ) :=
  Tiny (reverse ψ k f) ∧ ∃ a : ℕ → ℂ,
    Mirror k 1 (big q) trivialMark a (reverse ψ k f) ∧
    Matches ψ (q^3) 2 k f a trivialMark
lemma enabled (hq : 1 < q) : Enabled 1 (q^3) 2 :=
  Or.inr ⟨rfl,one_lt_pow₀ hq (by decide),rfl⟩
lemma chosen_aux {K : ℕ} {ξ₀ : DirichletCharacter ℂ 1} {ν₀ : DirichletCharacter ℂ K}
    (hf : Form (1*K) k (combine (ξ₀,ν₀)) f) (hK : K ∣ q) (hq : 1 < q) : Chosen ψ k f := by
  have hM : K*q^2 ∣ q^3 := by
    rw [show q^3 = q*q^2 by ring]
    exact mul_dvd_mul_right hK _
  have hu := Nat.coprime_one_left (q^3)
  have hv := Nat.coprime_one_left (q^3*2)
  have hh := enabled hq
  have h₁ := left_source (dvd_trans (dvd_mul_right _ _) hM) hu hf
  have h₂ := right_source ψ hM hu hf
  let d : q ∣ q^3 := dvd_pow_self _ (by decide : 3 ≠ 0)
  let ρ := (ψ.changeLevel d)^2
  let u := ZMod.unitOfCoprime 1 hv
  refine ⟨tiny_seq hv (General.dual u (pickTest ρ 2)) (h₁.input 2) (h₂.input 2),?_,?_,?_⟩
  · exact General.seq hv k (waveFun f) (waveFun (DM.twist f ψ)) (pickTest ρ 2)
  · exact mirror hv (dvd_refl _) hv trivialMark (pickTest ρ 2)
      (h₁.input 2) (h₂.input 2) isPrimitive_one_level_one (by simp)
      (pick_zero ρ hh) (pick_dual_zero ρ hh _)
  exact fun s hs => picked trivialMark ψ d hv h₁ h₂ (dvd_refl _) hh hs
lemma chosen (hf : Form N k ξ f) (hd : N ∣ q) (hq : 1 < q) : Chosen ψ k f := by
  obtain ⟨K,hK⟩ : ∃ K, N = 1*K := ⟨N,(one_mul _).symm⟩
  subst N
  have hK : 0 < K := by simpa using hf.level
  let _ : NeZero K := ⟨hK.ne'⟩
  obtain ⟨⟨ξ₀,ν₀⟩,rfl⟩ := (combine_bijective (Nat.coprime_one_left K)).surjective ξ
  exact chosen_aux ψ hf (by simpa using hd) hq
end GLPrime.Eisen.LocalDescent
end
end

-- Descent.Adjoint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open Residual
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
def correction (s : ℂ) :=
  losses (1*q) (combine (trivialMark,ψ.primitiveCharacter)) s
def scalar (q : ℕ) [NeZero q] := multiplier trivialMark (q^3) 2
def root (q : ℕ) (η : ℂ) := η * ↑(Real.exp (Real.log (big q:ℕ) / 2))
def dualSeq (k : ℕ) (f : ℕ → ℂ) := tw trivialMark⁻¹ (rev ψ 2 (reverse ψ k f))
structure ReflectedSeries (k : ℕ) (f : ℕ → ℂ) (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  grow : Growth F
  right : ∀ s : ℂ, 1 < s.re → F s = LSeries (mark ψ (A k f)) s
  left : ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ z : ℂ, z.re = 1 →
    scalar q * (correction ψ (1/2-z) * F (1/2-z)) =
      Smoothed.dual (transform (params k (archChoice trivialMark ψ)))
        (3*Real.log 1 + 3*Real.log (big q:ℕ) - Real.log ψ.conductor)
        (root q η) z * LSeries (dualSeq ψ k f) (1/2+z)
lemma scalar_lower (q : ℕ) [NeZero q] : 1 ≤ ‖scalar q‖ := by
  rw [scalar,mult_norm _ (Nat.coprime_one_left _)]
  exact_mod_cast width_pos (q^3) 2
theorem adjoint (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f)
    (heven : 2 ∣ q) (hd : N ∣ q) : ∃ F, ReflectedSeries ψ k f F := by
  have hq : 1 < q := Nat.le_of_dvd (NeZero.pos _) heven
  have hN : N ∣ 1*q := by simpa using hd
  obtain ⟨hb,a,hm,h⟩ := chosen ψ hf hd hq
  obtain ⟨η,W,hη,hW⟩ := extended_eq hf hn hN hb isPrimitive_one_level_one
    (Nat.coprime_one_left q) (enabled hq) h hm
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  rw [exact_cost] at hW
  have h₁ : scalar q ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (scalar_lower q)))
  obtain ⟨F,hF,hg,he,hr⟩ := extend _ _ (by simpa using heven : 2 ∣ 1*q) hf hn hN _
    (combine_level trivialMark ψ) hW.grow hW.diff h₁ hW.right
  have hs : mark (combine (trivialMark,ψ)) (A k f) = mark ψ (A k f) := by
    funext n
    rw [mark,mark,combine_nat,RealTwist.one_at,one_mul]
  refine ⟨F,hF,hg,fun s hz => by rw [hr s hz,hs],η,hη,fun z hz => ?_⟩
  rw [correction,← he,mul_div_cancel₀ _ h₁]
  exact hW.left z hz
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Petersson
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
def controlled (k : ℕ) (f : ℕ → ℂ) (B : ℝ) :=
  ∀ z : ℂ, 0 < z.im → ‖series f z‖ * z.im ^ ((k:ℝ)/2) ≤ B
lemma controlled.large (h : controlled k f B) (hl : B ≤ C) : controlled k f C :=
  fun z hz => (h z hz).trans hl
lemma controlled.cusp [NeZero M] [NeZero N] (h : controlled k f B)
    (hN : N.Coprime M) (hi : Input M k ξ (waveFun f)) (G : Label M) :
    controlled k (atCusp hN k (waveFun f) G) B := by
  intro z hz
  let τ : ℍ := ⟨z*M,by simpa using mul_pos hz (show (0:ℝ) < M from Nat.cast_pos.mpr (NeZero.pos M))⟩
  have he : (τ:ℂ)/M = z := mul_div_cancel_right₀ _
    (by exact_mod_cast NeZero.ne M : (M:ℂ) ≠ 0)
  have hh : z.im ≤ τ.im := by
    have h₁ : (1:ℝ) ≤ M := by exact_mod_cast NeZero.pos M
    change z.im ≤ (z*(M:ℂ)).im
    simp only [mul_im,natCast_im,natCast_re,mul_zero,zero_add]
    exact le_mul_of_one_le_right hz.le h₁
  have ha := hi.expansion hN G
  have hx : series (atCusp hN k (waveFun f) G) z = rep hN k (waveFun f) G τ := by
    rw [← ha.eq,onH,he]
  rw [hx]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le hh (by positivity : (0:ℝ) ≤ (k:ℝ)/2))
    (norm_nonneg _)).trans ?_
  rw [rep,weight_slash]
  exact h _ (UpperHalfPlane.im_pos _)
lemma controlled.avg (hc : controlled k f B) {y : ℝ} (hy : 0 < y) :
    ‖General.avg f f y‖ ≤ B^2/y^k := by
  have h x : ‖conj (series f ((x:ℝ)+(y:ℂ)*I)) * series f ((x:ℝ)+(y:ℂ)*I)‖ ≤ B^2/y^k := by
    have hx := hc ((x:ℝ)+(y:ℂ)*I) (by simpa using hy)
    simp only [add_im,ofReal_im,zero_add,mul_I_im,ofReal_re] at hx
    have ht := pow_le_pow_left₀ (by positivity) hx 2
    rw [mul_pow,← Real.rpow_mul_natCast hy.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast] at ht
    rw [norm_mul,norm_conj,← sq,le_div_iff₀ (by positivity)]
    exact ht
  simpa [General.avg] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (fun x _ => h x)
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Parseval
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
variable {S : Finset ℕ}
lemma controlled.raw (hf : Fourier f) (h : controlled k f B)
    (hm : 0 < m) (hs : ∀ n ∈ S, n ≤ m) :
    ∑ n ∈ S, ‖f n‖^2 ≤ B^2 / Real.exp (-(4*π)) * (m:ℝ)^k := by
  let y := (m:ℝ)⁻¹
  have hp : 0 < (m:ℝ) := by positivity
  have hy : 0 < y := by unfold y;positivity
  have hg := (cross_sum hf hf hy).map Complex.reCLM Complex.reCLM.continuous
  have hh : HasSum (fun n => ‖f n‖^2 * Real.exp (-(4*π*n*y))) (General.avg f f y).re := by
    refine hg.congr_fun fun n => ?_
    rw [Function.comp_apply,cross,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.reCLM_apply,Complex.ofReal_re]
    congr 2
    ring
  have hr := (re_le_norm (General.avg f f y)).trans (h.avg hy)
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),sum_mul]
  refine le_trans (b:=∑ n ∈ S, ‖f n‖^2 * Real.exp (-(4*π*n*y))) ?_
    (((hh.summable.sum_le_tsum S (fun n _ => by positivity)).trans_eq hh.tsum_eq).trans (hr.trans_eq (by simp [y])))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg ?_)) (sq_nonneg _)
  unfold y
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs i hi) (by positivity)
lemma controlled.band (hf : Fourier f) (h : controlled k f B)
    (hk : 2 ≤ k) (hm : 0 < m) (hs : ∀ n ∈ S, m ≤ n ∧ n ≤ 2*m) :
    ∑ n ∈ S, ‖normalized k f n‖^2 ≤ B^2 / Real.exp (-(4*π)) * 2^k * (m:ℝ) := by
  have hh := h.raw hf (show 0 < 2*m by positivity) (S:=S) (fun n hn => (hs n hn).2)
  have ht : 0 < (m:ℝ)^(k-1) := by positivity
  calc
    _ ≤ ∑ n ∈ S, ‖f n‖^2 / (m:ℝ)^(k-1) := by
      refine sum_le_sum fun n hn => ?_
      change wt k f n ≤ _
      rw [wt_eq hk]
      exact div_le_div_of_nonneg_left (sq_nonneg _) ht
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hs n hn).1) _)
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ ht]
      exact hh.trans_eq (by
        rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,
          show (m:ℝ)^k = m * (m:ℝ)^(k-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]]
        ring)
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Dyad
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
def summand (f : ℕ → ℂ) (n : ℕ) : ℝ := ‖LSeries.term f (3/2) n‖
def decay := (2:ℝ)^(-(1/2:ℝ))
lemma decay_lt : decay < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
def power (k : ℕ) (B : ℝ) := (B^2 / Real.exp (-(4*π)) * 2^k)*2
lemma power_nn (k : ℕ) (B : ℝ) : 0 ≤ power k B := by unfold power;positivity
lemma controlled.mixed (hf : Fourier f) (hg : Fourier g)
    (h : controlled k f B) (h' : controlled k g B) (hk : 2 ≤ k) (j : ℕ) :
    ∑ n ∈ Ico (2^j) (2^(j+1)), summand (scaled k f g) n ≤ power k B * decay^j := by
  let U := Ico (2^j:ℕ) (2^(j+1))
  have hU : ∀ n ∈ U, 2^j ≤ n ∧ n ≤ 2*2^j := by
    intro n hn
    rw [← pow_succ']
    exact ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le⟩
  have hm : 0 < (2:ℕ)^j := by positivity
  have hd : 0 < ((2:ℝ)^j)^(3/2:ℝ) := by positivity
  have hu := h.band hf hk hm hU
  have hv := h'.band hg hk hm hU
  let F := fun n => ‖normalized k f n‖^2
  let G := fun n => ‖normalized k g n‖^2
  calc
    _ ≤ ∑ n ∈ U, (F n+G n)/((2:ℝ)^j)^(3/2:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,_⟩ := hU n hn
      rw [summand,LSeries.norm_term_eq,ite_eq_right (hm.trans_le hl).ne',scaled,cross,norm_mul,
        norm_conj,div_ofNat_re,show (3:ℂ).re = 3 by norm_num]
      refine div_le_div₀ (by dsimp [F,G];positivity) ?_ hd ?_
      · dsimp [F,G]
        nlinarith [sq_nonneg (‖normalized k f n‖ - ‖normalized k g n‖)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl) (by norm_num)
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib]
      refine (div_le_div_of_nonneg_right (add_le_add hu hv) hd.le).trans_eq ?_
      push_cast
      rw [div_eq_iff hd.ne',decay,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_assoc (power k B),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),show (-(1/2:ℝ))*j+j*(3/2:ℝ)=j by ring,
        Real.rpow_natCast,power]
      ring
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
def OnLine (f : ℕ → ℂ) (B : ℝ) :=
   ∀ s : ℂ, s.re = 3/2 → ‖LSeries f s‖ ≤ B
lemma OnLine.relax (h : OnLine f A) (he : A ≤ B) : OnLine f B :=
  fun s hs => (h _ hs).trans he
lemma OnLine.of_partial (h : Tiny f) (hA : 0 ≤ A)
    (hh : ∀ S : Finset ℕ, ∑ i ∈ S, summand f i ≤ A) : OnLine f A := by
  intro s hs
  refine (norm_tsum_le_tsum_norm (h.sum (by linarith : 1 < s.re)).norm).trans ?_
  apply tsum_le_of_sum_le' hA
  intro S
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hh S)
  intro i _
  rw [summand,LSeries.norm_term_eq,LSeries.norm_term_eq,hs]
  norm_num
lemma partial_geo (h : ∀ j : ℕ,
    ∑ n ∈ Ico (2^j) (2^(j+1)), summand f n ≤ A * decay^j) (hA : 0 ≤ A)
    (S : Finset ℕ) : ∑ i ∈ S, summand f i ≤ A * (1-decay)⁻¹ := by
  have hs (m : ℕ) : ∑ n ∈ Ico 1 (2^m), summand f n ≤ A * ∑ j ∈ range m, decay^j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Ico_union_Ico_eq_Ico (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
        (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.le_succ m)),
        sum_union (Ico_disjoint_Ico_consecutive _ _ _),sum_range_succ,mul_add]
      exact add_le_add ih (h m)
  let m := S.sup id
  have hm : m < 2^m := Nat.lt_two_pow_self
  have he : ∑ i ∈ S, summand f i = ∑ i ∈ S.erase 0, summand f i := by
    symm
    by_cases hz : 0 ∈ S
    · rw [sum_erase_eq_sub hz]; simp [summand]
    rw [erase_eq_of_notMem hz]
  have hr : 0 ≤ decay := by unfold decay;positivity
  have ha := hasSum_geometric_of_lt_one hr decay_lt
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (t:=Ico 1 (2^m)) ?_
    (fun _ _ _ => norm_nonneg _)).trans ((hs m).trans (mul_le_mul_of_nonneg_left
      ((ha.summable.sum_le_tsum (range m) (fun _ _ => pow_nonneg hr _)).trans_eq ha.tsum_eq) hA))
  intro n hn
  obtain ⟨hp,hh⟩ := mem_erase.mp hn
  exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero hp,lt_of_le_of_lt (le_sup (f:=id) hh) hm⟩
lemma controlled.pair (hf : Fourier f) (hg : Fourier g) (ht : Tiny (scaled k f g))
    (h : controlled k f B) (h' : controlled k g B) (hk : 2 ≤ k) :
    OnLine (scaled k f g) (power k B * (1-decay)⁻¹) := by
  exact OnLine.of_partial ht (mul_nonneg (power_nn ..)
    (inv_nonneg.mpr (sub_nonneg.mpr decay_lt.le))) (partial_geo
      (h.mixed hf hg h' hk) (power_nn ..))
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Arithmetic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
def baseSum := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^(3/2:ℝ)
lemma baseSum_nn : 0 ≤ baseSum := tsum_nonneg fun _ => by positivity
lemma OnLine.constant (hB : 0 ≤ B) (h : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ B) :
    OnLine f (B*baseSum) := by
  intro s hs
  have ht := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)
  refine tsum_of_norm_bounded (ht.hasSum.mul_left B) ?_
  intro i
  rw [LSeries.norm_term_eq,hs,mul_one_div]
  split
  · positivity
  next hn => exact div_le_div_of_nonneg_right (h i (Nat.pos_of_ne_zero hn)) (by positivity)
lemma OnLine.conv (hf : Tiny f) (hg : Tiny g) (h : OnLine f A) (h' : OnLine g B) :
    OnLine (LSeries.convolution (f) (g)) (A * B) := by
  intro s hs
  have hm : 1 < s.re := by linarith
  rw [LSeries_convolution' (hf.sum hm) (hg.sum hm),norm_mul]
  exact mul_le_mul (h _ hs) (h' _ hs) (norm_nonneg _) ((norm_nonneg _).trans (h _ hs))
open Rankin (Cells hat)
variable [NeZero M] [NeZero r]
lemma rowNorm (ρ : DirichletCharacter ℂ M) (x : Cells M) : ‖rowTest ρ x‖ ≤ 1 := by
  rw [rowTest]
  split
  · exact ρ.norm_le_one _
  rw [norm_zero];norm_num
lemma cell_card (M : ℕ) [NeZero M] : Fintype.card (Cells M) = M^2 := by
  simp [Cells,Fintype.card_prod,ZMod.card,sq]
lemma sum_cells {F : Cells M → ℂ} (h : ∀ x, ‖F x‖ ≤ B) :
    ‖∑ x, F x‖ ≤ (M:ℝ)^2 * B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => h x).trans_eq ?_)
  rw [sum_const,card_univ,cell_card,nsmul_eq_mul,Nat.cast_pow]
lemma testBound (ρ : DirichletCharacter ℂ M) (x : Cells (M*r)) :
    ‖pickTest ρ r x‖ ≤ 1+((M*r:ℕ):ℝ)^2 := by
  rw [pickTest]
  split
  · exact (rowNorm _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [General.diff,pushed]
  refine (norm_sub_le _ _).trans (add_le_add (rowNorm _ _) ?_)
  rw [← mul_one (((M*r:ℕ):ℝ)^2)]
  refine sum_cells fun y => ?_
  split
  · exact rowNorm _ _
  rw [norm_zero];norm_num
lemma dualBound (ρ : DirichletCharacter ℂ M) (u : (ZMod (M*r))ˣ) (x : Cells (M*r)) :
    ‖General.dual u (pickTest ρ r) x‖ ≤ ((M*r:ℕ):ℝ)^2 * (1+((M*r:ℕ):ℝ)^2) := by
  rw [General.dual,norm_div,Complex.norm_natCast]
  refine (div_le_self (norm_nonneg _) (by exact_mod_cast NeZero.pos (M*r))).trans ?_
  rw [hat]
  apply sum_cells
  intro a
  rw [norm_mul,std_norm,one_mul]
  exact testBound _ _
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Cusp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
open Rankin (Cells)
variable [NeZero M] [NeZero N]
  {b₀ : Cells M → ℂ}
lemma labels (M : ℕ) [NeZero M] : Fintype.card (Label M) ≤ M^4 := by
  let v : Label M → Fin 2 → Fin 2 → ZMod M := fun A => A.val
  have hv : Function.Injective v := fun A B he => Subtype.ext (Subtype.ext he)
  refine (Fintype.card_le_of_injective _ hv).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_mul]
lemma cuspBound (hf : Input M k ξ (waveFun f)) (hg : Input M k ξ (waveFun g))
    (hk : 2 ≤ k) (hc : controlled k f B) (hd : controlled k g B)
    (hN : N.Coprime M) (H : Label M) :
    OnLine (component hN k (waveFun f) (waveFun g) H) (power k B * (1-decay)⁻¹) :=
  controlled.pair (hf.expansion hN H).summ (hg.expansion hN H).summ (component_tiny hN hf hg H)
    (hc.cusp hN hf H) (hd.cusp hN hg H) hk
lemma pieceBound (hf : Input M k ξ (waveFun f)) (hg : Input M k ξ (waveFun g))
    (hk : 2 ≤ k) (hc : controlled k f B) (hd : controlled k g B)
    (hN : N.Coprime M) (H : Label M) (hA : 0 ≤ A) (hb : ∀ x, ‖b₀ x‖ ≤ A) :
    OnLine (General.piece hN k (waveFun f) (waveFun g) b₀ H)
      ((A*baseSum)*(power k B * (1-decay)⁻¹)) := by
  refine OnLine.conv (row_tiny b₀ _) (component_tiny hN hf hg H) (OnLine.constant hA ?_)
    (cuspBound hf hg hk hc hd hN H)
  intro n _
  rw [rowSeq]
  split
  · exact hb _
  rw [norm_zero];exact hA
lemma unmark (α : DirichletCharacter ℂ 1) (f : ℕ → ℂ) : Rankin.tw α f = f := by
  funext n
  rw [Rankin.tw,RealTwist.one_at,one_mul]
lemma seqBound (hf : Input M k ξ (waveFun f)) (hg : Input M k ξ (waveFun g))
    (hk : 2 ≤ k) (hc : controlled k f B) (hd : controlled k g B)
    (hN : N.Coprime M) (hA : 0 ≤ A) (hb : ∀ x, ‖b₀ x‖ ≤ A) :
    OnLine (General.seq hN k (waveFun f) (waveFun g) b₀)
      ((M:ℝ)^(k-1) * ((M:ℝ)^4 * ((A*baseSum)*(power k B * (1-decay)⁻¹)))) := by
  intro s hs
  have ht := tiny_sum_L trivialMark (S:=univ)
    (fun G _ => tiny_piece hN b₀ hf hg G) (by linarith : 1 < s.re)
  simp only [unmark] at ht
  rw [General.seq,LSeries_smul,ht,norm_mul,norm_pow,norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun H _ =>
    pieceBound hf hg hk hc hd hN H hA hb s hs)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ]
  have := baseSum_nn
  have := power_nn k B
  have := sub_pos.mpr decay_lt
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast labels M) (by positivity)
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Back
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
open Rankin (Cells)
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
def backBound (k q : ℕ) (C : ℝ) :=
  let D := (big q:ℝ)
  D^(k-1) * (D^4 * ((D^2 * (1+D^2)*baseSum)*(power k ((q:ℝ)*C)*(1-decay)⁻¹)))
lemma back_aux {K : ℕ} {ξ₀ : DirichletCharacter ℂ 1} {ν₀ : DirichletCharacter ℂ K}
    (hf : Form (1*K) k (combine (ξ₀,ν₀)) f) (hK : K ∣ q) (hC : DM.Moderate k C (series f)) :
    OnLine (reverse ψ k f) (backBound k q C) := by
  have hM : K*q^2 ∣ q^3 := by
    rw [show q^3 = q*q^2 by ring]
    exact mul_dvd_mul_right hK _
  have hu := Nat.coprime_one_left (q^3)
  have hv := Nat.coprime_one_left (q^3*2)
  have h₁ := left_source (dvd_trans (dvd_mul_right _ _) hM) hu hf
  have h₂ := right_source ψ hM hu hf
  have he : controlled k f (q*C) := controlled.large hC.growth
    (le_mul_of_one_le_left hC.pos.le (by exact_mod_cast NeZero.pos q))
  have hf' : Fourier f := hf.summ
  have hg : controlled k (DM.twist f ψ) (q*C) := (hC.twist hf' ψ).growth
  unfold reverse backBound
  exact seqBound (h₁.input 2) (h₂.input 2) hf.weight he hg hv (by positivity) (dualBound _ _)
theorem back (hf : Form N k ξ f) (hd : N ∣ q) (hC : DM.Moderate k C (series f)) :
    OnLine (reverse ψ k f) (backBound k q C) := by
  obtain ⟨K,hK⟩ : ∃ K, N = 1*K := ⟨N,(one_mul _).symm⟩
  subst N
  have hK : 0 < K := by simpa using hf.level
  let _ : NeZero K := ⟨hK.ne'⟩
  obtain ⟨⟨ξ₀,ν₀⟩,rfl⟩ := (combine_bijective (Nat.coprime_one_left K)).surjective ξ
  exact back_aux ψ hf (by simpa using hd) hC
def backConstant (k : ℕ) (C : ℝ) :=
  2^(k-1)*(2^4*(2^2*(2*2^2)*baseSum*(power k C*(1-decay)⁻¹)))
def backDegree (k : ℕ) := 3*(k-1) + 26
lemma backConstant_nn (k : ℕ) (C : ℝ) : 0 ≤ backConstant k C := by
  have := baseSum_nn
  have := power_nn k C
  have := sub_pos.mpr decay_lt
  unfold backConstant
  positivity
lemma backBound_le (k q : ℕ) (C : ℝ) [NeZero q] :
    backBound k q C ≤ backConstant k C * (q:ℝ)^backDegree k := by
  have hm : (1:ℝ) ≤ big q := by exact_mod_cast NeZero.pos (big q)
  have he : 1+((big q):ℝ)^2 ≤ 2*((big q):ℝ)^2 := by nlinarith
  have := baseSum_nn
  have := power_nn k ((q:ℝ)*C)
  have := sub_pos.mpr decay_lt
  unfold backBound
  dsimp only
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity)) baseSum_nn) (by positivity))
      (by positivity)) (by positivity))
  unfold backConstant backDegree power big
  push_cast
  rw [mul_pow,pow_add,pow_mul]
  exact le_of_eq (by ring)
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
open Rankin (Cells)
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
open Rankin Residual
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (mark A)
open scoped ArithmeticFunction.Moebius
omit [NeZero q] in
lemma mu_bound : OnLine (tw ψ (fun v : ℕ => (μ v : ℂ))) baseSum := by
  rw [← one_mul baseSum]
  refine OnLine.constant zero_le_one fun n _ => ?_
  change ‖ψ n * (ArithmeticFunction.moebius n:ℂ)‖ ≤ 1
  rw [norm_mul,norm_intCast]
  exact (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n))
lemma ladder_bound : OnLine ladder baseSum := by
  rw [← one_mul baseSum]
  refine OnLine.constant zero_le_one fun n _ => ?_
  unfold ladder
  split <;> simp
lemma dual_bound (hf : Form N k ξ f) (hd : N ∣ q) (hq : 1 < q)
    (hC : DM.Moderate k C (series f)) :
    OnLine (dualSeq ψ k f) (backConstant k C * baseSum^2 * (q:ℝ)^backDegree k) := by
  have hr := (chosen ψ hf hd hq).1
  have hb := (back ψ hf hd hC).relax (backBound_le ..)
  have ha := OnLine.conv hr (mu_tiny.twist ψ.primitiveCharacter⁻¹) hb (mu_bound _)
  rw [dualSeq,unmark,rev,adjust,ite_eq_right (by decide : (2:ℕ) ≠ 1)]
  apply (OnLine.conv (remove_tiny _ hr) ladder_tiny ha ladder_bound).relax
  exact le_of_eq (by ring)
lemma exp_cost (q d : ℕ) [NeZero q] [NeZero d] :
    Real.exp (3*Real.log 1+3*Real.log (big q:ℕ) - Real.log d) ≤ ((big q):ℝ)^3 := by
  rw [Real.log_one,mul_zero,zero_add]
  have hd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast NeZero.pos d)
  have hq : (0:ℝ) < big q := Nat.cast_pos.mpr (NeZero.pos _)
  apply (Real.exp_le_exp.mpr (sub_le_self _ hd)).trans_eq
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hq]
lemma root_cost {η : ℂ} (hη : ‖η‖ = 1) (q : ℕ) [NeZero q] :
    ‖root q η‖ ≤ big q := by
  have hq : (1:ℝ) ≤ big q := by exact_mod_cast NeZero.pos (big q)
  have hp := Real.log_nonneg hq
  rw [root,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (Real.exp_le_exp.mpr (show Real.log (big q:ℕ)/2 ≤ Real.log (big q:ℕ) by
    linarith)).trans_eq (Real.exp_log (by linarith))
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Left
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
open Rankin (Cells)
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
open Rankin Residual
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (mark A)
open GLPrime.Smooth.Edge
variable {F : ℂ → ℂ}
lemma transform_uniform (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : Bool, PolyAt (transform (Adjoint.params k u)) D 3 1 := by
  obtain ⟨A,hA,ha⟩ := transform_growth _ (Adjoint.params_bound k true)
  obtain ⟨B,hB,hb⟩ := transform_growth _ (Adjoint.params_bound k false)
  refine ⟨A+B,by positivity,fun u z hz => ?_⟩
  cases u
  · exact (hb 1 (by simp) z hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))
  exact (ha 1 (by simp) z hz).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
lemma correction_strip (h : s.re = -(1/2:ℝ)) (w : ℂ) :
    ‖w‖ ≤ 256*(q:ℝ) * ‖scalar q * (correction ψ s * w)‖ := by
  have hc : correction ψ s ≠ 0 := loss_valid _ (by linarith) _
  have hd : ‖(correction ψ s)⁻¹‖ ≤ 256*(q:ℝ) := by
    simpa [correction] using losses_inv (combine (trivialMark,ψ.primitiveCharacter))
      (by linarith : s.re ≤ -1/2) (Nat.mul_pos (by decide : 0 < 1) (NeZero.pos q))
  conv_lhs => rw [← inv_mul_cancel_left₀ hc w,norm_mul]
  rw [norm_mul (scalar q)]
  exact mul_le_mul hd (le_mul_of_one_le_left (norm_nonneg _) (scalar_lower q)) (norm_nonneg _)
    (by positivity)
def leftConstant (k : ℕ) (C D : ℝ) :=
  256 * 2^4 * D * 2^3 * (backConstant k C * baseSum^2)
def leftDegree (k : ℕ) := backDegree k + 13
lemma reflected_left (hf : Form N k ξ f) (hd : N ∣ q) (hq : 1 < q)
    (hC : DM.Moderate k C (series f)) (hD : 0 ≤ D)
    (ht : ∀ u : Bool, PolyAt (transform (Adjoint.params k u)) D 3 1) (hF : ReflectedSeries ψ k f F)
    (s : ℂ) (hs : s.re = -(1/2:ℝ)) :
    ‖F s‖ ≤ leftConstant k C D * (q:ℝ)^leftDegree k * ‖s+2‖^3 := by
  obtain ⟨η,hη,he⟩ := hF.left
  let v := 1/2-s
  have hv : v.re = 1 := by simp [v,hs];norm_num
  have hm := he v hv
  rw [show 1/2-v = s by dsimp [v];ring] at hm
  apply (correction_strip ψ hs _).trans
  rw [hm,Smoothed.dual,norm_mul,norm_mul,norm_mul,norm_exp,re_ofReal_mul,hv,mul_one]
  have h₁ : 1+|v.im| ≤ 2 * ‖s+2‖ := by
    have hh := abs_im_le_norm (s+2)
    simp only [v,sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg]
    simp at hh
    linarith [slope_size hs.ge]
  have h₂ := (ht (archChoice trivialMark ψ) v hv).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3) hD)
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have h₃ := mul_le_mul (root_cost hη q) (exp_cost q ψ.conductor) (Real.exp_pos _).le (by positivity)
  have h₄ := dual_bound ψ hf hd hq hC _ (show (1/2+v).re = 3/2 by simp [hv];norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity)) h₄ (norm_nonneg _) (by positivity))
    (by positivity)) ?_
  unfold leftConstant leftDegree big
  push_cast
  rw [pow_add]
  exact le_of_eq (by ring)
end GLPrime.Eisen.LocalDescent
end
end

-- Height.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.LocalDescent
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open General
open GLPrime.Registry (onH weight_slash)
open scoped UpperHalfPlane MatrixGroups
open DM (Label Fourier)
variable {M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A B C D : ℝ} {ψ : DirichletCharacter ℂ q}
open Rankin (Cells)
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
open Rankin Residual
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (mark A)
open GLPrime.Smooth.Edge
variable {F : ℂ → ℂ}
lemma uniform_right (hf : Form N k ξ f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      OnLine (mark χ (Adjoint.A k f)) D := by
  have hh := Adjoint.A_sum trivialMark k f hf (by norm_num : 1 < (3/2:ℂ).re)
  refine ⟨∑' n, ‖LSeries.term (mark trivialMark (Adjoint.A k f)) (3/2) n‖,
    tsum_nonneg (fun n => norm_nonneg _),fun q χ z hz => ?_⟩
  apply tsum_of_norm_bounded hh.norm.hasSum
  intro n
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq,hz,show (3/2:ℂ).re = 3/2 by norm_num]
  split
  · exact le_rfl
  rw [mark,mark,RealTwist.one_at,mul_one,norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right
    (norm_nonneg _) (χ.norm_le_one _)) (by positivity)
theorem uniform_strip (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ∣ q → N ∣ q → ∃ F : ℂ → ℂ, ReflectedSeries χ k f F ∧
        ∀ z : ℂ, -(1/2:ℝ) ≤ z.re → z.re ≤ 3/2 →
          ‖F z‖ ≤ D * (q:ℝ)^leftDegree k * ‖z+2‖^3 := by
  obtain ⟨C,hC⟩ := DM.form_bound hf
  obtain ⟨D,hD,ht⟩ := transform_uniform k
  obtain ⟨B,hB,hb⟩ := uniform_right hf
  have ha : 0 ≤ leftConstant k C D := by
    unfold leftConstant
    have := backConstant_nn k C
    positivity
  refine ⟨leftConstant k C D + B,by positivity,fun q inst χ he hd => ?_⟩
  obtain ⟨F,hF⟩ := adjoint χ hf hn he hd
  have hq : 1 < q := Nat.le_of_dvd (NeZero.pos _) he
  refine ⟨F,hF,fun z hz hz' => Edge.maximum hF.diff ?_ 3 ?_ ?_ hz hz'⟩
  · obtain ⟨V,hV,hv⟩ := hF.grow
    exact ⟨V,2,hV,hv⟩
  · intro s hs
    apply (reflected_left χ hf hd hq hC hD ht hF s hs).trans
    gcongr
    exact le_add_of_nonneg_right hB
  intro s hs
  rw [hF.right s (by linarith)]
  apply (hb q χ s hs).trans
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  exact (le_add_of_nonneg_left ha).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (slope_size (by linarith)))))
end GLPrime.Eisen.LocalDescent
end
end

-- Additive.Extend
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Additive
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex OGP Periodic
variable {B M : ℕ} {f g : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {A C D E R T K : ℝ} {F G : ℂ → ℂ}
structure Fits (f : ℕ → ℂ) (C : ℝ) (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  right : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term f s) (F s)
  cost : ∀ z : ℂ, -(1/2) ≤ z.re → z.re ≤ 3/2 → ‖F z‖ ≤ C * ‖z+2‖^3
def Extend (f : ℕ → ℂ) (C : ℝ) := ∃ F, Fits f C F
lemma Extend.relax (h : Extend f C) (he : C ≤ D) : Extend f D := by
  obtain ⟨F,h⟩ := h
  exact ⟨F,h.diff,h.right,fun z hz h' => (h.cost _ hz h').trans
    (mul_le_mul_of_nonneg_right he (by positivity))⟩
lemma Extend.congr (h : Extend f C) (he : ∀ n : ℕ, 0 < n → f n = g n) : Extend g C := by
  obtain ⟨F,h⟩ := h
  refine ⟨F,h.diff,fun s hs => (h.right s hs).congr_fun ?_,h.cost⟩
  exact LSeries.term_congr (fun {n} hn => (he n (Nat.pos_of_ne_zero hn)).symm) s
lemma Extend.add (h : Extend f C) (hg : Extend g D) : Extend (fun n => f n + g n) (C+D) := by
  obtain ⟨F,h⟩ := h
  obtain ⟨G,hg⟩ := hg
  refine ⟨fun s => F s + G s,h.diff.add hg.diff,fun s hs =>
    ((h.right s hs).add (hg.right s hs)).congr_fun ?_,fun z hz ha => ?_⟩
  · intro n; by_cases hh : n = 0 <;> simp [LSeries.term,add_div,hh]
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (h.cost _ hz ha) (hg.cost _ hz ha))
lemma Extend.zero : Extend (fun _ => 0) 0 := by
  refine ⟨fun _ => 0,differentiable_const _,fun s _ => ?_,fun z _ _ => by simp⟩
  apply hasSum_zero.congr_fun
  intro n; simp [LSeries.term]
lemma Extend.mul (h : Extend f C) {u : ℂ} (hu : ‖u‖ ≤ D) (_hC : 0 ≤ C) :
    Extend (fun n => u * f n) (D*C) := by
  obtain ⟨F,h⟩ := h
  refine ⟨fun s => u * F s,h.diff.const_mul _,fun s hs =>
    ((h.right s hs).mul_left u).congr_fun ?_,fun z hz ha => ?_⟩
  · intro n; simp [LSeries.term,mul_div_assoc]
  rw [norm_mul,mul_assoc]
  exact mul_le_mul hu (h.cost _ hz ha) (norm_nonneg _) ((norm_nonneg _).trans hu)
lemma Extend.sum {ι : Type*} {a : ι → ℕ → ℂ} {c : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, Extend (a i) (c i)) : Extend (fun n => ∑ i ∈ S, a i n) (∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simpa using Extend.zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Dilate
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
lemma sum_cut (hd : 0 < d) {S : ℂ} (h : HasSum (LSeries.term f z) S) :
    HasSum (LSeries.term (cut f d) z) ((d:ℂ)^(-z) * S) := by
  have hi : Function.Injective (fun n : ℕ => d*n) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  apply (hi.hasSum_iff ?_).mp
  · apply (h.mul_left _).congr_fun
    intro i
    by_cases he : i = 0
    · simp [he]
    rw [Function.comp_apply,LSeries.term_of_ne_zero he,LSeries.term_of_ne_zero
      (mul_ne_zero hd.ne' he),cut_dvd f hd,Nat.cast_mul,natCast_mul_natCast_cpow,cpow_neg]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  intro n hn
  have he : ¬d ∣ n := fun h => hn (by obtain ⟨i,rfl⟩ := h;exact ⟨i,rfl⟩)
  simp [LSeries.term,cut,he]
lemma price (hd : 0 < d) (_hp : 1 ≤ p) (hle : d ≤ p^4) (hz : -(1/2) ≤ z.re) :
    ‖(d:ℂ)^(-z)‖ ≤ (p:ℝ)^2 := by
  rw [norm_natCast_cpow_of_pos hd,neg_re]
  apply (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ d by exact_mod_cast hd)
    (show -z.re ≤ 1/2 by linarith)).trans
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [← pow_mul];exact_mod_cast hle⟩
lemma Extend.dilate (h : Extend f C) (_hC : 0 ≤ C) (hd : 0 < d) (hp : 1 ≤ p) (hle : d ≤ p^4) :
    Extend (cut f d) ((p:ℝ)^2*C) := by
  obtain ⟨F,h⟩ := h
  refine ⟨fun z => (d:ℂ)^(-z)*F z,?_,fun s hs => sum_cut hd (h.right s hs),fun z hz hh => ?_⟩
  · have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    apply Differentiable.mul _ h.diff
    simp_rw [cpow_def_of_ne_zero hd']
    fun_prop
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (price hd hp hle hz) (h.cost _ hz hh) (norm_nonneg _) (by positivity)
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Reduce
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
def mark (F : ZMod q → ℂ) (f : ℕ → ℂ) (n : ℕ) := f n * F n
variable [NeZero q] (X : ZMod q → ℂ)
def slot (p d : ℕ) (f : ℕ → ℂ) := cut (mark (pull X p d) f) (p*d)
lemma slot_eq (hp : 0 < p) (hpq : p ∣ q) (hd : 0 < d) (n : ℕ) :
    slot X p d f (p*n) = cut f d n * part X p (p*n:ℕ) := by
  by_cases h : d ∣ n
  · obtain ⟨m,rfl⟩ := h
    rw [slot,← mul_assoc,cut_dvd _ (mul_pos hp hd),cut_dvd _ hd,mark,pull_nat X hpq,mul_assoc]
  have hm : ¬p*d ∣ p*n := by rwa [mul_dvd_mul_iff_left hp.ne']
  simp [slot,cut,hm,h]
lemma slot_out (h : ¬p ∣ n) (d : ℕ) : slot X p d f n = 0 := by
  have hn : ¬p*d ∣ n := fun he => h ((dvd_mul_right p d).trans he)
  simp [slot,cut,hn]
lemma step (hX : ∀ i, ‖X i‖ ≤ 1) (_hK : 1 ≤ K) (hf : Cubic f K)
    (hp : p.Prime) (hpq : p ∣ q) (hC : 0 ≤ C)
    (h : ∀ Y : ZMod (q/p) → ℂ, (∀ u, ‖Y u‖ ≤ 1) → Extend (mark Y f) C) :
    Extend (mark (part X p) f) (3*K*((p:ℝ)^2*C)) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hf p hp
  have hs (d : ℕ) (hd : 0 < d) (hle : d ≤ p^2) {v : ℂ} (hv : ‖v‖ ≤ K) :
      Extend (fun n => v * slot X p d f n) (K*((p:ℝ)^2*C)) := by
    have hd' : p*d ≤ p^4 :=
      (Nat.mul_le_mul_left p hle).trans ((show p*p^2 = p^3 by ring).le.trans
        (pow_le_pow_right₀ hp.pos (by decide : 3 ≤ 4)))
    exact ((h (pull X p d) (fun _ => part_bound X hX _ _)).dilate hC
      (mul_pos hp.pos hd) hp.pos hd').mul hv (by positivity)
  have h₁ := hs _ one_pos (one_le_pow₀ hp.pos) ha
  have h₂ := hs _ hp.pos (le_self_pow₀ hp.pos (by decide : (2:ℕ) ≠ 0)) hb
  have h₃ := hs _ (pow_pos hp.pos 2) le_rfl hc
  apply (((h₁.add h₂).add h₃).relax (le_of_eq (by ring))).congr
  intro n hn
  by_cases hd : p ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [slot_eq X hp.pos hpq one_pos,slot_eq X hp.pos hpq hp.pos,
      slot_eq X hp.pos hpq (pow_pos hp.pos 2),mark,he m (Nat.pos_of_mul_pos_left hn)]
    rw [show cut f 1 m = f m by simp [cut]]
    ring
  have he' : first (n:ZMod q) ≠ p := by
    rw [first_nat]
    intro e
    exact hd (e ▸ (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n q))
  simp [slot_out X hd,mark,part,he']
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Classes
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
open GLPrime.Line.Series (ticket)
lemma units [NeZero q] (X : ZMod q → ℂ) (hX : ∀ i, ‖X i‖ ≤ 1) (hD : 0 ≤ D)
    (h : ∀ ψ : DirichletCharacter ℂ q, Extend (fun n => f n * ticket ψ n) D) :
    Extend (mark (proj X) f) ((q:ℝ)*D) := by
  let T := fun ψ : DirichletCharacter ℂ q => fun n => hatM X ψ * (f n * ticket ψ n)
  have hu : Extend (fun n => ∑ ψ, T ψ n) (∑ _ψ : DirichletCharacter ℂ q, D) := by
    apply Extend.sum
    intro ψ _
    simpa only [one_mul] using (h ψ).mul (hatM_bound X hX ψ) hD
  have hn : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  apply (hu.relax ?_).congr
  · intro n _
    simp only [mark,proj,ticket,T,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_const,card_univ,hn,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le _) hD
lemma descent_degree (hK : 1 ≤ K) (j : ℕ) :
    ∃ l : ℕ, j+1 ≤ l ∧ ∀ q : ℕ,
      12*K*(∑ p ∈ q.primeFactors, (p:ℝ)^2*((q/p:ℕ):ℝ)^l) ≤ (q:ℝ)^l := by
  obtain ⟨t,_,ht⟩ := scale_step K (by linarith)
  refine ⟨t+(j+2),by omega,fun q => ?_⟩
  rw [pow_add (q:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (ht q) (by positivity : 0 ≤ (q:ℝ)^(j+2)))
  rw [mul_assoc (12*K), sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by linarith)
  obtain ⟨hp,hpq,_⟩ := Nat.mem_primeFactors.mp hp
  have he : (p:ℝ)*((q/p:ℕ):ℝ) = q := by exact_mod_cast Nat.mul_div_cancel' hpq
  rw [← he,pow_add,mul_pow]
  have hh : (p:ℝ)^2 ≤ (p:ℝ)^(j+2) :=
    pow_le_pow_right₀ (by exact_mod_cast hp.pos) (by omega)
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Induct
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
open GLPrime.Line.Series (ticket)
def AllWeights (f : ℕ → ℂ) (q : ℕ) (C : ℝ) :=
  ∀ F : ZMod q → ℂ, (∀ u, ‖F u‖ ≤ 1) → Extend (mark F f) C
theorem of_characters (hD : 0 ≤ D) (hK : 1 ≤ K) (hf : Cubic f K)
    (h : ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Extend (fun n => f n * ticket ψ n) (D*(q:ℝ)^j)) :
    ∃ l : ℕ, ∀ q : ℕ, 0 < q → AllWeights f q (2*D*(q:ℝ)^l) := by
  obtain ⟨l,hl,ht⟩ := descent_degree hK j
  refine ⟨l,fun q => ?_⟩
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq X hX
    let _ : NeZero q := ⟨hq.ne'⟩
    have hh : 0 < K := by linarith
    have h₁ : Extend (mark (proj X) f) (D*(q:ℝ)^l) := by
      apply (units X hX (by positivity) (h q hq)).relax
      rw [mul_left_comm,← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hq) hl) hD
    let V := 3*K*(2*D)
    let E (p : ℕ) := (p:ℝ)^2*((q/p:ℕ):ℝ)^l
    have hm : Extend (fun n => ∑ p ∈ q.primeFactors, mark (part X p) f n)
        (V * ∑ p ∈ q.primeFactors, E p) := by
      rw [mul_sum]
      refine Extend.sum _ fun p hp => ?_
      obtain ⟨hp,hpq,_⟩ := Nat.mem_primeFactors.mp hp
      have hq' := Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos
      apply (step X hX hK hf hp hpq (by positivity) (ih _ (Nat.div_lt_self hq hp.one_lt) hq')).relax
      unfold V E
      exact le_of_eq (by ring)
    have h₂ := hm.mul (by norm_num : ‖(2:ℂ)‖ ≤ 2) (by unfold V E;positivity)
    apply ((h₁.add h₂).relax ?_).congr
    · intro n _
      conv_rhs => rw [mark,partition X,mul_add,mul_left_comm (f n) 2,mul_sum]
      rfl
    unfold V E
    linarith [mul_le_mul_of_nonneg_right (ht q) hD]
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Twist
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
open GLPrime.Line.Series (ticket)
open General
open LocalDescent (leftDegree uniform_strip)
variable (ψ : DirichletCharacter ℂ q)
lemma cut_mark (f : ℕ → ℂ) (d n : ℕ) :
    cut f d n * ψ n = ψ d * cut (Adjoint.mark ψ f) d n := by
  by_cases h : d ∣ n
  · rw [cut,cut,ite_eq_left h,ite_eq_left h,Adjoint.mark]
    have he : ψ d * ψ (n/d:ℕ) = ψ n := by
      rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' h]
    rw [← he];ring
  simp [cut,h]
lemma marked_cubic (hf : Cubic f K) : Cubic (Adjoint.mark ψ f) K := by
  intro p hp
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hf p hp
  have hu (d : ℕ) {a : ℂ} (ha : ‖a‖ ≤ K) : ‖a * ψ d‖ ≤ K := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ha
  refine ⟨a*ψ p,b*ψ (p*p:ℕ),c*ψ (p*p^2:ℕ),hu _ ha,hu _ hb,hu _ hc,fun n hn => ?_⟩
  rw [Adjoint.mark,h n hn,Adjoint.mark,Nat.cast_mul,map_mul,Nat.cast_mul,map_mul,
    Nat.cast_mul,map_mul]
  linear_combination b*ψ p*cut_mark ψ f p n + c*ψ p*cut_mark ψ f (p^2) n
variable [NeZero B] (ρ : DirichletCharacter ℂ B)
lemma adjoint_monomial (hf : OGP.Form N k ξ f) (hn : ¬HolShift.HasCM f) (he : 2 ∣ B)
    (hd : N ∣ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Extend (fun n => Adjoint.mark ρ (Adjoint.A k f) n * ticket ψ n)
        (D*(q:ℝ)^leftDegree k) := by
  obtain ⟨D,hD,h⟩ := uniform_strip hf hn
  have hh (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (he : 2 ∣ q) (hd : N ∣ q) :
      Extend (Adjoint.mark χ (Adjoint.A k f)) (D*(q:ℝ)^leftDegree k) := by
    obtain ⟨F,hF,hb⟩ := h q χ he hd
    exact ⟨F,hF.diff,fun s hs => by
      rw [hF.right _ hs];exact (Adjoint.A_sum χ k f hf hs).hasSum,hb⟩
  refine ⟨D*(B:ℝ)^leftDegree k,by positivity,fun q hq ψ => ?_⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  by_cases hψ : ψ = 1
  · apply ((hh B ρ he hd).relax (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast hq : (1:ℝ) ≤ q)))).congr
    intro n _
    simp [ticket,hψ]
  have hv := hh (B*q) (combine (ρ,ψ)) (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hd _)
  rw [Nat.cast_mul,mul_pow,← mul_assoc] at hv
  exact hv.congr fun n _ => by rw [ticket,ite_eq_right hψ,Adjoint.mark,Adjoint.mark,combine_nat,mul_assoc]
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Rows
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
open GLPrime.Line.Series (ticket)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi
open Quartic.Select (mu mu_small)
def single := Adjoint.mark (1 : DirichletCharacter ℂ base) (Adjoint.A data.k data.c)
lemma single_eq (n : ℕ) : single n = if n.Coprime base then Sym.coeff 2 n else 0 := by
  rw [single,Adjoint.mark,← Quartic.coeff_eq]
  split
  · rename_i h
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),mul_one,Sym.coeff_clean _ h]
  rename_i h
  rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
lemma single_character :
    ∃ (D : ℝ) (j : ℕ), 0 ≤ D ∧ ∀ q : ℕ, 0 < q → AllWeights single q (D*(q:ℝ)^j) := by
  have hd : data.L ∣ base := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans base_level
  have he : 2 ∣ base := dvd_trans (show 2 ∣ 16 by decide) base_wide
  obtain ⟨D,hD,h⟩ := adjoint_monomial (1:DirichletCharacter ℂ base) data.form data.nonCM he hd
  obtain ⟨K,hK,hk⟩ := A_cubic data.k data.c data.form
  obtain ⟨l,hl⟩ := of_characters hD hK (marked_cubic _ hk) h
  exact ⟨2*D,l,by positivity,hl⟩
lemma gcd_filter (hd : 0 < d) (n : ℕ) :
    (d.gcd n).divisors = d.divisors.filter (fun a => a ∣ n) := by
  ext a
  simp only [Nat.mem_divisors,mem_filter,Nat.dvd_gcd_iff,hd.ne',(Nat.gcd_pos_of_pos_left _ hd).ne',
    ne_eq,not_false_eq_true,and_true]
lemma active_dilation (hd : 0 < d) (hc : d.Coprime base) (n : ℕ) :
    active d n = ∑ i ∈ d.divisors,
      (mu i * Sym.coeff 2 (d/i)) * cut single i n := by
  simp only [active,Nat.coprime_mul_iff_left,and_iff_right (hc.pow_left 2)]
  have he (i : ℕ) (hi : i ∈ d.divisors) (h : i ∣ n) :
      (n/i).Coprime base ↔ n.Coprime base := by
    have hr := hc.of_dvd_left (Nat.dvd_of_mem_divisors hi)
    conv_rhs => rw [← Nat.mul_div_cancel' h,Nat.coprime_mul_iff_left,and_iff_right hr]
  rw [← sum_filter_of_ne (p:=fun a => a ∣ n) (s:=d.divisors)
    (by intro i _ h;by_contra hi;exact h (by simp [cut,hi]))]
  split
  · rename_i hn
    rw [Voronoi.A,double,shared,gcd_filter hd]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    rw [cut,ite_eq_left h,single_eq,ite_eq_left ((he i hi h).mpr hn),mul_assoc]
  rename_i hn
  symm
  apply sum_eq_zero
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  rw [cut,ite_eq_left h,single_eq,ite_eq_right (mt (he i hi h).mp hn),mul_zero]
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Uniform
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
open GLPrime.Line.Series (ticket)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Voronoi
open Quartic.Select (mu mu_small)
lemma coefficient_le (d i : ℕ) : ‖mu i * Sym.coeff 2 (d/i)‖ ≤ (d:ℝ)^2 := by
  rw [norm_mul]
  have hd : Quartic.tauD (d/i) ≤ d := by
    unfold Quartic.tauD Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau
    exact_mod_cast (Nat.card_divisors_le_self _).trans (Nat.div_le_self _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (mu_small _)).trans
    ((Sym.coeff_bound _ _).trans (pow_le_pow_left₀ (Quartic.tauD_nn _) hd 2))
lemma mark_cut (X : ZMod q → ℂ) (i n : ℕ) :
    cut (mark (fun u => X ((i:ZMod q)*u)) f) i n = cut f i n * X n := by
  rw [cut,cut]
  split
  · rename_i h
    rw [mark,← Nat.cast_mul,Nat.mul_div_cancel' h]
  rw [zero_mul]
lemma vector_weights (hd : 0 < d) (hc : d.Coprime base) (hD : 0 ≤ D)
    (h : AllWeights single q D) :
    AllWeights (active d) q ((d:ℝ)^5*D) := by
  intro X hX
  let v := fun i => mu i * Sym.coeff 2 (d/i)
  let T : ℕ → ℕ → ℂ := fun i n => v i * cut (mark (fun u => X ((i:ZMod q)*u)) single) i n
  let B := (d:ℝ)^2*((d:ℝ)^2*D)
  have hs : Extend (fun n => ∑ i ∈ d.divisors, T i n) (∑ _i ∈ d.divisors, B) := by
    apply Extend.sum
    intro i hi
    have hle := (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hi)).trans
      (le_self_pow₀ hd (by decide : (4:ℕ) ≠ 0))
    exact ((h (fun u => X ((i:ZMod q)*u)) (fun _ => hX _)).dilate hD
      (Nat.pos_of_mem_divisors hi) hd hle).mul (coefficient_le d i) (by positivity)
  apply (hs.relax ?_).congr
  · intro n _
    conv_rhs => rw [mark,active_dilation hd hc,sum_mul]
    exact sum_congr rfl fun i _ => by dsimp [T,v];simp only [mark_cut,mul_assoc]
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (show (d.divisors.card:ℝ) ≤ (d:ℝ) by exact_mod_cast Nat.card_divisors_le_self _)
    (show 0 ≤ B by unfold B;positivity)).trans_eq
  unfold B
  ring
theorem uniform :
    ∃ (D : ℝ) (j : ℕ), 0 ≤ D ∧ ∀ d : ℕ, 0 < d → d.Coprime base →
      ∀ q : ℕ, 0 < q → AllWeights (active d) q (D*(d:ℝ)^5*(q:ℝ)^j) := by
  obtain ⟨D,j,hD,h⟩ := single_character
  refine ⟨D,j,hD,fun d hd hc q hq => ?_⟩
  rw [mul_comm D,mul_assoc]
  exact vector_weights hd hc (by positivity) (h q hq)
end GLPrime.Eisen.Higher.Additive
end
end

-- Additive.Odd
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
def Odd (X : ZMod q → ℂ) := ∀ i, X (-i) = -X i
variable (ho : Odd X)
include ho
lemma cancel : ∑ i ∈ range q, X i = 0 := by
  have he := Equiv.sum_comp (Equiv.neg (ZMod q)) X
  simp only [Equiv.neg_apply,ho _,sum_neg_distrib] at he
  rw [Sieve.nat_mod_sum]
  linear_combination -(1/2:ℂ) * he
include hX
lemma budget (n : ℕ) : ‖∑ i ∈ range n, X i‖ ≤ q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_total n q with h|h
    · apply (norm_sum_le ..).trans
      apply (sum_le_sum (s:=range n) fun i _ => hX i).trans
      simpa using h
    have he : ∑ i ∈ range n, X i = ∑ i ∈ range (n-q), X i := by
      conv_lhs => rw [← Nat.add_sub_of_le h,sum_range_add,cancel X ho]
      simp [ZMod.natCast_self]
    rw [he]
    exact ih _ (Nat.sub_lt (lt_of_lt_of_le (NeZero.pos _) h) (NeZero.pos _))
lemma odd_saving : Saving (fun i => X i) 0 1 q := by
  refine ⟨by norm_num,le_rfl,by simp,fun n hn => ?_⟩
  have he : insert 0 (Icc 1 n) = range (n+1) := by
    ext i;simp;omega
  have hz : X 0 = 0 := by
    have hh := ho 0
    rw [neg_zero] at hh
    linear_combination (1/2:ℂ) * hh
  simpa [count,← he,sum_insert (show 0 ∉ Icc 1 n by simp),hz] using budget X hX ho (n+1)
omit ho hX in
def plain (X : ZMod q → ℂ) := fun i : ℕ => X i
omit ho hX in
def regular (X : ZMod q → ℂ) := value (plain X) 0 false
lemma odd_diff (hs : 0 < s.re) : AnalyticAt ℂ (regular X) s :=
  (odd_saving X hX ho).value_analytic (by linarith)
lemma odd_agree (hs : 1 < s.re) :
    regular X s = LSeries (plain X) s := by
  have hv := value_eq (odd_saving X hX ho)
    (e:=false) (fun _ => rfl) hs (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hX n) hs)
  rw [GLPrime.Line.Series.factor,ite_eq_right (by decide : false ≠ true),one_mul] at hv
  exact hv
lemma odd_bound (hs : 3/4 ≤ s.re) : ‖regular X s‖ ≤ ‖s‖*(4*q) := by
  have h := (odd_saving X hX ho).tail_le (s:=s) (by linarith)
  rw [regular,value,GLPrime.Line.Series.factor,ite_eq_right (by decide : false ≠ true),
    one_mul,add_zero,norm_mul]
  apply mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]
end GLPrime.Eisen.Higher.Additive
end
end

-- Barnes.PNRead
section
namespace GLPrime.Eisen.Higher.Barnes
open Complex Finset Filter MeasureTheory GLPrime.Smooth.Smoothed GLPrime.Smooth
open scoped Real Classical Topology ComplexConjugate
noncomputable section
open Shape
variable {α₀ : ℝ} [σ₀ : Shape α₀] {J₀ : Family} [T₀ : Frame α₀ J₀]
def mass (C : ℝ) := ∫ t : ℝ, C * (size t ^ 2)⁻¹
def readout (F : ℂ → ℂ) (a y : ℝ) := verticalInt (weight F y) a
structure Slice (F : ℂ → ℂ) (a C : ℝ) : Prop where
  diff : ∀ z : ℂ, z.re = a → DifferentiableAt ℂ F z
  bd : ∀ z : ℂ, z.re = a → ‖F z‖ * size z.im ^ 2 ≤ C
theorem weight_norm (F : ℂ → ℂ) {y : ℝ} (hy : 0 < y) (z : ℂ) :
    ‖weight F y z‖ = ‖F z‖ * y ^ (-z.re) := by
  rw [weight,norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re]
variable {F : ℂ → ℂ} {a C y : ℝ} (h : Slice F a C)
include h
theorem Slice.int : IntAt F a := fast h.diff h.bd
theorem Slice.int_weight (hy : 0 < y) : IntAt (weight F y) a := by
  apply fast (C:=C*y^(-a)) (fun z hz => weight_diff (h.diff z hz) hy)
  intro z hz
  rw [weight_norm F hy,hz,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h.bd z hz) (by positivity)
theorem Slice.bound (hy : 0 < y) :
    ‖readout F a y‖ ≤ mass C * y ^ (-a) := by
  unfold readout verticalInt mass
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((size_int.const_mul C).mul_const _)
  refine .of_forall fun t => ?_
  rw [weight_norm F hy,line_re]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ (by have := size_pos t;positivity)]
  simpa using h.bd (line a t) (by simp)
theorem Slice.cont (hy : 0 < y) : ContinuousAt (readout F a) y := by
  have hd : ContinuousAt (fun x : ℝ => x^(-a)) y := by fun_prop (disch:=exact Or.inl hy.ne')
  have hei : ∀ᶠ x in 𝓝 y, x^(-a) < y^(-a)+1 := hd.eventually
    (gt_mem_nhds (by dsimp;linarith))
  unfold readout verticalInt
  apply continuousAt_of_dominated
    (bound:=fun t => ‖F (line a t)‖ * (y^(-a)+1))
  · filter_upwards [lt_mem_nhds hy] with x hx
    exact (h.int_weight hx).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds hy,hei] with x hx h'
    exact .of_forall fun t => by
      rw [weight_norm F hx,line_re]
      exact mul_le_mul_of_nonneg_left h'.le (norm_nonneg _)
  · exact h.int.norm.mul_const _
  exact .of_forall fun t => by
    unfold weight
    have hh : (y:ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
    fun_prop
end
end GLPrime.Eisen.Higher.Barnes
end

end Ogp01AnglesTypicalProof
