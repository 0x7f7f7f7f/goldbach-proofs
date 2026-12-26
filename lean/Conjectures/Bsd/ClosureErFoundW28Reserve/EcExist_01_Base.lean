import Conjectures.Bsd.ClosureErFoundW28Reserve.EcExist_00_Prelude

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Kron
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Kron
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Poch
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Poch

section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology
section Joint
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {x : F} {f : ℂ → ℂ → ℂ} {q a : ℂ}
def Joint (f : ℂ → ℂ → ℂ) (q a : ℂ) : Prop :=
  AnalyticAt ℂ (fun p => f p.1 p.2) (q,a)
lemma Joint.comp {g h : F → ℂ} (hf : Joint f (g x) (h x))
    (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) :
    AnalyticAt ℂ (fun t => f (g t) (h t)) x :=
  AnalyticAt.comp (f := fun t => (g t, h t)) hf (hg.prod hh)
lemma Joint.slice (hf : Joint f q a) : AnalyticAt ℂ (f q) a :=
  hf.comp (g := fun _ => q) (h := id) analyticAt_const analyticAt_id
lemma Joint.deriv (hf : Joint f q a) : Joint (fun t => deriv (f t)) q a := by
  let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ _ (0,1)
  unfold Joint at *
  refine ((ev.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  rcases p with ⟨y,z⟩
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv.symm
lemma Joint.transp (hf : Joint f q a) : Joint (Function.swap f) a q :=
  Joint.comp (g := Prod.snd) (h := Prod.fst) (x := (a,q)) hf analyticAt_snd analyticAt_fst
lemma Joint.ana (hf : Joint f q a) : AnalyticAt ℂ (fun p => f p.1 p.2) (q,a) := hf
end Joint
namespace Poch
def P (q a : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q^n)
variable {q a : ℂ}
lemma P_joint (hq : ‖q‖ < 1) (a) : Joint P q a := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  obtain ⟨C,hC⟩ := exists_gt ‖a‖
  let K := {p : ℂ × ℂ | ‖p.1‖ < r} ∩ {p | ‖p.2‖ < C}
  have ho : IsOpen K :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have h : HasProdLocallyUniformlyOn (fun n : ℕ => fun p : ℂ × ℂ => 1 + -(p.2 * p.1^n))
      (fun p => P p.1 p.2) K := by
    refine ((summable_geometric_of_lt_one ((norm_nonneg q).trans hr.le)
      hr').mul_left C).hasProdLocallyUniformlyOn_nat_one_add ho
        (.of_forall fun n p hp => ?_) (by fun_prop)
    rcases hp with ⟨hp,hp'⟩
    change ‖p.1‖ < r at hp
    change ‖p.2‖ < C at hp'
    rw [norm_neg, norm_mul, norm_pow]
    have := (norm_nonneg a).trans hC.le
    gcongr
  exact Analytic.analyticOnNhd_of_limit h (.of_forall (fun s => by
    dsimp
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact DifferentiableOn.mul (by fun_prop) ih)) ho _ ⟨hr,hC⟩
lemma P_prod (hq : ‖q‖ < 1) (a) : HasProd (fun n : ℕ => 1 - a*q^n) (P q a) :=
  (multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)).hasProd
lemma P_rec (hq : ‖q‖ < 1) (a) : P q a = (1-a) * P q (a*q) := by
  have tail : HasProd (fun n : ℕ => 1 - a*q^(n+1)) (P q (a*q)) := by
    simpa only [pow_succ', mul_assoc] using P_prod hq (a*q)
  refine (P_prod hq a).unique ?_
  simpa using HasProd.zero_mul (f := fun n => 1-a*q^n) tail
lemma P_ne (hq : ‖q‖ < 1) (h : ∀ n : ℕ, a*q^n ≠ 1) : P q a ≠ 0 := by
  simp_rw [P, sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun n => by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (h n).symm)
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)
lemma unit_ne (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) : P q a ≠ 0 := by
  refine P_ne hq fun n => ne_of_apply_ne norm ?_
  rw [norm_mul, norm_pow, norm_one]
  exact ((mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha).ne
@[simp] lemma P_zero (q) : P q 0 = 1 := by simp [P]
def r (a : ℂ) : ℂ := a / (1-a)^2
def s (a : ℂ) : ℂ := a*(1+a) / (1-a)^3
open EisensteinSeries
open scoped ArithmeticFunction.sigma
end Poch
open UpperHalfPlane Poch
def theta (t z : ℂ) :=
  ex (-(z/2)) * P (ex t) (ex z) * P (ex t) (ex (t-z)) / (-(tatePeriod) * P (ex t) (ex t)^2)
variable {τ : ℍ} {z : ℂ}
lemma P_diagne (τ : ℍ) : P (ex τ) (ex τ) ≠ 0 :=
  unit_ne (ex_lt τ) (ex_lt τ)
lemma theta_den (τ : ℍ) : -(tatePeriod) * P (ex τ) (ex τ)^2 ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr tatePeriod_ne_zero) (pow_ne_zero _ (P_diagne τ))
lemma anaP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : F} {g h : F → ℂ} (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) (hn : ‖g x‖ < 1) :
    AnalyticAt ℂ (fun t => P (g t) (h t)) x :=
  (P_joint hn _).comp hg hh
lemma joint_theta (τ : ℍ) (z) : Joint theta τ z := by
  unfold Joint theta
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.1) (τ, z) := (ex_ana _).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.2) (τ, z) := (ex_ana _).comp analyticAt_snd
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (-(p.2 / 2))) (τ, z) :=
    (ex_ana _).comp (analyticAt_snd.div analyticAt_const (by norm_num)).neg
  have h4 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1 - p.2)) (τ, z) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  exact ((h3.mul (anaP h1 h2 (ex_lt τ))).mul (anaP h1 h4 (ex_lt τ))).div
    (analyticAt_const.mul ((anaP h1 h1 (ex_lt τ)).pow 2)) (theta_den τ)
private lemma theta_odd_exp (τ : ℍ) (z : ℂ) : theta τ z =
    (ex (-(z/2)) - ex (z/2)) * (P (ex τ) (ex (τ+z)) * P (ex τ) (ex (τ-z))) /
      (-(tatePeriod) * P (ex τ) (ex τ)^2) := by
  rw [theta, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add,
    ← mul_assoc, mul_one_sub, ← ex_add, show -(z/2)+z = z/2 by ring, mul_assoc]
lemma theta_neg (τ : ℍ) (z) : theta τ (-z) = -theta τ z := by
  rw [theta_odd_exp τ (-z), theta_odd_exp τ z, neg_div, neg_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]
  ring
lemma theta_zero (τ : ℍ) : theta τ 0 = 0 := by rw [theta_odd_exp]; simp
lemma theta_one (τ : ℍ) (z) : theta τ (z+1) = -theta τ z := by
        rw [theta, theta, ← sub_sub, ex_sub _ 1, ex_one, div_one, ex_add, ex_one, mul_one,
    /- -/ add_div, neg_add, ex_add, ex_neg (1/2), ex_half]
        ring
lemma theta_tau (τ : ℍ) (z) :
    theta τ (z+τ) = -ex (-(τ/2) - z) * theta τ z := by
  rw [neg_mul, ← mul_neg, ← theta_neg]
  unfold theta
  rw [show (τ:ℂ)-(z+τ) = -z by ring, sub_neg_eq_add, add_comm (τ:ℂ) z,
    show -((z+τ)/2) = (-(τ/2) - z) + -(-z/2) by ring, ex_add]
  ring
lemma P_nonzero (h : z ∉ lat τ) : P (ex τ) (ex z) ≠ 0 := by
  refine P_ne (ex_lt τ) fun n e => h ?_
  rw [← ex_nat, ← ex_add, ex_eq_one] at e
  obtain ⟨m,e⟩ := e
  refine mem_lat.mpr ⟨-(n:ℤ), m, ?_⟩
  push_cast
  rw [← e]
  ring
lemma reflected_off (h : z ∉ lat τ) : (τ:ℂ)-z ∉ lat τ := by
  intro e
  exact h (by simpa using (lat τ).sub_mem (tau_mem τ) e)
lemma theta_ne (h : z ∉ lat τ) : theta τ z ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (ex_ne _) (P_nonzero h))
    (P_nonzero (reflected_off h))) (theta_den τ)
lemma theta_zero_iff (τ : ℍ) (z) : theta τ z = 0 ↔ z ∈ lat τ := by
  refine ⟨fun h => by_contradiction fun hz => theta_ne hz h, fun hz => ?_⟩
  let f := fun z => theta τ z = 0
  have h₁ : Function.Periodic f 1 := fun w => propext (by simp [f,theta_one])
  have hτ : Function.Periodic f τ := fun w => propext (by simp [f,theta_tau])
  obtain ⟨a,b,rfl⟩ := mem_lat.mp hz
  simpa [f] using Eq.mpr (((hτ.zsmul a).add_period (h₁.zsmul b)) 0) (theta_zero τ)
def thetaUnit (t z : ℂ) :=
  ex (-(z/2)) * dslope ex 0 z * P (ex t) (ex (t+z)) * P (ex t) (ex (t-z)) /
    ((tatePeriod) * P (ex t) (ex t)^2)
lemma theta_factor (τ : ℍ) (z) : theta τ z = z * thetaUnit τ z := by
  rw [theta, thetaUnit, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add, neg_mul, div_neg]
  have e := sub_smul_dslope ex 0 z
  rw [sub_zero, smul_eq_mul, ex_zero] at e
  rw [← neg_sub, ← e]
  ring
lemma thetaUnit_zero (τ : ℍ) : thetaUnit τ 0 = 1 := by
  have := P_diagne τ
  simp [thetaUnit, (ex_deriv 0).deriv]
  field_simp
lemma ana_dslope {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (dslope f z) z :=
  let ⟨_,hp⟩ := h; ⟨_,hp.dslope_fslope⟩
lemma joint_thetaUnit (τ : ℍ) : Joint thetaUnit τ 0 := by
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ => dslope ex 0 p.2) (τ, 0) :=
    (ana_dslope (ex_ana _)).comp (f := Prod.snd) (x := ((τ:ℂ),0)) analyticAt_snd
  unfold Joint thetaUnit
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.1) (τ, 0) := (ex_ana _).comp analyticAt_fst
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (-(p.2 / 2))) (τ, 0) :=
    (ex_ana _).comp (analyticAt_snd.div analyticAt_const (by norm_num)).neg
  have hadd : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1 + p.2)) (τ, 0) :=
    (ex_ana _).comp (analyticAt_fst.add analyticAt_snd)
  have hsub : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1 - p.2)) (τ, 0) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  exact (((h3.mul hd).mul (anaP h1 hadd (ex_lt τ))).mul (anaP h1 hsub (ex_lt τ))).div
    (analyticAt_const.mul ((anaP h1 h1 (ex_lt τ)).pow 2))
    (mul_ne_zero tatePeriod_ne_zero (pow_ne_zero _ (P_diagne τ)))
lemma deriv_theta_zero (τ : ℍ) : HasDerivAt (theta τ) 1 0 := by
  rw [show theta τ = _ from funext (theta_factor τ)]
  simpa [thetaUnit_zero] using!
    (hasDerivAt_id' (0 : ℂ)).mul (joint_thetaUnit τ).slice.differentiableAt.hasDerivAt
def L (t z : ℂ) := deriv (theta t) z / theta t z
lemma L_joint (h : z ∉ lat τ) : Joint L τ z :=
  (joint_theta τ z).deriv.ana.div (joint_theta τ z).ana (theta_ne h)
lemma deriv_theta (h : z ∉ lat τ) :
    HasDerivAt (theta τ) (L τ z * theta τ z) z := by
  rw [L, div_mul_cancel₀ _ (theta_ne h)]
  exact (joint_theta τ z).slice.differentiableAt.hasDerivAt
lemma off_add (h : z ∉ lat τ) {w} (hw : w ∈ lat τ) : z+w ∉ lat τ :=
  fun e => h (by simpa using (lat τ).sub_mem e hw)
lemma off_neg (h : z ∉ lat τ) : -z ∉ lat τ := by simpa
lemma L_one (h : z ∉ lat τ) : L τ (z+1) = L τ z := by
  have d₁ := (deriv_theta (off_add h (one_lat τ))).comp_add_const z 1
  have e := d₁.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_one τ)))
  rw [theta_one, mul_neg, neg_inj] at e
  exact mul_right_cancel₀ (theta_ne h) e
lemma L_tau (h : z ∉ lat τ) : L τ (z+τ) = L τ z - (tatePeriod) := by
  have d₁ := (deriv_theta (off_add h (tau_mem τ))).comp_add_const z τ
  have d₂ := ((ex_deriv _).comp z ((hasDerivAt_id' z).const_sub (-((τ:ℂ)/2)))).neg.mul
    (deriv_theta h)
  have e := d₁.unique (d₂.congr_of_eventuallyEq (.of_forall (theta_tau τ)))
  apply mul_right_cancel₀ (theta_ne (off_add h (tau_mem τ)))
  rw [e, theta_tau]
  simp only [Function.comp_apply, Pi.neg_apply]
  ring
lemma L_neg (h : z ∉ lat τ) : L τ (-z) = - L τ z := by
  have d := (deriv_theta (off_neg h)).comp (h := Neg.neg) z (hasDerivAt_id' z).neg
  have e := d.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_neg τ)))
  apply mul_right_cancel₀ (theta_ne h)
  rwa [theta_neg, mul_neg_one, mul_neg, neg_neg, ← neg_mul] at e
def L0 (t z : ℂ) := deriv (thetaUnit t) z / thetaUnit t z
lemma L0_joint (τ : ℍ) : Joint L0 τ 0 :=
  (joint_thetaUnit τ).deriv.ana.div (joint_thetaUnit τ).ana (by simp [thetaUnit_zero])
lemma L_regular (h : z ∉ lat τ) : L τ z = 1/z + L0 τ z := by
  have hne := theta_ne h
  rw [theta_factor] at hne
  obtain ⟨hz,hu⟩ := mul_ne_zero_iff.mp hne
  have d : DifferentiableAt ℂ (thetaUnit τ) z := by
    refine ((joint_theta τ z).slice.differentiableAt.div differentiableAt_id hz).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact ((div_eq_iff ht).mpr (by rw [theta_factor, mul_comm])).symm
  have e := (deriv_theta h).unique (((hasDerivAt_id' z).mul d.hasDerivAt).congr_of_eventuallyEq
    (.of_forall (theta_factor τ)))
  rw [theta_factor] at e
  unfold L0
  field_simp
  linear_combination e
lemma L0_ana (h : z ∉ lat τ) : AnalyticAt ℂ (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  refine ((L_joint h).slice.sub ((analyticAt_const (v := (1 : ℂ))).div analyticAt_id hz)).congr ?_
  filter_upwards [off_lat h] with x hx
  exact sub_eq_iff_eq_add'.mpr (L_regular hx)
lemma deriv_L_reg (h : z ∉ lat τ) :
    deriv (L τ) z = - (1/z^2) + deriv (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  have d := (((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id' z) hz).add
    (L0_ana h).differentiableAt.hasDerivAt)
  simpa [div_eq_mul_inv] using (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => L_regular)).deriv
open PeriodPair
def eta (t : ℂ) := - deriv (L0 t) 0
lemma deriv_L_defect (hz : z ∉ lat τ) :
    -deriv (L τ) z - ℘[stdPair τ] z = eta τ := by
  let f x := -deriv (L τ) x - ℘[stdPair τ] x
  have hd x (hx : x ∉ lat τ) := (L_joint hx).slice.differentiableAt.hasDerivAt
  have hp w c (hw : w ∈ lat τ)
      (he : ∀ x, x ∉ lat τ → L τ (x+w) = L τ x - c) :
      Per f w := by
    intro y
    filter_upwards [punct_off (stdPair τ) y] with x hx
    have e := ((hd _ (off_add hx hw)).comp_add_const x w).unique
      (((hd x hx).sub_const c).congr_of_eventuallyEq ((off_lat hx).mono he))
    simp [f,e, per_X hw x]
  have hτ := hp τ (tatePeriod) (tau_mem τ) fun _ => L_tau
  have h1 := hp 1 0 (one_lat τ) fun _ h => by rw [sub_zero, L_one h]
  have ha x (hx : x ∉ lat τ) : AnalyticAt ℂ f x :=
    (L_joint hx).slice.deriv.neg.sub (ana_X hx)
  let g x := -deriv (L0 τ) x - (stdPair τ).weierstrassPExcept 0 x
  have hg : AnalyticAt ℂ g 0 :=
    (L0_joint τ).slice.deriv.neg.sub ((stdPair τ).analyticAt_weierstrassPExcept _)
  have he : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with x hx
    dsimp only [f,g]
    rw [deriv_L_reg hx, expand_X]
    ring
  have e := elliptic_const (stdPair τ) hτ h1 (ext_lattice (L:=stdPair τ) hτ h1
    ⟨_,hg,he⟩ (fun x hx => .analytic (ha x hx))) z 0
  rw [fill_apply (ha z hz).continuousAt, fill_of_eq hg.continuousAt he] at e
  simpa only [f,g, eta, weierstrassPExcept_zero, sub_zero] using e
open EisensteinSeries
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair UpperHalfPlane
variable {x y z : ℂ} {τ : ℍ} {w : ℂ}
lemma hasDeriv_L (hx : x ∉ lat τ) :
    HasDerivAt (L τ) (- ℘[stdPair τ] x - eta τ) x := by
  rw [show - ℘[stdPair τ] x - eta τ = deriv (L τ) x by rw [← deriv_L_defect hx]; ring]
  exact (L_joint hx).slice.differentiableAt.hasDerivAt
def kron (τ : ℍ) (x w : ℂ) := theta τ (x + w) / (theta τ x * theta τ w)
namespace Kron
lemma joint (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    Joint (kron τ) x w :=
  ((joint_theta τ _).slice.comp (analyticAt_fst.add analyticAt_snd)).div
    (((joint_theta τ _).slice.comp analyticAt_fst).mul
      ((joint_theta τ _).slice.comp analyticAt_snd)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
lemma symm (τ : ℍ) (x w : ℂ) : kron τ x w = kron τ w x := by
  rw [kron, kron, add_comm x, mul_comm]
lemma one (τ : ℍ) (x w : ℂ) : kron τ (x+1) w = kron τ x w := by
  simp [kron, add_right_comm x 1 w, theta_one]
lemma tau (τ : ℍ) (x w : ℂ) : kron τ (x+τ) w = ex (-w) * kron τ x w := by
  rw [kron, add_right_comm x _ w, theta_tau, theta_tau, ← sub_sub,
    sub_eq_add_neg _ w, ex_add, ← neg_mul, mul_assoc, mul_assoc,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _)), mul_div_assoc]
  rfl
def hat (τ : ℍ) (w x : ℂ) :=
  theta τ (x+w) / (thetaUnit τ x * theta τ w)
def reg (τ : ℍ) (w : ℂ) := dslope (hat τ w) 0
lemma hat_zero (hw : w ∉ lat τ) : hat τ w 0 = 1 := by
  simp [hat, thetaUnit_zero, theta_ne hw]
lemma hat_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (hat τ w) 0 :=
  ((joint_theta τ _).slice.comp (analyticAt_id.add analyticAt_const)).div
    ((joint_thetaUnit τ).slice.mul analyticAt_const)
    (mul_ne_zero (by simp [thetaUnit_zero]) (theta_ne hw))
lemma hat_div (τ : ℍ) (x w : ℂ) : kron τ x w = hat τ w x / x := by
  rw [kron, theta_factor τ x, mul_assoc, hat, div_div, mul_comm x]
lemma reg_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (reg τ w) 0 := ana_dslope (hat_ana hw)
lemma regular (hx : x ≠ 0) (hw : w ∉ lat τ) : kron τ x w = 1/x + reg τ w x := by
  have e := sub_smul_dslope (hat τ w) 0 x
  rw [sub_zero, smul_eq_mul, hat_zero hw] at e
  rw [hat_div, reg]
  field_simp
  linear_combination -e
def d (τ : ℍ) (x w : ℂ) := deriv (kron τ x) w
lemma hasDeriv (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (kron τ x) (d τ x w) w :=
  (joint hx hw).slice.differentiableAt.hasDerivAt
lemma hasDeriv_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (fun z => kron τ z w) (d τ w x) x := by
  simp_rw [symm τ _ w]
  exact hasDeriv hw hx
lemma d_eq (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ x w = deriv (theta τ) (x+w) / (theta τ x * theta τ w) - L τ w * kron τ x w := by
  have he := ((joint_theta τ (x+w)).slice.differentiableAt.hasDerivAt.comp_const_add x w).div
    ((deriv_theta hw).const_mul (theta τ x)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
  rw [(hasDeriv hx hw).unique he, kron]
  have := theta_ne hx; have := theta_ne hw
  field_simp
lemma d_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ w x = d τ x w + (L τ w - L τ x) * kron τ x w := by
  rw [d_eq hx hw, d_eq hw hx, symm τ w x, add_comm w x, mul_comm (theta _ w)]
  ring
lemma d_log (hx : x ∉ lat τ) (hw : w ∉ lat τ) (hs : x+w ∉ lat τ) :
    d τ x w = (L τ (x+w) - L τ w) * kron τ x w := by
  rw [d_eq hx hw, (deriv_theta hs).deriv, kron]
  ring
private lemma kron_shift (τ : ℍ) (x y w p a : ℂ)
    (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
    kron τ (x+p) w * kron τ (y-p) w = kron τ x w * kron τ y w := by
  rw [h, mul_comm a, mul_assoc, ← h, sub_add_cancel]
lemma prod_neg (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ (-x) w = ℘[stdPair τ] w - ℘[stdPair τ] x := by
  let f t := kron τ t w * kron τ (-t) w + ℘[stdPair τ] t
  have hp p a (hl : p ∈ lat τ) (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
      Per f p := .of_periodic fun t => by
    unfold f; rw [per_X hl t, neg_add, ← sub_eq_add_neg, kron_shift _ _ _ _ _ _ h]
  have h1 := hp 1 1 (one_lat τ) fun t => by rw [one,one_mul]
  have hτ := hp _ _ (tau_mem τ) fun t => tau τ t w
  have hf t (ht : t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul
      ((joint (off_neg ht) hw).transp.slice.comp analyticAt_id.neg)).add (ana_X ht)

  have h0 : ExtHol f 0 := by
    have hg : AnalyticAt ℂ (fun t => reg τ w (-t)) 0 :=
      (show AnalyticAt ℂ (reg τ w) (-0) by simpa using reg_ana hw).comp analyticAt_id.neg
    let r t := reg τ w (-t) - reg τ w t
    have ha : AnalyticAt ℂ (dslope r 0) 0 := ana_dslope (hg.sub (reg_ana hw))
    refine ⟨_, (ha.add ((reg_ana hw).mul hg)).add
      ((stdPair τ).analyticAt_weierstrassPExcept 0), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    have he : dslope r 0 t = (reg τ w (-t) - reg τ w t) / t := by
      rw [eq_div_iff ht,mul_comm,← smul_eq_mul]
      simpa [r] using sub_smul_dslope r 0 t
    dsimp only [Pi.add_apply,Pi.mul_apply,f]
    rw [he, regular ht hw, regular (neg_ne_zero.mpr ht) hw, expand_X]
    field_simp
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_lattice (L := stdPair τ) hτ h1 h0 (fun t ht => .analytic (hf t ht))) x w
  rw [fill_apply (hf _ hx).continuousAt, fill_apply (hf _ hw).continuousAt] at e
  have hzero : kron τ (-w) w = 0 := by simp [kron,theta_zero]
  simp only [f,hzero,mul_zero,zero_add] at e
  exact eq_sub_of_add_eq e
end Kron
namespace Chord
def m (τ : ℍ) (x y : ℂ) := 2 * (L τ (x+y) - L τ x - L τ y)
lemma symm (τ : ℍ) (x y : ℂ) : m τ x y = m τ y x := by
  rw [m,m,add_comm x]; ring
open Kron
lemma slope (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] x - ℘'[stdPair τ] y =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] y) := by
  have hn := off_neg hy
  have dx := ((hasDeriv hy hx).mul (hasDeriv hn hx)).unique
    (((deriv_X hx).sub_const _).congr_of_eventuallyEq ((off_lat hx).mono fun _ => prod_neg hy))
  have dy := ((hasDeriv_swap hy hx).mul
    ((hasDeriv_swap hn hx).comp y (hasDerivAt_id' y).neg)).unique
    (((deriv_X hy).const_sub _).congr_of_eventuallyEq ((off_lat hy).mono fun _ ht => prod_neg ht hx))
  rw [← prod_neg hy hx,←dx,sub_eq_add_neg,←dy,d_swap hn hx,d_swap hy hx,
    d_log hy hx (add_comm x y ▸ hs),L_neg hy,add_comm y x,m]
  dsimp
  ring
lemma dm (hx : x ∉ lat τ) (hs : x+y ∉ lat τ) :
    HasDerivAt (fun t => m τ t y) (2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y))) x := by
  convert! ((((hasDeriv_L hs).comp_add_const x y).sub (hasDeriv_L hx)).sub_const (L τ y)).const_mul 2 using 1
  ring
lemma tangent (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    6 * ℘[stdPair τ] x ^ 2 - (stdPair τ).g₂ / 2 =
      2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) * (℘[stdPair τ] x - ℘[stdPair τ] y) +
        m τ x y * ℘'[stdPair τ] x := by
  refine ((deriv_Y hx).sub_const (℘'[stdPair τ] y)).unique
    (((dm hx hs).mul ((deriv_X hx).sub_const _)).congr_of_eventuallyEq ?_)
  filter_upwards [off_lat hx, (continuousAt_id.add continuousAt_const).eventually (off_lat hs)]
    with t ht hty
  exact slope ht hy hty
private lemma X_add_aux (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ)
    (h : ℘[stdPair τ] x ≠ ℘[stdPair τ] y) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  have d := tangent hy hx (add_comm x y ▸ hs)
  rw [add_comm y x, symm] at d
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination (tangent hx hy hs - d + m τ x y * slope hx hy hs) / 4
lemma X_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  refine (fill_apply (f := fun t => ℘[stdPair τ] (t+y)) (x := x)
    ((deriv_X hs).comp_add_const x y).continuousAt).symm.trans ?_
  refine fill_of_eq (g := fun t => m τ t y ^ 2 / 4 - ℘[stdPair τ] t - ℘[stdPair τ] y) ?_ ?_
  · exact ((((dm hx hs).continuousAt.pow 2).div_const 4).sub (ana_X hx).continuousAt).sub
      continuousAt_const
  filter_upwards [punct_off (stdPair τ) x,
    (punct_add x y).eventually (punct_off (stdPair τ) _),
    (punct_sub x y).eventually (punct_off (stdPair τ) _)] with t ht h₁ h₂
  exact X_add_aux ht hy h₁ fun e => (X_eq_iff ht hy).mp e |>.elim h₂ h₁
lemma Y_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] (x+y) =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) - ℘'[stdPair τ] x := by
  have e : x + -(x+y) = -y := by abel
  have hm : m τ x (-(x+y)) = m τ x y := by
    rw [m,m,e,L_neg hy,L_neg hs]
    ring
  rw [← hm, ← weierstrassP_neg _ (x+y), ← slope hx (off_neg hs) (by rw [e]; exact off_neg hy),
    derivWeierstrassP_neg]
  ring
end Chord
structure IsChord (p x y x' y' x'' y'' m : ℂ) : Prop where
  slope : y - y' = m * (x - x')
  tangent : x = x' → 6 * x ^ 2 - p / 2 = m * y
  X : x'' = m^2 / 4 - x - x'
  Y : y'' = m * (x - x'') - y
lemma IsChord.scale {p x y x' y' x'' y'' m a : ℂ}
    (h : IsChord p x y x' y' x'' y'' m) (ha : a ≠ 0) :
    IsChord (p/a^4) (x/a^2) (y/a^3) (x'/a^2) (y'/a^3) (x''/a^2) (y''/a^3) (m/a) where
  slope := by rw [← sub_div, h.slope, ← sub_div]; ring
  tangent he := by
    have := h.tangent ((div_left_inj₀ (pow_ne_zero 2 ha)).mp he)
    linear_combination (norm := ring) this / a^4
  X := by rw [h.X]; ring
  Y := by rw [h.Y]; ring
variable {S : PeriodPair}
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
namespace OAI.OrderedMultiplication
variable {M : Type*} [MonoidWithZero M] [Preorder M] {a b : M}
theorem mul_le_one_of_nonneg_right [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb
end OAI.OrderedMultiplication
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}
def Pt (E : WeierstrassCurve F) := E.toAffine.Point
namespace Pt
open Affine
def x : Pt E → F
  | Point.zero => 0
  | Point.some u _ _ => u
def y : Pt E → F
  | Point.zero => 0
  | Point.some _ v _ => v
variable {u v : F} {P Q : Pt E}
def dx (P : Pt E) : F := 3*P.x^2 + 2*E.a₂*P.x + E.a₄ - E.a₁*P.y
end Pt
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.EC
structure Bichar (A M : Type*) [AddCommGroup A] [CommGroupWithZero M] where
  toFun : A → A → M
  nz : ∀ x y, toFun x y ≠ 0
  left : ∀ x y z, toFun (x+y) z = toFun x z * toFun y z
  right : ∀ x y z, toFun x (y+z) = toFun x y * toFun x z
namespace Bichar
variable {A M : Type*} [AddCommGroup A] [CommGroupWithZero M] (B : Bichar A M)
instance : FunLike (Bichar A M) A (A → M) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr
@[simp] lemma ne_zero (x y) : B x y ≠ 0 := B.nz x y
lemma add_left (x y z) : B (x+y) z = B x z * B y z := B.left ..
lemma add_right (x y z) : B x (y+z) = B x y * B x z := B.right ..
@[simp] lemma zero_left (x) : B 0 x = 1 := by
  apply mul_right_cancel₀ (B.ne_zero 0 x)
  rw [← add_left, add_zero, one_mul]
@[simp] lemma zero_right (x) : B x 0 = 1 := by
  apply mul_right_cancel₀ (B.ne_zero x 0)
  rw [← add_right, add_zero, one_mul]
def row (x : A) : AddChar A M := ⟨B x, B.zero_right x, B.add_right x⟩
def col (y : A) : AddChar A M := ⟨fun x ↦ B x y, B.zero_left y, fun _ _ ↦ B.add_left ..⟩
lemma neg_left (x y) : B (-x) y = (B x y)⁻¹ :=
  (B.col y).map_neg_eq_inv x
lemma nsmul_left (n : ℕ) (x y) : B (n • x) y = B x y ^ n :=
  (B.col y).map_nsmul_eq_pow n x
lemma zsmul_left (n : ℤ) (x y) : B (n • x) y = B x y ^ n :=
  (B.col y).map_zsmul_eq_zpow n x
lemma sub_left (x z y) : B (x-z) y = B x y / B z y := by
  rw [sub_eq_add_neg, add_left, neg_left, div_eq_mul_inv]
lemma sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    B (∑ i ∈ s, f i) y = ∏ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, add_left, ih]
lemma neg_right (y x) : B y (-x) = (B y x)⁻¹ :=
  (B.row y).map_neg_eq_inv x
lemma nsmul_right (n : ℕ) (y x) : B y (n • x) = B y x ^ n :=
  (B.row y).map_nsmul_eq_pow n x
lemma zsmul_right (n : ℤ) (y x) : B y (n • x) = B y x ^ n :=
  (B.row y).map_zsmul_eq_zpow n x
lemma sub_right (y x z) : B y (x-z) = B y x / B y z := by
  rw [sub_eq_add_neg, add_right, neg_right, div_eq_mul_inv]
lemma sum_right {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    B y (∑ i ∈ s, f i) = ∏ i ∈ s, B y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, add_right, ih]
lemma swap_of_alternating (h : ∀ x, B x x = 1) (x y) : B x y = (B y x)⁻¹ := by
  apply mul_right_cancel₀ (B.ne_zero y x)
  rw [inv_mul_cancel₀ (B.ne_zero y x)]
  have a := h (x+y)
  rw [add_left, add_right, add_right, h x, h y, one_mul, mul_one] at a
  exact a
variable {B}
variable (B) (ι : Type*) [Fintype ι]
variable {B}
end Bichar
end OAI.NumberTheory.RankCircuits.EC
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Function
def Z := ℝ × ℝ
namespace Z
instance : NormedAddCommGroup Z := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
instance : NormedSpace ℝ Z := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : NormedSpace ℚ Z := inferInstanceAs (NormedSpace ℚ (ℝ × ℝ))
instance : Module.IsTorsionFree ℕ Z := inferInstanceAs (Module.IsTorsionFree ℕ (ℝ × ℝ))
instance : ProperSpace Z := inferInstanceAs (ProperSpace (ℝ × ℝ))
def coord : Z ≃ₗᵢ[ℝ] ℝ × ℝ :=
  LinearIsometryEquiv.refl _ _
def mk (u v : ℝ) : Z := (u, v)
def u : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap
def v : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap
@[simp] lemma u_mk (a b : ℝ) : u (mk a b) = a := rfl
@[simp] lemma v_mk (a b : ℝ) : v (mk a b) = b := rfl
@[simp] lemma mk_eta (z : Z) : mk (u z) (v z) = z := rfl
@[simp] lemma mk_zero : mk 0 0 = 0 := rfl
lemma ext {x y : Z} (hu : u x = u y) (hv : v x = v y) : x = y :=
  Prod.ext hu hv
lemma norm_def (z : Z) : ‖z‖ = max ‖u z‖ ‖v z‖ := rfl
def frac (n : ℕ) : Z →+ Z where
  toFun z := (n : ℚ)⁻¹ • z
  map_zero' := smul_zero _
  map_add' := smul_add _
@[simp] lemma nsmul_frac (n : ℕ) [NeZero n] (z) : n • frac n z = z := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) z
@[simp] lemma frac_nsmul (n : ℕ) [NeZero n] (z) : frac n (n • z) = z := by
  rw [map_nsmul, nsmul_frac]
end Z
def Pt := UnitAddCircle × UnitAddCircle
instance : NormedAddCommGroup Pt :=
  inferInstanceAs (NormedAddCommGroup (UnitAddCircle × UnitAddCircle))
namespace Pt
def coord : Pt ≃+ UnitAddCircle × UnitAddCircle :=
  AddEquiv.refl _
instance : CompactSpace Pt := inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))
lemma norm_coord (x : Pt) : ‖coord x‖ = ‖x‖ := rfl
lemma norm_le (x : Pt) : ‖x‖ ≤ 1 / 2 := by
  have hh (a : UnitAddCircle) : ‖a‖ ≤ 1 / 2 := by
    simpa only [abs_one] using AddCircle.norm_le_half_period (x := a) 1 one_ne_zero
  rw [← norm_coord, Prod.norm_def]
  exact max_le (hh _) (hh _)
end Pt
def pr : Z →+ Pt :=
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  Pt.coord.symm.toAddMonoidHom.comp (q.prodMap q)
lemma coord_pr (z : Z) : Pt.coord (pr z) = (↑(Z.u z), ↑(Z.v z)) := rfl
lemma norm_pr {z : Z} (hz : ‖z‖ ≤ 1 / 2) : ‖pr z‖ = ‖z‖ := by
  rw [Z.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  rw [← Pt.norm_coord, coord_pr, Prod.norm_def, Z.norm_def]
  simp only [Real.norm_eq_abs]
  congr 1
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one]; exact hz.1)
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one]; exact hz.2)
lemma norm_pr_le (z : Z) : ‖pr z‖ ≤ ‖z‖ :=
  (le_total ‖z‖ _).elim (fun h ↦ (norm_pr h).le) ((pr z).norm_le.trans)
lemma continuous_pr : Continuous pr :=
  AddMonoidHomClass.continuous_of_bound pr 1 fun z ↦ by rw [one_mul]; exact norm_pr_le z
lemma pr_eq_zero_iff (z : Z) :
    pr z = 0 ↔ ∃ i j : ℤ, z = Z.mk i j := by
  rw [← Pt.coord.injective.eq_iff, coord_pr, map_zero, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨i, h⟩, ⟨j, e⟩⟩
    exact ⟨i, j, Z.ext h.symm e.symm⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
def Pt.up (x : Pt) : Z :=
  let f := AddCircle.equivIco (1 : ℝ) (- (1 / 2))
  Z.mk (f (Pt.coord x).1) (f (Pt.coord x).2)
@[simp]
lemma pr_up (x : Pt) : pr x.up = x :=
  Pt.coord.injective (Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco)
lemma pr_surjective : Surjective pr := fun x ↦ ⟨_, pr_up x⟩
@[simp]
lemma Pt.norm_up (x : Pt) : ‖x.up‖ = ‖x‖ := by
  have hf (y : UnitAddCircle) :
      ‖((AddCircle.equivIco (1 : ℝ) (- (1 / 2)) y).val)‖ ≤ 1 / 2 := by
    let u := AddCircle.equivIco (1 : ℝ) (- (1 / 2)) y
    exact abs_le.mpr ⟨u.property.1, u.property.2.le.trans (by norm_num)⟩
  have hu : ‖x.up‖ ≤ 1 / 2 := by
    rw [Z.norm_def]
    exact max_le (hf _) (hf _)
  rw [← norm_pr hu, pr_up]
@[simp]
lemma Pt.up_zero : (0 : Pt).up = 0 := by rw [← norm_eq_zero, norm_up, norm_zero]
lemma isOpenMap_pr : IsOpenMap pr :=
  let hc : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  hc.prodMap hc
lemma isQuotientMap_pr : Topology.IsQuotientMap pr :=
  isOpenMap_pr.isQuotientMap continuous_pr pr_surjective
def grid (n : ℕ) : AddSubgroup Pt := (nsmulAddMonoidHom n).ker
abbrev Grid (n : ℕ) := ↥(grid n)
variable {n m : ℕ}
lemma mem_grid {x : Pt} : x ∈ grid n ↔ n • x = 0 := Iff.rfl
lemma grid_mono (h : n ∣ m) : grid n ≤ grid m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  rw [mem_grid, mul_comm, mul_smul, mem_grid.mp hx, smul_zero]
namespace Grid
variable [NeZero n]
def pair : ZMod n × ZMod n →+ Grid n :=
  let q : ZMod n × ZMod n →+ Pt :=
    Pt.coord.symm.toAddMonoidHom.comp (ZMod.toAddCircle.prodMap ZMod.toAddCircle)
  q.codRestrict (grid n) fun (x, y) ↦ by
    rw [mem_grid, ← map_nsmul, Prod.smul_mk]
    have hh (z : ZMod n) : n • z = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [hh, hh]
    exact map_zero q
lemma coord_pair (x : ZMod n × ZMod n) :
    Pt.coord (pair x) = (ZMod.toAddCircle x.1, ZMod.toAddCircle x.2) := rfl
lemma pair_intCast (i j : ℤ) :
    (pair ((i : ZMod n), j) : Pt) = pr (Z.mk (i / (n : ℝ)) (j / (n : ℝ))) := by
  apply Pt.coord.injective
  rw [coord_pair, coord_pr, Z.u_mk, Z.v_mk]
  simp only [ZMod.toAddCircle_intCast]
lemma pair_bijective : Bijective (pair (n := n)) := by
  constructor
  · intro x y h
    replace h := congrArg (fun z : Grid n ↦ Pt.coord z) h
    simp only [coord_pair, Prod.mk.injEq, (ZMod.toAddCircle_injective n).eq_iff] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := pr_surjective x
    rw [mem_grid, ← map_nsmul, pr_eq_zero_iff] at hx
    obtain ⟨i, j, h⟩ := hx
    refine ⟨(i,j), Subtype.ext ?_⟩
    rw [pair_intCast]
    change _ = pr z
    apply congrArg pr
    rw [← smul_right_inj (NeZero.ne n), h]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    apply Z.ext <;> simp <;> field_simp
def ofPair : ZMod n × ZMod n ≃+ Grid n := AddEquiv.ofBijective pair pair_bijective
instance : Fintype (Grid n) := Fintype.ofEquiv _ ofPair.toEquiv
lemma card : Fintype.card (Grid n) = n ^ 2 := by
  rw [← Fintype.card_congr (ofPair (n := n)).toEquiv, Fintype.card_prod, ZMod.card, sq]
end Grid
lemma period (i j : ℤ) : pr (Z.mk i j) = 0 :=
  (pr_eq_zero_iff _).mpr ⟨_, _, rfl⟩
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
structure Hamel where
  proj : Z →+ Z
  period : ∀ z, pr z = 0 → proj z = z
  tors : ∀ z, ∃ n : ℕ, 0 < n ∧ pr (n • proj z) = 0
lemma hamel_exists : Nonempty Hamel := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1:ℝ) ≠ 0 from one_ne_zero)
  let g : Z →+ Z := {
    toFun z := Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero' := by simp
    map_add' := by intros; apply Z.ext <;> simp
  }
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff z).mp hz
    have hh (a : ℤ) : f a = a := by
      simpa [hf] using map_zsmul f a (1 : ℝ)
    simp [g, hh]
  · intro z
    change ∃ n : ℕ, 0 < n ∧ pr (n • Z.mk (f (Z.u z)) (f (Z.v z))) = 0
    generalize f (Z.u z) = a, f (Z.v z) = b
    refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num * b.den, a.den * b.num, ?_⟩
    have ha := congrArg (fun t : ℚ ↦ (t : ℝ)) a.den_mul_eq_num
    have hb := congrArg (fun t : ℚ ↦ (t : ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    apply Z.ext <;> simp [← ha, ← hb] <;> ring
def bar : Z →+ Z := hamel_exists.some.proj
lemma bar_period {z} (hz : pr z = 0) : bar z = z :=
  hamel_exists.some.period z hz
lemma bar_tors (z) : ∃ n : ℕ, 0 < n ∧ pr (n • bar z) = 0 :=
  hamel_exists.some.tors z
lemma bar_grid {z : Z} {n : ℕ} (hn : n ≠ 0) (hz : pr z ∈ grid n) : bar z = z := by
  rw [mem_grid, ← map_nsmul] at hz
  rw [← smul_right_inj hn, ← map_nsmul, bar_period hz]
@[simp] lemma bar_bar (z) : bar (bar z) = bar z := by
  obtain ⟨n, hn, e⟩ := bar_tors z
  rw [← smul_right_inj hn.ne', ← map_nsmul, bar_period e]
def turn : AddChar ℝ ℂ where
  toFun x := Complex.exp ((x : ℂ) * (Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [add_mul, Complex.exp_add]
lemma turn_one : turn 1 = -1 := by simp [turn]
lemma turn_ne (x) : turn x ≠ 0 := Complex.exp_ne_zero _
lemma turn_sq (x) : turn x ^ 2 = 1 ↔ ∃ n : ℤ, x = n := by
  rw [sq, ← AddChar.map_add_eq_mul]
  simp only [turn, AddChar.coe_mk, Complex.exp_eq_one_iff]

  refine exists_congr fun n ↦ ?_
  push_cast
  have hp : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [show ((x : ℂ) + x) * (Real.pi * Complex.I) =
    x * (2 * Real.pi * Complex.I) by ring, mul_left_inj' hp]
  norm_cast
def Z.area (x y : Z) : ℝ := u x * v y - v x * u y
def phase : Bichar Z ℂ where
  toFun x y := turn (Z.area (bar x) (bar y))
  nz _ _ := turn_ne _
  left x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring
  right x y z := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp only [map_add, Z.area]; ring
lemma phase_def (x y) : phase x y = turn (Z.area (bar x) (bar y)) := rfl
@[simp] lemma phase_self (x) : phase x x = 1 := by
  simp [phase_def, Z.area, mul_comm, AddChar.map_zero_eq_one]
lemma phase_swap (x y) : phase x y = (phase y x)⁻¹ :=
  phase.swap_of_alternating phase_self x y
@[simp] lemma phase_bar_left (x y) : phase (bar x) y = phase x y := by simp [phase_def]
@[simp] lemma phase_bar_right (x y) : phase x (bar y) = phase x y := by simp [phase_def]
lemma phase_sq_period {x y} (hx : pr x = 0) (hy : pr y = 0) : phase x y ^ 2 = 1 := by
  rw [phase_def, bar_period hx, bar_period hy, turn_sq]
  obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hx
  obtain ⟨k,l,rfl⟩ := (pr_eq_zero_iff _).mp hy
  exact ⟨i*l-j*k, by simp [Z.area]⟩
lemma phase_pow_one {x y} {m n : ℕ} (hx : pr (m • bar x) = 0) (hy : pr (n • bar y) = 0) :
    phase x y ^ (n*m*2) = 1 := by
  simpa only [phase.nsmul_left, phase.nsmul_right, phase_bar_left, phase_bar_right, pow_mul]
    using phase_sq_period hx hy
lemma phase_tors (x y) : ∃ n : ℕ, 0 < n ∧ phase x y ^ n = 1 := by
  obtain ⟨m,hm,hx⟩ := bar_tors x
  obtain ⟨n,hn,hy⟩ := bar_tors y
  exact ⟨_,by positivity,phase_pow_one hx hy⟩
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open UpperHalfPlane
structure Theta where
  tau : ℍ
  s : ℂ
  sne : s ≠ 0
  gauge : Bichar Pt ℂ
namespace Theta
variable (T : Theta)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
def coord : Z →ₗ[ℝ] ℂ where
  toFun z := Z.v z * (T.tau : ℂ) + Z.u z
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [Complex.real_smul]; ring
lemma coord_def (z) : T.coord z = Z.v z * (T.tau : ℂ) + Z.u z := rfl
instance : FiniteDimensional ℝ Z := inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))
lemma coord_bijective : Function.Bijective T.coord := by
  constructor
  · intro x y h
    obtain ⟨e,f⟩ := indep_real T.tau h
    exact Z.ext f e
  · intro z
    let b := z.im / T.tau.im
    refine ⟨Z.mk (z.re - b * T.tau.re) b, ?_⟩
    apply Complex.ext <;> simp [coord_def, b, T.tau.im_ne_zero]
def chart : Z ≃L[ℝ] ℂ :=
  ((LinearEquiv.ofBijective T.coord T.coord_bijective).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ T.s T.sne).restrictScalars ℝ)).toContinuousLinearEquiv
lemma chart_def (x) : T.chart x = T.s * T.coord x := rfl
@[simp] lemma coord_chart_symm (t) : T.coord (T.chart.symm t) = t / T.s := by
  rw [eq_div_iff T.sne, mul_comm, ← chart_def, T.chart.apply_symm_apply]
lemma coord_lat (x) : T.coord x ∈ lat T.tau ↔ pr x = 0 := by
  rw [mem_lat, pr_eq_zero_iff]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b,a,T.coord_bijective.injective (by rw [← h]; simp [coord_def])⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨b,a,by simp [coord_def]⟩
def q : Bichar Z ℂ where
  toFun x y := Complex.exp (((Z.v x : ℂ) * T.coord y - Z.area (bar x) y) * (Real.pi * Complex.I)) *
    T.gauge (pr x) (pr y)
  nz := by simp
  left x y z := by
    rw [map_add pr, T.gauge.add_left, mul_mul_mul_comm (Complex.exp _) (T.gauge (pr x) _) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]; ring
  right x y z := by
    rw [map_add pr, T.gauge.add_right, mul_mul_mul_comm (Complex.exp _) (T.gauge _ (pr y)) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]; ring
def lin : Bichar Z ℂ where
  toFun x y := Complex.exp (2 * Real.pi * Complex.I * Z.v x * T.coord y)
  nz := by simp
  left := by intros; rw [← Complex.exp_add]; congr 1; simp; ring
  right := by intros; rw [← Complex.exp_add]; congr 1; simp; ring
def frame : Bichar Z ℂ where
  toFun x y := T.q x y * T.q y x / T.lin x y
  nz := by simp
  left := by intros; simp only [Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ring_nf
  right := by intros; simp only [Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ring_nf
lemma frame_def (x y) : T.frame x y = T.q x y * T.q y x / T.lin x y := rfl
lemma frame_period {x} (hx : pr x = 0) (y) : T.frame x y = phase x y := by
  rw [frame_def, div_eq_iff (T.lin.ne_zero x y), phase_def, bar_period hx]
  change (Complex.exp _ * T.gauge (pr x) (pr y)) * (Complex.exp _ * T.gauge (pr y) (pr x))
    = Complex.exp _ * Complex.exp _
  rw [hx, Bichar.zero_left, Bichar.zero_right, mul_one, mul_one, bar_period hx,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; simp [coord_def,Z.area]; ring
def sigma (x : Z) : ℂ :=
  T.s * theta T.tau (T.coord x) * T.q x x
open PeriodPair
def x (p : Pt) : ℂ :=
  ℘[stdPair T.tau] (T.coord p.up) / T.s ^ 2
def y (p : Pt) : ℂ :=
  ℘'[stdPair T.tau] (T.coord p.up) / (2 * T.s ^ 3)
def zeta (p : Pt) : ℂ :=
  (L T.tau (T.coord p.up) + 2 * Real.pi * Complex.I * Z.v p.up) / T.s
end Theta
def eps (x : Z) : ℂ :=
  turn (Z.u x ^ 2 + Z.u x * Z.v x + Z.v x ^ 2)
def mult (l x : Z) : ℂ :=
  eps l * phase l x
def Period (d : ℤ) (f : Z → ℂ) : Prop :=
  ∀ ⦃l⦄, pr l = 0 → ∀ x, f (l + x) = mult l x ^ d * f x
namespace Theta
variable (T : Theta)
open Classical in
def lead (x : Z) : ℂ :=
  if pr x = 0 then eps x else T.sigma x
def changeAt (d : ℤ) (z x y : Z) : ℂ :=
  (T.q y y * T.frame x y) ^ d * (T.frame z y * phase z y)
def trace (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) (t : ℂ) : ℂ :=
  f (x + T.chart.symm t) / T.changeAt d z x (T.chart.symm t)
def Hol (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) : Prop :=
  AnalyticAt ℂ (T.trace d z f x) 0
structure Sec (d : ℤ) (z : Z) (f : Z → ℂ) : Prop where
  per : Period d f
  hol : ∀ x, T.Hol d z f x
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
namespace OAI.NumberTheory.RankCircuits
scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) := PadicComplex p.val
variable (K : Type*) [Field K]
abbrev FinEmb (p : Nat.Primes) := K →+* Cp p
end OAI.NumberTheory.RankCircuits
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
inductive World
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)
def World.v : World → AbsoluteValue ℂ ℝ
  | .inf g => (NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | .fin g => (NormedField.toAbsoluteValue _).comp g.toRingHom.injective
def shortCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0,0,0,a,b⟩
def curveTrace (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in
structure Model where
  T : Theta
  (a b : ℤ)
  g2 : (stdPair T.tau).g₂ = -4 * (a : ℂ) * T.s ^ 4
  g3 : (stdPair T.tau).g₃ = -4 * (b : ℂ) * T.s ^ 6
  disc : 4*a^3 + 27*b^2 ≠ 0
  auto : (ℂ ≃+* ℂ) → Pt ≃+ Pt
  auto_x : ∀ g P, T.x (auto g P) = g (T.x P)
  auto_y : ∀ g P, T.y (auto g P) = g (T.y P)
def Model.Good (E : Model) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬(p.val : ℤ) ∣ 4*E.a^3 + 27*E.b^2
def Model.tr (E : Model) : Nat.Primes → ℤ :=
  curveTrace (shortCurve E.a E.b)
structure Geo extends Model where
  delta : World → Pt → ℝ
  logN : World → Pt → ℝ
  metric : ∀ w z, w.v (T.sigma z) = delta w (pr z) * Real.exp (logN w (pr z))
  quadratic : ∀ w P Q, logN w (P+Q) + logN w (P-Q) = 2*(logN w P + logN w Q)
  Cgeo : ℕ
  Cgeo_pos : 0 < Cgeo
  coeff : a.natAbs + b.natAbs ≤ Cgeo
  x_metric : ∀ w P, P ≠ 0 →
    delta w P ^ 2 * max 1 (w.v (T.x P)) ∈ Set.Icc ((1:ℝ)/Cgeo) Cgeo
  arch_upper : ∀ g P, delta (.inf g) P ≤ Cgeo * ‖auto g P‖
  arch_lower : ∀ g P, ‖auto g P‖ ≤ Cgeo * delta (.inf g) P
  x_exact : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    toModel.Good p ∨ 1 < ‖g (T.x P)‖ →
    delta (.fin g) P ^ 2 * max 1 ‖g (T.x P)‖ = 1
structure Base extends Geo where
  r : ℕ
  r_pos : 0 < r
  seed : AddSubgroup Pt
  seed_torsion : ∀ P ∈ seed, IsOfFinAddOrder P → P = 0
  seed_fixed : ∀ g P, P ∈ seed → auto g P = P
  vec : Pt →+ EuclideanSpace ℝ (Fin r)
  arch_seed : ∀ g P, P ∈ seed → logN (.inf g) P = ‖vec P‖ ^ 2
  fin_seed : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ∈ seed → logN (.fin g) P = 0

  ell : Nat.Primes
  ell_large : 11 ≤ ell.val
  ell_good : toModel.Good ell
  ell_seed : ∀ (g : ℂ ≃+* Cp ell) P, P ∈ seed → delta (.fin g) P < 1

  rad : ℤ
  rad_ne : rad ≠ 0
  ell_rad : ¬ (ell.val : ℤ) ∣ rad
  root : ℂ
  root_sq : root ^ 2 = (rad : ℂ)
  bad : Finset Nat.Primes
  ell_bad : ell ∈ bad
  clean_good : ∀ p, p ∉ bad → toModel.Good p
  clean_large : ∀ p, p ∉ bad → 11 ≤ p.val
  clean_rad : ∀ p, p ∉ bad → ¬ (p.val : ℤ) ∣ rad

  C : ℕ
  C_large : 100 ≤ C
  C_dom : r + Cgeo + bad.card + rad.natAbs ≤ C
  bad_le : ∀ p ∈ bad, p.val ≤ C
  dense : ∀ v, ∃ P ∈ seed, dist (vec P) v ≤ C
  sep : ∀ p ∈ bad, ∀ (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    IsOfFinAddOrder P → 1 / (C : ℝ) ≤ delta (.fin g) P
namespace Base
variable (E : Base)
abbrev ℓ : ℕ := E.ell.val
def level (n : ℕ) : AddSubgroup Pt :=
  E.seed.comap (nsmulAddMonoidHom n)
end Base
def fullLevel (E : Base) (k : ℕ) : ℕ :=
  32 * (E.ℓ ^ k) ^ 32
def UnramifiedAt (K : Type*) [Field K] [CharZero K] (p : Nat.Primes) : Prop :=
  ∀ (e : FinEmb K p) (σ : K ≃ₐ[ℚ] K),
    (∀ x, ‖e x‖ ≤ 1 → ‖e (σ x) - e x‖ < 1) → σ = 1
structure Adequate (E : Base) (k : ℕ) (S : Subfield ℂ) : Prop where
  nf : NumberField S
  gal : IsGalois ℚ S
  unr : ∀ p, p ∉ E.bad → UnramifiedAt S p
  degree : Module.finrank ℚ S ∣ E.C * E.ℓ ^ (k*E.C)
  roots : ∀ z : ℂ, z ^ ((E.ℓ ^ k) ^ (256 + E.ℓ)) = 1 → z ∈ S
  root : E.root ∈ S
  x : ∀ P ∈ E.level (fullLevel E k), E.T.x P ∈ S
  y : ∀ P ∈ E.level (fullLevel E k), E.T.y P ∈ S
  sigma : ∀ z, pr z ∈ E.level (fullLevel E k) → E.T.sigma z ∈ S
  phase : ∀ z w, pr z ∈ E.level (fullLevel E k) → pr w ∈ E.level (fullLevel E k) → phase z w ∈ S
structure Env extends Base where
  sub : ℕ → Subfield ℂ
  adequate : ∀ k, C ≤ k → Adequate toBase k (sub k)
def Model.θ (E : Model) (p : Nat.Primes) : ℝ :=
  Real.arccos (E.tr p / (2 * Real.sqrt p.val))
namespace Base
variable (E : Base)
open Classical in
def flip (p : Nat.Primes) : Bool :=
  decide (¬IsSquare (E.rad : ZMod p.val))
def angle (p : Nat.Primes) : ℝ :=
  if E.flip p then E.θ p + Real.pi else E.θ p
def Untwisted : Prop := E.rad = 1
structure Matches (W : WeierstrassCurve ℤ) (r : ℕ) : Prop where
  rank_or : r = 0 ∨ (r = E.r ∧ E.Untwisted)
  cos : ∀ p, p ∉ E.bad →
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace W p : ℝ)
end Base
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
def discriminant (a b : ℤ) : ℤ := -16*(4*a^3 + 27*b^2)
def Smooth (a b : ℤ) (F : Type*) [Field F] : Prop :=
  (discriminant a b : F) ≠ 0
variable {F K : Type*} [Field F] [Field K] {a b : ℤ}
lemma smooth_char_zero [CharZero F] (h : 4*a^3 + 27*b^2 ≠ 0) : Smooth a b F := by
  rw [Smooth, Int.cast_ne_zero]
  exact mul_ne_zero (by decide) h
lemma discriminant_cast (a b) :
    (discriminant a b : F) = -16*(4*(a:F)^3 + 27*(b:F)^2) := by
  simp [discriminant]
lemma Smooth.two (h : Smooth a b F) : (2:F) ≠ 0 := by
  rw [Smooth,discriminant_cast, show (16:F) = 2^4 by ring] at h
  intro e
  rw [e] at h
  simp at h
lemma Smooth.disc (h : Smooth a b F) : 4*(a:F)^3 + 27*(b:F)^2 ≠ 0 := by
  rw [Smooth,discriminant_cast] at h
  exact right_ne_zero_of_mul h
def On (a b : ℤ) (x y : F) := y^2 = x^3 + a*x + b
namespace On
variable {x y : F}
lemma map_iff (j : F →+* K) : On a b (j x) (j y) ↔ On a b x y := by
  unfold On
  rw [←map_intCast j a,←map_intCast j b, ←map_pow, ←map_pow, ←map_mul, ←map_add, ←map_add,
    j.injective.eq_iff]
lemma map (h : On a b x y) (j : F →+* K) : On a b (j x) (j y) :=
  (map_iff j).mpr h
lemma discriminant_expansion (h : On a b x y) :
    let d := 3*x^2 + a
    (discriminant a b : F) =
      d^2 * (16*((3*x)^2-4*d)) +
        (2*y)^2 * (4*(-4*(3*x)^3-27*y^2+18*(3*x)*d)) := by
  dsimp only
  rw [discriminant_cast,mul_pow 2 y, h]
  ring
lemma smooth (h : On a b x y) (s : Smooth a b F) :
    3*x^2+a ≠ 0 ∨ 2*y ≠ 0 := by
  by_contra! hh
  exact s (by rw [h.discriminant_expansion,hh.1,hh.2]; ring)
end On
structure Slope (a : ℤ) (x y u v m : F) : Prop where
  slope : m * (x-u) = y-v
  dual : m * (y+v) = x^2 + x*u + u^2 + a
structure Chord (a : ℤ) (x y u v X Y m : F) : Prop extends Slope a x y u v m where
  sum : X = m^2 - x - u
  last : Y = m*(x-X) - y
namespace Slope
variable {x y u v m n : F}
lemma of_ne (hxy : On a b x y) (huv : On a b u v) (h : x ≠ u)
    (hm : m*(x-u) = y-v) : Slope a x y u v m := by
  refine ⟨hm, mul_right_cancel₀ (sub_ne_zero.mpr h) ?_⟩
  unfold On at *
  linear_combination hxy - huv + (y+v)*hm
lemma self (hm : m*(2*y) = 3*x^2 + a) : Slope a x y x y m :=
  ⟨by ring, by linear_combination hm⟩
lemma nonvertical (h : Slope a x y u v m) (s : Smooth a b F) (hxy : On a b x y) :
    x ≠ u ∨ y + v ≠ 0 := by
  by_contra! hh
  rcases hh with ⟨rfl,e⟩
  have yv : y = v := sub_eq_zero.mp (by rw [←h.slope];ring)
  rcases hxy.smooth s with hz|hz
  · apply hz
    linear_combination -h.dual + m * e
  · exact hz (by linear_combination yv + e)
lemma unique (h : Slope a x y u v m) (h' : Slope a x y u v n) (s : Smooth a b F)
    (hxy : On a b x y) : m = n := by
  rcases h.nonvertical s hxy with ne|ne
  · exact mul_right_cancel₀ (sub_ne_zero.mpr ne) (h.slope.trans h'.slope.symm)
  · exact mul_right_cancel₀ ne (h.dual.trans h'.dual.symm)
end Slope
namespace Chord
variable {x y u v X Y m : F}
lemma map (h : Chord a x y u v X Y m) (j : F →+* K) :
    Chord a (j x) (j y) (j u) (j v) (j X) (j Y) (j m) :=
  ⟨⟨by simpa using congrArg j h.slope, by simpa using congrArg j h.dual⟩,
   by simpa using congrArg j h.sum, by simpa using congrArg j h.last⟩
lemma pair (h : Chord a x y u v X Y m) :
    x*u+u*X+X*x = a-2*m*(y-m*x) := by
  rw [h.sum]
  linear_combination h.dual - m*h.slope
lemma prod (h : Chord a x y u v X Y m) (hxy : On a b x y) :
    x*u*X = (y-m*x)^2 - b := by
  unfold On at hxy
  linear_combination x*h.pair - hxy - x^2*h.sum
end Chord
structure Curve (a b : ℤ) (F G : Type*) [Field F] [AddCommGroup G] where
  smooth : Smooth a b F
  x : G → F
  y : G → F
  x0 : x 0 = 0
  y0 : y 0 = 0
  on : ∀ {P}, P ≠ 0 → On a b (x P) (y P)
  exists_pt : ∀ {u v}, On a b u v → ∃ P, P ≠ 0 ∧ x P = u ∧ y P = v
  inj : ∀ {P Q}, P ≠ 0 → Q ≠ 0 → x P = x Q → y P = y Q → P = Q
  x_neg : ∀ P, x (-P) = x P
  y_neg : ∀ P, y (-P) = -y P
  add : ∀ {P Q}, P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 → ∃ m,
    Chord a (x P) (y P) (x Q) (y Q) (x (P+Q)) (y (P+Q)) m
namespace Curve
@[simp] lemma _s_x0 {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) : E.x 0 = 0 := E.x0
@[simp] lemma _s_y0 {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) : E.y 0 = 0 := E.y0
@[simp] lemma _s_x_neg {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) (P : G) : E.x (-P) = E.x P := E.x_neg P
@[simp] lemma _s_y_neg {a b : ℤ} {G : Type*} [AddCommGroup G] (E : Curve a b F G) (P : G) : E.y (-P) = -E.y P := E.y_neg P
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable (E : Curve a b F G)
lemma ext {P Q} (h : P = 0 ↔ Q = 0) (hx : E.x P = E.x Q) (hy : E.y P = E.y Q) :
    P = Q := by
  by_cases hp : P = 0
  · exact hp.trans (h.mp hp).symm
  exact E.inj hp (h.not.mp hp) hx hy
lemma add_of_chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) {X Y m}
    (h : Chord a (E.x P) (E.y P) (E.x Q) (E.y Q) X Y m) :
    P+Q ≠ 0 ∧ E.x (P+Q) = X ∧ E.y (P+Q) = Y := by
  have ne : P+Q ≠ 0 := by
    intro eq
    have := h.nonvertical E.smooth (E.on hp)
    rw [eq_neg_of_add_eq_zero_left eq] at this
    simp at this
  obtain ⟨n,c⟩ := E.add hp hq ne
  have mn := h.unique c.toSlope E.smooth (E.on hp)
  subst n
  have e := c.sum.trans h.sum.symm
  exact ⟨ne,e,by rw [c.last,h.last,e]⟩
lemma x_eq_iff {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) : E.x P = E.x Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro eq
    have sy : E.y P ^ 2 = E.y Q ^ 2 := by
      rw [show E.y P ^ 2 = _ from E.on hp, show E.y Q ^ 2 = _ from E.on hq,eq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sy with e|e
    · exact .inl (E.inj hp hq eq e)
    · exact .inr (E.inj hp (by simpa) (by simpa) (by simpa))
  · rintro (rfl|rfl) <;> simp
lemma y_eq_zero (P) : E.y P = 0 ↔ P + P = 0 := by
  constructor
  · intro e
    rw [←neg_eq_iff_add_eq_zero]
    exact E.ext (by simp) (by simp) (by simp [e])
  · intro h
    have : E.y P = -E.y P := (congrArg E.y (eq_neg_of_add_eq_zero_left h)).trans (E.y_neg P)
    exact (mul_eq_zero_iff_left E.smooth.two).mp (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp this)
def mkPt {x y : F} (h : On a b x y) : G :=
  (E.exists_pt h).choose
@[simp] lemma mkPt_ne {x y} (h : On a b x y) : E.mkPt h ≠ 0 := (E.exists_pt h).choose_spec.1
@[simp] lemma x_mkPt {x y} (h : On a b x y) : E.x (E.mkPt h) = x := (E.exists_pt h).choose_spec.2.1
@[simp] lemma y_mkPt {x y} (h : On a b x y) : E.y (E.mkPt h) = y := (E.exists_pt h).choose_spec.2.2
variable (D : Curve a b K H) (j : F →+* K)
lemma exists_map : ∃ f : G →+ H, ∀ P,
    (f P = 0 ↔ P = 0) ∧ D.x (f P) = j (E.x P) ∧ D.y (f P) = j (E.y P) := by
  classical
  let f := fun P ↦ if h : P ≠ 0 then D.mkPt ((E.on h).map j) else 0
  have f0 : f 0 = 0 := by simp [f]

  have ne (P) : f P = 0 ↔ P = 0 := by
    by_cases h : P = 0 <;> simp [f,h]
  have x (P) : D.x (f P) = j (E.x P) := by
    by_cases h : P = 0 <;> simp [f,h]
  have y (P) : D.y (f P) = j (E.y P) := by
    by_cases h : P = 0 <;> simp [f,h]
  refine ⟨⟨⟨f,f0⟩,?_⟩, fun P ↦ ⟨ne P,x P,y P⟩⟩
  intro P Q
  change f (P+Q) = f P + f Q
  rcases eq_or_ne P 0 with rfl|hp
  · simp [f0]
  rcases eq_or_ne Q 0 with rfl|hq
  · simp [f0]
  by_cases h : P+Q = 0
  · rw [h,f0, eq_comm, ←eq_neg_iff_add_eq_zero,eq_neg_of_add_eq_zero_left h]
    exact D.ext (by simp [ne]) (by simp [x]) (by simp [y])
  obtain ⟨m,c⟩ := E.add hp hq h
  have cj := c.map j
  simp only [←x,←y] at cj
  obtain ⟨n,ex,ey⟩ := D.add_of_chord ((ne P).not.mpr hp) ((ne Q).not.mpr hq) cj
  exact (D.inj n ((ne _).not.mpr h) ex ey).symm
def map : G →+ H := (E.exists_map D j).choose
@[simp] lemma map_zero_iff (P) : E.map D j P = 0 ↔ P = 0 :=
  ((E.exists_map D j).choose_spec P).1
@[simp] lemma x_map (P) : D.x (E.map D j P) = j (E.x P) :=
  ((E.exists_map D j).choose_spec P).2.1
@[simp] lemma y_map (P) : D.y (E.map D j P) = j (E.y P) :=
  ((E.exists_map D j).choose_spec P).2.2
lemma map_injective : Function.Injective (E.map D j) :=
  (injective_iff_map_eq_zero _).mpr fun P ↦ (E.map_zero_iff D j P).mp
lemma mem_range (P) : (∃ Q, E.map D j Q = P) ↔
    (∃ x, j x = D.x P) ∧ (∃ y, j y = D.y P) := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨⟨_,(E.x_map ..).symm⟩,⟨_,(E.y_map ..).symm⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    rcases eq_or_ne P 0 with rfl|hp
    · exact ⟨0,by simp⟩
    have h : On a b x y := (On.map_iff j).mp (by rw [hx,hy]; exact D.on hp)
    exact ⟨E.mkPt h, D.inj (by simp) hp (by simp [hx]) (by simp [hy])⟩
end Curve
end OAI.NumberTheory.RankCircuits.EC
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Topology
@[simp] lemma eps_ne (l) : eps l ≠ 0 := turn_ne _
@[simp] lemma mult_ne (l x) : mult l x ≠ 0 := mul_ne_zero (eps_ne _) (phase.ne_zero _ _)
@[simp] lemma eps_zero : eps 0 = 1 := by simp [eps, AddChar.map_zero_eq_one]
@[simp] lemma eps_neg (l) : eps (-l) = eps l := by simp [eps]
@[simp] lemma mult_zero_left (x) : mult 0 x = 1 := by simp [mult]
@[simp] lemma mult_zero_right (l) : mult l 0 = eps l := by simp [mult]
lemma eps_sq {l} (hl : pr l = 0) : eps l ^ 2 = 1 := by
  obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hl
  exact (turn_sq _).mpr ⟨i^2+i*j+j^2, by simp⟩
lemma eps_add {l k} (hl : pr l = 0) (hk : pr k = 0) :
    eps (l+k) = eps l * eps k * phase l k := by
  rw [eps, eps, eps, phase_def, bar_period hl, bar_period hk,
      ←AddChar.map_add_eq_mul, ←AddChar.map_add_eq_mul]

  obtain ⟨a,b,rfl⟩ := (pr_eq_zero_iff _).mp hl
  obtain ⟨c,d,rfl⟩ := (pr_eq_zero_iff _).mp hk
  let i := a*c+b*c+b*d
  have h := (turn_sq i).mpr ⟨i,rfl⟩
  conv => rhs; rw [← mul_one (turn _), ← h, sq (turn _), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1; simp [i, Z.area]; ring
lemma mult_add_left {l k} (hl : pr l = 0) (hk : pr k = 0) (x) :
    mult (l+k) x = mult l (k+x) * mult k x := by
  simp only [mult,eps_add hl hk,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
  ring
lemma mult_add_right (l x y) : mult l (x+y) = mult l x * phase l y := by
  rw [mult,mult,phase.add_right,mul_assoc]
variable {d e : ℤ} {z w : Z} {f g : Z → ℂ}
lemma Period.congr (hf : Period d f) {x y} (h : pr x = pr y) :
    f x = mult (x-y) y ^ d * f y := by
  simpa only [sub_add_cancel] using hf (l := x-y) (by simp [h]) y
lemma Period.translate (hf : Period d f) (u : Z) :
    Period d fun x ↦ f (x+u) * phase (d • u) x :=
  fun {l} hl x ↦ by
    dsimp only
    rw [add_assoc, hf hl, mult_add_right, phase.add_right, phase.zsmul_left, phase_swap l u]
    ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.inv (Monomial.atom (phase u l)))) d) (Monomial.atom (f (x + u)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (phase u l)) d) (Monomial.atom (phase (d • u) x)))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.mul (Monomial.atom (f (x + u))) (Monomial.atom (phase (d • u) x)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
namespace Theta
variable (T : Theta)
@[simp] lemma changeAt_ne (d z x y) : T.changeAt d z x y ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (by simp)) (by simp)
@[simp] lemma trace_zero (d z f x) : T.trace d z f x 0 = f x := by simp [trace, changeAt]
lemma trace_period (hf : Period d f) {l} (hl : pr l = 0) (z x) :
    T.trace d z f (l+x) = fun t ↦ mult l x ^ d * T.trace d z f x t := by
  funext; simp only [trace, changeAt]
  rw [add_assoc, hf hl, mult_add_right, Bichar.add_left, T.frame_period hl]
  ((rename_i _ri0; apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (mult l x)) (Monomial.atom (phase l (T.chart.symm _ri0)))) d) (Monomial.atom (f (x + T.chart.symm _ri0)))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.mul (Monomial.atom (phase l (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0))))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0)))))) (Monomial.mul (Monomial.int_pow (Monomial.atom (mult l x)) d) (Monomial.div (Monomial.atom (f (x + T.chart.symm _ri0))) (Monomial.mul (Monomial.int_pow (Monomial.mul (Monomial.atom (T.q (T.chart.symm _ri0) (T.chart.symm _ri0))) (Monomial.atom (T.frame x (T.chart.symm _ri0)))) d) (Monomial.mul (Monomial.atom (T.frame z (T.chart.symm _ri0))) (Monomial.atom (phase z (T.chart.symm _ri0))))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
lemma tendsto_inc (x) : Tendsto (fun t ↦ x + T.chart.symm t) (𝓝 0) (𝓝 x) := by
  simpa using tendsto_const_nhds (x := x) |>.add (T.chart.symm.continuous.tendsto 0)
variable {T} {x : Z}
lemma Hol.ana (hf : T.Hol d z f x) : AnalyticAt ℂ (T.trace d z f x) 0 := hf
variable {ι : Type*}
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Theta
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (T : Theta)
@[simp] lemma sigma_neg (x) : T.sigma (-x) = -T.sigma x := by
  simp [sigma, theta_neg, Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]
@[simp] lemma sigma_eq_zero (x) : T.sigma x = 0 ↔ pr x = 0 := by
  simp [sigma, T.sne, theta_zero_iff, T.coord_lat]
@[simp] lemma sigma_zero : T.sigma 0 = 0 := by simp
lemma q_quad_add (x y) :
    T.q (x+y) (x+y) = T.q x x * T.q y y * T.lin x y * T.frame x y := by
  simp only [frame_def,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]; ((apply (Monomial.prove (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y x))) (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y y)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q y y))) (Monomial.atom (T.lin x y))) (Monomial.div (Monomial.mul (Monomial.atom (T.q x y)) (Monomial.atom (T.q y x))) (Monomial.atom (T.lin x y)))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
lemma lin_def (x y) :
    T.lin x y = Complex.exp (2 * Real.pi * Complex.I * Z.v x * T.coord y) := rfl
lemma q_quad_period {l} (hl : pr l = 0) :
    T.q l l = Complex.exp (Z.v l * T.coord l * (Real.pi * Complex.I)) := by
  change Complex.exp _ * T.gauge (pr l) (pr l) = _
  simp [bar_period hl,Z.area,mul_comm,hl]
lemma sigma_period {l} (hl : pr l = 0) (x) : T.sigma (l+x) = mult l x * T.sigma x := by
        let H : AddSubgroup Z := {
          carrier := {l | pr l = 0 ∧ ∀ x, T.sigma (l+x) = mult l x * T.sigma x}
          zero_mem' := ⟨by simp, by simp⟩
    /- -/ add_mem' := fun ha hb ↦ ⟨by simp [ha.1,hb.1], fun x ↦ by
            rw [add_assoc, ha.2, hb.2, mult_add_left ha.1 hb.1, mul_assoc]⟩
          neg_mem' := fun {a} ha ↦ ⟨by simp [ha.1], fun x ↦ by
            rw [show -a+x = -(a + -x) by abel, sigma_neg, ha.2]
            simp [mult,Bichar.zero_left, Bichar.zero_right, Bichar.add_left, Bichar.add_right, Bichar.sub_left, Bichar.sub_right, Bichar.neg_left, Bichar.neg_right, Bichar.nsmul_left, Bichar.nsmul_right, Bichar.zsmul_left, Bichar.zsmul_right, Bichar.sum_left, Bichar.sum_right]⟩
        }
        have h1 : Z.mk 1 0 ∈ H := by
          have hp : pr (Z.mk 1 0) = 0 := by simpa using period 1 0
          refine ⟨hp, fun y ↦ ?_⟩
          rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _)]
          simp [mult,eps,turn_one,coord_def,theta_one,lin_def,sigma]; ring
        have h2 : Z.mk 0 1 ∈ H := by
          have hp : pr (Z.mk 0 1) = 0 := by simpa using period 0 1
          refine ⟨hp, fun y ↦ ?_⟩
          rw [sigma,q_quad_add,frame_period T hp,q_quad_period T hp,map_add,add_comm (T.coord _),
            show T.coord (Z.mk 0 1) = T.tau by simp [coord_def], theta_tau]
          simp [mult,eps,turn_one,lin_def,sigma]

          have he : ex (-((T.tau:ℂ)/2) - T.coord y) *
              Complex.exp ((T.tau:ℂ) * (Real.pi * Complex.I)) *
              Complex.exp (2 * Real.pi * Complex.I * T.coord y) = 1 := by
            rw [ex, ←Complex.exp_add, ←Complex.exp_add, ←Complex.exp_zero]
            congr 1; unfold OAI.NumberTheory.Transcendence.tatePeriod; ring
          conv => rhs; rw [← mul_one (_*_ : ℂ), ← he]
          ac_rfl
        have : l ∈ H := by
          obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hl
          rw [show Z.mk i j = i • Z.mk 1 0 + j • Z.mk 0 1 by apply Z.ext <;> simp]
          exact H.add_mem (H.zsmul_mem h1 _) (H.zsmul_mem h2 _)
        exact this.2 x
lemma trace_sigma (x) :
    T.trace 1 0 T.sigma x = fun t ↦
      T.s * theta T.tau (T.coord x + t/T.s) * T.q x x *
      Complex.exp (2 * Real.pi * Complex.I * Z.v x * (t/T.s)) := by
  funext t
  rw [trace,sigma,q_quad_add,lin_def,map_add,coord_chart_symm,changeAt]
  simp only [Bichar.zero_left,zpow_one]; ((apply (Monomial.prove (Monomial.div (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord x + t / T.s)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom (T.q x x)) (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t)))) (Monomial.atom (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Z.v x) * (t / T.s))))) (Monomial.atom (T.frame x (T.chart.symm t))))) (Monomial.mul (Monomial.mul (Monomial.atom (T.q (T.chart.symm t) (T.chart.symm t))) (Monomial.atom (T.frame x (T.chart.symm t)))) (Monomial.mul (Monomial.one 1) (Monomial.one 1)))) (Monomial.mul (Monomial.mul (Monomial.mul (Monomial.atom T.s) (Monomial.atom (theta (↑T.tau) (T.coord x + t / T.s)))) (Monomial.atom (T.q x x))) (Monomial.atom (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Z.v x) * (t / T.s))))))) <;> first | (intro; ring1) | simp [div_eq_zero_iff, pow_eq_zero_iff', Monomial.int_pow_eq_zero, or_and_right, or_assoc, or_left_comm, or_comm])
lemma sec_sigma : T.Sec 1 0 T.sigma where
  per _ hl x := by rw [sigma_period _ hl, zpow_one]
  hol x := by
    rw [Hol, trace_sigma]
    have h1 : AnalyticAt ℂ (fun t => theta T.tau (T.coord x + t / T.s)) 0 :=
      (joint_theta _ _).slice.comp (analyticAt_const.add (analyticAt_id.div analyticAt_const T.sne))
    have h2 : AnalyticAt ℂ (fun t => Complex.exp (2 * Real.pi * Complex.I * Z.v x * (t / T.s))) 0 :=
      (analyticAt_const.mul (analyticAt_id.div analyticAt_const T.sne)).cexp'
    exact ((analyticAt_const.mul h1).mul analyticAt_const).mul h2
lemma deriv_trace_sigma_zero : HasDerivAt (T.trace 1 0 T.sigma 0) 1 0 := by
  rw [trace_sigma]
  have h := (deriv_theta_zero T.tau).comp_of_eq 0
    ((hasDerivAt_id' 0).div_const T.s) (by simp)
  simpa [T.sne, Function.comp_def] using h.const_mul T.s
lemma deriv_trace_sigma_period {l} (hl : pr l = 0) :
    HasDerivAt (T.trace 1 0 T.sigma l) (eps l) 0 := by
  rw [← add_zero l, trace_period _ T.sec_sigma.per hl 0 0]
  simpa using T.deriv_trace_sigma_zero.const_mul (eps l)
lemma lead_of_period {l} (hl : pr l = 0) : T.lead l = eps l := ite_eq_left hl
lemma lead_of_ne {x} (h : pr x ≠ 0) : T.lead x = T.sigma x := ite_eq_right h
@[simp] lemma lead_ne (x) : T.lead x ≠ 0 := by
  by_cases h : pr x = 0
  · rw [lead_of_period T h]; exact eps_ne _
  · simp [T.lead_of_ne h,h]
@[simp] lemma lead_zero : T.lead 0 = 1 := by rw [lead_of_period _ (map_zero _),eps_zero]
lemma lead_period {l} (hl : pr l = 0) (x) :
    T.lead (l+x) = mult l x * T.lead x := by
  by_cases h : pr x = 0
  · rw [lead_of_period T h, lead_of_period T (by simp [hl,h]), eps_add hl h, mult]
    ac_rfl
  · rw [T.lead_of_ne h, T.lead_of_ne (by simp [hl,h]), sigma_period T hl]
end Theta
open Filter Topology
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Topology
namespace Theta
variable {T : Theta} {d e : ℤ} {z w : Z} {f g : Z → ℂ}
def diff (T : Theta) (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) : ℂ :=
  deriv (T.trace d z f x) 0
lemma diff_period (hp : Period d f) (z) : Period d (T.diff d z f) := by
  intro l hl x
  rw [diff, T.trace_period hp hl, diff, deriv_const_mul_field]
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Theta
open PeriodPair OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (T : Theta)
def pair := scalePair (stdPair T.tau) T.s T.sne
lemma scale : LatticeScale (stdPair T.tau) T.pair T.s := scalePair_scale ..
def A := -T.pair.g₂ / 4
def B := -T.pair.g₃ / 4
lemma chart_lat (u) : T.chart u ∈ T.pair.lattice ↔ pr u = 0 := by
  rw [chart_def,T.scale.mem,coord_lat]
lemma chart_off {u} (hu : pr u ≠ 0) : T.chart u ∉ T.pair.lattice :=
  (T.chart_lat u).not.mpr hu
private lemma coord_congr (u) : T.coord (pr u).up - T.coord u ∈ lat T.tau := by
  rw [←map_sub,T.coord_lat,map_sub,pr_up,sub_self]
lemma x_coord (u) : T.x (pr u) = ℘[stdPair T.tau] (T.coord u) / T.s ^ 2 := by
  rw [x,X_eq (T.coord_congr u)]
lemma y_coord (u) : T.y (pr u) = ℘'[stdPair T.tau] (T.coord u) / (2 * T.s ^ 3) := by
  rw [y,Y_eq (T.coord_congr u)]
lemma x_chart (u) : T.x (pr u) = ℘[T.pair] (T.chart u) := by
  rw [x_coord,chart_def,T.scale.X]
lemma y_chart (u) : T.y (pr u) = ℘'[T.pair] (T.chart u) / 2 := by
  rw [y_coord,chart_def,T.scale.Y]; ring
@[simp] lemma x_zero : T.x 0 = 0 := by simp [x]
@[simp] lemma y_zero : T.y 0 = 0 := by simp [y]
@[simp] lemma x_neg (P) : T.x (-P) = T.x P := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [← map_neg,x_chart,x_chart,map_neg,weierstrassP_neg]
@[simp] lemma y_neg (P) : T.y (-P) = -T.y P := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [← map_neg,y_chart,y_chart,map_neg,derivWeierstrassP_neg,neg_div]
lemma y_sq {P} (hP : P ≠ 0) : T.y P ^ 2 = T.x P ^ 3 + T.A * T.x P + T.B := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [y_chart,x_chart,div_pow,derivWeierstrassP_sq _ _ (T.chart_off hP),A,B]
  ring
lemma x_eq_iff {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) : T.x P = T.x Q ↔ P = Q ∨ P = -Q := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  obtain ⟨v,rfl⟩ := pr_surjective Q
  rw [x_chart,x_chart,X_eq_iff (T.chart_off hP) (T.chart_off hQ),
    ←map_sub,←map_add,chart_lat,chart_lat,map_sub,map_add,sub_eq_zero,eq_neg_iff_add_eq_zero]
lemma y_eq_zero (P) : T.y P = 0 ↔ P + P = 0 := by
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [y_chart,div_eq_zero_iff,Y_zero,two_mul,←map_add,chart_lat,map_add,
    or_iff_left two_ne_zero]
lemma xy_inj {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : T.x P = T.x Q) (hy : T.y P = T.y Q) : P = Q := by
  rcases (T.x_eq_iff hP hQ).mp hx with h|rfl
  · exact h
  rw [y_neg] at hy
  rw [neg_eq_iff_add_eq_zero, ←T.y_eq_zero]
  linear_combination -hy / 2
lemma xy_surj {x y} (h : y^2 = x^3 + T.A*x + T.B) :
    ∃ P, P ≠ 0 ∧ T.x P = x ∧ T.y P = y := by
  have e : (2*y)^2 = 4*x^3 - T.pair.g₂*x - T.pair.g₃ := by rw [mul_pow,h,A,B]; ring
  obtain ⟨z,hz,hx,hy⟩ := cubic_surj T.pair e
  obtain ⟨u,rfl⟩ := T.chart.surjective z
  exact ⟨pr u,(T.chart_lat u).not.mp hz,(T.x_chart u).trans hx,by rw [y_chart,hy]; ring⟩
lemma deriv_x {u} (hu : pr u ≠ 0) :
    HasDerivAt (fun t ↦ T.x (pr (u + T.chart.symm t))) (2*T.y (pr u)) 0 := by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  rw [mul_div_cancel₀ _ two_ne_zero]
  simpa [Function.comp_def] using! (deriv_X (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm
lemma deriv_y {u} (hu : pr u ≠ 0) :
    HasDerivAt (fun t ↦ T.y (pr (u + T.chart.symm t))) (3*T.x (pr u)^2+T.A) 0 := by
  simp only [x_chart,y_chart,map_add T.chart,T.chart.apply_symm_apply]
  convert! ((deriv_Y (T.chart_off hu)).comp_of_eq 0
    ((hasDerivAt_id' _).const_add (T.chart u)) (add_zero _).symm).div_const 2 using 1
  unfold A; ring
@[simp] lemma zeta_zero : T.zeta 0 = 0 := by simp [zeta,L,theta_zero]
private lemma diff_sigma_aux {u} (hu : pr u ≠ 0) :
    T.diff 1 0 T.sigma u = T.sigma u *
      ((L T.tau (T.coord u) + 2 * Real.pi * Complex.I * Z.v u) / T.s) := by
  have h₁ := ((deriv_theta ((T.coord_lat _).not.mpr hu)).comp_of_eq 0
    (((hasDerivAt_id' 0).div_const T.s).const_add (T.coord u)) (by simp))
  have h₂ := ((((hasDerivAt_id' 0).div_const T.s).const_mul
    (2 * Real.pi * Complex.I * Z.v u)).cexp)
  have h := (((h₁.const_mul T.s).mul_const (T.q u u)).mul h₂).deriv
  simp only [Function.comp_def] at h
  rw [diff,trace_sigma,sigma]
  refine h.trans ?_
  simp; ring
lemma diff_sigma {u} (hu : pr u ≠ 0) :
    T.diff 1 0 T.sigma u = T.sigma u * T.zeta (pr u) := by
  let e := (pr_up (pr u)).symm
  rw [(diff_period (T := T) T.sec_sigma.per 0).congr e, T.diff_sigma_aux (by simpa),
    T.sec_sigma.per.congr e, ←mul_assoc,zeta]
lemma zeta_coord {u} (hu : pr u ≠ 0) :
    T.zeta (pr u) = (L T.tau (T.coord u) + 2 * Real.pi * Complex.I * Z.v u) / T.s :=
  mul_left_cancel₀ (show T.sigma u ≠ 0 by simpa)
    ((T.diff_sigma hu).symm.trans (T.diff_sigma_aux hu))
@[simp] lemma zeta_neg (P) : T.zeta (-P) = -T.zeta P := by
  rcases eq_or_ne P 0 with rfl | h
  · simp
  obtain ⟨u,rfl⟩ := pr_surjective P
  rw [←map_neg,T.zeta_coord (by simpa),T.zeta_coord h,map_neg,
    L_neg ((T.coord_lat _).not.mpr h),map_neg,Complex.ofReal_neg]
  ring
def slope (P Q : Pt) : ℂ := T.zeta (P+Q) - T.zeta P - T.zeta Q
structure ChordData (P Q : Pt) : Prop where
  slope_eq : T.y P - T.y Q = T.slope P Q * (T.x P - T.x Q)
  tangent : T.x P = T.x Q → 3*T.x P^2 + T.A = T.slope P Q * (2*T.y P)
  x_add : T.x (P+Q) = T.slope P Q ^ 2 - T.x P - T.x Q
  y_add : T.y (P+Q) = T.slope P Q * (T.x P - T.x (P+Q)) - T.y P
lemma chord {P Q} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P+Q ≠ 0) : T.ChordData P Q := by
  have c : IsChord T.pair.g₂ (T.x P) (2*T.y P) (T.x Q) (2*T.y Q)
      (T.x (P+Q)) (2*T.y (P+Q)) (2*T.slope P Q) := by
    obtain ⟨u,rfl⟩ := pr_surjective P
    obtain ⟨v,rfl⟩ := pr_surjective Q
    have m : 2*T.slope (pr u) (pr v) = Chord.m T.tau (T.coord u) (T.coord v) / T.s := by
      rw [slope,Chord.m,←map_add,T.zeta_coord (by rwa [map_add]),T.zeta_coord hP,T.zeta_coord hQ]
      simp only [map_add,Complex.ofReal_add]; ring

    have yc (a) : 2*T.y (pr a) = ℘'[stdPair T.tau] (T.coord a) / T.s^3 := by
      rw [y_coord]; ring
    rw [T.scale.g₂,m,←map_add]
    simp only [x_coord,yc,map_add T.coord]
    have hx := (T.coord_lat _).not.mpr hP
    have hy := (T.coord_lat _).not.mpr hQ
    have hs : T.coord u + T.coord v ∉ lat T.tau := by rwa [←map_add,T.coord_lat,map_add]
    refine IsChord.scale ⟨Chord.slope hx hy hs,fun e ↦ ?_, Chord.X_add hx hy hs,
      Chord.Y_add hx hy hs⟩ T.sne
    rw [Chord.tangent hx hy hs,e,sub_self,mul_zero,zero_add]
  constructor
  · linear_combination c.slope / 2
  · intro e; unfold A; linear_combination c.tangent e / 2
  · rw [c.X]; ring
  · linear_combination c.Y / 2
@[simp] lemma slope_neg (P Q) : T.slope (-P) (-Q) = -T.slope P Q := by
  rw [slope,slope,←neg_add,zeta_neg,zeta_neg,zeta_neg]; ring
@[simp] lemma slope_zero (P) : T.slope P 0 = 0 := by simp [slope]
@[simp] lemma slope_zero_left (P) : T.slope 0 P = 0 := by simp [slope]
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
structure Fits (T : Theta) (a b : ℤ) : Prop where
  A : T.A = a
  B : T.B = b
namespace Fits
variable {T : Theta} {a b : ℤ} (h : Fits T a b)
include h
lemma g2 : T.pair.g₂ = -4 * (a:ℂ) := by rw [←h.A,Theta.A]; ring
lemma g3 : T.pair.g₃ = -4 * (b:ℂ) := by rw [←h.B,Theta.B]; ring
lemma smooth : Smooth a b ℂ := by
  rw [Smooth,discriminant_cast,show -16*(4*(a:ℂ)^3 + 27*(b:ℂ)^2) =
    disc T.pair.g₂ T.pair.g₃ by rw [h.g2,h.g3,disc]; ring]
  exact disc_ne _
lemma on {P} (hp : P ≠ 0) : On a b (T.x P) (T.y P) := by
  rw [On,T.y_sq hp,h.A,h.B]
lemma chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0) :
    Chord a (T.x P) (T.y P) (T.x Q) (T.y Q)
      (T.x (P+Q)) (T.y (P+Q)) (T.slope P Q) := by
  have c := T.chord hp hq hne
  refine ⟨?_,c.x_add,c.y_add⟩
  by_cases eq : T.x P = T.x Q

  · rcases (T.x_eq_iff hp hq).mp eq with rfl|rfl
    · exact Slope.self (by rw [←h.A,c.tangent eq])
    · exact (hne (neg_add_cancel Q)).elim
  · exact Slope.of_ne (h.on hp) (h.on hq) eq c.slope_eq.symm
def curve : Curve a b ℂ Pt where
  smooth := h.smooth
  x := T.x
  y := T.y
  x0 := T.x_zero
  y0 := T.y_zero
  on := h.on
  exists_pt hxy := T.xy_surj (by rw [h.A,h.B]; exact hxy)
  inj := T.xy_inj
  x_neg := T.x_neg
  y_neg := T.y_neg
  add hp hq ne := ⟨_,h.chord hp hq ne⟩
lemma bijective (g : ℂ ≃+* ℂ) : Function.Bijective (h.curve.map h.curve g.toRingHom) :=
  ⟨h.curve.map_injective .., fun P ↦
    (h.curve.mem_range _ _ P).mpr ⟨g.surjective _,g.surjective _⟩⟩
def model : Model where
  T := T
  a := a
  b := b
  g2 := (div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₂.symm.trans h.g2)
  g3 := (div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₃.symm.trans h.g3)
  disc := by exact_mod_cast h.smooth.disc
  auto g := AddEquiv.ofBijective _ (h.bijective g)
  auto_x g := h.curve.x_map h.curve g.toRingHom
  auto_y g := h.curve.y_map h.curve g.toRingHom
end Fits
instance : Inhabited (Bichar Pt ℂ) := ⟨{
  toFun _ _ := 1
  nz _ _ := one_ne_zero
  left _ _ _ := (one_mul _).symm
  right _ _ _ := (one_mul _).symm
}⟩
lemma exists_fits {a b} (h : 4*a^3 + 27*b^2 ≠ 0) : ∃ T, Fits T a b := by
  have d : disc (-4 * (a:ℂ)) (-4 * (b:ℂ)) ≠ 0 := by
    rw [show disc (-4 * (a:ℂ)) (-4 * (b:ℂ)) = (discriminant a b : ℂ) by
      rw [disc,discriminant_cast]; ring]
    exact smooth_char_zero h
  obtain ⟨τ,e⟩ := surj_j (invariant (-4 * (a:ℂ)) (-4 * (b:ℂ)))
  rw [j_pairJ] at e
  obtain ⟨s,sne,h2,h3⟩ := scale_of_invariant (disc_ne (stdPair τ)) d e
  let T : Theta := ⟨τ,s,sne,default⟩
  have e2 : T.pair.g₂ = -4 * (a:ℂ) := T.scale.g₂.trans h2.symm
  have e3 : T.pair.g₃ = -4 * (b:ℂ) := T.scale.g₃.trans h3.symm
  exact ⟨T,by rw [Theta.A,e2]; ring, by rw [Theta.B,e3]; ring⟩
namespace Model
variable (E : Model)
lemma fits : Fits E.T E.a E.b where
  A := by
    rw [Theta.A,E.T.scale.g₂,E.g2,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring
  B := by
    rw [Theta.B,E.T.scale.g₃,E.g3,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring
def curve : Curve E.a E.b ℂ Pt := E.fits.curve
@[simp] lemma curve_x : E.curve.x = E.T.x := rfl
@[simp] lemma curve_y : E.curve.y = E.T.y := rfl
lemma on {P} (hp : P ≠ 0) : On E.a E.b (E.T.x P) (E.T.y P) := E.fits.on hp
lemma chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0) :
    Chord E.a (E.T.x P) (E.T.y P) (E.T.x Q) (E.T.y Q)
      (E.T.x (P+Q)) (E.T.y (P+Q)) (E.T.slope P Q) :=
  E.fits.chord hp hq hne
@[simp] lemma _s_auto_x (E : Model) (g : ℂ ≃+* ℂ) (P : Pt) : E.T.x (E.auto g P) = g (E.T.x P) := E.auto_x g P
@[simp] lemma _s_auto_y (E : Model) (g : ℂ ≃+* ℂ) (P : Pt) : E.T.y (E.auto g P) = g (E.T.y P) := E.auto_y g P
@[simp] lemma auto_one (P) : E.auto 1 P = P :=
  E.curve.ext (by simp) (E.auto_x ..) (E.auto_y ..)
lemma auto_mul (g h) (P) : E.auto (g*h) P = E.auto g (E.auto h P) := by
  apply E.curve.ext <;> simp
lemma auto_congr {g h : ℂ ≃+* ℂ} {P}
    (hx : g (E.T.x P) = h (E.T.x P)) (hy : g (E.T.y P) = h (E.T.y P)) :
    E.auto g P = E.auto h P := by
  apply E.curve.ext <;> simp [hx,hy]
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
