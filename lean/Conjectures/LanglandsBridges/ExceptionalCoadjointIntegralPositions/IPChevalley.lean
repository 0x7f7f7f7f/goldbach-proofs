import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPRootOps

/-
Adapted from the following files in lean/Conjectures/LanglandsBridges/E8IntegralHistoryDistance
Words.lean and Chevalley.lean
by wcwishson, verified in commit b2c23479333d24075af5df19931a6eeedeb1e0ff.
Licensed under Apache-2.0. The repository includes the license in LICENSE.

Changes for ExceptionalCoadjointIntegralPositions
The namespaces MX8 and AffO are now IPMX8 and IPAffO. The Ids structure from
Words.lean precedes the relations and their proofs from Chevalley.lean.
The root operators come from the companion IPRootOps file. The final ring1 in
gauss_core was moved after the branchwise simplification to act only on the
remaining goal.
-/

namespace IPAffO
open IPMX8

structure Ids (K : Type) [Field K] : Prop where
  zero : ∀ r, T r (0 : K) = 1
  add : ∀ {r : D}, root r → ∀ x y : K, T r x * T r y = T r (x+y)
  comm : ∀ {r s : D}, root r → root s → s ≠ -r → ¬root (r+s) →
    ∀ x y : K, T r x * T s y = T s y * T r x
  braid : ∀ {r s : D}, root r → root s → root (r+s) → ∀ x y : K, ∃ z : K,
    (z = 1 ∨ z = -1) ∧ T r x * T s y = T s y * T (r+s) (z*x*y) * T r x
  opp : ∀ {r : D}, root r → ∀ {x y : K}, 1-x*y ≠ 0 →
    T (-r) y * T r x = T r (x/(1-x*y)) * (N r (1-x*y)⁻¹ * N r (-1)) * T (-r) (y/(1-x*y))
  conj : ∀ {r s : D}, root r → root s → ∀ {x : K}, x ≠ 0 → ∃ z : K,
    (z = 1 ∨ z = -1) ∧
    (∀ y, N r x * T s y = T (σ r s) (z*x^(-b r s)*y) * N r x) ∧
    (∀ y, N r x * T (-s) y = T (σ r (-s)) (z*x^(-b r (-s))*y) * N r x)

end IPAffO

noncomputable section
namespace IPAffO
open IPMX8
variable {K : Type} [Field K] {u v w : D}

lemma adE_vanish (hu : root u) (hv : root v) (h : 0 ≤ b u v) :
    adE u (E v : M K) = 0 := by
  have hn : v ≠ -u := by
    rintro rfl
    rw [b_neg_right,show b u u = 2 from hu] at h
    omega
  rw [adE_E hu hv,ite_eq_right hn,E_nonroot (u+v) (by rw [root_add_iff hu hv]; omega),
    smul_zero]

lemma adE_act (hu : root u) (hv : root v) (h : b u v = -1) :
    adE u (E v : M K) = (sg u v : K) • E (u+v) := by
  rw [adE_E hu hv,ite_eq_right]
  rintro rfl
  rw [b_neg_right,show b u u = 2 from hu] at h
  omega

lemma adE_oppE (hu : root u) : adE u (E (-u) : M K) = -H u := by
  rw [adE_E hu ((root_neg_iff _).mpr hu),ite_eq_left rfl]

lemma adE_negRight (hu : root u) (hv : root v) :
    adE u (adE v (E (-v) : M K)) = (b u v : K) • E u := by
  rw [adE_oppE hv,map_neg,adE_H hu,neg_smul,neg_neg]

lemma adE_regular (hu : root u) (hv : root v) (hw : root w) (hn : w ≠ -v)
    (ht : w ≠ -(u+v)) :
    adE u (adE v (E w : M K)) =
    if b v w = -1 then ((sg v w : K)*sg u (v+w)) • E (u+v+w) else 0 := by
  rw [adE_E hv hw,ite_eq_right hn,map_smul]
  by_cases hp : root (v+w)
  · have hne : v+w ≠ -u := by
      intro h
      exact ht (by rw [show w = -u - v by rw [←h]; abel]; abel)
    rw [adE_E hu hp,ite_eq_right hne,ite_eq_left ((root_add_iff hv hw).mp hp),add_assoc,
      mul_smul]
  rw [ite_eq_right (mt (root_add_iff hv hw).mpr hp),E_nonroot _ hp,map_zero,smul_zero]

lemma b_total (hu : root u) (hv : root v) (hw : root w) (ht : root (u+v+w)) :
    b u v + b u w + b v w = -2 := by
  rw [root,b_add_self,b_add_self,b_add_left,show b u u = 2 from hu,show b v v = 2 from hv,
    show b w w = 2 from hw] at ht
  omega

lemma adE_near_neg (hu : root u) (hv : root v) (hb : b u v = 1) :
    adE u (adE v (E (-u) : M K)) = E v := by
  have h := (root_neg_iff u).mpr hu
  have ha : b v (-u) = -1 := by rw [b_neg_right,b_symm,hb]
  have hp := (root_add_iff hv h).mpr ha
  have h' : b u (v + -u) = -1 := by
    rw [b_add_right,hb,b_neg_right,show b u u = 2 from hu]; decide
  rw [adE_act hv h ha,map_smul,adE_act hu hp h',show u + (v + -u) = v by abel,
    sg_add_right,sg_neg_right,sg_neg_right,sg_self hu,sg_skew (.inr hb),← mul_smul]
  rcases sg_sign (K:=K) u v with hs|hs <;> simp [hs]

lemma adE_near (hu : root u) (hv : root v) (hb : b u v = 1) (X : M K) :
    adE u (adE v X) = cf (-v) X • E u + cf (-u) X • E v := by
  suffices h : adE u * adE v = ((cf (-v)).smulRight (E u) + (cf (-u)).smulRight (E v) : EndM K) by
    exact congrArg (fun f : EndM K => f X) h
  have hn : u ≠ v := by
    rintro rfl
    rw [show b u u = 2 from hu] at hb
    contradiction
  have hsum : ¬root (u+v) := by rw [root_add_iff hu hv,hb]; decide
  refine root_ext (fun d => ?_) (fun w hw => ?_)
  · rw [mul_apply_eq_comp,adE_H hv,map_smul,adE_vanish hu hv (by omega)]
    simp [cf_H]
  rw [mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,
    cf_E _ _ ((root_neg_iff _).mpr hv),cf_E _ _ ((root_neg_iff _).mpr hu)]
  by_cases h1 : w = -v
  · subst w
    simp [adE_negRight hu hv,hb,hn]
  by_cases h2 : w = -u
  · subst w
    simp [adE_near_neg hu hv hb,Ne.symm hn]
  have ht : w ≠ -(u+v) := by rintro rfl; exact hsum ((root_neg_iff _).mp hw)
  have hnr : ¬root (u+v+w) := by
    intro h
    have hq := b_total hu hv hw h
    rw [b_symm u w,b_symm v w] at hq
    have := neg_one_le_b hw hu h2
    have := neg_one_le_b hw hv h1
    omega
  rw [adE_regular hu hv hw h1 ht,E_nonroot _ hnr,ite_eq_right (Ne.symm h1),
    ite_eq_right (Ne.symm h2)]
  simp
end IPAffO
end

noncomputable section
namespace IPAffO
open IPMX8
variable {K : Type} [Field K] {u v w : D}

private lemma ortho_neg (hu : root u) (hv : root v) (hb : b u v = 0) :
    adE u (adE v (E (-v) : M K)) = adE v (adE u (E (-v) : M K)) := by
  rw [adE_negRight hu hv,adE_vanish hu ((root_neg_iff _).mpr hv) (by rw [b_neg_right,hb]; omega),
    hb,Int.cast_zero,zero_smul,map_zero]

lemma adE_ortho (hu : root u) (hv : root v) (hb : b u v = 0) (X : M K) :
    adE u (adE v X) = adE v (adE u X) := by
  suffices h : (adE u * adE v : EndM K) = adE v * adE u by
    exact congrArg (fun f : EndM K => f X) h
  have hb' : b v u = 0 := by rw [b_symm,hb]
  refine root_ext (fun d => ?_) (fun w hw => ?_)
  · rw [mul_apply_eq_comp,mul_apply_eq_comp,adE_H hu,adE_H hv,map_smul,map_smul,
      adE_vanish hu hv hb.ge,adE_vanish hv hu hb'.ge,smul_zero,smul_zero]
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  by_cases h1 : w = -v
  · subst w
    exact ortho_neg hu hv hb
  by_cases h2 : w = -u
  · subst w
    exact (ortho_neg hv hu hb').symm
  have ht : w ≠ -(u+v) := by
    rintro rfl
    rw [root_neg_iff,root_add_iff hu hv,hb] at hw
    contradiction
  rw [adE_regular hu hv hw h1 ht,adE_regular hv hu hw h2 (by rwa [add_comm]),add_comm v u]
  by_cases hh : root (u+v+w)
  · have hq := b_total hu hv hw hh
    have hy : -1 ≤ b u w := by rw [b_symm]; exact neg_one_le_b hw hu h2
    have hx : -1 ≤ b v w := by rw [b_symm]; exact neg_one_le_b hw hv h1
    rw [ite_eq_left (show b v w = -1 by omega),ite_eq_left (show b u w = -1 by omega),
      sg_add_right,sg_add_right,sg_symm hb]
    module
  rw [E_nonroot _ hh]
  simp

lemma adE_nonneg (hu : root u) (hv : root v) (hb : 0 ≤ b u v) (X : M K) :
    adE u (adE v X) = adE v (adE u X) := by
  by_cases h : u = v
  · rw [h]
  have := b_le_one hu hv h
  by_cases h0 : b u v = 0
  · exact adE_ortho hu hv h0 X
  rw [adE_near hu hv (by omega),adE_near hv hu (by rw [b_symm]; omega),add_comm]

lemma cf_negative_T (_hu : root u) (hv : root v) (hn : v ≠ -u) (x : K) (X : M K) :
    cf (-v) (T u x X) = cf (-v) X + x * sg u (u+v) * cf (-(u+v)) X := by
  have hh := (root_neg_iff _).mpr hv
  have hn' : -v ≠ u := by intro h; exact hn (by rw [← h,neg_neg])
  rw [T_apply,map_add,map_add,map_smul,map_smul,cf_E _ _ hh,ite_eq_right hn',
    cf_adE _ _ hh,ite_eq_right hn',show -v-u = -(u+v) by abel,sg_neg_right]
  simp [mul_assoc]

lemma cf_neg_stay (hu : root u) (hv : root v) (hb : 0 ≤ b u v) (x : K) (X : M K) :
    cf (-v) (T u x X) = cf (-v) X := by
  have hn : v ≠ -u := by
    rintro rfl
    rw [b_neg_right,show b u u = 2 from hu] at hb
    omega
  rw [cf_negative_T hu hv hn,cf_nonroot (-(u+v)) (by
    rw [root_neg_iff,root_add_iff hu hv]; omega),mul_zero,add_zero]

lemma adE_T_stay (hu : root u) (hv : root v) (hb : 0 ≤ b u v) (x : K) (X : M K) :
    T u x (adE v X) = adE v (T u x X) := by
  have hn : -u ≠ v := by
    rintro rfl
    rw [b_neg_right,show b u u = 2 from hu] at hb
    omega
  have hh := (root_neg_iff _).mpr hu
  rw [T_apply,T_apply,adE_nonneg hu hv hb,cf_adE _ _ hh,ite_eq_right hn,
    cf_nonroot (-u-v) (by rw [show -u-v = -(u+v) by abel,root_neg_iff,root_add_iff hu hv]; omega),
    map_add,map_add,map_smul,map_smul,adE_vanish hv hu (by rw [b_symm]; exact hb)]
  simp

lemma T_commute (hu : root u) (hv : root v) (hn : v ≠ -u) (hs : ¬root (u+v))
    (x y : K) : T u x * T v y = T v y * T u x := by
  have hb : 0 ≤ b u v := by
    have h : -1 ≤ b u v := by rw [b_symm]; exact neg_one_le_b hv hu hn
    rw [root_add_iff hu hv] at hs
    omega
  apply LinearMap.ext
  intro X
  rw [mul_apply_eq_comp,mul_apply_eq_comp,T_apply v,T_apply v,map_add,map_add,map_smul,
    map_smul,T_stay hu hv hb,cf_neg_stay hu hv hb,adE_T_stay hu hv hb]
end IPAffO
end

noncomputable section
namespace IPAffO
open IPMX8
variable {K : Type} [Field K] {u v w : D}

lemma adE_pair_neg (hu : root u) (hv : root v) (ht : root (u+v)) :
    adE u (adE v (E (-v) : M K)) - adE v (adE u (E (-v) : M K)) =
      (sg u v : K) • adE (u+v) (E (-v)) := by
  have hb := (root_add_iff hu hv).mp ht
  have hn := (root_neg_iff _).mpr hv
  have hp : b (u+v) (-v) = -1 := by
    rw [b_add_left,b_neg_right,b_neg_right,hb,show b v v = 2 from hv]; decide
  rw [adE_negRight hu hv,adE_vanish hu hn (by rw [b_neg_right,hb]; decide),map_zero,sub_zero,
    adE_act ht hn hp,sg_neg_right,sg_add_left,sg_self hv,add_neg_cancel_right,hb]
  rcases sg_sign (K:=K) u v with h|h <;> simp [h]

lemma adE_pair_sum (hu : root u) (hv : root v) (ht : root (u+v)) :
    adE u (adE v (E (-(u+v)) : M K)) - adE v (adE u (E (-(u+v)) : M K)) =
      (sg u v : K) • adE (u+v) (E (-(u+v))) := by
  have hb := (root_add_iff hu hv).mp ht
  have hn := (root_neg_iff _).mpr ht
  have hp : b u (-(u+v)) = -1 := by
    rw [b_neg_right,b_add_right,hb,show b u u = 2 from hu]; decide
  have hq : b v (-(u+v)) = -1 := by
    rw [b_neg_right,b_add_right,b_symm v u,hb,show b v v = 2 from hv]; decide
  rw [adE_act hv hn hq,adE_act hu hn hp,map_smul,map_smul,
    show v + -(u+v) = -u by abel,show u + -(u+v) = -v by abel,adE_oppE hu,adE_oppE hv,
    adE_oppE ht,H_add,sg_neg_right,sg_neg_right,sg_add_right,sg_add_right,
    sg_self hv,sg_self hu,sg_skew (.inl hb)]
  module

lemma adE_pair (hu : root u) (hv : root v) (ht : root (u+v)) (X : M K) :
    adE u (adE v X) - adE v (adE u X) = (sg u v : K) • adE (u+v) X := by
  suffices h : (adE u * adE v - adE v * adE u : EndM K) =
      (sg u v : K) • adE (u+v) by
    exact congrArg (fun f : EndM K => f X) h
  have hb := (root_add_iff hu hv).mp ht
  have hb' : b v u = -1 := by rw [b_symm,hb]
  refine root_ext (fun d => ?_) (fun w hw => ?_)
  · rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      LinearMap.smul_apply,adE_H hu,adE_H hv,adE_H ht,map_smul,map_smul,
      adE_act hu hv hb,adE_act hv hu hb',sg_skew (.inl hb),add_comm v u,b_add_left,Int.cast_add]
    module
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.smul_apply]
  by_cases h1 : w = -v
  · subst w
    exact adE_pair_neg hu hv ht
  by_cases h2 : w = -u
  · subst w
    have h := adE_pair_neg (K:=K) hv hu (by rwa [add_comm])
    rw [add_comm v u,sg_skew (.inl hb),neg_smul] at h
    rw [← neg_sub,h,neg_neg]
  by_cases h3 : w = -(u+v)
  · subst w
    exact adE_pair_sum hu hv ht
  rw [adE_regular hu hv hw h1 h3,adE_regular hv hu hw h2 (by rwa [add_comm]),add_comm v u,
    adE_E ht hw,ite_eq_right h3]
  by_cases hh : root (u+v+w)
  · have hq := b_total hu hv hw hh
    have hy : -1 ≤ b u w := by rw [b_symm]; exact neg_one_le_b hw hu h2
    have hx : -1 ≤ b v w := by rw [b_symm]; exact neg_one_le_b hw hv h1
    rw [sg_add_left,sg_add_right,sg_add_right,sg_skew (.inl hb)]
    by_cases he : b v w = -1
    · rw [ite_eq_left he,ite_eq_right (show b u w ≠ -1 by omega)]
      module
    rw [ite_eq_right he,ite_eq_left (show b u w = -1 by omega)]
    module
  rw [E_nonroot _ hh]
  simp

end IPAffO
end

noncomputable section
namespace IPAffO
open IPMX8
variable {K : Type} [Field K] {u v : D}

private lemma pair_norm (hu : root u) (hv : root v) (ht : root (u+v)) :
    b u (u+v) = 1 ∧ b v (u+v) = 1 ∧ v ≠ -u ∧ -u ≠ v := by
  have hb := (root_add_iff hu hv).mp ht
  have hn : v ≠ -u := by rintro rfl; rw [add_neg_cancel] at ht; exact not_root_zero ht
  refine ⟨?_,?_,hn,Ne.symm hn⟩
  · rw [b_add_right,show b u u = 2 from hu,hb]; decide
  rw [b_add_right,b_symm v u,show b v v = 2 from hv,hb]; decide

lemma adE_T_pair (hu : root u) (hv : root v) (ht : root (u+v)) (x : K) (X : M K) :
    T u x (adE v X) = adE v (T u x X) + (sg u v*x) • adE (u+v) (T u x X) := by
  have hb := (root_add_iff hu hv).mp ht
  obtain ⟨ha,_,_,hn⟩ := pair_norm hu hv ht
  have ha' : b (u+v) u = 1 := by rw [b_symm,ha]
  have hcoef : cf (-u) (adE v X) = sg u v * cf (-(u+v)) X := by
    rw [cf_adE _ _ ((root_neg_iff _).mpr hu),ite_eq_right hn,show -u-v = -(u+v) by abel,
      sg_neg_right,sg_add_right,sg_self hv,sg_skew (.inl hb),neg_mul_neg,mul_one,add_zero]
  have hax := sub_eq_iff_eq_add.mp (adE_pair hu hv ht X)
  rw [T_apply,T_apply,hcoef,hax,map_add,map_add,map_smul,map_smul,
    adE_act hv hu (by rw [b_symm,hb]),sg_skew (.inl hb),add_comm v u,map_add,map_add,
    map_smul,map_smul,adE_near ht hu ha',adE_vanish ht hu (by omega)]
  module

lemma T_near (hu : root u) (hv : root v) (hb : b u v = 1) (x y : K) (X : M K) :
    T u x (T v y X) =
    X + x • adE u X + y • adE v X +
      (x^2 * cf (-u) X + x*y*cf (-v) X) • E u +
      (y^2 * cf (-v) X + x*y*cf (-u) X) • E v := by
  rw [T_apply u,cf_neg_stay hv hu (by rw [b_symm]; omega),T_apply v,
    map_add,map_add,map_smul,map_smul,adE_near hu hv hb,adE_vanish hu hv (by omega)]
  module

lemma T_pair (hu : root u) (hv : root v) (ht : root (u+v)) (x y : K) :
    T u x * T v y = T v y * T (u+v) (sg u v*x*y) * T u x := by
  have hb := (root_add_iff hu hv).mp ht
  obtain ⟨ha,hc,hn,_⟩ := pair_norm hu hv ht
  apply LinearMap.ext
  intro X
  rw [mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,T_near hv ht hc,T_apply v,
    map_add,map_add,map_smul,map_smul,adE_T_pair hu hv ht,T_shift hu hv hb,
    cf_neg_stay hu ht (by omega),cf_negative_T hu hv hn,sg_add_right,sg_self hu]
  rcases sg_sign (K:=K) u v with hs|hs <;> rw [hs] <;> module

end IPAffO
end

noncomputable section
namespace IPAffO
open IPMX8
variable {K : Type} [Field K] {u v : D} {x : K}

private lemma coef_cancel (u v : D) (hx : x ≠ 0) :
    eta u (-v) * x ^ (-b u (-v)) * (eta u v * x ^ (-b u v)) = 1 := by
  rw [eta_neg,b_neg_right,neg_neg,mul_mul_mul_comm,eta_sq,one_mul,
    ← zpow_add₀ hx,add_neg_cancel,zpow_zero]

private lemma coef_mul (hu : root u) (v w : D) (hx : x ≠ 0) :
    sg v w * (eta u (v+w) * x ^ (-b u (v+w))) =
      (eta u v * x ^ (-b u v)) * (eta u w * x ^ (-b u w)) * sg (σ u v) (σ u w) := by
  rw [← mul_assoc,eta_mul hu,b_add_right,neg_add,zpow_add₀ hx]
  ring

private lemma opp_scale (A B C : M K) (a b y : K) (h : b*a = 1) :
    b • A - y • B + y^2 • a • C = b • (A - (a*y) • B + (a*y)^2 • C) := by
  rw [smul_add,smul_sub,← mul_smul,← mul_smul,← mul_smul,← mul_assoc b a y,h,one_mul,
    show b*(a*y)^2 = y^2*a by calc
      _ = b*a*(y^2*a) := by ring
      _ = _ := by rw [h,one_mul]]

lemma N_conj (hu : root u) (hv : root v) (hx : x ≠ 0) (y : K) :
    N u x * T v y = T (σ u v) (eta u v * x ^ (-b u v) * y) * N u x := by
  have hv' := σ_root hu hv
  refine root_ext (fun d => ?_) (fun w hw => ?_)
  · rw [mul_apply_eq_comp,mul_apply_eq_comp,T_H hv,map_sub,map_smul,N_H hu hx,
      N_E hu hv hx,T_H hv',σ_isometry hu]
    module
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  by_cases h : w = -v
  · subst w
    rw [T_oppE hv,map_add,map_sub,map_smul,map_smul,N_H hu hx,N_E hu hw hx,
      N_E hu hv hx,σ_neg,map_smul,T_oppE hv']
    exact opp_scale _ _ _ _ _ _ (coef_cancel u v hx)
  have h' : σ u w ≠ -σ u v := by rw [← σ_neg]; exact (σ_inj hu).ne h
  rw [T_E hv hw,ite_eq_right h,map_add,map_smul,N_E hu hw hx,map_smul,
    T_E hv' (σ_root hu hw),ite_eq_right h']
  by_cases hsum : root (v+w)
  · rw [N_E hu hsum hx,σ_add,smul_add,← mul_smul,← mul_smul,mul_assoc y (sg v w),
      coef_mul hu _ _ hx]
    module
  have hn : ¬root (σ u v + σ u w) := by
    rw [root_add_iff hv' (σ_root hu hw),σ_isometry hu,← root_add_iff hv hw]
    exact hsum
  rw [E_nonroot _ hsum,E_nonroot _ hn,map_zero,smul_zero,smul_zero,add_zero,add_zero]
end IPAffO
end

namespace IPAffO
open IPMX8
variable {K : Type} [Field K] {u v : D} {x y : K}

lemma gauss_core (hu : root u) (hd : 1-x*y ≠ 0) (S : EndM K)
    (hH : ∀ v : D, S (H v) = H v)
    (hE : ∀ v : D, root v → S (E v) = (1-x*y)^(-b u v) • E v) :
    T (-u) y * T u x = T u (x/(1-x*y)) * S * T (-u) (y/(1-x*y)) := by
  have hb : b u u = 2 := hu
  have hneg := (root_neg_iff _).mpr hu
  have hp : S (E u) = ((1-x*y)^2)⁻¹ • E u := by
    rw [hE u hu,hb,zpow_neg]
    norm_num
  have hm : S (E (-u)) = (1-x*y)^2 • E (-u) := by
    rw [hE _ hneg,b_neg_right,hb,neg_neg]
    norm_num
  apply root_ext
  · intro d
    simp only [mul_apply_eq_comp,T_H hu,T_neg_H hu,map_add,map_sub,map_smul,hH,hm,
      T_oppE hu,T_oppE' hu]
    match_scalars <;> field_simp [hd]
    ring1
  intro v hv
  by_cases he : v = u
  · subst v
    simp only [mul_apply_eq_comp,T_self hu,T_oppE' hu,T_oppE hu,T_H hu,hb,
      Int.cast_ofNat,map_add,map_smul,hH,hp,hm]
    match_scalars <;> field_simp [hd] <;> first | ring1 | (ring_nf; field_simp [hd,show 1-y*x ≠ 0 by rwa [mul_comm y]])
  by_cases hn : v = -u
  · subst v
    simp only [mul_apply_eq_comp,T_self hneg,T_oppE hu,T_oppE' hu,T_neg_H hu,
      hb,Int.cast_ofNat,map_add,map_sub,map_smul,hm]
    match_scalars <;> field_simp [hd] <;> ring1
  have hi := b_le_one hu hv (Ne.symm he)
  have hl := neg_one_le_b hv hu hn
  rw [b_symm] at hl
  rcases show b u v = -1 ∨ b u v = 0 ∨ b u v = 1 by omega with h|h|h
  · have hw := (root_add_iff hu hv).mpr h
    have hpw : b u (u+v) = 1 := by rw [b_add_right,hb,h];decide
    have hnv : 0 ≤ b (-u) v := by rw [b_neg_left,h];decide
    have hg : (sg u (u+v) : K) = -sg u v := by rw [sg_add_right,sg_self hu,neg_one_mul]
    simp only [mul_apply_eq_comp,T_shift hu hv h,map_add,map_smul,T_stay hneg hv hnv,
      T_shift_neg hu hw hpw,add_sub_cancel_left,hg,hE _ hv,h,neg_neg,zpow_one]
    rcases sg_sign (K:=K) u v with hs|hs <;> rw [hs] <;> match_scalars <;> field_simp [hd] <;> ring1
  · have hpv : 0 ≤ b u v := h.ge
    have hnv : 0 ≤ b (-u) v := by rw [b_neg_left,h,neg_zero]
    simp only [mul_apply_eq_comp,T_stay hu hv hpv,T_stay hneg hv hnv,
      hE _ hv,h,neg_zero,zpow_zero,one_smul]
  · have hw := (root_sub_iff hv hu).mpr (by rw [b_symm,h])
    have hpw : b u (v-u) = -1 := by rw [b_sub_right,hb,h];decide
    have hpv : 0 ≤ b u v := by omega
    have hg : (sg u (v-u) : K) = -sg u v := by
      rw [sub_eq_add_neg,sg_add_right,sg_neg_right,sg_self hu,mul_neg_one]
    simp only [mul_apply_eq_comp,T_stay hu hv hpv,T_shift_neg hu hv h,map_add,map_smul,
      hE _ hv,hE _ hw,hpw,h,zpow_neg,zpow_one,inv_inv,T_shift hu hw hpw,hg,
      show u+(v-u) = v by abel]
    rcases sg_sign (K:=K) u v with hs|hs <;> rw [hs] <;> match_scalars <;> field_simp [hd] <;> first | ring1 | (ring_nf; field_simp [hd,show 1-y*x ≠ 0 by rwa [mul_comm y]])
    ring1

end IPAffO

namespace IPAffO
open IPMX8
variable {K : Type} [Field K] {u v : D} {x y : K}

lemma n_cancel (hu : root u) (X : M K) : N u 1 (N u (-1) X) = X := by
  simp only [N,mul_apply_eq_comp,inv_one,inv_neg,T_cancel hu,T_cancel ((root_neg_iff _).mpr hu)]

theorem T_opp (hu : root u) (hd : 1-x*y ≠ 0) :
    T (-u) y * T u x = T u (x/(1-x*y)) * (N u (1-x*y)⁻¹ * N u (-1)) * T (-u) (y/(1-x*y)) := by
  apply gauss_core hu hd
  · intro v
    rw [mul_apply_eq_comp,N_H hu (neg_ne_zero.mpr one_ne_zero),N_H hu (inv_ne_zero hd),σ_inv hu]
  · intro v hv
    have he (w : D) (hw : root w) : N u (1-x*y)⁻¹ (E w) = (1-x*y)^(b u w) • N u 1 (E w) := by
      rw [N_E hu hw (inv_ne_zero hd),N_E hu hw one_ne_zero,one_zpow,mul_one,←mul_smul,inv_zpow,zpow_neg,inv_inv,mul_comm]
    have hcan := n_cancel hu (E v : M K)
    rw [N_E hu hv (neg_ne_zero.mpr one_ne_zero),map_smul] at hcan
    rw [mul_apply_eq_comp,N_E hu hv (neg_ne_zero.mpr one_ne_zero),map_smul,he _ (σ_root hu hv),
      σ_pair hu,smul_comm (eta u v * _) _,hcan]

end IPAffO

namespace IPAffO
open IPMX8

theorem ids (K : Type) [Field K] : Ids K where
  zero := T0
  add := T_add
  comm := T_commute
  braid := fun {u v} hu hv ht x y => ⟨sg u v,sg_sign u v,T_pair hu hv ht x y⟩
  opp := fun {_} hu {_ _} hd => T_opp hu hd
  conj := by
    intro u v hu hv x hx
    refine ⟨eta u v,eta_sign u v,N_conj hu hv hx,?_⟩
    intro y
    rw [N_conj hu ((root_neg_iff _).mpr hv) hx,eta_neg]

end IPAffO
