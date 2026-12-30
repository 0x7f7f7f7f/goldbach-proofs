import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldPrimaryRank.HeightPoly
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Projector
import Conjectures.CenterManuscripts.FieldPrimaryRank.Reduction
import Conjectures.CenterManuscripts.FieldValidityTest
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P010
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P011
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P012
import Conjectures.CenterManuscripts.MordellWeilIndex
import Mathlib
import Mathlib.Tactic.Linarith
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
section
noncomputable section
open WeierstrassCurve
namespace IntegralOrbit
section Valuations
variable {F Γ:Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
  (v:Valuation F Γ)
lemma strict_mul {a b c:F} (h:v a<v c) (k:v b≤v c) :
    v (a*b)<v (c^2):=by
  rw [map_mul,map_pow,sq]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h k zero_le (zero_le.trans_lt h)
lemma left_scale {a b:F} {g:Γ} (h:v a≤1) (k:v b<g) :
    v (a*b)<g:=by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le h).trans_lt k
lemma scale_pair {a b c d:F} (h:v a≤1) (k:v b≤v d) (l:v c<v d) :
    v (a*b*c)<v (d^2):=by
  rw [mul_assoc,mul_comm b]
  exact left_scale v h (strict_mul v l k)
variable {E:Affine F}
structure Good (E:Affine F):Prop where
  h2:v E.b₂≤1
  h4:v E.b₄≤1
  h6:v E.b₆≤1
  h8:v E.b₈≤1
  hd:v E.Δ⁻¹≤1
def nearZero (P:E.Point):Prop :=
  v (P.xRep 1)<v (P.xRep 0)
lemma near_pair {P Q:E.Point} (hp:nearZero v P) (hq:nearZero v Q) :
    v (P.sym2x Q 1)<v (P.sym2x Q 0)∧v (P.sym2x Q 2)<v (P.sym2x Q 0):=by
  unfold nearZero at *
  simp only [Affine.Point.sym2x,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.isValue]
  have h:=zero_le.trans_lt hp
  have k:=zero_le.trans_lt hq
  exact ⟨v.map_add_lt (by simpa only [map_mul] using mul_lt_mul_of_pos_left hq h)
    (by simpa only [map_mul] using mul_lt_mul_of_pos_right hp k),
    by change v (P.xRep 1*Q.xRep 1)<_
       simp only [map_mul]
       exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp hq.le zero_le k⟩
lemma near_right {P Q:E.Point}
    (hy:v (P.sym2x Q 1)<v (P.sym2x Q 0))
    (hz:v (P.sym2x Q 2)<v (P.sym2x Q 0)):nearZero v Q:=by
  by_contra hn
  have hq:=le_of_not_gt hn
  change v (P.xRep 0*Q.xRep 1+P.xRep 1*Q.xRep 0)<v (P.xRep 0*Q.xRep 0) at hy
  change v (P.xRep 1*Q.xRep 1)<v (P.xRep 0*Q.xRep 0) at hz
  have h₁:v (P.xRep 0*Q.xRep 0)≤v (P.xRep 0*Q.xRep 1):=by
    simp only [map_mul];gcongr
  have h₂:v (P.xRep 1*Q.xRep 0)≤v (P.xRep 1*Q.xRep 1):=by
    simp only [map_mul];gcongr
  rw [v.map_add_eq_of_lt_left (h₂.trans_lt (hz.trans_le h₁))] at hy
  exact hy.not_ge h₁
set_option maxHeartbeats 600000 in
open MvPolynomial in
lemma near_sub [DecidableEq F] (hg:Good v E) {P Q:E.Point}
    (hp:nearZero v P) (hq:nearZero v Q):nearZero v (P - Q):=by
  classical
  obtain ⟨hy,hz⟩:=near_pair v hp hq
  let X:=P.sym2x Q
  let f (i:Fin 3):=(E.addSubMap i).eval X
  obtain ⟨t,_,he⟩:=Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0:v (f 0)=v (X 0^2):=by
    simp only [f,addSubMap,Matrix.cons_val_zero,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
    have h4:=scale_pair v hg.h4 le_rfl hz
    have h6:=scale_pair v hg.h6 hy.le hz
    have h8:=left_scale v hg.h8 (show v (X 2^2)<v (X 0^2) by
      simpa only [sq] using strict_mul v hz hz.le)
    have u:=v.map_sub_eq_of_lt_left h4
    have w:=v.map_sub_eq_of_lt_left (h6.trans_eq u.symm)
    exact (v.map_sub_eq_of_lt_left (h8.trans_eq (w.trans u).symm)).trans (w.trans u)
  have h1:v (f 1)<v (f 0):=by
    rw [h0]
    simp only [f,addSubMap,Matrix.cons_val_one,Matrix.cons_val_zero,
      eval_add,eval_mul,eval_pow,eval_C,eval_X]
    have htwo:v 2≤1:=by simpa using v.map_natCast_le_one 2
    refine v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_
    · rw [mul_comm (2*_), ← mul_assoc,mul_comm _ 2]
      exact scale_pair v htwo le_rfl hy
    · exact scale_pair v hg.h2 le_rfl hz
    · exact scale_pair v hg.h4 hy.le hz
    · exact left_scale v hg.h6 (by simpa only [sq] using strict_mul v hz hz.le)
  have h2:v (f 2)<v (f 0):=by
    rw [h0]
    change v (eval X (MvPolynomial.X 1^2 - C 4*MvPolynomial.X 0*MvPolynomial.X 2))<_
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_pow]
    refine v.map_sub_lt ?_ (scale_pair v (by simpa using v.map_natCast_le_one 4) le_rfl hz)
    simpa only [sq] using strict_mul v hy hy.le
  have hf (i:Fin 3):v (f i)=v t*v ((P+Q).sym2x (P - Q) i):=by
    rw [← map_mul]
    exact congrArg v (congrFun he i).symm
  rw [hf,hf] at h1 h2
  exact near_right v (lt_of_mul_lt_mul_left' h1) (lt_of_mul_lt_mul_left' h2)
lemma bounded_x {P:E.Point} (h:¬ nearZero v P) :
    P.xRep 1=1∧v (P.xRep 0)≤1:=by
  cases P <;> simp [nearZero,Affine.Point.xRep] at h ⊢
  exact h
lemma sym_bound {P Q:E.Point} (hp:¬ nearZero v P) (hq:¬ nearZero v Q)
    (i:Fin 3):v (P.sym2x Q i)≤1:=by
  obtain ⟨ap,bp⟩:=bounded_x v hp
  obtain ⟨aq,bq⟩:=bounded_x v hq
  fin_cases i
  · change v (P.xRep 0*Q.xRep 0)≤1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le bp).trans bq
  · change v (P.xRep 0*Q.xRep 1+P.xRep 1*Q.xRep 0)≤1
    rw [ap,aq,mul_one,one_mul]
    exact v.map_add_le bp bq
  · change v (P.xRep 1*Q.xRep 1)≤1
    simp [ap,aq]
lemma regular_mul {a b:F} (ha:v a≤1) (hb:v b≤1):v (a*b)≤1:=by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans hb
variable [E.IsElliptic]
set_option maxHeartbeats 600000 in
open MvPolynomial in
lemma regular_coeff (hg:Good v E) {X:Fin 3→F} (hx:∀ j,v (X j)≤1)
    (i:Fin 3):v ((C (↑E.Δ'⁻¹:F)*addSubMapCoeff E (2,i)).eval X)≤1:=by
  rw [eval_mul,eval_C,Units.val_inv_eq_inv_val,coe_Δ']
  apply regular_mul v hg.hd
  have n4:v 4≤1:=by simpa using v.map_natCast_le_one 4
  have n5:v 5≤1:=by simpa using v.map_natCast_le_one 5
  have n6:v 6≤1:=by simpa using v.map_natCast_le_one 6
  have n8:v 8≤1:=by simpa using v.map_natCast_le_one 8
  have n12:v 12≤1:=by simpa using v.map_natCast_le_one 12
  have n27:v 27≤1:=by simpa using v.map_natCast_le_one 27
  have n28:v 28≤1:=by simpa using v.map_natCast_le_one 28
  have n32:v 32≤1:=by simpa using v.map_natCast_le_one 32
  fin_cases i <;> simp [addSubMapCoeff] <;>
    repeat' first
      | assumption
      | exact hx _
      | exact hg.h2
      | exact hg.h4
      | exact hg.h6
      | exact hg.h8
      | apply v.map_add_le
      | apply v.map_sub_le
      | apply regular_mul
      | rw [sq]
      | rw [v.map_neg]
open MvPolynomial in
lemma separate [DecidableEq F] (hg:Good v E) {P Q:E.Point}
    (hp:¬ nearZero v P) (hq:¬ nearZero v Q)
    (ha:¬ nearZero v (P+Q)) (hs:¬ nearZero v (P-Q)) :
    v (P.xRep 0 - Q.xRep 0)=1:=by
  have ap:=(bounded_x v hp).1
  have aq:=(bounded_x v hq).1
  obtain ⟨t,_,he⟩:=Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have tval:t=(P.xRep 0 - Q.xRep 0)^2:=by
    have u:=congrFun he 2
    change t*((P+Q).xRep 1*(P-Q).xRep 1) =
      eval (P.sym2x Q) (X 1^2 - C 4*X 0*X 2) at u
    rw [(bounded_x v ha).1,(bounded_x v hs).1,one_mul,mul_one,eval_sub,eval_pow,eval_X,
      eval_mul,eval_X,eval_mul,eval_X,eval_C] at u
    rw [u]
    change (P.xRep 0*Q.xRep 1+P.xRep 1*Q.xRep 0)^2 -
      4*(P.xRep 0*Q.xRep 0)*(P.xRep 1*Q.xRep 1)=_
    rw [ap,aq]
    ring
  apply le_antisymm (v.map_sub_le (bounded_x v hp).2 (bounded_x v hq).2)
  by_contra! h
  have ht:v t<1:=by
    rw [tval,map_pow]
    exact pow_lt_one₀ zero_le h (by decide)
  have H:=addSubMapCoeff_condition E (P.sym2x Q) 2
  change _=(P.xRep 1*Q.xRep 1)^4 at H
  rw [ap,aq,mul_one,one_pow] at H
  apply (lt_irrefl (1:Γ))
  conv_lhs=>rw [← v.map_one, ← H]
  apply v.map_sum_lt one_ne_zero
  intro j _
  rw [← show t*(P+Q).sym2x (P-Q) j=_ from congrFun he j]
  rw [v.map_mul,v.map_mul]
  exact (mul_le_of_le_one_left zero_le (regular_coeff v hg (sym_bound v hp hq) j)).trans_lt
    ((mul_le_of_le_one_right zero_le (sym_bound v ha hs j)).trans_lt ht)
open Finset in
lemma unit_moment {J:Type} [Fintype J] (i:J) (x c:J→F)
    (hc:∀ j,v (c j)=1) (hx:∀ j,v (x j)≤1)
    (hd:∀ j,j≠i→v (x i - x j)=1) :
    ∃ k:ℕ,v (∑ j,c j*x j^k)=1:=by
  classical
  by_contra h
  have h₀ (k:ℕ):v (∑ j,c j*x j^k)<1:=by
    refine lt_of_le_of_ne (v.map_sum_le fun j _ => ?_) (fun H=>h ⟨k,H⟩)
    rw [v.map_mul,map_pow,hc,one_mul]
    exact pow_le_one₀ zero_le (hx j)
  have hp (S:Finset J) (k:ℕ) :
      v (∑ j,c j*x j^k * ∏ u∈S,(x j - x u))<1:=by
    induction S using Finset.induction_on generalizing k with
    | empty=>simpa using h₀ k
    | @insert a S ha ih =>
      convert v.map_sub_lt (ih (k+1)) (left_scale v (hx a) (ih k)) using 2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [prod_insert ha,pow_succ]
      ring
  have H:=hp (univ.erase i) 0
  rw [Finset.sum_eq_single_of_mem i (mem_univ i)] at H
  · have u:v (∏ t∈univ.erase i,(x i - x t))=1:=by
      rw [map_prod]
      exact prod_eq_one (fun j hj=>hd j (mem_erase.mp hj).1)
    simp [v.map_mul,hc,u] at H
  · intro j _ hji
    rw [prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ j⟩) (sub_self _),mul_zero]
variable [DecidableEq F] {T:Type} [AddCommGroup T]
omit [E.IsElliptic] in
lemma not_near_doubles (hg:Good v E) (e:T →+ E.Point) (R:E.Point)
    (hR:∀ t, ¬ nearZero v (R+R+e t)) (P:E.Point) :
    ∃ U:E.Point,(U=0∨U=R) ∧
      ∀ t, ¬ nearZero v (P+U+(P+U)+e t):=by
  by_cases h:∀ t, ¬ nearZero v (P+P+e t)
  · exact ⟨0, .inl rfl,by simpa using h⟩
  push Not at h
  obtain ⟨s,hs⟩:=h
  refine ⟨R, .inr rfl,fun t ht=>hR (t-s) ?_⟩
  convert near_sub v hg ht hs using 1
  rw [map_sub]
  abel
lemma table (hg:Good v E) (e:T →+ E.Point)
    (he:∀ t,t≠0 → ¬ nearZero v (e t)) (P:E.Point)
    (hp:∀ t, ¬ nearZero v (P+P+e t)) :
    (∀ t,v ((P+e t).xRep 0)≤1) ∧
      ∀ t,t≠0→v ((P+e 0).xRep 0 - (P+e t).xRep 0)=1:=by
  have u (t:T):¬ nearZero v (P+e t):=by
    intro h
    have h':nearZero v (-(P+e t)):=by simpa only [nearZero,Affine.Point.xRep_neg] using h
    apply hp (t+t)
    convert near_sub v hg h h' using 1
    rw [map_add]
    abel
  refine ⟨fun t=>(bounded_x v (u t)).2,fun t ht=>separate v hg (u 0) (u t) ?_ ?_⟩
  · convert hp t using 2
    rw [map_zero]
    abel
  · convert he (-t) (neg_ne_zero.mpr ht) using 2
    rw [map_zero,map_neg]
    abel
end Valuations
open scoped NNReal
section Descent
variable {L F:Type} [Field L] [Field F] [Algebra L F]
lemma eigen_lift [Algebra.IsAlgebraic L F] (c:Gal(F/L)→F)
    (hc:∀ σ,c σ≠0) (hm:∀ σ τ,c (σ*τ)=c σ*σ (c τ))
    (a:F) (ha:∀ σ:Gal(F/L),σ a=a→c σ=1) :
    ∃ w:F,w≠0 ∧ ∀ σ:Gal(F/L),c σ*σ w=w:=by
  classical
  let O:=MulAction.orbit Gal(F/L) a
  have fin:O.Finite:=by
    apply ((minpoly L a).aroots F).toFinset.finite_toSet.subset
    rintro x ⟨σ,rfl⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩
    rw [← minpoly.algHom_eq σ.toAlgHom σ.injective a]
    exact minpoly.aeval _ _
  let:Fintype O:=fin.fintype
  have he (x:O):∃ σ:Gal(F/L),σ a=x.val:=x.2
  choose r hr using he
  have heq (x:O) (σ:Gal(F/L)) (h:σ a=x.val):c (r x)=c σ:=by
    have hj:(σ⁻¹*r x) a=a:=by
      change σ.symm (r x a)=_
      rw [hr, ← h,σ.symm_apply_apply]
    have:=hm σ (σ⁻¹*r x)
    rwa [ha _ hj,map_one,mul_one,mul_inv_cancel_left] at this
  let j:O:=⟨a,MulAction.mem_orbit_self _⟩
  obtain ⟨k,hk⟩:=unit_moment (1:Valuation F ℝ≥0) j Subtype.val (fun x=>c (r x))
    (fun x=>Valuation.one_apply_eq_one_iff.mpr (hc _))
    (fun _=>Valuation.one_apply_le_one _)
    (fun x hx=>Valuation.one_apply_eq_one_iff.mpr
      (sub_ne_zero.mpr fun e=>hx (Subtype.ext e.symm)))
  refine ⟨_,Valuation.one_apply_eq_one_iff.mp hk,fun σ => ?_⟩
  let e:O ≃ O:=MulAction.toPerm σ
  rw [map_sum,Finset.mul_sum]
  refine Eq.trans ?_ (e.sum_comp (fun x:O=>c (r x)*x.val^k))
  apply Finset.sum_congr rfl
  intro x _
  have hs:(σ*r x) a=(e x).val:=congrArg σ (hr x)
  rw [heq (e x) _ hs,hm,map_mul,map_pow, ← mul_assoc]
  rfl
end Descent
section LocalOrbit
variable {K F F' Γ:Type} [Field K] [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    [Algebra K F] [Algebra K F'] {E:Affine K}
abbrev pm (E:Affine K) (ι:F →ₐ[K] F'):=Affine.Point.map (W':=E) ι
lemma pm_rep (ι:F →ₐ[K] F') (P:(E.baseChange F).Point) (j:Fin 2) :
    (pm E ι P).xRep j=ι (P.xRep j):=by
  cases P <;> fin_cases j <;> simp [pm, ← Affine.Point.zero_def,Affine.Point.map_some,Affine.Point.xRep]
lemma local_unit [LinearOrderedCommGroupWithZero Γ] [(E.baseChange F).IsElliptic]
    (v:Valuation F Γ) (hg:Good v (E.baseChange F))
    {T:Type} [AddCommGroup T] [Fintype T] (e:T →+ (E.baseChange F).Point)
    (he:∀ t,t≠0 → ¬ nearZero v (e t))
    (R:(E.baseChange F).Point) (hR:∀ t, ¬ nearZero v (R+R+e t))
    (c:T→F) (hc:∀ t,v (c t)=1) (hm:∀ s t,c (s+t)=c s*c t)
    (P:(E.baseChange F).Point) :
    ∃ f:F,v f=1 ∧ ∀ (τ:F →ₐ[K] F) (s:T),(∀ t,τ (c t)=c t) →
      (∀ t,pm E τ (e t)=e t)→pm E τ R=R→pm E τ P=P+e s →
        c s*τ f=f:=by
  obtain ⟨U,hU,h⟩:=not_near_doubles v hg e R hR P
  obtain ⟨hu,hd⟩:=table v hg e he (P+U) h
  let x (t:T):=(P+U+e t).xRep 0
  obtain ⟨k,hk⟩:=unit_moment v 0 x c hc hu hd
  refine ⟨_,hk,fun τ s hτ hT h₁ h₂ => ?_⟩
  have h₃:pm E τ U=U:=by rcases hU with rfl|rfl;exact map_zero _;exact h₁
  rw [map_sum,Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft s) (fun t=>c t*x t^k))
  apply Finset.sum_congr rfl
  intro t _
  have ht:τ (x t)=x (s+t):=by
    unfold x
    rw [← pm_rep,map_add,map_add,hT,h₃,h₂,map_add]
    apply congrArg (fun V:(E.baseChange F).Point=>V.xRep 0)
    abel
  change _=c (s+t)*x (s+t)^k
  rw [map_mul,map_pow,hτ,ht,hm,mul_assoc]
end LocalOrbit
section Lift
variable {K A Γ:Type} [Field K] [Field A] [Algebra K A]
    [LinearOrderedCommGroupWithZero Γ]
lemma lifting (v:Valuation K Γ) (A:Type) [Field A] [Algebra K A] :
    ∃ V:ValuationSubring A,
      (∀ x,v x≤1→V.valuation (algebraMap K A x)≤1) ∧
      (∀ x,V.valuation (algebraMap K A x)=1→v x=1):=by
  let f:v.valuationSubring →+* A :=
    (algebraMap K A).comp v.valuationSubring.toSubring.subtype
  obtain ⟨V,h,hf⟩:=IsLocalRing.exists_factor_valuationRing f
  let g:=f.codRestrict V.toSubring h
  have small (x:K) (hx:v x≤1) (he:V.valuation (algebraMap K A x)=1) :
      v x=1:=by
    let t:v.valuationSubring:=⟨x,hx⟩
    have ht:IsUnit t:=IsUnit.of_map g t ((V.valuation_eq_one_iff (g t)).mpr he)
    exact (Valuation.valuationSubring.integers v).one_of_isUnit ht
  refine ⟨V,fun x hx=>(V.valuation_le_one_iff _).mpr (h ⟨x,hx⟩),fun x he => ?_⟩
  rcases v.valuationSubring.mem_or_inv_mem x with h₁|h₂
  · exact small x h₁ he
  have hi:=small x⁻¹ h₂ (by rw [map_inv₀,map_inv₀,he,inv_one])
  simpa only [map_inv₀,inv_eq_one] using hi
lemma fixed_scalar [IsGalois K A] {x:A} (h:∀ σ:Gal(A/K),σ x=x) :
    ∃ b:K,algebraMap K A b=x:=by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ=>h σ
lemma valuation_descent [IsGalois K A] {v:Valuation K Γ} {u:ValuationSubring A}
    (hu:∀ x,u.valuation (algebraMap K A x)=1→v x=1)
    (a:K) (m:ℕ) (w f:A) (hw:w≠0)
    (he:w^m=algebraMap K A a) (hf:u.valuation f=1)
    (hx:∀ σ:Gal(A/K),σ (w/f)=w/f) :
    ∃ b:K,b≠0∧v a=v b^m:=by
  have h0:f≠0:=by rintro rfl;simp at hf
  obtain ⟨b,hb⟩:=fixed_scalar hx
  have hb0:b≠0:=fun h=>div_ne_zero hw h0 (hb.symm.trans (by rw [h,map_zero]))
  have t:v (a/b^m)=1:=by
    apply hu
    rw [map_div₀,map_pow,hb, ← he,div_pow,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _
      (pow_ne_zero _ hw),map_pow,hf,one_pow]
  rw [map_div₀,map_pow,div_eq_one_iff_eq (pow_ne_zero _ (v.ne_zero_iff.mpr hb0))] at t
  exact ⟨b,hb0,t⟩
end Lift
open NumberField IsDedekindDomain
open scoped WithZero
abbrev Place (L:Type) [Field L] [NumberField L]:=HeightOneSpectrum (𝓞 L)
section Primes
variable {K L:Type} [Field K] [NumberField K] [Field L] [NumberField L]
lemma place_power (p:Place L) (a:Lˣ) (m:ℕ)
    (h:∃ b:p.adicCompletion L,b≠0 ∧
      Valued.v (algebraMap L (p.adicCompletion L) a.val)=Valued.v b^m) :
    p.valuationOfNeZeroMod m (QuotientGroup.mk a)=1:=by
  rw [p.valuationOfNeZeroMod_mk_eq_one_iff]
  obtain ⟨b,hb,h⟩:=h
  let t:=WithZero.unzero (Valued.v.ne_zero_iff.mpr hb)
  have hu:p.valuationOfNeZero a=t^m:=by
    rw [p.valuationOfNeZero_eq_iff,WithZero.coe_pow,WithZero.coe_unzero, ← h]
    exact (HeightOneSpectrum.adicCompletion.valued_coe L p a.val).symm
  rw [hu,toAdd_pow,nsmul_eq_mul]
  exact dvd_mul_right _ _
open HeightOneSpectrum UniformSpace in
lemma over_place [Algebra K L] (p:Place L) :
    ∃ q:Place K,Nonempty (q.adicCompletion K →ₐ[K] p.adicCompletion L):=by
  let q:=p.under (𝓞 K)
  have hl:p.asIdeal.LiesOver q.asIdeal:=by
    dsimp [q,under]
    infer_instance
  let f:=algebraMap (WithVal (q.valuation K)) (WithVal (p.valuation L))
  have hc:Continuous f:=(uniformContinuous_algebraMap_liesOver K L q p).continuous
  let h:=(adicCompletion.equiv L p).symm.toRingHom.comp
    ((Completion.mapRingHom f hc).comp (adicCompletion.equiv K q).toRingHom)
  refine ⟨q,⟨⟨h, ?_⟩⟩⟩
  intro x
  apply (adicCompletion.equiv L p).injective
  change Completion.mapRingHom f hc (↑(WithVal.toVal (q.valuation K) x))=_
  rw [Completion.mapRingHom_coe]
  rfl
end Primes
section Transport
variable {K F A:Type} [Field K] [Field F] [Field A]
    [Algebra K F] [Algebra K A]
lemma pull_aut [Normal K F] (i:F →ₐ[K] A) (τ:Gal(A/K)) :
    ∃ σ:Gal(F/K), ∀ x,τ (i x)=i (σ x):=by
  let:=i.toRingHom.toAlgebra
  have:IsScalarTower K F A := .of_algebraMap_eq fun x=>(i.commutes x).symm
  exact ⟨τ.restrictNormal F,fun x=>(τ.restrictNormal_commutes F x).symm⟩
lemma factor [Algebra.IsAlgebraic K F] {B:Type} [Field B] [Algebra K B]
    [IsAlgClosed B] (i:F →ₐ[K] A) (j:B →ₐ[K] A) :
    ∃ f:F →ₐ[K] B,j.comp f=i:=by
  let:=j.toRingHom.toAlgebra
  have:IsScalarTower K B A := .of_algebraMap_eq fun x=>(j.commutes x).symm
  obtain ⟨f,rfl⟩:=(Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F:=K)
    (K:=F) A B fun _=>IsAlgClosed.splits _).surjective i
  exact ⟨f,by ext x;exact (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply
    (F:=K) A B (fun _=>IsAlgClosed.splits _) f x).symm⟩
lemma pm_res {V:Type} [Field V] [Algebra K V] [Algebra V F] [IsScalarTower K V F]
    [DecidableEq F] (E:Affine K) (τ:Gal(F/V)) (P:(E.baseChange F).Point) :
    Affine.Point.map (W':=E) τ.toAlgHom P=pm E (τ.restrictScalars K).toAlgHom P:=by
  cases P <;> rfl
open ArithmeticFibre
lemma soluble_extend (E:WeierstrassCurve K) (z:G K→B E)
    {V W:Type} [Field V] [Field W] [Algebra K V] [Algebra K W]
    (i:V →ₐ[K] W) (h:soluble E z V):soluble E z W:=by
  classical
  intro ι
  let:=i.toRingHom.toAlgebra
  have:IsScalarTower K V W := .of_algebraMap_eq fun x=>(i.commutes x).symm
  have:IsScalarTower K V (AlgebraicClosure W) := .to₁₂₄ K V W (AlgebraicClosure W)
  let j:AlgebraicClosure V →ₐ[V] AlgebraicClosure W:=IsAlgClosed.lift
  let f:=j.restrictScalars K
  obtain ⟨ι₀,rfl⟩:=factor ι f
  obtain ⟨P,hP⟩:=h ι₀
  refine ⟨pm E.toAffine f P,fun τ σ H => ?_⟩
  obtain ⟨ρ,hρ⟩:=pull_aut j (τ.restrictScalars V)
  have h₀ (x:L K):ρ (ι₀ x)=ι₀ (σ x) :=
    j.injective ((hρ (ι₀ x)).symm.trans (H x))
  have ht:(τ.restrictScalars K).toAlgHom.comp f =
      f.comp (ρ.restrictScalars K).toAlgHom:=by ext x;exact hρ x
  rw [← Affine.Point.map_map,hP ρ σ h₀,map_sub,pm_res _ ρ,pm_res _ τ]
  unfold pm
  rw [Affine.Point.map_map,Affine.Point.map_map,ht]
end Transport
open ArithmeticFibre Filter
section GoodPlaces
variable {M K:Type} [Field M] [NumberField M] [Field K]
lemma integral_cofinite (x:M) :
    ∀ᶠ p:Place M in cofinite,p.valuation M x≤1:=by
  by_cases h:x=0
  · simp [h]
  have u:∀ᶠ p:Place M in cofinite,p.valuation M x=1 :=
    eventually_cofinite.mpr (HeightOneSpectrum.finite_setOf_valuation_ne_one h)
  exact u.mono (fun _ he=>he.le)
lemma good_places (W:Affine M) :
    ∀ᶠ p:Place M in cofinite,Good (p.valuation M) W:=by
  filter_upwards [integral_cofinite W.b₂,integral_cofinite W.b₄,integral_cofinite W.b₆,
    integral_cofinite W.b₈,integral_cofinite W.Δ⁻¹] with p a b c d e
  exact ⟨a,b,c,d,e⟩
variable {A Γ:Type} [Field A] [Algebra K A] [Algebra K M] [Algebra M A]
    [IsScalarTower K M A] [LinearOrderedCommGroupWithZero Γ]
lemma good_transfer (E:Affine K) (p:Place M) (v:Valuation A Γ)
    (hp:Good (p.valuation M) (E.baseChange M))
    (hv:∀ x,p.valuation M x≤1→v (algebraMap M A x)≤1) :
    Good v (E.baseChange A):=by
  obtain ⟨a,b,c,d,e⟩:=hp
  constructor
  all_goals
    simp only [Affine.baseChange,baseChange,WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄,WeierstrassCurve.map_b₆,WeierstrassCurve.map_b₈,
      WeierstrassCurve.map_Δ,IsScalarTower.algebraMap_apply K M A, ← map_inv₀] at *
    apply hv
    assumption
end GoodPlaces
open scoped Classical
section Split
variable {K:Type} [Field K] {E:WeierstrassCurve K}
    (M:IntermediateField K (L K))
lemma closure:IsAlgClosure M (L K) :=
  ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=K) M⟩
def Fix (P:B E):=∀ σ:Gal(L K/M),act E (σ.restrictScalars K) P=P
def IntegralAt [NumberField M] (p:Place M) (P:B E):Prop :=
  P≠0 ∧ ∃ x:M,algebraMap M (L K) x=P.xRep 0∧p.valuation M x≤1
lemma integral_at_cofinite [NumberField M] (P:B E) (hP:P≠0) (hf:Fix M P) :
    ∀ᶠ p:Place M in cofinite,IntegralAt M p P:=by
  have:IsAlgClosure M (L K):=closure M
  have hx (σ:Gal(L K/M)):σ (P.xRep 0)=P.xRep 0:=by
    change σ.restrictScalars K (P.xRep 0)=_
    exact (pm_rep (E:=E.toAffine) (σ.restrictScalars K).toAlgHom P 0).symm.trans
      (congrArg (fun Q:B E=>Q.xRep 0) (hf σ))
  obtain ⟨x,hx'⟩:=fixed_scalar hx
  filter_upwards [integral_cofinite x] with p hp
  exact ⟨hP,x,hx',hp⟩
lemma integral_transfer [NumberField M] {A Γ:Type} [Field A] [Algebra M A] [Algebra K A]
    [IsScalarTower K M A] [DecidableEq A] [LinearOrderedCommGroupWithZero Γ]
    (p:Place M) (v:Valuation A Γ)
    (hv:∀ x,p.valuation M x≤1→v (algebraMap M A x)≤1)
    (ι:L K →ₐ[M] A) (P:B E) (h:IntegralAt M p P) :
    ¬ nearZero v (pm E.toAffine (ι.restrictScalars K) P):=by
  obtain ⟨hP,x,hx,hv'⟩:=h
  have hy:P.xRep 1=1:=by
    cases P
    · exact (hP rfl).elim
    · rfl
  unfold nearZero
  rw [pm_rep,pm_rep,hy,map_one,map_one, ← hx]
  change ¬ 1<v (ι _)
  rw [ι.commutes]
  exact not_lt.mpr (hv _ hv')
end Split
section Specialize
variable {K:Type} [Field K] {E:WeierstrassCurve K}
    {M:IntermediateField K (L K)} [NumberField M]
    {T:Type} [AddCommGroup T]
structure Regular (p:Place M) (e:T →+ B E) (R:B E):Prop where
  curve:Good (p.valuation M) (E.toAffine.baseChange M)
  tors:∀ t,t≠0→IntegralAt M p (e t)
  aux:∀ t,IntegralAt M p (R+R+e t)
lemma regular_cofinite [Finite T] {e:T →+ B E} (he:Function.Injective e)
    (he':∀ t,Fix M (e t)) (R:B E) (hR:Fix M R)
    (hoff:∀ t,R+R+e t≠0) :
    ∀ᶠ p:Place M in cofinite,Regular p e R:=by
  have u:∀ᶠ p:Place M in cofinite, ∀ t,t≠0→IntegralAt M p (e t):=by
    rw [eventually_all]
    intro t
    by_cases ht:t=0
    · exact Eventually.of_forall fun _ h=>(h ht).elim
    filter_upwards [integral_at_cofinite M (e t)
      (fun h=>ht (he (h.trans (map_zero e).symm))) (he' t)] with _ hp
    exact fun _=>hp
  have w:∀ᶠ p:Place M in cofinite, ∀ t,IntegralAt M p (R+R+e t):=by
    rw [eventually_all]
    intro t
    refine integral_at_cofinite M _ (hoff t) (fun σ => ?_)
    rw [map_add,map_add,hR σ,he' t σ]
  filter_upwards [good_places (E.toAffine.baseChange M),u,w] with p a b c
  exact ⟨a,b,c⟩
omit [NumberField M] in
lemma fix_commute {A:Type} [Field A] [Algebra K A] [Algebra M A] [IsScalarTower K M A]
    [DecidableEq A] (ι:L K →ₐ[M] A) (τ:Gal(A/K)) (σ:Gal(L K/M))
    (hσ:∀ x,τ (ι x)=ι (σ x)) (R:B E) (hR:Fix M R) :
    pm E.toAffine τ.toAlgHom (pm E.toAffine (ι.restrictScalars K) R) =
      pm E.toAffine (ι.restrictScalars K) R:=by
  have h:τ.toAlgHom.comp (ι.restrictScalars K) =
      (ι.restrictScalars K).comp (σ.restrictScalars K).toAlgHom:=by ext x;exact hσ x
  unfold pm
  rw [Affine.Point.map_map,h, ← Affine.Point.map_map,show Affine.Point.map
    (W':=E.toAffine) (σ.restrictScalars K).toAlgHom R=R from hR σ]
abbrev Dual (T F:Type) [AddCommGroup T] [Field F]:=Multiplicative T →* Fˣ
def valc (χ:Dual T (L K)) (s:T):L K := ↑(χ (Multiplicative.ofAdd s))
lemma character_pow {t:T} {m:ℕ} (χ:Dual T (L K)) (h:m•t=0) :
    valc χ t^m=1:=by
  unfold valc
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul,h,ofAdd_zero,map_one,
    Units.val_one]
lemma closed_lift {M A F:Type} [Field M] [Field F] [Field A] [Algebra M F]
    [Algebra M A] [IsAlgClosure M F] [IsAlgClosed A]:Nonempty (F →ₐ[M] A) :=
  ⟨IsAlgClosed.lift⟩
set_option maxHeartbeats 650000 in
lemma local_power [E.IsElliptic] [Fintype T] {e:T →+ B E} (he:∀ t,Fix M (e t))
    (R:B E) (hR:Fix M R) (χ:Dual T (L K))
    (hχ:∀ (σ:Gal(L K/M)) t,σ (valc χ t)=valc χ t)
    (p:Place M) (hp:Regular p e R)
    {m:ℕ} (hm:m≠0) (hT:∀ t:T,m•t=0)
    {V Γ:Type} [Field V] [CharZero V] [Algebra M V] [Algebra K V] [IsScalarTower K M V]
    [LinearOrderedCommGroupWithZero Γ] (v:Valuation V Γ)
    (hv:∀ x:M,p.valuation M x≤1→v (algebraMap M V x)≤1)
    (z:G K→T) (hz:soluble E (fun σ=>e (z σ)) V)
    (w:L K) (hw:w≠0)
    (heig:∀ σ:Gal(L K/M),valc χ (z (σ.restrictScalars K))*σ w=w)
    (a:Mˣ) (ha:w^m=algebraMap M (L K) a.val) :
    ∃ b:V,b≠0∧v (algebraMap M V a.val)=v b^m:=by
  let A:=AlgebraicClosure V
  have:IsAlgClosure M (L K):=closure M
  have:IsScalarTower K M A := .to₁₂₄ K M V A
  have:(E.toAffine.baseChange A).IsElliptic :=
    ⟨by simpa only [Affine.baseChange,baseChange,WeierstrassCurve.map_Δ] using
      E.isUnit_Δ.map (algebraMap K A)⟩
  obtain ⟨ι⟩:=closed_lift (M:=M) (A:=A) (F:=L K)
  let i:=ι.restrictScalars K
  let j:=pm E.toAffine i
  obtain ⟨u,hu,hu'⟩:=lifting v A
  have small (x:M) (hx:p.valuation M x≤1):u.valuation (algebraMap M A x)≤1:=by
    rw [IsScalarTower.algebraMap_apply M V A]
    exact hu _ (hv x hx)
  have hg:=good_transfer E.toAffine p u.valuation hp.curve small
  have nb:=integral_transfer (E:=E) M p u.valuation small ι
  have tr (t:T) (ht:t≠0):¬ nearZero u.valuation (j (e t)) :=
    nb _ (hp.tors t ht)
  have ar (t:T):¬ nearZero u.valuation (j R+j R+j (e t)):=by
    rw [← map_add, ← map_add]
    exact nb _ (hp.aux t)
  let c t:=ι (valc χ t)
  have hc (t:T):u.valuation (c t)=1:=by
    apply (pow_eq_one_iff_of_nonneg zero_le hm).mp
    unfold c
    rw [← map_pow, ← map_pow,character_pow χ (hT t),map_one,map_one]
  have hm' (s t:T):c (s+t)=c s*c t:=by
    unfold c valc
    rw [ofAdd_add,map_mul,Units.val_mul,map_mul]
  obtain ⟨P,hP⟩:=hz i
  obtain ⟨f,hf,huf⟩:=local_unit (E:=E.toAffine) u.valuation hg (j.comp e) tr
    (j R) ar c hc hm' P
  refine valuation_descent hu' _ m (ι w) f ((map_ne_zero ι).mpr hw) ?_ hf ?_
  · rw [← map_pow,ha,ι.commutes, ← IsScalarTower.algebraMap_apply M V A]
  intro τ
  obtain ⟨σ,hσ⟩:=pull_aut ι (τ.restrictScalars M)
  let s:=z (σ.restrictScalars K)
  have H:=fix_commute (E:=E) ι (τ.restrictScalars K) σ hσ
  have hp':pm E.toAffine (τ.restrictScalars K).toAlgHom P=P+(j.comp e) s:=by
    have b:=hP τ (σ.restrictScalars K) hσ
    rw [pm_res] at b
    exact sub_eq_iff_eq_add.mp b.symm |>.trans (add_comm _ _)
  have tf:c s*τ f=f :=
    huf (τ.restrictScalars K).toAlgHom s
      (fun t=>(hσ _).trans (congrArg ι (hχ σ t))) (fun t=>H _ (he t)) (H R hR) hp'
  have tw:c s*τ (ι w)=ι w:=by
    change ι _*τ.restrictScalars M (ι w)=_
    rw [hσ, ← map_mul]
    exact congrArg ι (heig σ)
  have cn:c s≠0:=fun h=>one_ne_zero ((hc s).symm.trans (by rw [h,map_zero]))
  rw [map_div₀, ← mul_div_mul_left _ _ cn,tf,tw]
set_option maxHeartbeats 600000 in
lemma local_mem [NumberField K] [E.IsElliptic] [Fintype T]
    {e:T →+ B E} (he:∀ t,Fix M (e t))
    (R:B E) (hR:Fix M R) (χ:Dual T (L K))
    (hχ:∀ (σ:Gal(L K/M)) t,σ (valc χ t)=valc χ t)
    (p:Place M) (hp:Regular p e R)
    {m:ℕ} (hm:m≠0) (hT:∀ t:T,m•t=0)
    (z:G K→T) (hz:∀ q:Place K,soluble E (fun σ=>e (z σ)) (q.adicCompletion K))
    (w:L K) (hw:w≠0)
    (heig:∀ σ:Gal(L K/M),valc χ (z (σ.restrictScalars K))*σ w=w)
    (a:Mˣ) (ha:w^m=algebraMap M (L K) a.val) :
    p.valuationOfNeZeroMod m (QuotientGroup.mk a)=1:=by
  obtain ⟨q,⟨i⟩⟩:=over_place (K:=K) p
  have h:=soluble_extend E _ i (hz q)
  let V:=p.adicCompletion M
  have:CharZero V:=⟨fun x y h=>Nat.cast_injective (R:=M)
    ((algebraMap M V).injective (by simpa only [map_natCast] using h))⟩
  exact place_power p a m
    (local_power he R hR χ hχ p hp hm hT (Valued.v (R:=V))
      (fun x hx=>(HeightOneSpectrum.adicCompletion.valued_coe M p x).trans_le hx)
      z h w hw heig a ha)
end Specialize
section Character
variable {D F:Type} [Field D] [Field F] [Algebra D F]
lemma same_eigen {m:ℕ} (fixed:∀ (σ:Gal(F/D)) x,x^m=1→σ x=x)
    {a b:Dˣ} (he:(QuotientGroup.mk a:Units.modPow D m)=QuotientGroup.mk b)
    {w u:F} (hw:w≠0) (hu:u≠0)
    (ha:w^m=algebraMap D F a.val) (hb:u^m=algebraMap D F b.val)
    (σ:Gal(F/D)) (c d:F) (hc:c*σ w=w) (hd:d*σ u=u) :
    c=d:=by
  obtain ⟨x,hx⟩:=MonoidHom.mem_range.mp (QuotientGroup.eq.mp he)
  rw [powMonoidHom_apply] at hx
  let r:=algebraMap D F x.val
  have hr:r^m=(w^m)⁻¹*u^m:=by
    rw [ha,hb,← map_inv₀,← map_mul]
    unfold r
    rw [← map_pow, ← Units.val_pow_eq_pow_val,hx,Units.val_mul,Units.val_inv_eq_inv_val]
  have hr0:r≠0:=(map_ne_zero _).mpr x.ne_zero
  have t:(w/u*r)^m=1:=by
    rw [mul_pow,div_pow,hr]
    field_simp
  have hσ:=fixed σ _ t
  rw [map_mul,map_div₀,show σ r=r from σ.commutes x.val] at hσ
  have eq:=(div_eq_div_iff ((map_ne_zero σ).mpr hu) hu).mp
    (mul_right_cancel₀ hr0 hσ)
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr hw)
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr hu)
  rw [hc,mul_right_comm d,hd]
  rw [← eq,mul_comm]
end Character
section Kernels
open Topology
variable {K:Type} [Field K] {E:WeierstrassCurve K} {m:ℕ}
    {T:Type} [AddCommGroup T]
lemma fixed_near (P:B E):∀ᶠ σ:G K in 𝓝 1,act E σ P=P:=by
  have h:=(IsLocallyConstant.iff_eventually_eq _).mp (locally E P) 1
  have u:act E 1 P=P:=by
    cases P
    · rfl
    · rfl
  filter_upwards [h] with σ hσ
  change act E σ P - P=act E 1 P - P at hσ
  exact (sub_left_inj.mp hσ).trans u
lemma split_field [Finite T] (e:T →+ B E) (R:B E) (hm:m≠0) :
    ∃ M:IntermediateField K (L K),FiniteDimensional K M∧(∀ t,Fix M (e t))∧Fix M R ∧
      ∀ (σ:Gal(L K/M)) x,x^m=1→σ x=x:=by
  let μ:=(Polynomial.nthRoots m (1:L K)).toFinset
  have he:∀ᶠ σ:G K in 𝓝 1, ∀ t,act E σ (e t)=e t :=
    eventually_all.mpr fun _=>fixed_near _
  have hu:∀ᶠ σ:G K in 𝓝 1, ∀ x:μ,σ x=x :=
    eventually_all.mpr fun x=>constant_coord (K:=K) x.val 1
  obtain ⟨M,hM,h⟩:=(krullTopology_mem_nhds_one_iff K (L K) _).mp
    (he.and ((fixed_near R).and hu))
  have hfix (σ:Gal(L K/M)):σ.restrictScalars K∈M.fixingSubgroup:=by
    apply (M.mem_fixingSubgroup_iff _).mpr
    exact fun x hx=>σ.commutes (⟨x,hx⟩:M)
  refine ⟨M,hM,fun t σ=>(h (hfix σ)).1 t,fun σ=>(h (hfix σ)).2.1, ?_⟩
  intro σ x hx
  exact (h (hfix σ)).2.2 ⟨x,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hm)).mpr hx)⟩
structure Admissible [NumberField K] (e:T →+ B E) (z:G K→T):Prop where
  cont:IsLocallyConstant (fun σ=>e (z σ))
  law:∀ σ τ,e (z (σ*τ))=e (z σ)+act E σ (e (z τ))
  sol:∀ q:Place K,soluble E (fun σ=>e (z σ)) (q.adicCompletion K)
variable [NumberField K] {e:T →+ B E} {z:G K→T}
lemma stabilizer_element (he:Function.Injective e) (hz:Admissible e z) :
    ∃ a:L K, ∀ σ:G K,σ a=a→z σ=0:=by
  have h1:e (z 1)=0:=by
    have hh:=hz.law 1 1
    rw [one_mul,show act E 1 (e (z 1))=e (z 1) by cases e (z 1) <;> rfl] at hh
    exact (left_eq_add.mp hh)
  obtain ⟨M,_,h⟩:=(krullTopology_mem_nhds_one_iff K (L K) _).mp
    ((IsLocallyConstant.iff_eventually_eq _).mp hz.cont 1)
  obtain ⟨x,hx⟩:=Field.exists_primitive_element K M
  have H:Algebra.adjoin K ({x}:Set M) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra,hx,IntermediateField.top_toSubalgebra]
  refine ⟨x,fun σ hs=>he ?_⟩
  have hh:σ.toAlgHom.comp M.val=M.val:=by
    apply AlgHom.ext_of_adjoin_eq_top H
    rintro y (rfl:y=x)
    exact hs
  have hi:σ∈M.fixingSubgroup :=
    (M.mem_fixingSubgroup_iff σ).mpr fun y hy=>DFunLike.congr_fun hh ⟨y,hy⟩
  rw [map_zero, ← h1]
  exact h hi
end Kernels
section Parameters
variable {K:Type} [Field K] [NumberField K] {E:WeierstrassCurve K}
    {T:Type} [AddCommGroup T] {M:IntermediateField K (L K)}
    {e:T →+ B E} {R:B E} {m:ℕ}
set_option maxHeartbeats 600000 in
lemma parameter [NumberField M] [E.IsElliptic] [Fintype T] (hm:m≠0)
    (hT:∀ t:T,m•t=0) (hi:Function.Injective e) (he:∀ t,Fix M (e t))
    (hR:Fix M R) (fixed:∀ (σ:Gal(L K/M)) x,x^m=1→σ x=x)
    (χ:Dual T (L K)) (z:G K→T) (hz:Admissible e z) :
    ∃ a:Mˣ,(QuotientGroup.mk a:Units.modPow M m) ∈
        selmerGroup (K:=M) (n:=m) (S:={p:Place M | ¬ Regular p e R}) ∧
      ∃ w:L K,w≠0∧w^m=algebraMap M (L K) a.val ∧
        ∀ σ:Gal(L K/M),valc χ (z (σ.restrictScalars K))*σ w=w:=by
  have:IsAlgClosure M (L K):=closure M
  let c (σ:Gal(L K/M)):=valc χ (z (σ.restrictScalars K))
  have hχ (σ:Gal(L K/M)) (t:T):σ (valc χ t)=valc χ t :=
    fixed σ _ (character_pow χ (hT _))
  have hc (σ):c σ≠0:=Units.ne_zero _
  have hl (σ τ:Gal(L K/M)):c (σ*τ)=c σ*σ (c τ):=by
    have add:z ((σ*τ).restrictScalars K)=z (σ.restrictScalars K) +
        z (τ.restrictScalars K):=by
      apply hi
      change e (z (σ.restrictScalars K*τ.restrictScalars K))=_
      rw [hz.law,he _ σ,map_add]
    unfold c
    rw [add,hχ]
    unfold valc
    rw [ofAdd_add,map_mul,Units.val_mul]
  obtain ⟨x,hx⟩:=stabilizer_element hi hz
  obtain ⟨w,hw,hw'⟩:=eigen_lift c hc hl x (fun σ hs=>by
    unfold c valc
    rw [hx _ hs,ofAdd_zero,map_one,Units.val_one])
  have hpow (σ:Gal(L K/M)):σ (w^m)=w^m:=by
    have h:=congrArg (fun r=>r^m) (hw' σ)
    rw [map_pow]
    rw [mul_pow,show c σ^m=1 from character_pow _ (hT _),one_mul] at h
    exact h
  obtain ⟨a,ha⟩:=fixed_scalar hpow
  have ha':a≠0:=fun h=>pow_ne_zero m hw (ha.symm.trans (by rw [h,map_zero]))
  let b:=Units.mk0 a ha'
  refine ⟨b, ?_,w,hw,ha.symm,hw'⟩
  intro p hp
  exact local_mem he R hR χ hχ p (not_not.mp hp) hm hT z hz.sol w hw hw' b ha.symm
lemma distinguish (M:IntermediateField K (L K)) [FiniteDimensional K M]
    (hi:Function.Injective e) :
    ∃ f:(M →ₐ[K] L K)→G K, ∀ x y:G K→T,
      Admissible e x→Admissible e y→(∀ t,x (f t)=y (f t)) →
      (∀ σ:Gal(L K/M),x (σ.restrictScalars K)=y (σ.restrictScalars K))→x=y:=by
  let r:G K→M →ₐ[K] L K:=fun σ=>σ.toAlgHom.comp M.val
  have pick (t:M →ₐ[K] L K):∃ σ,t∈Set.range r → r σ=t:=by
    by_cases h:t∈Set.range r
    · obtain ⟨σ,rfl⟩:=h
      exact ⟨σ,fun _=>rfl⟩
    · exact ⟨1,fun h'=>(h h').elim⟩
  choose f hf using pick
  refine ⟨f,fun x y hx hy h₁ h₂ => ?_⟩
  funext σ
  let τ:=f (r σ)
  have ht:r τ=r σ:=hf _ ⟨σ,rfl⟩
  have hu:τ⁻¹*σ∈M.fixingSubgroup:=by
    rw [M.mem_fixingSubgroup_iff]
    intro x hx
    change τ.symm (σ x)=_
    exact τ.symm_apply_eq.mpr (DFunLike.congr_fun ht ⟨x,hx⟩).symm
  have key:x (τ⁻¹*σ)=y (τ⁻¹*σ):=h₂ (M.fixingSubgroupEquiv ⟨_,hu⟩)
  apply hi
  conv_lhs=>rw [← mul_inv_cancel_left τ σ,hx.law,key,h₁]
  conv_rhs=>rw [← mul_inv_cancel_left τ σ,hy.law]
set_option maxHeartbeats 650000 in
lemma finite_maps [E.IsElliptic] [Finite T] (hm:m≠0)
    (hT:∀ t:T,m•t=0) (hi:Function.Injective e)
    (hoff:∀ t,R+R+e t≠0) :
    Finite {z:G K→T // Admissible e z}:=by
  obtain ⟨M,hM,he,hR,fixed⟩:=split_field e R hm
  have:NumberField M:=NumberField.of_module_finite K M
  let S:={p:Place M | ¬ Regular p e R}
  have hS:S.Finite:=eventually_cofinite.mp (regular_cofinite hi he R hR hoff)
  let D:=selmerGroup (K:=M) (n:=m) (S:=S)
  have:NeZero m:=⟨hm⟩
  have:Finite D:=finite_selmerGroup_of_numberField M S m hS
  let:Fintype T:=Fintype.ofFinite _
  have:Finite (Dual T (L K)):=Finite.of_equiv (Multiplicative T)
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative T) (L K)).some.symm.toEquiv
  obtain ⟨f,hf⟩:=distinguish M hi
  let Z:={z:G K→T // Admissible e z}
  choose a ha w hw hp eig using
    fun (z:Z) (χ:Dual T (L K))=>parameter hm hT hi he hR fixed χ z.val z.property
  let code (z:Z):((M →ₐ[K] L K)→T)×(Dual T (L K)→D) :=
    (fun t=>z.val (f t),fun χ=>⟨QuotientGroup.mk (a z χ),ha z χ⟩)
  refine Finite.of_injective code ?_
  intro x y H
  apply Subtype.ext
  refine hf _ _ x.property y.property (fun t=>congrFun (congrArg Prod.fst H) t)
    (fun σ => ?_)
  apply Multiplicative.ofAdd.injective
  apply (CommGroup.forall_apply_eq_apply_iff (Multiplicative T) (M:=L K)).mp
  intro χ
  have eq:(QuotientGroup.mk (a x χ):Units.modPow M m)=QuotientGroup.mk (a y χ) :=
    congrArg Subtype.val (congrFun (congrArg Prod.snd H) χ)
  exact Units.ext (same_eigen fixed eq (hw x χ) (hw y χ) (hp x χ) (hp y χ) σ
    _ _ (eig x χ σ) (eig y χ σ))
end Parameters
section Torsion
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic]
lemma auxiliary (m:ℕ) (hm:2 ≤ m):∃ R:B E,(m*2)•R≠0:=by
  by_contra! h
  obtain ⟨u,hu⟩:=Conjectures.CenterManuscripts.FieldDivisionGeometry K E (m*2) (by omega) 0
  obtain ⟨_,hv⟩:=Conjectures.CenterManuscripts.FieldDivisionGeometry K E (m*2+1) (by omega) 0
  let f:{r:B E // (m*2+1)•r=0} → {r:B E // (m*2)•r=0} :=
    fun x=>⟨x.val,h _⟩
  have hc:=Nat.card_le_card_of_injective f (fun _ _ he =>
    Subtype.ext (congrArg (fun y:{r:B E // (m*2)•r=0}=>y.val) he))
  rw [hu,hv] at hc
  nlinarith
end Torsion
end IntegralOrbit
open IntegralOrbit
lemma Conjectures.CenterManuscripts.FieldSelmerFinite:(by
  classical
  exact ∀ (K:Type) [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic], ∀ m:ℕ,2 ≤ m→let L:=AlgebraicClosure K;let G:=L ≃ₐ[K] L;let B:=(E.toAffine.baseChange L).Point;let act:=fun σ:G=>WeierstrassCurve.Affine.Point.map (W':=E.toAffine) σ.toAlgHom;let lc:=fun (z:G→B) (V:Type) [Field V] [Algebra K V]=>∀ ι:L →ₐ[K] AlgebraicClosure V, ∃ P:(E.toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ:AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ:G),(∀ x,τ (ι x)=ι (σ x))→WeierstrassCurve.Affine.Point.map (W':=E.toAffine) ι (z σ)=WeierstrassCurve.Affine.Point.map (W':=E.toAffine) τ.toAlgHom P - P;let Z:=fun z:G→B=>IsLocallyConstant z∧(∀ σ τ,z (σ*τ)=z σ+act σ (z τ))∧(∀ v:NumberField.InfinitePlace K,lc z v.Completion) ∧ ∀ v:IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),lc z (v.adicCompletion K);let C:={z:G→B // Z z ∧ ∀ σ,m•z σ=0};let S:=Quot (fun z w:C=>∃ T:B,m•T=0 ∧ ∀ σ,z.val σ - w.val σ=act σ T - T);Finite S):=by
  classical
  intro K _ _ E _ m hm L G B act lc Z C S
  let T:=(m•AddMonoidHom.id B).ker
  have ht (x:B):x∈T↔m•x=0:=Iff.rfl
  have hT (x:T):m•x=0:=Subtype.ext ((ht x.val).mp x.property)
  have:Finite T:=(Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  obtain ⟨R,hR⟩:=auxiliary E m hm
  have off (x:T):R+R+T.subtype x≠0:=by
    intro he
    apply hR
    rw [mul_smul,two_smul]
    have hh:=congrArg (fun P:B=>m•P) he
    change m•(R+R+T.subtype x)=m•(0:B) at hh
    rw [nsmul_add, ← map_nsmul,hT,map_zero,add_zero,nsmul_zero] at hh
    exact hh
  have hf:=finite_maps (m:=m) (by omega) hT T.subtype_injective off
  let lift (z:C):G→T:=fun σ=>⟨z.val σ,(ht _).mpr (z.property.2 σ)⟩
  have h (z:C):Admissible (E:=E) T.subtype (lift z) :=
    ⟨z.property.1.1,z.property.1.2.1,z.property.1.2.2.2⟩
  have:Finite C:=Finite.of_injective
    (fun z:C=>(⟨lift z,h z⟩:{x // Admissible (E:=E) T.subtype x}))
    (fun z w eq=>Subtype.ext (funext fun σ =>
      congrArg Subtype.val (congrFun (congrArg Subtype.val eq) σ)))
  exact Finite.of_surjective (fun z:C=>(Quot.mk _ z:S)) (fun q=>Quot.exists_rep q)
end
section
namespace PRank
noncomputable section
open scoped Classical nonZeroDivisors
open NumberField WeierstrassCurve IsDedekindDomain
open IntegralOrbit
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K) (m:ℕ)
abbrev tors:=(m•AddMonoidHom.id (B E)).ker
structure SplitData (M H:IntermediateField K (L K)) [NumberField M] where
  hm:2 ≤ m
  hMH:M≤H
  R:B E
  n:ℕ
  D:ℕ
  s:ℕ
  hs:0<s
  hn:Module.finrank ℚ M≤n
  hD:(discr M).natAbs≤D
  he:∀ P:B E,m•P=0→IntegralOrbit.Fix M P
  hR:IntegralOrbit.Fix M R
  fixed:∀ x:L K,x^m=1→x∈M
  regular:∀ p:HeightOneSpectrum (𝓞 M),(s:𝓞 M)∉p.asIdeal →
    IntegralOrbit.Regular (M:=M) p (tors E m).subtype R
  roots:Roots H m n (coeffBound n m s D)
namespace SplitData
variable {E m} {M H:IntermediateField K (L K)} [NumberField M]
    [E.IsElliptic] (d:SplitData E m M H)
include d
lemma vanish (z:C E m) (σ:G K) (hσ:σ∈H.fixingSubgroup):z.val σ=0:=by
  let T:=tors E m
  have ht (t:T):m•t=0:=Subtype.ext (show m•t.val=0 from t.property)
  have he (t:T):IntegralOrbit.Fix M (T.subtype t):=d.he t.val t.property
  have hm:=d.hm
  have hf:Finite T:=(Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  let:Fintype T:=Fintype.ofFinite _
  let y:G K→T:=fun τ=>⟨z.val τ,z.property.2 τ⟩
  have hy:Admissible (E:=E) T.subtype y :=
    ⟨z.property.1.1,z.property.1.2.1,z.property.1.2.2.2⟩
  have fixed (τ:Gal(L K/M)) (x:L K) (hx:x^m=1):τ x=x :=
    τ.commutes (⟨x,d.fixed x hx⟩:M)
  have hσ':σ∈M.fixingSubgroup:=(M.mem_fixingSubgroup_iff _).mpr fun x hx =>
    (H.mem_fixingSubgroup_iff _).mp hσ x (d.hMH hx)
  suffices hs:y σ=0 by exact congrArg T.subtype hs
  apply Multiplicative.ofAdd.injective
  apply (CommGroup.forall_apply_eq_apply_iff (Multiplicative T) (M:=L K)).mp
  intro χ
  obtain ⟨a,ha,w,hw,hpow,hwχ⟩ :=
    parameter (m:=m) (by omega) ht T.subtype_injective he d.hR fixed χ y hy
  have hwH:w∈H:=by
    refine d.roots.power (by omega) d.hs d.hn d.hD d.hMH a ?_ hpow
    intro p hp
    have hi:=ha p (not_not.mpr (d.regular p hp))
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      FractionalIdeal.toAdd_valuationOfNeZero,Int.dvd_neg] at hi
    exact hi
  have hχ:valc χ (y σ)*σ w=w:=hwχ (M.fixingSubgroupEquiv ⟨σ,hσ'⟩)
  rw [(H.mem_fixingSubgroup_iff σ).mp hσ _ hwH] at hχ
  rw [ofAdd_zero,map_one]
  exact Units.ext (mul_right_cancel₀ hw (hχ.trans (one_mul _).symm))
lemma fix_division (Q:B E) (hQ:∃ P,ArithmeticFibre.inc E P=m•Q)
    (σ:G K) (hσ:σ∈H.fixingSubgroup):act E σ Q=Q:=by
  have hm:m•ArithmeticFibre.cob E Q=0:=by
    rw [← map_nsmul]
    exact (ArithmeticFibre.descent E _).mpr hQ
  have localQ (V:Type) [Field V] [Algebra K V] :
      ArithmeticFibre.soluble E (ArithmeticFibre.cob E Q) V:=by
    have h:ArithmeticFibre.soluble E 0 V:=by
      intro ι
      exact ⟨0,fun τ ρ _=>by simp⟩
    simpa only [zero_add] using ArithmeticFibre.shift E Q h
  have hz:Z E (ArithmeticFibre.cob E Q) :=
    ⟨ArithmeticFibre.locally E Q,ArithmeticFibre.cocycle E Q,fun _=>localQ _,fun _=>localQ _⟩
  exact sub_eq_zero.mp (d.vanish ⟨ArithmeticFibre.cob E Q,hz,fun τ=>congrFun hm τ⟩ σ hσ)
lemma coords_division (x y:L K)
    (h:(E.toAffine.baseChange (L K)).Nonsingular x y)
    (hQ:∃ P,ArithmeticFibre.inc E P=m•Affine.Point.some x y h) :
    x∈H∧y∈H:=by
  have he (σ:G K) (hσ:σ∈H.fixingSubgroup):σ x=x∧σ y=y:=by
    have he:=d.fix_division _ hQ σ hσ
    rw [act,Affine.Point.map_some] at he
    exact Affine.Point.some.inj he
  rw [← InfiniteGalois.fixedField_fixingSubgroup H,
    IntermediateField.mem_fixedField_iff,IntermediateField.mem_fixedField_iff]
  exact ⟨fun σ hσ=>(he σ hσ).1,fun σ hσ=>(he σ hσ).2⟩
lemma lift_division (Q:B E) (hQ:∃ P,ArithmeticFibre.inc E P=m•Q) :
    ∃ q:(E.toAffine.baseChange H).Point,Affine.Point.map (W':=E.toAffine) H.val q=Q:=by
  cases Q with
  | zero=>exact ⟨0,map_zero _⟩
  | some x y h =>
    obtain ⟨hx,hy⟩:=d.coords_division x y h hQ
    let a:H:=⟨x,hx⟩
    let b:H:=⟨y,hy⟩
    have h':=(E.toAffine.baseChange_nonsingular H.val.injective a b).mp h
    exact ⟨Affine.Point.some a b h',rfl⟩
end SplitData
end
end PRank
end
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open NumberField Filter Topology
namespace Adic
abbrev U:=Ultrafilter.of (atTop:Filter ℕ)
abbrev u:=U.toFilter
def modulus (n:ℕ):=n.factorial^(n+1)
lemma mod_pos (n:ℕ):0 < modulus n:=pow_pos (Nat.factorial_pos n) _
variable {p:ℕ} [hp:Fact p.Prime]
lemma tends_zero:Tendsto (fun n=>(modulus n:ℚ_[p])) u (𝓝 0):=by
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply squeeze_zero_norm' _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg (p:ℚ_[p])) Padic.norm_p_lt_one)
  filter_upwards [eventually_ge_atTop p] with n hn
  obtain ⟨c,hc⟩:p^n ∣ modulus n :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.out.pos hn) n).trans (pow_dvd_pow _ (by omega))
  rw [hc,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
  apply mul_le_of_le_one_right (by positivity)
  simpa using (Padic.norm_int_le_one (p:=p) (c:ℤ))
lemma has_lim (z:ℕ→ℤ):∃ a:ℚ_[p],Tendsto (fun n=>(z n:ℚ_[p])) u (𝓝 a):=by
  let f:=fun n=>(z n:ℚ_[p])
  obtain ⟨a,_,ha⟩:=(isCompact_closedBall (0:ℚ_[p]) 1).ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ n in u,f n∈Metric.closedBall 0 1 from
      Eventually.of_forall fun n=>by simpa [Metric.mem_closedBall,f] using
        (Padic.norm_int_le_one (p:=p) (z n)))
  exact ⟨a,ha⟩
variable {H W:Type} [Field H] [Field W] (i:H →+* W) (j:ℚ_[p] →+* W)
inductive Lim:(ℕ→H)→W→Prop where
  | term (z:ℕ→ℤ) {a:ℚ_[p]} (ha:Tendsto (fun n=>(z n:ℚ_[p])) u (𝓝 a)) (b:H) :
      Lim (fun n=>(z n:H)*b) (j a*i b)
  | plus {f g x y}:Lim f x→Lim g y→Lim (fun n=>f n+g n) (x+y)
namespace Lim
variable {i j} {f g:ℕ→H} {x y:W}
lemma mul (hf:Lim i j f x) (hg:Lim i j g y) :
    Lim i j (fun n=>f n*g n) (x*y):=by
  induction hf with
  | plus _ _ h1 h2=>simp only [add_mul];exact h1.plus h2
  | @term z a h b =>
    induction hg with
    | plus _ _ h1 h2=>simp only [mul_add];exact h1.plus h2
    | @term t a' ht c =>
      have l:=Lim.term (i:=i) (j:=j) (fun n=>z n*t n) (a:=a*a') (by simpa using h.mul ht) (b*c)
      simp only [Int.cast_mul,map_mul] at l
      convert l using 1
      · funext n;ring
      · ring
lemma constant (b:H):Lim i j (fun _=>b) (i b):=by
  simpa using Lim.term (i:=i) (j:=j) (fun _=>1) tendsto_const_nhds b
lemma zero:Lim i j (fun _=>0) 0:=by simpa using (constant (i:=i) (j:=j) 0)
lemma neg (h:Lim i j f x):Lim i j (fun n => -f n) (-x):=by
  simpa using (constant (-1)).mul h
lemma sub (h:Lim i j f x) (k:Lim i j g y):Lim i j (fun n=>f n-g n) (x-y):=by
  simpa only [sub_eq_add_neg] using h.plus k.neg
lemma pow (h:Lim i j f x) (r:ℕ):Lim i j (fun n=>f n^r) (x^r):=by
  induction r with
  | zero=>simpa using (constant (i:=i) (j:=j) 1)
  | succ r ih=>simpa only [pow_succ] using ih.mul h
lemma sum {ι:Type} (s:Finset ι) (F:ι→ℕ→H) (X:ι→W)
    (h:∀ a,Lim i j (F a) (X a)) :
    Lim i j (fun n => ∑ a∈s,F a n) (∑ a∈s,X a):=by
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact zero
  | @insert a s ha ih=>simp only [Finset.sum_insert ha];exact (h a).plus ih
end Lim
end Adic
end
end PRank
end
section
lemma Conjectures.CenterManuscripts.FieldSelmerCardinality:(
by
  classical
  exact ∀ (K:Type) [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic], ∀ m:ℕ,2 ≤ m→let L:=AlgebraicClosure K;let G:=L ≃ₐ[K] L;let B:=(E.toAffine.baseChange L).Point;let act:=fun σ:G=>WeierstrassCurve.Affine.Point.map (W':=E.toAffine) σ.toAlgHom;let lc:=fun (z:G→B) (V:Type) [Field V] [Algebra K V]=>∀ ι:L →ₐ[K] AlgebraicClosure V, ∃ P:(E.toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ:AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ:G),(∀ x,τ (ι x)=ι (σ x))→WeierstrassCurve.Affine.Point.map (W':=E.toAffine) ι (z σ)=WeierstrassCurve.Affine.Point.map (W':=E.toAffine) τ.toAlgHom P - P;let Z:=fun z:G→B=>IsLocallyConstant z∧(∀ σ τ,z (σ*τ)=z σ+act σ (z τ))∧(∀ v:NumberField.InfinitePlace K,lc z v.Completion) ∧ ∀ v:IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),lc z (v.adicCompletion K);let C:={z:G→B // Z z ∧ ∀ σ,m•z σ=0};let S:=Quot (fun z w:C=>∃ T:B,m•T=0 ∧ ∀ σ,z.val σ - w.val σ=act σ T - T);let D:={z:G→B // Z z ∧ ∃ P:B, ∀ σ,m•z σ=act σ P - P};let X:=Quot (fun z w:D=>∃ T:B, ∀ σ,z.val σ - w.val σ=act σ T - T);Finite S∧Finite X∧Nat.card S=m^Module.finrank ℤ E.toAffine.Point*Nat.card {P:E.toAffine.Point // m•P=0}*Nat.card X
):=by
  classical
  intro K _ _ E _ m hm L G B act lc Z C S D X
  let A:=E.toAffine.Point
  let M:=nsmulAddMonoidHom (α:=A) m
  let H:=M.range
  haveI:Module.Finite ℤ A:=Conjectures.CenterManuscripts.FieldMordellWeil K E
  haveI:Finite S:=Conjectures.CenterManuscripts.FieldSelmerFinite K E m hm
  obtain ⟨f,_,hf⟩:=Conjectures.CenterManuscripts.FieldKummerFibres K E m hm
  let e:∀ x:X, {s:S // f s=x} ≃ (A ⧸ H):=fun x=>Classical.choice (hf x)
  have surj:Function.Surjective f:=fun x=>⟨((e x).symm 0).val,((e x).symm 0).property⟩
  haveI:Finite X:=Finite.of_surjective f surj
  refine ⟨inferInstance,inferInstance,?_⟩
  let equiv:S ≃ (A ⧸ H)×X:=(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans
      ((Equiv.sigmaEquivProd X (A ⧸ H)).trans (Equiv.prodComm _ _)))
  rw [Nat.card_congr equiv,Nat.card_prod]
  have hc:Nat.card (A ⧸ H)=m^Module.finrank ℤ A*Nat.card M.ker :=
    (Conjectures.CenterManuscripts.MordellWeilIndex A m (by omega)).2
  rw [hc]
  rfl
end
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
abbrev PtCode:=Option (A×A)
abbrev Cert:=A×A×List A×List PtCode
abbrev Cert.h (c:Cert):=c.1
abbrev Cert.a0 (c:Cert):=c.2.1
abbrev Cert.conj (c:Cert):=c.2.2.1
abbrev Cert.points (c:Cert):=c.2.2.2
def coords {F:Type} [Field F] {W:Affine F}:W.Point→Option (F×F)
  | .zero=>none
  | .some x y _=>some (x,y)
def decodePt {F:Type} (v:A→F) (P:PtCode):Option (F×F) :=
  P.map (fun p=>(v p.1,v p.2))
variable {K:Type} [Field K] [NumberField K]
def readH {H:IntermediateField K (L K)} [NumberField H] (β:H) (u:A):L K :=
  H.val (val β u)
def Verified (a:K) (E:WeierstrassCurve K) (m:ℕ) (c:Cert) :=
  ∃ M H:IntermediateField K (L K), ∃ (_:NumberField M) (_:NumberField H) (β:H),
    Nonempty (SplitData E m M H)∧Normal K H∧Normal ℚ H∧IsIntegral ℤ β∧valid β c.h ∧
    val β c.a0=algebraMap K H a ∧
    (↑(c.conj.map (readH β)):Multiset (L K))=(pol c.h).aroots (L K) ∧
    ∃ ts:List (B E),ts.Nodup∧(∀ Q,Q∈ts↔m•Q=0) ∧
      c.points.map (decodePt (readH β))=ts.map coords
def BuildSpec:Prop :=
  ∃ Check:(Input×ℕ)×Cert→Prop,REPred Check ∧
    ∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A),valid a l →
      ∀ b c d e f:A,let E:=elliptic a b c d e f
      ∀ [E.IsElliptic], ∀ m:ℕ,2 ≤ m →
        (∃ t,Check (((l,b,c,d,e,f),m),t)) ∧
        ∀ t,Check (((l,b,c,d,e,f),m),t)→Verified a E m t
end
end PRank
end
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open NumberField Filter Topology
namespace Adic
variable {p:ℕ} [Fact p.Prime]
variable {H W:Type} [Field H] [NumberField H] [Field W] [CharZero W]
variable (i:H →+* W) (j:ℚ_[p] →+* W)
def termwise (f:ℕ→H):=∀ n,IsIntegral ℤ (f n)
lemma lift_int {f:ℕ→H} (h:termwise f):∃ w,Lim i j f w:=by
  let a:ℕ→𝓞 H:=fun n=>⟨f n,h n⟩
  let b:=RingOfIntegers.basis H
  let z:=fun k n=>b.repr (a n) k
  choose x hx using fun k=>has_lim (p:=p) (z k)
  have t:=Lim.sum Finset.univ _ _ (fun k =>
    Lim.term (i:=i) (j:=j) _ (hx k) ((b k):H))
  refine ⟨∑ k,j (x k)*i (b k),?_⟩
  convert t using 1
  funext n
  have u:=congrArg (algebraMap (𝓞 H) H) (b.sum_repr (a n))
  simp only [map_sum,zsmul_eq_mul,map_mul,map_intCast] at u
  exact u.symm
variable {i j} {f g:ℕ→H} {x y:W}
lemma Lim.repr (h:Lim i j f x) :
    ∃ a:Module.Free.ChooseBasisIndex ℤ (𝓞 H)→ℚ_[p],
      (∀ k,Tendsto (fun n=>((integralBasis H).repr (f n) k:ℚ_[p])) u (𝓝 (a k))) ∧
      x = ∑ k,j (a k)*i (integralBasis H k):=by
  induction h with
  | @term z c hz b =>
    refine ⟨fun k=>c*((integralBasis H).repr b k:ℚ_[p]),fun k => ?_,?_⟩
    · have ht:=hz.mul (tendsto_const_nhds (x:=((integralBasis H).repr b k:ℚ_[p])))
      apply ht.congr'
      filter_upwards with n
      rw [← zsmul_eq_mul b (z n),map_zsmul,Finsupp.smul_apply,zsmul_eq_mul,
        Rat.cast_mul,Rat.cast_intCast]
    · conv_lhs=>rhs;rw [← (integralBasis H).sum_repr b]
      simp only [map_sum,Algebra.smul_def,map_mul,map_ratCast,show ∀ r:ℚ,i (algebraMap ℚ H r)=(r:W) from fun r=>by simp,
        Finset.mul_sum,mul_assoc]
  | plus _ _ hf hg =>
    obtain ⟨a,ha,ea⟩:=hf
    obtain ⟨b,hb,eb⟩:=hg
    refine ⟨a+b,fun k => ?_,?_⟩
    · simpa only [map_add,Finsupp.add_apply,Rat.cast_add,Pi.add_apply] using (ha k).add (hb k)
    · simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,ea,eb]
lemma Lim.unique (hf:Lim i j f x) (hg:Lim i j g y) (he:f =ᶠ[u] g):x=y:=by
  obtain ⟨a,ha,ea⟩:=hf.repr
  obtain ⟨b,hb,eb⟩:=hg.repr
  have hab:a=b:=by
    funext k
    apply tendsto_nhds_unique (ha k)
    exact (hb k).congr' (he.symm.mono fun n hn=>by rw [hn])
  rw [ea,eb,hab]
lemma Lim.vanish (hf:Lim i j f x)
    (hz:∀ᶠ n in u,IsIntegral ℤ (f n/(modulus n:H))):x=0:=by
  let g:ℕ→H:=fun n=>if IsIntegral ℤ (f n/(modulus n:H)) then
    f n/(modulus n:H) else 0
  have hh:termwise g:=by intro n;unfold g;split;assumption;exact isIntegral_zero
  obtain ⟨y,hy⟩:=lift_int i j hh
  have hm:Lim i j (fun n=>(modulus n:H)) 0:=by
    simpa using (Lim.term (i:=i) (j:=j) (fun n=>(modulus n:ℤ)) (a:=0)
      (by simpa using (tends_zero (p:=p))) 1)
  have h:=hm.mul hy
  rw [zero_mul] at h
  apply hf.unique h
  filter_upwards [hz] with n hn
  simp only [g,if_pos hn]
  exact (mul_div_cancel₀ _ (by exact_mod_cast (mod_pos n).ne':(modulus n:H)≠0)).symm
lemma Lim.natural {i':H →+* W} (h:Lim i j f x) (τ:W →+* W) (σ:H →+* H)
    (he:∀ b,τ (i b)=i' (σ b)) (hj:∀ a,τ (j a)=j a) :
    Lim i' j (fun n=>σ (f n)) (τ x):=by
  induction h with
  | term z ha b =>
    simp only [map_mul,map_intCast,hj,he]
    exact Lim.term z ha (σ b)
  | plus _ _ h1 h2=>simp only [map_add];exact h1.plus h2
end Adic
end
end PRank
end
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
lemma countLaw:CountLaw:=by
  intro K _ _ E hE m hm
  exact FieldSelmerCardinality K E m hm
lemma from_selmer (h:Orders):Target:=via_orders h countLaw
end
end PRank
end
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Computable
variable {K:Type} [Field K] [NumberField K]
def subA (x u:A):A:=u.foldr (fun q t=>addA [q] (mulA t x)) []
lemma subAC:Computable₂ subA:=by
  have h:Computable (fun t:(A×A)×ℚ×A=>addA [t.2.1] (mulA t.2.2 t.1.1)) :=
    addAC.comp (list_cons.comp (fst.comp snd) (const []))
      (mulAC.comp (snd.comp snd) (fst.comp fst))
  exact foldC snd (const []) h.to₂
lemma val_nil (a:K):val a []=0:=by simp [val,pol]
lemma val_single (a:K) (q:ℚ):val a [q]=(q:K):=by simp [val_cons,val_nil]
lemma val_subA (a:K) (x u:A) :
    val a (subA x u)=val (val a x) u:=by
  induction u with
  | nil=>rfl
  | cons q u ih =>
    change val a (addA [q] (mulA (subA x u) x))=_
    rw [val_addA,val_mulA,val_single,ih,val_cons];simp
lemma val_minus (a:K) (u v:A) :
    val a (DoubleCoset.minus u v)=val a u - val a v:=by
  simp [DoubleCoset.minus,val_single,val_addA,val_mulA,sub_eq_add_neg]
def eqPt (l:A) (P Q:PtCode) :=
  let p:=P.getD ([],[])
  let q:=Q.getD ([],[])
  bif P.isSome then Q.isSome && eqA l p.1 q.1 && eqA l p.2 q.2 else !Q.isSome
lemma eqPtC:Computable fun t:A×PtCode×PtCode=>eqPt t.1 t.2.1 t.2.2:=by
  have hu:Computable (fun t:A×PtCode×PtCode=>t.2.1):=fst.comp snd
  have hv:Computable (fun t:A×PtCode×PtCode=>t.2.2):=snd.comp snd
  have hp:=option_getD hu (const ([],[]))
  have hq:=option_getD hv (const ([],[]))
  have hs:=Primrec.option_isSome.to_comp.comp hv
  apply (Computable.cond (Primrec.option_isSome.to_comp.comp hu)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hs
      (eqAC.comp (fst.pair ((fst.comp hp).pair (fst.comp hq)))))
      (eqAC.comp (fst.pair ((snd.comp hp).pair (snd.comp hq)))))
    (Primrec.not.to_comp.comp hs)).of_eq
  intro x
  rfl
lemma eqPt_iff (a:K) {l:A} (ha:minpoly ℚ a=pol l) (P Q:PtCode) :
    eqPt l P Q=true↔decodePt (val a) P=decodePt (val a) Q:=by
  cases P <;> cases Q <;> simp [eqPt,decodePt,eqA_iff a ha]
lemma coords_injective {F:Type} [Field F] {W:Affine F} :
    Function.Injective (coords (W:=W)):=by
  intro P Q
  cases P <;> cases Q <;> simp [coords]
structure Ops where
  inv:A→A→A
  invC:Computable₂ inv
  inv_spec:∀ {K:Type} [Field K] [NumberField K] (a:K) {l:A},valid a l →
    ∀ x,val a (inv l x)=(val a x)⁻¹
  integral:A→A→Bool
  integralC:Computable₂ integral
  integral_iff:∀ {K:Type} [Field K] [NumberField K] (a:K) {l:A},valid a l →
    ∀ x,integral l x=true↔IsIntegral ℤ (val a x)
  legal:A→Bool
  legalC:Computable legal
  legal_iff:∀ l,legal l=true↔RankPlane.Legal l
  deg:A→ℕ
  degC:Computable deg
  deg_eq:∀ l,deg l=(pol l).natDegree
lemma ops:Nonempty Ops:=by
  obtain ⟨g,cg,hg⟩:=Conjectures.CenterManuscripts.FieldPowerInverse
  obtain ⟨f,cf,hf⟩:=Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨k,ck,hk⟩:=RankPlane.legal_algorithm
  obtain ⟨d,cd,hd⟩:=RankPlane.degree_algorithm
  refine ⟨⟨fun l x=>bif isZeroA l x then [] else g (l,x),
    (Computable.cond (isZeroAC.comp fst snd) (const []) cg).to₂,?_,
    fun l x=>f (l,x),cf.to₂,fun a _ hv=>hf _ a _ hv,k,ck,hk,d,cd,hd⟩⟩
  intro K _ _ a l ha x
  by_cases hx:val a x=0
  · rw [(isZeroA_iff a ha.1 x).mpr hx,hx];simp [val_nil]
  have hz:isZeroA l x=false:=Bool.eq_false_iff.mpr (mt (isZeroA_iff a ha.1 x).mp hx)
  rw [hz,Bool.cond_false]
  exact (inv_eq_of_mul_eq_one_right (hg K a l ha x hx).1).symm
end
end PRank
end
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open NumberField Filter Topology
namespace Adic
open MvPolynomial
variable {α H:Type} [Field H]
abbrev Form (α:Type):=MvPolynomial α ℤ
def run (x:α→H):=eval₂Hom (Int.castRingHom H) x
lemma run_X (x:α→H) (a:α):run x (X a)=x a:=by simp [run]
lemma run_C (x:α→H) (z:ℤ):run x (MvPolynomial.C z)=z:=by simp [run]
def Close (n x y:H):=IsIntegral ℤ ((x-y)/n)
lemma Close.fixed (n x:H):Close n x x:=by simp [Close,isIntegral_zero]
lemma Close.add {n x y z w:H} (h:Close n x y) (g:Close n z w) :
    Close n (x+z) (y+w):=by
  unfold Close
  rw [add_sub_add_comm,add_div];exact IsIntegral.add h g
lemma Close.mul {n x y z w:H} (h:Close n x y) (g:Close n z w)
    (a:IsIntegral ℤ x) (b:IsIntegral ℤ w):Close n (x*z) (y*w):=by
  unfold Close
  rw [show (x*z-y*w)/n=x*((z-w)/n)+((x-y)/n)*w by ring]
  exact (a.mul g).add (IsIntegral.mul h b)
lemma Close.scale {n x y z:H} (h:Close n x y) (a:IsIntegral ℤ z) :
    Close n (z*x) (z*y):=by
  unfold Close
  rw [← mul_sub,mul_div_assoc]
  exact a.mul h
def Good (P:Form α) (e:ℕ) :=
  ∀ {F:Type} [Field F] (n d:F),IsIntegral ℤ d →
    ∀ x y:α→F,(∀ i,IsIntegral ℤ (d*x i))→(∀ i,IsIntegral ℤ (d*y i)) →
      (∀ i,Close n (x i) (y i)) →
      IsIntegral ℤ (d^e*run x P)∧Close n (d^e*run x P) (d^e*run y P)
lemma Good.raise {P:Form α} {e:ℕ} (h:Good P e) (r:ℕ):Good P (r+e):=by
  intro F _ n d hd x y hx hy hxy
  obtain ⟨a,b⟩:=h n d hd x y hx hy hxy
  rw [pow_add,mul_assoc,mul_assoc]
  exact ⟨(hd.pow _).mul a,b.scale (hd.pow _)⟩
lemma scale_exists (P:Form α):∃ e,Good P e:=by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    intro F _ n d hd x y hx hy hxy
    rw [run_C,run_C,pow_zero,one_mul]
    exact ⟨isIntegral_intCast _,Close.fixed _ _⟩
  | add P Q f g =>
    obtain ⟨a,ha⟩:=f
    obtain ⟨b,hb⟩:=g
    have ha':Good P (b+a):=ha.raise b
    rw [add_comm] at ha'
    refine ⟨a+b,?_⟩
    intro F _ n d hd x y hx hy hxy
    obtain ⟨h,k⟩:=ha' n d hd x y hx hy hxy
    obtain ⟨u,v⟩:=hb.raise a n d hd x y hx hy hxy
    rw [map_add,map_add,mul_add,mul_add]
    exact ⟨h.add u,k.add v⟩
  | mul_X P i f =>
    obtain ⟨e,he⟩:=f
    refine ⟨e+1,?_⟩
    intro F _ n d hd x y hx hy hxy
    obtain ⟨h,k⟩:=he n d hd x y hx hy hxy
    rw [map_mul,map_mul,run_X,run_X,pow_succ,mul_mul_mul_comm (d^e) d,
      mul_mul_mul_comm (d^e) d]
    exact ⟨h.mul (hx i),k.mul ((hxy i).scale hd) h (hy i)⟩
def deg (P:Form α):=(scale_exists P).choose
def Test (P:Form α) (d:ℕ) (r:ℕ) (x:α→H) :=
    IsIntegral ℤ ((d:H)^deg P*run x P/(modulus r:H))
lemma test_of_exact (P:Form α) (d r:ℕ) (x y:α→H)
    (hx:∀ i,IsIntegral ℤ ((d:H)*x i)) (hy:∀ i,IsIntegral ℤ ((d:H)*y i))
    (hc:∀ i,Close (modulus r:H) (x i) (y i)) (hz:run y P=0):Test P d r x:=by
  have t:=((scale_exists P).choose_spec (modulus r:H) (d:H) (isIntegral_natCast d) x y hx hy hc).2
  simpa only [Test,deg,Close,hz,mul_zero,sub_zero] using t
variable {p:ℕ} [Fact p.Prime] {W:Type} [Field W]
variable {i:H →+* W} {j:ℚ_[p] →+* W}
lemma lim_run (P:Form α) {x:ℕ→α→H} {y:α→W}
    (h:∀ a,Lim i j (fun r=>x r a) (y a)) :
    Lim i j (fun r=>run (x r) P) (run y P):=by
  induction P using MvPolynomial.induction_on with
  | C z=>simpa [run_C] using (Lim.constant (i:=i) (j:=j) (z:H))
  | add f g a b=>simpa only [map_add] using a.plus b
  | mul_X f a b=>simp only [map_mul,run_X];exact b.mul (h a)
lemma exact_of_test [NumberField H] [CharZero W] (P:Form α) {d:ℕ} (hd:d≠0)
    {x:ℕ→α→H} {y:α→W} (h:∀ a,Lim i j (fun r=>x r a) (y a))
    (ht:∀ᶠ r in u,Test P d r (x r)):run y P=0:=by
  have hv:=((Lim.constant ((d:H)^deg P)).mul (lim_run P h)).vanish ht
  rw [map_pow,map_natCast] at hv
  exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (by exact_mod_cast hd))
end Adic
end
end PRank
end
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open FieldSysCommon
def UpperSpec:Prop :=
  ∃ upper:Input×ℕ×ℕ→Prop,REPred upper ∧
    ∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A),valid a l →
    ∀ b c d e f:A,let E:=elliptic a b c d e f
    ∀ [E.IsElliptic], ∀ m:ℕ,2 ≤ m → ∀ N:ℕ,
      (upper ((l,b,c,d,e,f),m,N)→m^rk E<N) ∧
      (Nat.card (Sel E m)<N→upper ((l,b,c,d,e,f),m,N))
end
end PRank
end
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open DoubleCoset (minus minusC)
variable {F:Type} [Field F] [CharZero F]
def curve (v:A→F) (s:Input):Affine F :=
  ⟨v s.2.1,v s.2.2.1,v s.2.2.2.1,v s.2.2.2.2.1,v s.2.2.2.2.2⟩
namespace Ops
variable (T:Ops)
structure Models (l:A) (v:A→F):Prop where
  nil:v []=0
  lit:∀ q:ℚ,v [q]=(q:F)
  add:∀ x y,v (addA x y)=v x+v y
  sub:∀ x y,v (minus x y)=v x - v y
  mul:∀ x y,v (mulA x y)=v x*v y
  pow:∀ x n,v (powA x n)=v x^n
  inv:∀ x,v (T.inv l x)=(v x)⁻¹
  eq:∀ x y,eqA l x y=true↔v x=v y
lemma models {K:Type} [Field K] [NumberField K] (a:K) {l:A} (ha:valid a l) :
    T.Models l (val a) :=
  ⟨val_nil a,val_single a,val_addA a,val_minus a,val_mulA a,val_powA a,T.inv_spec a ha,
    eqA_iff a ha.1⟩
lemma Models.map {T:Ops} {l:A} {v:A→F} (h:T.Models l v)
    {F':Type} [Field F'] [CharZero F'] (φ:F →+* F'):T.Models l (φ ∘ v):=by
  constructor <;> simp [h.nil,h.lit,h.add,h.sub,h.mul,h.pow,h.inv,h.eq,φ.injective.eq_iff]
omit [CharZero F] in
lemma Models.point {T:Ops} {l:A} {v:A→F} (h:T.Models l v) (P Q:PtCode) :
    eqPt l P Q=true↔decodePt v P=decodePt v Q:=by
  cases P <;> cases Q <;> simp [eqPt,decodePt,h.eq]
def negY (s:Input) (x y:A) :=
  minus (minus (minus [] y) (mulA s.2.1 x)) s.2.2.2.1
def slope (s:Input) (p q:A×A) :=
  bif eqA s.1 p.1 q.1 then
    bif eqA s.1 p.2 (negY s q.1 q.2) then [] else
      mulA (minus (addA (addA (mulA [3] (powA p.1 2)) (mulA (mulA [2] s.2.2.1) p.1))
        s.2.2.2.2.1) (mulA s.2.1 p.2)) (T.inv s.1 (minus p.2 (negY s p.1 p.2)))
  else mulA (minus p.2 q.2) (T.inv s.1 (minus p.1 q.1))
def addX (s:Input) (p q:A×A) (k:A) :=
  minus (minus (minus (addA (powA k 2) (mulA s.2.1 k)) s.2.2.1) p.1) q.1
def addAt (s:Input) (p q:A×A) :=
  let k:=T.slope s p q
  let x:=addX s p q k
  let y:=negY s x (addA (mulA k (minus x p.1)) p.2)
  bif eqA s.1 p.1 q.1 && eqA s.1 p.2 (negY s q.1 q.2) then none else some (x,y)
def plus (s:Input) (P Q:PtCode):PtCode :=
  bif P.isSome then bif Q.isSome then T.addAt s (P.getD ([],[])) (Q.getD ([],[])) else P else Q
def onCurve (s:Input) (P:PtCode):Bool :=
  let x:=(P.getD ([],[])).1
  let y:=(P.getD ([],[])).2
  bif P.isSome then eqA s.1
    (addA (addA (powA y 2) (mulA (mulA s.2.1 x) y)) (mulA s.2.2.2.1 y))
    (addA (addA (addA (powA x 3) (mulA s.2.2.1 (powA x 2))) (mulA s.2.2.2.2.1 x))
      s.2.2.2.2.2)
  else true
namespace Models
variable {T} {v:A→F} {s:Input} (h:T.Models s.1 v)
include h
omit [CharZero F] in
lemma neg (x y:A):v (negY s x y)=(curve v s).negY (v x) (v y):=by
  simp [negY,h.nil,h.sub,h.mul,curve]
omit [CharZero F] in
lemma slope_eq (p q:A×A):v (T.slope s p q) =
    (curve v s).slope (v p.1) (v q.1) (v p.2) (v q.2):=by
  simp only [slope,Bool.cond_eq_ite,h.eq,h.neg,apply_ite v,h.inv,h.add,h.mul,h.sub,
    h.nil,h.lit,h.pow,Affine.slope,div_eq_mul_inv]
  norm_num
  rfl
omit [CharZero F] in
lemma x_eq (p q:A×A) (k:A) :
    v (addX s p q k)=(curve v s).addX (v p.1) (v q.1) (v k):=by
  simp only [addX,h.sub,h.add,h.mul,h.pow,Affine.addX];rfl
omit [CharZero F] in
lemma add_some (p q:A×A)
    (hp:(curve v s).Nonsingular (v p.1) (v p.2))
    (hq:(curve v s).Nonsingular (v q.1) (v q.2)) :
    decodePt v (T.addAt s p q) =
      coords (Affine.Point.some _ _ hp+Affine.Point.some _ _ hq):=by
  by_cases e:v p.1=v q.1∧v p.2=(curve v s).negY (v q.1) (v q.2)
  · rw [Affine.Point.add_of_Y_eq e.1 e.2]
    simp only [addAt,Bool.cond_eq_ite,Bool.and_eq_true,h.eq,h.neg,ite_eq_left e]
    rfl
  rw [Affine.Point.add_some e]
  simp only [addAt,Bool.cond_eq_ite,Bool.and_eq_true,h.eq,h.neg,ite_eq_right e,
    decodePt,Option.map_some,coords,h.add,h.mul,h.sub,h.x_eq,h.slope_eq]
  rfl
omit [CharZero F] in
lemma plus {W:Affine F} (hw:curve v s=W)
    {P Q:PtCode} {X Y:W.Point} (hx:decodePt v P=coords X)
    (hy:decodePt v Q=coords Y):decodePt v (T.plus s P Q)=coords (X+Y):=by
  subst W
  cases P with
  | none =>
    cases X with
    | zero=>exact hy
    | some=>cases hx
  | some p =>
    cases Q with
    | none =>
      cases Y with
      | zero=>change decodePt v (some p)=coords (X+0);rw [add_zero];exact hx
      | some=>cases hy
    | some q =>
      cases X with
      | zero=>cases hx
      | some x y hp =>
        cases Y with
        | zero=>cases hy
        | some t u hq =>
          simp only [decodePt,coords,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hx hy
          obtain ⟨rfl,rfl⟩:=hx
          obtain ⟨rfl,rfl⟩:=hy
          exact h.add_some p q hp hq
omit [CharZero F] in
lemma on_curve {W:Affine F} [W.IsElliptic] (hw:curve v s=W) (P:PtCode) :
    onCurve s P=true ↔ ∃ X:W.Point,decodePt v P=coords X:=by
  subst W
  cases P with
  | none=>exact iff_of_true rfl ⟨0,rfl⟩
  | some p =>
    have he:onCurve s (some p)=true↔(curve v s).Equation (v p.1) (v p.2):=by
      simp only [onCurve,Option.getD_some,Option.isSome_some,Bool.cond_true,
        h.eq,h.add,h.mul,h.pow,Affine.equation_iff]
      rfl
    rw [he,Affine.equation_iff_nonsingular]
    refine ⟨fun hx=>⟨.some _ _ hx,rfl⟩,?_⟩
    rintro (⟨_ | ⟨x,y,hx⟩,hh⟩)
    · cases hh
    simp only [decodePt,coords,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl⟩:=hh
    exact hx
end Models
section
open Computable
variable {X:Type} [Primcodable X] {s:X→Input}
    {x y:X→A} {p q:X→A×A}
lemma negYC (hs:Computable s) (hx:Computable x) (hy:Computable y) :
    Computable fun u=>negY (s u) (x u) (y u):=by
  apply (minusC.comp (minusC.comp (minusC.comp (const []) hy)
    (mulAC.comp (fst.comp (snd.comp hs)) hx))
    (fst.comp (snd.comp (snd.comp (snd.comp hs))))).of_eq
  intro;rfl
lemma slopeC (hs:Computable s) (hp:Computable p) (hq:Computable q) :
    Computable fun u=>T.slope (s u) (p u) (q u):=by
  have h:=fst.comp hs
  have c:=snd.comp hs
  have a₁:=fst.comp c
  have a₂:=fst.comp (snd.comp c)
  have a₄:=fst.comp (snd.comp (snd.comp (snd.comp c)))
  have x:=fst.comp hp
  have y:=snd.comp hp
  have u:=fst.comp hq
  have v:=snd.comp hq
  have numer:=minusC.comp (addAC.comp (addAC.comp (mulAC.comp (const [3])
    (powAC.comp x (const 2))) (mulAC.comp (mulAC.comp (const [2]) a₂) x))
    a₄) (mulAC.comp a₁ y)
  have denom:=T.invC.comp h (minusC.comp y (negYC hs x y))
  apply (Computable.cond (eqAC.comp (h.pair (x.pair u)))
    (Computable.cond (eqAC.comp (h.pair (y.pair (negYC hs u v)))) (const [])
      (mulAC.comp numer denom))
    (mulAC.comp (minusC.comp y v) (T.invC.comp h (minusC.comp x u)))).of_eq
  intro;rfl
lemma addAtC (hs:Computable s) (hp:Computable p) (hq:Computable q) :
    Computable fun u=>T.addAt (s u) (p u) (q u):=by
  have k:=T.slopeC hs hp hq
  have l:=fst.comp hs
  have a₁:=fst.comp (snd.comp hs)
  have a₂:=fst.comp (snd.comp (snd.comp hs))
  have x:=fst.comp hp
  have y:=snd.comp hp
  have u:=fst.comp hq
  have v:=snd.comp hq
  have X:=minusC.comp (minusC.comp (minusC.comp (addAC.comp (powAC.comp k (const 2))
    (mulAC.comp a₁ k)) a₂) x) u
  have Y:=negYC hs X (addAC.comp (mulAC.comp k (minusC.comp X x)) y)
  have h:=Primrec.and.to_comp.comp (eqAC.comp (l.pair (x.pair u)))
    (eqAC.comp (l.pair (y.pair (negYC hs u v))))
  apply (Computable.cond h (const none) (option_some.comp (X.pair Y))).of_eq
  intro;rfl
lemma plusC:Computable fun u:Input×PtCode×PtCode=>T.plus u.1 u.2.1 u.2.2:=by
  have hp:Computable fun u:Input×PtCode×PtCode=>u.2.1:=fst.comp snd
  have hq:Computable fun u:Input×PtCode×PtCode=>u.2.2:=snd.comp snd
  have x:=option_getD hp (const ([],[]))
  have y:=option_getD hq (const ([],[]))
  apply (Computable.cond (Primrec.option_isSome.to_comp.comp hp)
    (Computable.cond (Primrec.option_isSome.to_comp.comp hq) (T.addAtC fst x y) hp) hq).of_eq
  intro;rfl
lemma onCurveC {p:X→PtCode} (hs:Computable s) (hp:Computable p) :
    Computable fun u=>onCurve (s u) (p u):=by
  have x:=fst.comp (option_getD hp (const ([],[])))
  have y:=snd.comp (option_getD hp (const ([],[])))
  have c:=snd.comp hs
  have a₁:=fst.comp c
  have a₂:=fst.comp (snd.comp c)
  have a₃:=fst.comp (snd.comp (snd.comp c))
  have a₄:=fst.comp (snd.comp (snd.comp (snd.comp c)))
  have a₆:=snd.comp (snd.comp (snd.comp (snd.comp c)))
  have lhs:=addAC.comp (addAC.comp (powAC.comp y (const 2))
    (mulAC.comp (mulAC.comp a₁ x) y)) (mulAC.comp a₃ y)
  have rhs:=addAC.comp (addAC.comp (addAC.comp (powAC.comp x (const 3))
    (mulAC.comp a₂ (powAC.comp x (const 2)))) (mulAC.comp a₄ x)) a₆
  have hall:=((Computable.cond (Primrec.option_isSome.to_comp.comp hp)
    (eqAC.comp ((fst.comp hs).pair (lhs.pair rhs))) (const true)))
  refine hall.of_eq ?_
  intro u
  simp only [onCurve]
end
end Ops
end
end PRank
end
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Geo
open Adic
abbrev Idx:=Fin 3
abbrev Addr:=(Fin 5) ⊕ (Idx×Idx)
abbrev Poly:=Form Addr
abbrev Pred (F:Type):=Poly→(Addr→F)→Prop
variable {F:Type} [Field F]
def exactP:Pred F:=fun P x=>run x P=0
def probe (r:ℕ):Pred F:=fun P x=>∀ d:ℕ,d≤r →
    (∀ i,IsIntegral ℤ ((d:F)*x i))→Test P d r x
def coeff (W:Projective F):Fin 5→F := ![W.a₁,W.a₂,W.a₃,W.a₄,W.a₆]
def bundle (W:Projective F) (v w z:Vec F):Addr→F :=
  Sum.elim (coeff W) (fun x => ![v,w,z] x.1 x.2)
def symb (i:Fin 5):Poly:=MvPolynomial.X (.inl i)
def base:Projective Poly:=⟨symb 0,symb 1,symb 2,symb 3,symb 4⟩
def vec (i:Idx):Vec Poly:=fun j=>MvPolynomial.X (.inr (i,j))
def traceP:Poly:=vec 0 0+vec 0 1+vec 0 2 - 1
def curveP:Poly :=
  let v:=vec 0
  v 1^2*v 2+base.a₁*v 0*v 1*v 2+base.a₃*v 1*v 2^2 -
    (v 0^3+base.a₂*v 0^2*v 2+base.a₄*v 0*v 2^2+base.a₆*v 2^3)
def minor (i j:Idx):Poly :=
  let a:=base.addXYZ (vec 0) (vec 1)
  a i*vec 2 j - a j*vec 2 i
def Frame (R:Pred F) (W:Projective F) (A:Rows F) :=
  R traceP (bundle W (fun i=>A i i) 0 0) ∧ ∀ i,R curveP (bundle W (A i) 0 0)
def Bridge (R:Pred F) (W:Projective F) (A:Rows F) (w:Vec F) (B:Rows F) :=
  ∀ i j k l,R (minor k l) (bundle W (A i) w (B j))
variable (W:Projective F) (v w z:Vec F)
lemma run_base:base.map (run (bundle W v w z))=W:=by
  ext <;> simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,base,symb,run_X] <;> rfl
lemma run_vec (i:Idx) :
    (run (bundle W v w z)) ∘ vec i = ![v,w,z] i:=by
  funext j;exact run_X _ _
lemma run_add (i:Idx):run (bundle W v w z) (base.addXYZ (vec 0) (vec 1) i) =
    W.addXYZ v w i:=by
  have h:=map_addXYZ (W':=base) (run (bundle W v w z)) (vec 0) (vec 1)
  rw [run_base,run_vec,run_vec] at h
  exact congrFun h.symm i
lemma bridge_iff (A B:Rows F):Bridge exactP W A w B ↔
    ∀ i j,Cross (W.addXYZ (A i) w) (B j):=by
  simp only [Bridge,exactP,minor,map_sub,map_mul,run_add,sub_eq_zero,Cross]
  simp only [vec,run_X];rfl
lemma frame_iff (A:Rows F):Frame exactP W A ↔
    (∑ i,A i i)=1 ∧ ∀ i,W.Equation (A i):=by
  simp only [Frame,exactP,traceP,curveP,map_sub,map_add,map_mul,map_pow,map_one,
    Fin.sum_univ_three,sub_eq_zero (b:=(1:F)),equation_iff]
  simp only [base,symb,vec,run_X];rfl
lemma frame_of_system {P:W.toAffine.Point} {A:Rows F} [NumberField F]
    (h:system W P A):Frame exactP W A:=by
  refine (frame_iff W A).mpr ⟨h.2.1,fun i => ?_⟩
  obtain ⟨c,hc⟩:=h.2.2 i
  rw [hc]
  by_cases hu:c=0
  · simp [hu,equation_iff]
  exact (equation_smul _ (isUnit_iff_ne_zero.mpr hu)).mpr (ns P).1
lemma bridge_of_sum [DecidableEq F] {P Q T:W.toAffine.Point} {A B:Rows F}
    (ha:∀ i, ∃ c:F,A i=c•row P) (hb:∀ i, ∃ c:F,B i=c•row Q)
    (he:Q=P+T):Bridge exactP W A (row T) B:=by
  apply (bridge_iff W _ _ _).mpr
  intro i j
  obtain ⟨c,hc⟩:=ha i
  obtain ⟨d,hd⟩:=hb j
  rw [hc,hd,show W.addXYZ (c•row P) (row T)=(c*1)^2•W.addXYZ (row P) (row T)
    by simpa using W.addXYZ_smul (row P) (row T) c 1]
  have h:=cross_of_sum (ns P) (ns T) (ns Q) (by rw [rep,rep,rep,he])
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination ((c*1)^2*d)*h i j
lemma select_row [W.IsElliptic] {A:Rows F} (h:Frame exactP W A) :
    ∃ i,W.Nonsingular (A i):=by
  obtain ⟨ht,he⟩:=(frame_iff W A).mp h
  by_contra! hn
  have hz (i):A i=0:=by
    by_contra hc;exact hn i (regular hc (he i))
  simp [hz] at ht
end Geo
end
end PRank
end
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Conjectures.CenterManuscripts
namespace Upper
open Nat.Partrec.Code Encodable
lemma robust {X:Type} [Primcodable X] {p:X→Prop} (h:REPred p) :
    ∃ r:X×ℕ→Bool,Primrec r ∧ ∀ x,p x ↔ ∃ k,r (x,k)=true:=by
  obtain ⟨c,hc⟩:=exists_code.mp h
  refine ⟨fun u=>(evaln u.2 c (encode u.1)).isSome,?_,?_⟩
  · open Primrec in
      exact option_isSome.comp (primrec_evaln.comp (pair (pair snd (const c)) (Primrec.encode.comp fst)))
  intro x
  have he:eval c (encode x)=(Part.assert (p x) fun _=>Part.some ()).map encode:=by
    rw [hc];simp
  constructor
  · intro hp
    have hh:encode ()∈eval c (encode x):=by
      rw [he];exact Part.mem_map _ (Part.mem_assert_iff.mpr ⟨hp,Part.mem_some _⟩)
    obtain ⟨k,hk⟩:=evaln_complete.mp hh
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩
  rintro ⟨k,hk⟩
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hk
  have hh:=evaln_sound (x:=a) ha
  rw [he] at hh
  obtain ⟨_,h0,_⟩:=(Part.mem_map_iff _).mp hh
  exact (Part.mem_assert_iff.mp h0).choose
variable {X:Type} [Primcodable X] (lo:X×ℕ →. ℕ) (upper:X×ℕ×ℕ→Prop)
def good (t:X×ℕ×ℕ) :=
  ((lo (t.1,t.2.1)).bind fun k =>
    Part.assert (upper (t.1,t.2.2+2,(t.2.2+2)^(k+1))) fun _=>Part.some ()).Dom
lemma goodRE (hl:Partrec lo) (hu:REPred upper):REPred (good lo upper):=by
  have hp:Primrec₂ (fun a b:ℕ=>a^b):=by
    let step (x:ℕ) (t:ℕ×ℕ):=t.2*x
    have hs:Primrec₂ step :=
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
    exact (Primrec.nat_rec (Primrec.const 1) hs).of_eq fun x y=>by
      induction y <;> simp_all [step,pow_succ]
  have lm:Primrec fun t:(X×ℕ×ℕ)×ℕ=>t.1.2.2+2 :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 2)
  have hc:=hu
  unfold REPred at hc
  have u:=hc.comp ((Primrec.fst.comp Primrec.fst).pair (lm.pair
    (hp.comp lm (Primrec.succ.comp Primrec.snd)))).to_comp
  exact ((hl.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).to_comp).bind u.to₂).dom_re
omit [Primcodable X] in
lemma good_iff (x:X) (t j:ℕ) :
    good lo upper (x,t,j) ↔ ∃ k∈lo (x,t),upper (x,j+2,(j+2)^(k+1)):=by
  simp [good,Part.dom_iff_mem,Part.mem_bind_iff,Part.mem_assert_iff]
lemma simultaneous (hl:Partrec lo) (hu:REPred upper) :
    ∃ f:X →. ℕ,Partrec f ∧ ∀ (x:X) (r:ℕ),
      (∃ a:ℕ→ℕ,Monotone a∧(∀ t,a t∈lo (x,t)∧a t≤r) ∧ ∃ N, ∀ t≥N,a t=r) →
      (∀ m,2 ≤ m → ∀ N,upper (x,m,N)→m^r<N) →
      (∃ m,2 ≤ m∧upper (x,m,m^(r+1))) → r∈f x:=by
  obtain ⟨u,pu,hu⟩:=robust (goodRE lo upper hl hu)
  let test (x:X) (t:(ℕ×ℕ)×ℕ):=u ((x,t.1),t.2)
  have ht:Computable₂ test:=(pu.comp ((Primrec.fst.pair
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))).to_comp.to₂
  obtain ⟨s,hs,h⟩:=FieldSysCommon.search ht
  let f (x:X):=(s x).bind (fun t=>lo (x,t.1.1))
  refine ⟨f,hs.bind (hl.comp (Primrec.fst.pair
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).to_comp).to₂,?_⟩
  rintro x r ⟨a,_,ha,N,hN⟩ hg ⟨m,hm,hup⟩
  have gp:good lo upper (x,N,m-2):=by
    rw [good_iff,Nat.sub_add_cancel hm]
    exact ⟨a N,(ha N).1,by rw [hN _ le_rfl];exact hup⟩
  obtain ⟨k,hk⟩:=(hu _).mp gp
  obtain ⟨⟨⟨t,j⟩,i⟩,hs',ht'⟩:=h x ⟨((N,m-2),k),hk⟩
  obtain ⟨b,hb,hup'⟩:=(good_iff lo upper x t j).mp ((hu _).mpr ⟨i,ht'⟩)
  have hbr:b≤r:=(Part.mem_unique hb (ha t).1).symm ▸ (ha t).2
  have e:b=r:=by
    have hlt:=hg (j+2) (by omega) _ hup'
    have hr:=(Nat.pow_lt_pow_iff_right (show 1<j+2 by omega)).mp hlt
    omega
  exact Part.mem_bind_iff.mpr ⟨_,hs',e ▸ hb⟩
end Upper
lemma upper_search (h:UpperSpec):Target:=by
  obtain ⟨lo,hl,hlo⟩:=FieldRankLowerSearch
  obtain ⟨upper,hu,hup⟩:=h
  obtain ⟨f,hf,hf'⟩:=Upper.simultaneous lo upper hl hu
  refine ⟨f,hf,?_⟩
  intro K _ _ a l ha b c d e g E hE hp
  have hU := @hup K _ _ a l ha b c d e g hE
  refine ⟨rk E,hf' _ _ (@hlo K _ _ a l ha b c d e g hE)
    (fun m hm N=>(hU m hm N).1) ?_,rfl⟩
  obtain ⟨m,hm,hsmall⟩:=small E (countLaw K E) hp
  exact ⟨m,hm,(hU m hm _).2 hsmall⟩
end
end PRank
end
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Polynomial
namespace Build
variable {K:Type} [Field K] [NumberField K] {a:K} {l:A}
variable {F:Type} [Field F] [NumberField F]
lemma via (ψ:F →+* L K) (b:F) (u:A) :
    ψ (val b u)=aeval (ψ b) (pol u) :=
  (aeval_algHom_apply ψ.toRatAlgHom b (pol u)).symm
lemma image (ha:valid a l) {b:F} {h:A} (hb:valid b h)
    (φ:F →ₐ[ℚ] L K) (x:A) (hx:φ (val b x)=algebraMap K (L K) a) :
    ∃ H:IntermediateField K (L K), ∃ (_:NumberField H) (β:H),
      valid β h∧val β x=algebraMap K H a ∧
      (∀ y,readH β y=φ (val b y))∧(∀ y,y∈H ↔ ∃ z,φ z=y):=by
  have hK (k:K):algebraMap K (L K) k∈φ.fieldRange.toSubfield:=by
    obtain ⟨y,hy⟩:=(show Function.Surjective (val a) from FieldRect.val_onto a ha.2) k
    refine ⟨val (val b x) y,?_⟩
    have hg:=via φ.toRingHom (val b x) y
    have hg':=via (algebraMap K (L K)) a y
    rw [hy] at hg'
    rw [hg',← hx]
    exact hg
  let H:=φ.fieldRange.toSubfield.toIntermediateField hK
  let ψ:F →ₐ[ℚ] H:=φ.codRestrict (H.restrictScalars ℚ).toSubalgebra
    (fun y=>⟨y,rfl⟩)
  have sur:Function.Surjective ψ:=by
    intro z
    obtain ⟨t,ht⟩:=z.property
    exact ⟨t,Subtype.ext ht⟩
  have hF:FiniteDimensional ℚ H:=Module.Finite.of_surjective ψ.toLinearMap sur
  let nf:NumberField H:=NumberField.mk
  let β:H:=ψ b
  have ht (u:A):val β u=ψ (val b u):=aeval_algHom_apply ψ b _
  refine ⟨H,nf,β,⟨(minpoly.algHom_eq ψ ψ.injective b).trans hb.1,?_⟩,?_,?_,fun _=>Iff.rfl⟩
  · rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top]
    intro y
    obtain ⟨z,rfl⟩:=sur y
    obtain ⟨u,rfl⟩:=(show Function.Surjective (val b) from FieldRect.val_onto b hb.2) z
    exact ⟨pol u,ht u⟩
  · rw [ht];exact Subtype.ext hx
  · intro u;rw [readH,ht];rfl
lemma chooseImage (ha:valid a l) {b:F} {x:A}
    (hx:val (val b x) l=0) :
    ∃ φ:F →ₐ[ℚ] L K,φ (val b x)=algebraMap K (L K) a:=by
  have he:minpoly ℚ (val b x)=minpoly ℚ a:=by
    have hl:RankPlane.Legal l:=RankPlane.legal_of ha
    exact (minpoly.eq_of_irreducible_of_monic (p:=pol l) hl.2 hx hl.1).symm.trans ha.1.symm
  apply IntermediateField.exists_algHom_of_splits_of_aeval
    (fun y=>⟨IsIntegral.of_finite ℚ y,IsAlgClosed.splits _⟩)
  rw [he,aeval_algebraMap_apply,minpoly.aeval,map_zero]
lemma presentation (K:Type) [Field K] [NumberField K] :
    ∃ a:K, ∃ l:A,valid a l∧IsIntegral ℤ a:=by
  obtain ⟨a,hi,ha⟩:=RankPlane.integral_gen K
  obtain ⟨l,hl⟩:=FieldRect.pol_onto (minpoly ℚ a)
  exact ⟨a,l,⟨hl.symm,ha⟩,hi⟩
end Build
end
end PRank
end
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Geo
open Adic NumberField Filter
variable {H:Type} [Field H] [NumberField H] {r:ℕ}
def Near (r:ℕ) (A B:Rows H):=∀ i j,Close (modulus r:H) (A i j) (B i j)
lemma diff_int {x y:H} (h:Close (modulus r:H) x y):IsIntegral ℤ (x-y):=by
  have hn:(modulus r:H)≠0:=by exact_mod_cast (mod_pos r).ne'
  simpa only [div_mul_cancel₀ _ hn] using IsIntegral.mul h (isIntegral_natCast (modulus r))
lemma close_probe {P:Poly} {x y:Addr→H} (hc:∀ i,Close (modulus r:H) (x i) (y i))
    (hy:exactP P y):probe r P x:=by
  intro d _ hx
  refine test_of_exact P d r x y hx (fun i => ?_) hc hy
  rw [show (d:H)*y i=(d:H)*x i - d*(x i-y i) by ring]
  exact (hx i).sub ((isIntegral_natCast _).mul (diff_int (hc i)))
variable {W:Projective H} {A B C D:Rows H} {w:Vec H}
lemma close_frame (ha:Near r A B) (h:Frame exactP W B):Frame (probe r) W A:=by
  constructor
  · apply close_probe _ h.1
    rintro (i|⟨k,i⟩)
    · exact Close.fixed _ _
    fin_cases k
    · exact ha i i
    · exact Close.fixed _ _
    · exact Close.fixed _ _
  intro i
  apply close_probe _ (h.2 i)
  rintro (a|⟨k,j⟩)
  · exact Close.fixed _ _
  fin_cases k
  · exact ha i j
  · exact Close.fixed _ _
  · exact Close.fixed _ _
lemma close_bridge (ha:Near r A B) (hc:Near r C D) (h:Bridge exactP W B w D) :
    Bridge (probe r) W A w C:=by
  intro i j k l
  apply close_probe _ (h i j k l)
  rintro (a|⟨u,b⟩)
  · exact Close.fixed _ _
  fin_cases u
  · exact ha i b
  · exact Close.fixed _ _
  · exact hc j b
def move {F F':Type} (σ:F→F') (U:Rows F):Rows F':=fun i j=>σ (U i j)
lemma Near.map (h:Near r A B) (σ:H →+* H):Near r (move σ A) (move σ B):=by
  intro i j
  have h':=IsIntegral.map_of_comp_eq (RingHom.id ℤ) σ (by ext;simp) (h i j)
  simpa only [Close,move,map_div₀,map_sub,map_natCast] using h'
variable {p:ℕ} [Fact p.Prime] {V:Type} [Field V] [CharZero V]
variable {ι:H →+* V} {j:ℚ_[p] →+* V}
lemma clear_lim {f:ℕ→H} {x:V} (h:Lim ι j f x) :
    ∃ d:ℕ,d≠0 ∧ ∀ n,IsIntegral ℤ ((d:H)*f n):=by
  induction h with
  | term z _ b =>
    have:=IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    obtain ⟨d,hd,hi⟩:=((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) b).restrictScalars ℤ).exists_integral_multiple
    rw [zsmul_eq_mul] at hi
    refine ⟨d.natAbs,Int.natAbs_ne_zero.mpr hd,fun n => ?_⟩
    have hb:IsIntegral ℤ ((d.natAbs:H)*b):=by
      rcases le_total 0 d with h|h
      · rw [← Int.cast_natCast,Int.natAbs_of_nonneg h];exact hi
      · rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos h,Int.cast_neg,neg_mul];exact hi.neg
    rw [mul_left_comm];exact (isIntegral_intCast _).mul hb
  | plus _ _ hf hg =>
    obtain ⟨a,ha,fa⟩:=hf
    obtain ⟨b,hb,gb⟩:=hg
    refine ⟨a*b,mul_ne_zero ha hb,fun n => ?_⟩
    rw [Nat.cast_mul,mul_add,mul_assoc,mul_left_comm,mul_assoc]
    exact ((isIntegral_natCast _).mul (fa n)).add ((isIntegral_natCast _).mul (gb n))
lemma pass {x:ℕ→Addr→H} {y:Addr→V} {P:Poly}
    (hl:∀ a,Lim ι j (fun r=>x r a) (y a)) (ht:∀ᶠ n in u,probe n P (x n)) :
    exactP P y:=by
  choose d hd hi using fun a=>clear_lim (hl a)
  let D := ∏ a,d a
  have hn:D≠0:=Finset.prod_ne_zero_iff.mpr fun a _=>hd a
  apply exact_of_test P hn hl
  filter_upwards [ht,(show ∀ᶠ n in u,D≤n from
    (eventually_ge_atTop D).filter_mono (Ultrafilter.of_le _))] with n h h'
  apply h D h'
  intro a
  obtain ⟨z,hz⟩:=(show d a ∣ D from Finset.dvd_prod_of_mem d (Finset.mem_univ a))
  rw [hz,Nat.cast_mul,mul_comm _ (z:H),mul_assoc]
  exact (isIntegral_natCast _).mul (hi a n)
def Tracks (ι:H →+* V) (j:ℚ_[p] →+* V) (U:ℕ→Rows H) (A:Rows V) :=
    ∀ a b,Lim ι j (fun n=>U n a b) (A a b)
variable {U Z:ℕ→Rows H} {Y X:Rows V}
lemma pass_frame (h:Tracks ι j U Y) (ht:∀ᶠ n in u,Frame (probe n) W (U n)) :
    Frame exactP (W.map ι) Y:=by
  have co (i):Lim ι j (fun _=>coeff W i) (coeff (W.map ι) i):=by
    fin_cases i <;> exact Lim.constant _
  constructor
  · refine pass (ι:=ι) (j:=j) (x:=fun n=>bundle W (fun a=>U n a a) 0 0) ?_ (ht.mono fun _ hn=>hn.1)
    rintro (i|⟨k,i⟩)
    · exact co i
    fin_cases k
    · exact h i i
    · exact Lim.zero
    · exact Lim.zero
  intro i
  refine pass (ι:=ι) (j:=j) (x:=fun n=>bundle W (U n i) 0 0) ?_ (ht.mono fun _ hn=>hn.2 i)
  rintro (a|⟨k,b⟩)
  · exact co a
  fin_cases k
  · exact h i b
  · exact Lim.zero
  · exact Lim.zero
lemma pass_bridge (h:Tracks ι j U Y) (g:Tracks ι j Z X)
    (ht:∀ᶠ n in u,Bridge (probe n) W (U n) w (Z n)) :
    Bridge exactP (W.map ι) Y (ι ∘ w) X:=by
  intro a b k l
  refine pass (ι:=ι) (j:=j) (x:=fun n=>bundle W (U n a) w (Z n b)) ?_ (ht.mono fun _ hn=>hn a b k l)
  rintro (i|⟨s,i⟩)
  · fin_cases i <;> exact Lim.constant _
  fin_cases s
  · exact h a i
  · exact Lim.constant _
  · exact g b i
end Geo
end
end PRank
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth Filter ShelfModel Transfer Lift
namespace Oracle
structure Ticket where
  code:ShelfModel.Alphabet 32
abbrev World:=Finset Ticket
abbrev Reader:=World→ℝ
abbrev Form:=Reader →ₗ[ℝ] ℝ
structure Supports (σ:Form) (P:World→Prop):Prop where
  const (x:ℝ):σ (fun _=>x)=x
  positive (f:Reader) (B:ℝ)
    (hb:∀ w, |f w| ≤ B)
    (hp:∀ w,P w→0≤f w):0≤σ f
def width:(fixed Real):=hexp (hexp ((17/16)*hlog (hlog horizonH)))
def precision:(fixed Real) :=
  let l:=hlog (hlog horizonH)
  max 2 (hexp (l/hlog (hlog l)))
def ceiling:(fixed Real):=hexp precision
def Low (G:Scale):=Much G.v 1 precision
def Thin (x:(fixed Real)):=Much x 1 ceiling
abbrev Worlds:=fixed World
abbrev Read:=(Arr Worlds (fixed Real))
abbrev Menu:=IPred Read
def rcard {α:Type u} (s:Hy (Finset α)):Hy ℝ :=
  Lift.map (fun t:Finset α=>(t.card:ℝ)) s
def Fits {α:Type u} (s:Hy (Finset α)):=Grow horizonH (rcard s) 1
def inSet {α:Type u} (x:Hy α) (s:Hy (Finset α)) :=
  Truth (Lift.map₂ (fun a t=>a∈t) x s)
def oneSet {α:Type u} (x:Hy α):Hy (Finset α):=Lift.map (fun a=>{a}) x
def unionSet {α:Type u} [DecidableEq α] (s t:Hy (Finset α)) :=
  Lift.map₂ (fun a b=>a ∪ b) s t
lemma rep_read (j:Stage):Rep j Read (fun _=>Reader) :=
  rep_arr (rep_std _ World) (rep_std _ ℝ)
lemma rep_menu (j:Stage):Rep j Menu (fun _=>Reader→Prop) :=
  rep_arr (rep_read j) (rep_std _ Prop)
lemma read_type:Read=fixed Reader :=
  ((rep_read .first).eq_iff (rep_std _ Reader)).mpr (Eventually.of_forall fun _=>rfl)
lemma menu_type:Menu=fixed (Reader→Prop) :=
  ((rep_menu .first).eq_iff (rep_std _ (Reader→Prop))).mpr (Eventually.of_forall fun _=>rfl)
def asReader (f:Read):Hy Reader:=itransport _ _ read_type f
def asMenu (m:Menu):Hy (Reader→Prop):=itransport _ _ menu_type m
lemma repr_reader {j:Stage} {f:Read} {F:Sample→Reader} (hf:Rep j f F) :
    Rep j (asReader f) F:=rep_itransport (rep_read j) (rep_std _ Reader) read_type (fun _=>rfl) hf
lemma repr_menu {j:Stage} {m:Menu} {M:Sample→Reader→Prop} (hm:Rep j m M) :
    Rep j (asMenu m) M :=
  rep_itransport (rep_menu j) (rep_std _ (Reader→Prop)) menu_type (fun _=>rfl) hm
def asReaders {I:Obj} (f:Arr I Read):Arr I (fixed Reader) :=
  itransport _ _ (congrArg (Arr I) read_type) f
lemma move_eval {I A B:Obj} (e:A=B) (f:Arr I A) (x:I) :
    ieval (itransport _ _ (congrArg (Arr I) e) f) x=itransport _ _ e (f x):=by
  subst e
  simp only [itransport_eq]
lemma asReaders_apply {I:Obj} (f:Arr I Read) (i:I) :
    asReaders f i=asReader (f i):=move_eval read_type f i
def coreApply (σ:Hy Form) (f:Read):Hy ℝ :=
  Lift.map₂ (fun (s:Form) (r:Reader)=>s r) σ (asReader f)
def coreNormal (σ:Hy Form):Prop:=Truth (Lift.map (fun s=>Supports s (fun _=>True)) σ)
def coreHonors (σ:Hy Form) (t:Worlds):Prop :=
  Truth (Lift.map₂ (fun s (z:ℝ×World) =>
    Supports s (fun w=>(w.card:ℝ)≤z.1∧z.2 ⊆ w)) σ (Lift.map₂ Prod.mk width t))
def Box (x:(fixed Real)):=1<precision - x∧precision - x<ceiling
def Wins (x y:(fixed Real)) :=
  precision - x≤(1+1/precision^2)*(precision - y)
structure Observer (full:Prop) where
  eval:Read→(fixed Real)
  realize (s:Hy (Finset Reader)) (t:Worlds) (hs:Fits s) (ht:Fits t) :
    ∃ σ:Hy Form,
      coreNormal σ ∧
      (full→coreHonors σ t) ∧
      ∀ f:Read,inSet (asReader f) s→eval f=coreApply σ f
variable {α:Type u} {I:Obj}
lemma Supports.mono {σ:Form} {P Q:World→Prop}
    (h:Supports σ P) (h₀:∀ w,P w→Q w):Supports σ Q :=
  ⟨h.1,fun f B hb hp=>h.2 f B hb (fun w hw=>hp w (h₀ w hw))⟩
lemma set_rep {j:Stage} {x:Hy α} {X:Sample→α} {s:Hy (Finset α)}
    {S:Sample→Finset α} (hx:Rep j x X) (hs:Rep j s S) :
    Tr j (inSet x s) (fun i=>X i∈S i) :=
  rep_truth (rep_map₂ (fun a t=>a∈t) hx hs)
lemma card_rep {j:Stage} {s:Hy (Finset α)} {S:Sample→Finset α} (hs:Rep j s S) :
    Rep j (rcard s) (fun i=>((S i).card:ℝ)):=rep_map _ hs
lemma Fits.ofBound {s:Hy (Finset α)} {b:Hy ℝ} (hb:Grow horizonH b 1)
    (hs:rcard s≤b):Fits s:=by
  obtain ⟨j,S,h⟩:=exists_rep_hy s
  have e:0≤rcard s :=
    (ple (pz _) (card_rep h)).mpr (Eventually.of_forall fun _=>Nat.cast_nonneg _)
  exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg e,abs_of_nonneg (e.trans hs)];exact hs)) hb
lemma fits_empty:Fits (std (∅ : Finset α)):=by
  apply Fits.ofBound (b:=0) (Grow.zero _)
  exact (ple (card_rep (rep_std .first (∅ : Finset α))) (pz _)).mpr (Eventually.of_forall fun _=>by simp)
lemma fits_singleton (x:Hy α):Fits (oneSet x):=by
  apply Fits.ofBound (b:=1) (Grow.refl _)
  obtain ⟨j,X,h⟩:=exists_rep_hy x
  exact (ple (card_rep (rep_map (fun a=>({a}:Finset α)) h)) (po _)).mpr (Eventually.of_forall fun _=>by simp)
lemma in_one (x:Hy α):inSet x (oneSet x):=by
  obtain ⟨j,X,h⟩:=exists_rep_hy x
  exact (set_rep h (rep_map (fun a=>({a}:Finset α)) h)).mpr
    (Eventually.of_forall fun _=>Finset.mem_singleton_self _)
lemma Fits.union [DecidableEq α] {s t:Hy (Finset α)}
    (hs:Fits s) (ht:Fits t):Fits (unionSet s t):=by
  apply Fits.ofBound (b:=rcard s+rcard t) (Grow.add hs ht)
  obtain ⟨j,S,T,u,v⟩:=pair_rep_hy s t
  apply (ple (card_rep (rep_map₂ (· ∪ ·) u v)) (pa (card_rep u) (card_rep v))).mpr
  exact Eventually.of_forall fun i=>by exact_mod_cast Finset.card_union_le (S i) (T i)
set_option maxHeartbeats 1200000 in
lemma in_union [DecidableEq α] {x:Hy α} {s t:Hy (Finset α)} :
    inSet x s∨inSet x t→inSet x (unionSet s t):=by
  obtain ⟨j,S,T,u,v⟩:=pair_rep_hy s t
  have e:Rep j (unionSet s t) (fun i=>S i ∪ T i):=rep_map₂ (fun a b:Finset α=>a ∪ b) u v
  obtain ⟨r,X,h⟩:=(rep_std j α).exists_rep x
  have h1:=set_rep (α:=α) (x:=x) h (u.reidx r)
  have h2:=set_rep (α:=α) (x:=x) h (v.reidx r)
  have h3:=set_rep (α:=α) (x:=x) h (e.reidx r)
  rintro (f|f)
  · exact h3.mpr ((h1.mp f).mono fun i hi=>Finset.mem_union.mpr (Or.inl hi))
  · exact h3.mpr ((h2.mp f).mono fun i hi=>Finset.mem_union.mpr (Or.inr hi))
lemma fits_range [Testable I] (f:Arr I (fixed α)) :
    ∃ s:Hy (Finset α),Fits s ∧ ∀ x:Hy α,inSet x s ↔ ∃ i,f i=x:=by
  classical
  obtain ⟨j,A,h⟩:=exists_rep_hy I
  obtain ⟨r,F,hf⟩:=(rep_arr h (rep_std j α)).exists_rep f
  obtain ⟨u,_,t⟩:=reindex_of_eventually ((rep_finite (h.reidx r)).mp (Testable.finite (A:=I)).out)
  have hi:=(h.reidx r).reidx u
  let S:=fun i=>(Set.finite_range (F (u i))).toFinset
  obtain ⟨s,hs⟩:=(rep_std u.stage (Finset α)).exists_represented S
  refine ⟨s,Fits.ofBound (testable_card I) ?_,fun x => ?_⟩
  · apply (ple (card_rep hs) (phnat (α:=ℝ) (rep_hcard hi))).mpr
    apply Eventually.of_forall
    intro i
    have:=t i
    letI:=Fintype.ofFinite (A (r (u i)))
    have e:S i=Finset.univ.image (F (u i)):=by ext;simp [S]
    rw [e,Nat.cast_le,Nat.card_eq_fintype_card]
    simpa using Finset.card_image_le (f:=F (u i)) (s:=Finset.univ)
  · obtain ⟨v,X,hx⟩:=(rep_std u.stage α).exists_rep x
    have a:=set_rep hx (hs.reidx v)
    have b:=tr_ex I _ (fun i=>f i=x)
        (fun i=>fun a=>F (u (v i)) a=X i) (hi.reidx v) (by
      intro y q Y hy
      exact (rep_ieval ((hi.reidx v).reidx q) (rep_std _ α)
        (((hf.reidx u).reidx v).reidx q) hy).eq_iff (hx.reidx q))
    unfold Tr at a b
    rw [a,b]
    simp [S,Set.mem_range]
open Filter
variable {full:Prop} {ω:Observer full}
def Observer.around (ω:Observer full):Filter (Observer full) where
  sets:={p | ∃ s:Hy (Finset Reader),Fits s ∧
    ∀ t:Observer full,(∀ f:Read,inSet (asReader f) s→t.eval f=ω.eval f)→t∈p}
  univ_sets:=⟨_,fits_empty,fun _ _=>trivial⟩
  sets_of_superset:=by
    rintro _ _ ⟨s,hs,h⟩ ss
    exact ⟨s,hs,fun t g=>ss (h t g)⟩
  inter_sets:=by
    classical
    rintro _ _ ⟨s,hs,h⟩ ⟨s',hs',h'⟩
    refine ⟨_,hs.union hs',fun t g =>
      ⟨h t (fun f hf=>g f ?_),h' t (fun f hf=>g f ?_)⟩⟩
    · exact in_union (.inl hf)
    · exact in_union (.inr hf)
lemma Observer.of_around {p:Observer full→Prop} (h:ω.around.Eventually p) :
    p ω :=
  let ⟨_,_,g⟩:=h
  g _ (fun _ _=>rfl)
lemma Observer.agree (ω:Observer full) (f:Read) :
    ∀ᶠ t in ω.around,t.eval f=ω.eval f :=
  ⟨_,fits_singleton (asReader f),fun _ g=>g f (in_one _)⟩
lemma Observer.agreeAll (ω:Observer full) [Testable I] (f:(Arr I Read)) :
    ∀ᶠ t in ω.around, ∀ i,t.eval (f i)=ω.eval (f i):=by
  obtain ⟨s,hs,h⟩:=fits_range (asReaders f)
  refine ⟨s,hs,fun _ g i=>g _ ?_⟩
  exact (h _).mpr ⟨i,asReaders_apply f i⟩
structure Spec (ω:Observer full):Prop where
  opt (s:Hy (Finset (Reader→Prop))) (hs:Fits s)
    (h:∀ᶠ t in ω.around, ∀ m:Menu,inSet (asMenu m) s →
      (∃ f,f∈m) ∧ ∀ f∈m,Box (t.eval f)) :
    ∃ p:(Arr Menu Read), ∀ m:Menu,inSet (asMenu m) s →
      p m∈m ∧ ∀ f∈m,Wins (ω.eval (p m)) (ω.eval f)
def Ready:=∃ ω:Observer True,Spec ω
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth ShelfModel Filter Transfer Lift
namespace Oracle
lemma approx_exists {ι:Type u} (p:ι→Prop) (f:ι→ℝ)
    {ε:ℝ} (he:0<ε) (h:∃ x,p x) (b:∃ y, ∀ x,p x→f x≤y) :
    ∃ x,p x ∧ ∀ y,p y→f y≤f x+ε:=by
  let s:={r | ∃ x,p x∧f x=r}
  have h₁:s.Nonempty :=
    let ⟨x,hx⟩:=h
    ⟨f x,x,hx,rfl⟩
  have h₂:BddAbove s:=by
    obtain ⟨y,hy⟩:=b
    refine ⟨y,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hy t ht
  obtain ⟨r,⟨x,hx,rfl⟩,hx'⟩:=exists_lt_of_lt_csSup h₁ (sub_lt_self (sSup s) he)
  exact ⟨x,hx,fun y hy=>(le_csSup h₂ ⟨y,hy,rfl⟩).trans (sub_lt_iff_lt_add.mp hx').le⟩
def blank:Worlds:=std (∅ : World)
private lemma best (ε:ℝ) (he:0<ε) :
    ∃ p:(Reader→Prop)→Reader, ∀ m:Reader→Prop,
      (∃ f,m f)→(∃ y, ∀ f,m f→f ∅ ≤ y) →
      m (p m) ∧ ∀ f,m f→f ∅ ≤ p m ∅ + ε:=by
  classical
  have h (m:Reader→Prop) :
      ∃ g:Reader,(∃ f,m f)→(∃ y, ∀ f,m f→f ∅ ≤ y) →
        m g ∧ ∀ f,m f→f ∅ ≤ g ∅ + ε:=by
    by_cases a:(∃ f,m f)∧(∃ y, ∀ f,m f→f ∅ ≤ y)
    · obtain ⟨x,h⟩:=approx_exists _ (fun f=>f ∅) he a.1 a.2
      exact ⟨x,fun _ _=>h⟩
    exact ⟨0,fun h g=>(a ⟨h,g⟩).elim⟩
  exact Classical.skolem.mp h
private lemma entry_mem {j:Stage} {m:Menu} {M:Sample→Reader→Prop}
    {f:Read} {F:Sample→Reader} (hm:Rep j m M) (hf:Rep j f F) :
    Tr j (f∈m) (fun i=>M i (F i)) :=
  rep_truth (rep_ieval (rep_read j) (rep_std j Prop) hm hf)
private lemma blank_rep {j:Stage} {f:Read} {F:Sample→Reader} (hf:Rep j f F) :
    Rep j (f blank) (fun i=>F i ∅) :=
  rep_ieval (rep_std j World) (rep_std j ℝ) hf (rep_std j (∅ : World))
private lemma bounded_blank {j:Stage} {m:Menu} {M:Sample→Reader→Prop}
    (hm:Rep j m M) (h:∃ y, ∀ f∈m,f blank≤y) :
    ∀ᶠ i in base j, ∃ y, ∀ f,M i f→f ∅ ≤ y:=by
  refine (tr_ex (fixed ℝ) _ _ (fun i y=>∀ f,M i f→f ∅ ≤ y) (rep_std j ℝ) ?_).mp h
  intro y r Y hy
  refine tr_all Read _ _ _ (rep_read _) ?_
  intro f u F hf
  exact tr_arrow _ _ _ _ (entry_mem ((hm.reidx r).reidx u) hf) (ple (blank_rep hf) (hy.reidx u))
set_option maxHeartbeats 1000000 in
lemma optimizeBlank (ε:Hy ℝ) (he:0<ε) :
    ∃ p:Arr Menu Read, ∀ m:Menu,(∃ f,f∈m)→(∃ y, ∀ f∈m,f blank≤y) →
      p m∈m ∧ ∀ f∈m,f blank≤p m blank+ε:=by
  obtain ⟨j,E,h⟩:=exists_rep_hy ε
  obtain ⟨r,_,t⟩:=reindex_of_eventually ((plt (pz _) h).mp he)
  choose P w using fun i=>best _ (t i)
  obtain ⟨p,hp⟩:=(rep_arr (rep_menu r.stage) (rep_read _)).exists_represented P
  refine ⟨p,?_⟩
  intro m ne bd
  obtain ⟨v,M,hm⟩:=(rep_menu r.stage).exists_rep m
  have hn:=(tr_ex Read _ (fun f=>f∈m) (fun i f=>M i f) (rep_read v.stage)
    (fun _ q _ hf=>entry_mem (hm.reidx q) hf)).mp ne
  have u:=rep_ieval (rep_menu _) (rep_read _) (hp.reidx v) hm
  have z:=(hn.and (bounded_blank hm bd)).mono fun i e=>w (v i) (M i) e.1 e.2
  refine ⟨(entry_mem hm u).mpr (z.mono fun _ g=>g.1),?_⟩
  refine (tr_all Read _ (fun f=>f∈m→f blank≤p m blank+ε)
    (fun i f=>M i f→f ∅ ≤ P (v i) (M i) ∅ + E (r (v i))) (rep_read _) ?_).mpr
      (z.mono fun _ g=>g.2)
  intro f q F hf
  exact tr_arrow _ _ _ _ (entry_mem (hm.reidx q) hf)
    (ple (blank_rep hf) (pa (blank_rep (u.reidx q)) (((h.reidx r).reidx v).reidx q)))
private def fallback (n:¬Ready):Observer Ready where
  eval f:=f blank
  realize s _ _ _:=by
    let σ:Form:=LinearMap.proj (∅ : World)
    refine ⟨std σ, ?_,fun h=>(n h).elim,fun f _ => ?_⟩
    · apply (rep_truth (rep_map (fun a:Form=>Supports a (fun _=>True)) (rep_std .first σ))).mpr
      exact Eventually.of_forall fun _=>⟨fun _=>rfl,fun _ _ _ h=>h _ trivial⟩
    · obtain ⟨j,F,hf⟩:=(rep_read .first).exists_rep f
      exact ((blank_rep hf).eq_iff
        (rep_map₂ (fun (a:Form) (r:Reader)=>a r) (rep_std _ σ) (repr_reader hf))).mpr
          (Eventually.of_forall fun _=>rfl)
private lemma fallback_spec (n:¬Ready):Spec (fallback n) where
  opt s _ h:=by
    have hp:0<precision:=lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    have he:0<1/precision^2:=one_div_pos.mpr (pow_pos hp _)
    obtain ⟨p,hp⟩:=optimizeBlank _ he
    refine ⟨p,fun m hm => ?_⟩
    have hh:=Observer.of_around h m hm
    change (∃ f,f∈m) ∧ ∀ f∈m,Box (f blank) at hh
    have u:=hp m hh.1 ⟨precision,fun f hf=>by linarith [(hh.2 f hf).1]⟩
    refine ⟨u.1,fun f hf => ?_⟩
    change Wins (p m blank) (f blank)
    unfold Wins
    linarith [u.2 f hf,mul_le_mul_of_nonneg_left (hh.2 f hf).1.le he.le]
lemma has:∃ ω:Observer Ready,Spec ω:=by
  by_cases h:Ready
  · rw [eq_true h];exact h
  · exact ⟨_,fallback_spec h⟩
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Polynomial Computable
namespace Build
variable {F:Type} [Field F] [CharZero F] {T:Ops} {l:A} {v:A→F}
def numA (i:ℕ):A:=[i]
lemma numAC:Computable numA:=by
  have hc:Primrec (fun i:ℕ=>(i:ℚ)) :=
    (RankPlane.int_rat.comp primrec_int_ofNat).of_eq fun i=>by simp
  exact list_cons.comp hc.to_comp (const [])
omit [CharZero F] in
lemma numVal (h:T.Models l v) (i:ℕ):v (numA i)=(i:F):=by
  simp [numA,h.lit]
lemma substitute (h:T.Models l v) (x u:A):v (subA x u)=aeval (v x) (pol u):=by
  induction u with
  | nil=>simp [subA,h.nil,pol]
  | cons q u ih =>
    change v (addA [q] (mulA (subA x u) x))=_
    rw [h.add,h.mul,h.lit,ih,pol_cons,map_add,map_mul,aeval_X,aeval_C];simp
def prodDiff (x:A) (xs:List A):A :=
  xs.foldr (fun y t=>mulA (DoubleCoset.minus x y) t) [1]
lemma prodDiffC:Computable₂ prodDiff:=by
  have h:Computable (fun t:(A×List A)×A×A =>
      mulA (DoubleCoset.minus t.1.1 t.2.1) t.2.2) :=
    mulAC.comp (DoubleCoset.minusC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)
  refine (foldC snd (const [1]) h.to₂).of_eq ?_
  intro;simp only [prodDiff]
omit [CharZero F] in
lemma prodDiff_val (h:T.Models l v) (x:A) (xs:List A) :
    v (prodDiff x xs)=(xs.map fun y=>v x - v y).prod:=by
  induction xs with
  | nil=>simp [prodDiff,h.lit]
  | cons y ys ih =>
    change v (mulA _ (prodDiff x ys))=_
    rw [h.mul,h.sub,ih,List.map_cons,List.prod_cons]
def table (T:Ops) (l u:A) (xs:List A) :=
  decide (xs.length=T.deg u) &&
    (List.range (xs.length+1)).all fun i =>
      eqA l (subA (numA i) u) (prodDiff (numA i) xs)
lemma tableC {X:Type} [Primcodable X] (T:Ops)
    {l u:X→A} {xs:X→List A} (hl:Computable l) (hu:Computable u) (hx:Computable xs) :
    Computable fun x=>table T (l x) (u x) (xs x):=by
  have len:=list_length.comp hx
  have h1:=(Primrec.eq.comp (Primrec.fst (α:=ℕ) (β:=ℕ)) Primrec.snd).decide.to_comp.comp
    (len.pair (T.degC.comp hu))
  have h2:=Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp len)
  have t:Computable (fun p:X×ℕ=>numA p.2):=numAC.comp snd
  have h3:=eqAC.comp ((hl.comp fst).pair ((subAC.comp t (hu.comp fst)).pair
    (prodDiffC.comp t (hx.comp fst))))
  refine (Primrec.and.to_comp.comp h1 (allC h2 h3.to₂)).of_eq ?_
  intro;simp only [table]
lemma table_spec [IsAlgClosed F] (h:T.Models l v) {u:A} (hu:(pol u).Monic)
    (xs:List A) :
    table T l u xs=true↔(↑(xs.map v):Multiset F)=(pol u).aroots F:=by
  let p:=(pol u).map (algebraMap ℚ F)
  let roots:Multiset F:=xs.map v
  let q:=(roots.map fun y=>X - Polynomial.C y).prod
  have hp:p.natDegree=(pol u).natDegree:=hu.natDegree_map _
  have hq:q.natDegree=xs.length:=by
    rw [show q=_ from rfl,natDegree_multiset_prod_X_sub_C_eq_card]
    simp [roots]
  have hv (i:ℕ):v (prodDiff (numA i) xs)=q.eval (i:F):=by
    rw [prodDiff_val h,numVal h]
    unfold q
    rw [eval_multiset_prod,Multiset.map_map]
    simp [roots,Function.comp_def]
  have he (i:ℕ):v (subA (numA i) u)=p.eval (i:F):=by
    rw [substitute h,numVal h,eval_map_algebraMap]
  simp only [table,Bool.and_eq_true,decide_eq_true_eq,T.deg_eq,List.all_eq_true,
    List.mem_range,h.eq,hv,he]
  change _↔roots=p.roots
  constructor
  · rintro ⟨hd,hg⟩
    have he:p=q:=eq_of_natDegree_lt_card_of_eval_eq p q
      (f:=fun i:Fin (xs.length+1)=>(i.val:F))
      (fun _ _ he=>Fin.ext (Nat.cast_injective he))
      (fun i=>hg _ i.isLt) (by simp [hp,hq,hd])
    rw [he]
    exact (roots_multiset_prod_X_sub_C _).symm
  intro hs
  have hh:=IsAlgClosed.splits p
  have hcard:=hh.natDegree_eq_card_roots
  rw [← hs] at hcard
  have he:p=q:=by
    unfold q
    rw [hs]
    exact hh.eq_prod_roots_of_monic (hu.map _)
  exact ⟨by simpa [hp,roots] using hcard.symm,fun _ _=>by rw [he]⟩
end Build
end
end PRank
end
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K)
variable {H V:Type} [Field H] [Field V] [Algebra K H] [Algebra K V]
abbrev Pts (H:Type) [Field H] [Algebra K H]:=(E.toAffine.baseChange H).Point
variable [DecidableEq H] [DecidableEq V]
abbrev embed (ι:H →ₐ[K] V):Pts E H →+ Pts E V:=Affine.Point.map (W':=E.toAffine) ι
abbrev GalH (K H:Type) [Field K] [Field H] [Algebra K H]:=H ≃ₐ[K] H
abbrev Action (σ:GalH K H):=embed E σ.toAlgHom
abbrev Tors (H:Type) [Field H] [Algebra K H] [DecidableEq H] (q:ℕ) :=
    (q•AddMonoidHom.id (Pts E H)).ker
abbrev Cand (H:Type) [Field H] [Algebra K H] [DecidableEq H] (q:ℕ):=GalH K H→Tors E H q
def coc {q:ℕ} (c:Cand E H q):=∀ σ τ,(c (σ*τ)).val =
  (c σ).val+Action E σ (c τ).val
def equiv (m:ℕ) (c b:Cand E H (2*m)):=∃ t:Tors E H (2*m),m•t.val=0 ∧
  ∀ σ,2•(c σ).val - 2•(b σ).val=Action E σ t.val - t.val
def InBox (R:H→Prop) (A:Rows H):=∀ i j,R (A i j)
def trial {q:ℕ} (c:Cand E H q) (r:ℕ) (R:H→Prop) :=
  ∃ A:Rows H,InBox R A∧Frame (probe r) (E.baseChange H) A ∧
    ∀ (σ:GalH K H) (t:Tors E H q),
    ∃ Z:Rows H,InBox R Z∧Frame (probe r) (E.baseChange H) Z ∧
      Bridge (probe r) (E.baseChange H) A (row t.val) Z ∧
      Bridge (probe r) (E.baseChange H) Z (row ((c σ).val - t.val)) (move σ A)
lemma row_embed (ι:H →ₐ[K] V) (P:Pts E H) :
    row (embed E ι P)=ι ∘ row P:=by
  cases P with
  | zero =>
    change row (embed E ι 0)=_
    rw [map_zero]
    change (![0,1,0]:Vec V)=ι ∘ ![0,1,0]
    funext i;fin_cases i <;> simp
  | some x y h=>rw [embed,Affine.Point.map_some];funext i;fin_cases i <;> simp [row]
lemma map_base (ι:H →ₐ[K] V) :
    (E.baseChange H).toProjective.map ι.toRingHom=E.baseChange V:=by
  unfold Projective.map toProjective
  ext <;> simp [WeierstrassCurve.baseChange]
lemma move_pt (σ:GalH K H) {v:Vec H} (hv:(E.baseChange H).toProjective.Nonsingular v) :
    (E.baseChange H).toProjective.Nonsingular (σ ∘ v) ∧
    pt (E.baseChange H) (σ ∘ v)=Action E σ (pt (E.baseChange H) v):=by
  have t:=((E.baseChange H).toProjective.map_nonsingular (f:=σ.toAlgHom.toRingHom)
    σ.injective v).mpr hv
  rw [map_base] at t
  refine ⟨t,?_⟩
  have he:σ ∘ v ≈ row (Action E σ (pt (E.baseChange H) v)):=by
    rw [Action,row_embed]
    obtain ⟨u,hu⟩:=repr_eq hv
    refine ⟨Units.map σ.toMonoidHom u,?_⟩
    funext i
    change σ u.val*σ (row (pt (E.baseChange H) v) i)=σ (v i)
    rw [← map_mul,← show u.val*row (pt (E.baseChange H) v) i=v i from congrFun hu i]
  exact (Point.toAffine_of_equiv he).trans (rep _)
lemma real_test [NumberField H] {q:ℕ} {c:Cand E H q} (P:Pts E H)
    (hc:∀ σ,(c σ).val=Action E σ P - P) {r:ℕ} {R:H→Prop}
    (cover:∀ x:H,IsIntegral ℤ x → ∃ y,R y∧Close (modulus r:H) y x) :
    trial E c r R:=by
  have lift (Q:Pts E H):∃ A B:Rows H,InBox R A∧Near r A B ∧
      system (E.baseChange H) Q B:=by
    obtain ⟨B,hB⟩:=project Q
    choose A ha hb using fun i j=>cover _ (hB.1 i j)
    exact ⟨A,B,ha,hb,hB⟩
  obtain ⟨A,B,ha,hab,hb⟩:=lift P
  refine ⟨A,ha,close_frame hab (frame_of_system _ hb),fun σ t => ?_⟩
  obtain ⟨Z,D,hz,hzd,hd⟩:=lift (P+t.val)
  refine ⟨Z,hz,close_frame hzd (frame_of_system _ hd),
    close_bridge hab hzd (bridge_of_sum _ hb.2.2 hd.2.2 rfl),
    close_bridge hzd (hab.map σ.toAlgHom.toRingHom) ?_⟩
  have hσ (i):∃ x:H,move σ B i=x•row (Action E σ P):=by
    obtain ⟨x,hx⟩:=hb.2.2 i
    refine ⟨σ x,?_⟩
    rw [Action,row_embed]
    funext j
    simp [move,hx]
  exact bridge_of_sum _ hd.2.2 hσ (by rw [hc];abel)
end Witness
end
end PRank
end
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Polynomial Computable
namespace Build
def gen:A:=[0,1]
lemma pol_gen:pol gen=X:=by
  simp only [gen,pol_cons,show pol []=0 by simp [pol]]
  simp
lemma val_gen {F:Type} [Field F] [NumberField F] (b:F):val b gen=b:=by
  simp [val,pol_gen]
lemma pol_sub (x u:A):pol (subA x u)=(pol u).comp (pol x):=by
  induction u with
  | nil=>simp [subA,pol]
  | cons q u ih =>
    change pol (addA [q] (mulA (subA x u) x))=_
    rw [pol_addA,pol_mulA,ih,pol_cons,pol_cons]
    simp [show pol []=0 by simp [pol]]
lemma pol_power (u:A) (n:ℕ):pol (powA u n)=(pol u)^n:=by
  induction n with
  | zero=>simp [powA,pol]
  | succ n ih =>
    change pol (mulA (powA u n) u)=_
    rw [pol_mulA,ih,pow_succ]
def unity (m:ℕ):A:=DoubleCoset.minus (powA gen m) [1]
lemma unityC:Computable unity :=
  DoubleCoset.minusC.comp (powAC.comp (const gen) Computable.id) (const [1])
lemma pol_unity (m:ℕ):pol (unity m)=X^m - Polynomial.C 1:=by
  rw [unity,DoubleCoset.minus,pol_addA,pol_mulA,pol_power,pol_gen,pol_cons,pol_cons]
  simp [show pol []=0 by simp [pol],sub_eq_add_neg,pol_gen]
def powerWord (m:ℕ) (u:List ℤ):A :=
  subA (powA gen m) ((u++[1]).map fun z:ℤ=>(z:ℚ))
lemma powerWordC:Computable₂ powerWord:=by
  have hi:Computable fun t:ℕ×List ℤ=>t.2 ++ [1]:=list_append.comp snd (const [1])
  exact (subAC.comp (powAC.comp (const gen) fst)
    (mapC hi (RankPlane.int_rat.to_comp.comp snd).to₂)).to₂
lemma poly_int (u:List ℤ) :
    pol (u.map fun z:ℤ=>(z:ℚ))=(IntegralTest.zp u).map (algebraMap ℤ ℚ):=by
  induction u with
  | nil=>simp [pol,IntegralTest.zp]
  | cons z u ih =>
    rw [List.map_cons,pol_cons,ih]
    simp [IntegralTest.zp]
lemma pol_powerWord (m:ℕ) (u:List ℤ):pol (powerWord m u) =
    ((RankPlane.wordPoly u).map (algebraMap ℤ ℚ)).comp (X^m):=by
  rw [powerWord,pol_sub,pol_power,pol_gen,poly_int];rfl
lemma monic_word (u:List ℤ):(RankPlane.wordPoly u).Monic:=by
  apply monic_of_natDegree_le_of_coeff_eq_one u.length
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [RankPlane.wordPoly,IntegralTest.coeffZ,List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp;omega)]
    rfl
  simp [RankPlane.wordPoly,IntegralTest.coeffZ,List.getD_eq_getElem?_getD]
def box (m n B:ℕ):List A :=
  (RankPlane.tuples (RankPlane.alphabet B) n).map (powerWord m)
lemma boxC {X:Type} [Primcodable X] {m n b:X→ℕ}
    (hm:Computable m) (hn:Computable n) (hb:Computable b) :
    Computable fun x=>box (m x) (n x) (b x) :=
  mapC (RankPlane.tuplesP.to_comp.comp (RankPlane.alphabetP.to_comp.comp hb) hn)
    (powerWordC.comp (hm.comp fst) snd).to₂
lemma monic_box {m:ℕ} (hm:0 < m) (n B:ℕ) (u:A) (hu:u∈box m n B) :
    (pol u).Monic:=by
  obtain ⟨w,_,rfl⟩:=List.mem_map.mp hu
  rw [pol_powerWord]
  exact ((monic_word w).map _).comp (monic_X.pow _) (by simp [hm.ne'])
lemma expC:Computable₂ (fun a n:ℕ=>a^n) :=
  (RankPlane.expNat RankPlane.Pr.arg.left RankPlane.Pr.arg.right).alg.to₂
lemma boundC {X:Type} [Primcodable X] {m n s d:X→ℕ}
    (hm:Computable m) (hn:Computable n) (hs:Computable s) (hd:Computable d) :
    Computable fun x=>coeffBound (n x) (m x) (s x) (d x):=by
  have hm2:=expC.comp (const 2) hn
  have mul:=Primrec.nat_mul.to_comp
  have mid:=mul.comp (mul.comp hm2 (Primrec.succ.to_comp.comp hd)) (expC.comp hs hn)
  exact mul.comp (expC.comp (Primrec.succ.to_comp.comp (expC.comp mid hm)) hn) hm2
end Build
end
end PRank
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel
open Filter Transfer SimpleLift
universe u v
lemma test₂ {α:Type u} {β:Type v} {x:Hy α} {y:Hy β}
    {i j} {a:Sample→α} {b:Sample→β}
    (hx:Rep i x a) (hy:Rep j y b) (p:α→β→Prop) :
    (test p x y) ↔ ∀ᶠ w in full,p (a (trim i w)) (b (trim j w)):=by
  let r:=Reidx.grow (Stage.le_joint_left i j)
  let s:=Reidx.grow (Stage.le_joint_right i j)
  replace hx:=hx.reidx r
  replace hy:=hy.reidx s
  have h:Tr (i.joint j) (test p x y) (fun t=>p (a (r t)) (b (s t))):=p2 p hx hy
  refine h.trans (eventually_congr ((r.eqv.and s.eqv).mono ?_))
  intro w e
  exact iff_of_eq (congrArg₂ p (congrArg a e.1) (congrArg b e.2))
lemma repr_idx:Rep .first idx Sample.idx:=rep_germ ..
def scrolls (s:Plane.Sample) :=
  s.tape.flatten.map (List.take (max s.idx (horizonCount s.idx)))
def queue (j:Plane.Stage):Hy (List (List Letter)) :=
  germ (.bare j) fun s=>scrolls s.head
def capacity:(fixed ℕ):=germ .first fun s=>s.head.budget
lemma repr_queue (j:Plane.Stage) :
    Rep (.bare j) (queue j) (fun s=>scrolls s.head):=rep_germ ..
lemma repr_capacity:Rep .first capacity (fun s=>s.head.budget):=rep_germ ..
lemma capacity_large (n:ℕ):std n≤capacity:=by
  have h:=repr_capacity
  have t:Tr .first (std n≤capacity) (fun i=>n ≤ i.head.budget):=p2 (· ≤ ·) (tr_std ℕ n) h
  exact t.mpr (plane (Plane.budget_ge fun _=>n))
lemma capacity_small (f:ℕ→ℕ):(unary f capacity) ≤ idx:=by
  have h:=repr_capacity;have r:=repr_idx
  have t:Tr .first ((unary f capacity) ≤ idx)
      (fun i=>f i.head.budget ≤ i.idx):=p2 (· ≤ ·) (u1 f h) r
  exact t.mpr (idx_ge _)
lemma queue_short (j:Plane.Stage):test (fun l c=>l.length≤c) (queue j) capacity:=by
  apply (test₂ (repr_queue j) repr_capacity (fun l c=>l.length≤c)).mpr
  apply plane (p:=fun s=>(scrolls (Plane.trim j s)).length ≤ s.budget)
  filter_upwards [Plane.short] with s h
  simpa only [scrolls,List.length_map] using (Plane.trim_prefix j s).length_le.trans h
lemma queue_bound (j:Plane.Stage) :
    test (fun l h=>∀ b∈l,b.length≤h) (queue j) horizonN:=by
  have r:=repr_idx
  have t:Rep .first horizonN (fun i=>max i.idx (horizonCount i.idx)):=by
    exact u1 (fun k=>max k (horizonCount k)) r
  apply (test₂ (repr_queue j) t (fun l h=>∀ b∈l,b.length≤h)).mpr
  exact .of_forall fun _ _ h=>by obtain ⟨_,_,rfl⟩:=List.mem_map.mp h;exact List.length_take_le ..
lemma queue_mono {i j:Plane.Stage} (h:i≤j) :
    test (· <+: ·) (queue i) (queue j):=by
  apply (test₂ (repr_queue i) (repr_queue j) (· <+: ·)).mpr
  apply plane (p:=fun s=>scrolls (Plane.trim i s) <+: scrolls (Plane.trim j s))
  filter_upwards [Plane.Stage.le_iff.mp h] with s hs
  rw [← Plane.trim_trim hs]
  exact (Plane.trim_prefix ..).map _
lemma queue_hits (x:Hy Letter):∃ j,test (fun x l=>x∈l.flatten) x (queue j):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy x
  let ask (s:Plane.Sample) :=
    (List.range (max s.idx (horizonCount s.idx))).map fun z=>a ⟨s,z⟩
  refine ⟨j.horizon.next, ?_⟩
  have p:=(test₂ h (repr_queue j.horizon.next) (fun x l=>x∈l.flatten)).mpr (by
    filter_upwards [plane (Plane.capture j.horizon ask),j.small] with w hw hz
    refine List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hw, ?_⟩
    rw [List.take_of_length_le]
    · exact List.mem_map_of_mem (List.mem_range.mpr hz)
    · simp only [ask,List.length_map,List.length_range]
      exact le_rfl)
  exact p
end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Filter
open SimpleLift Transfer Transfer.Prog
def tinyHorizon:Hy ℕ:=unary rootCount idx
lemma le_tinyHorizon (n:Hy ℕ)
    (h:(((SampleFrame.start.bind n).bind idx).bind horizonN).fact
      (fun s=>s.1.1.2^(s.1.2+1) ≤ s.2)) :
    n≤tinyHorizon:=by
  obtain ⟨j,s,q⟩:=((SampleFrame.start.bind n).bind idx).witness
  have a:=q.1.2
  have b:=q.2
  have c:=u1 (fun i=>max i (horizonCount i)) b
  have t:Tr j ((((SampleFrame.start.bind n).bind idx).bind horizonN).fact
      (fun s=>s.1.1.2^(s.1.2+1) ≤ s.2))
      (fun i=>(s i).1.2^((s i).2+1) ≤ max (s i).2 (horizonCount (s i).2)) :=
    tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty a) b) c)
  exact (p2 (· ≤ ·) a (u1 rootCount b)).mpr ((t.mp h).mono fun _ e=>le_rootCount e)
lemma tinyHorizon_le:tinyHorizon≤horizonN:=by
  exact (p2 (· ≤ ·) (u1 rootCount repr_idx) (u1 (fun i=>max i (horizonCount i)) repr_idx)).mpr
    (Eventually.of_forall fun _=>le_trans (Nat.le_self_pow (by omega:_+1≠(0:ℕ)) _) (root_pow _))
private lemma repr_root:Rep .first tinyHorizon (fun s=>rootCount s.idx):=u1 rootCount repr_idx
private lemma sat_nat (P:Requests→Hy (Set ℕ)) (h:∀ a:Finset Requests,
    ∃ x:(fixed ℕ),x<tinyHorizon ∧ ∀ k∈a,test (· ∈ ·) x (P k)) :
    ∃ x:(fixed ℕ),x<tinyHorizon ∧ ∀ k,test (· ∈ ·) x (P k):=by
  classical
  choose J A rep using fun k=>exists_rep_hy (P k)
  let cond (w:World) k:=A k (trim (J k) w)
  obtain ⟨i,hi⟩:=source.after fun k=>(J k).coord
  have cond_eq (s) (x y:Outer) (e:∀ j < i,x j=y j) :
      cond ⟨s,x⟩=cond ⟨s,y⟩ :=
    funext fun k=>congrArg _ (trim_congr (J k) _ _ _ fun j hj=>e j (hj.trans_lt (hi k)))
  let Sat (n:ℕ) (C:Requests→Set ℕ) (a:Finset Requests) (v:ℕ) :=
    v<rootCount n ∧ ∀ k∈a,v∈C k
  let pick (n C a):ℕ:=if e:∃ v,Sat n C a v then e.choose else 0
  let z (w:World):=pick w.idx (cond w) (w.outer i)
  have sz (w):z w<rootCount w.idx:=by
    unfold z pick
    split
    · rename_i e;exact e.choose_spec.1
    · exact rootCount_pos _
  let j:Stage :=
    ⟨.first,z,i,fun _=>1,fun w=>by simpa using sz w,fun s x y e=>by
      change pick s.idx _ (x i)=pick s.idx _ (y i)
      rw [cond_eq s x y (fun _ h=>e _ h.le),e i le_rfl]⟩
  refine ⟨germ j Sample.z, ?_,fun k => ?_⟩
  · have:=(test₂ (rep_germ j Sample.z) repr_root (· < ·)).mpr (.of_forall sz)
    exact this
  · have win:∀ᶠ w in full, ∃ v,Sat w.idx (cond w) (w.outer i) v:=by
      refine source.fresh i (fun a x=>∀ᶠ s in Plane.full, ∃ v,Sat s.idx (cond ⟨s,x⟩) a v)
        ?_ ∅ ?_
      · intro a x y e
        simp only [fun s=>cond_eq s x y e]
      intro a _
      change ∀ᶠ w in full, ∃ v,Sat w.idx (cond w) a v
      obtain ⟨x,l,u⟩:=h a
      obtain ⟨jx,b,r⟩:=exists_rep_hy x
      have conc:∀ᶠ w in full, ∀ k'∈a,b (trim jx w)∈cond w k':=by
        refine (eventually_all_finite a.finite_toSet).mpr fun k' g => ?_
        apply (test₂ r (rep k') (· ∈ ·)).mp
        have z':=u k' g
        exact z'
      filter_upwards [(test₂ r repr_root (· < ·)).mp (by exact l),conc]
      exact fun w h g=>⟨_,h,g⟩
    have sees:∀ᶠ w in full,k∈w.outer i :=
      source.fresh i (fun a _=>∀ᶠ _ in Plane.full,k∈a) (fun _ _ _ _ => .rfl)
        {k} (fun _ g => .of_forall fun _ => .of_forall fun _=>g (Finset.mem_singleton_self _))
    have:=(test₂ (rep_germ j Sample.z) (rep k) (· ∈ ·)).mpr (by
      filter_upwards [win,sees] with w e g
      change z w∈cond w k
      simp only [z,pick,dite_eq_left e];exact e.choose_spec.2 k g)
    exact this
private def memSet (p:Hy (Set ℕ)) (x:(fixed ℕ)):Prop:=test (· ∈ ·) x p
lemma strong_sat {I:Obj} (hf:HFinite I) (hc:hcard I≤tinyHorizon)
    (P:(ℕ→ℕ)→IPred I) (h:∀ a:Finset (ℕ→ℕ), ∃ i, ∀ k∈a,i∈P k) :
    ∃ i, ∀ k,i∈P k:=by
  obtain ⟨i₀,-⟩:=h ∅
  obtain ⟨f,hf⟩:∃ f:Arr (fixed ℕ) I, ∀ i, ∃ n<tinyHorizon,f n=i:=by
    let q:=(SampleFrame.start.bind I).next (fun s=>s.2) i₀ (fun t=>t.2)
    obtain ⟨j,s,g⟩:=(q.bind tinyHorizon).witness
    have a:=g.1.1.2
    have b:=g.2
    refine (tr_ex _ _ _ (fun t f=>∀ i, ∃ n<(s t).2,f n=i)
      (rep_arr (tr_std _ ℕ) a) ?_).mpr ?_
    · intro f r F e
      refine tr_all _ _ _ _ (a.reidx r) fun i u y k => ?_
      refine tr_ex _ _ _ _ (tr_std _ ℕ) fun n v Y m => ?_
      exact tr_and _ _ _ _ (p2 (· < ·) m (((b.reidx r).reidx u).reidx v))
        (tr_eq _ _ _ _ _ _
          (rep_ieval (tr_std _ ℕ) (((a.reidx r).reidx u).reidx v) ((e.reidx u).reidx v) m)
          (k.reidx v))
    · filter_upwards [(rep_finite a).mp hf.out,(p2 (· ≤ ·) (rep_hcard a) b).mp hc] with t fin card
      let:=Fintype.ofFinite (s t).1.1.2
      rw [Nat.card_eq_fintype_card] at card
      let e:=(Fintype.equivFin (s t).1.1.2).symm
      exact ⟨fun n=>if h:n<_ then e ⟨n,h⟩ else (s t).1.2,
        fun i=>⟨_,(e.symm i).isLt.trans_le card,by simp⟩⟩
  let q k:=((SampleFrame.start.bind I).next (fun s=>s.2→Prop) (P k)
    (fun t=>rep_arr t.2 (tr_std _ Prop))).next (fun s=>ℕ→s.1.2) f
      (fun t=>rep_arr (tr_std _ ℕ) t.1.2)
  let Q k:Hy (Set ℕ):=(q k).value (fun _=>Set ℕ)
    (fun s=>{n | s.1.2 (s.2 n)}) (fun _=>tr_std _ _)
  have e k x:memSet (Q k) x↔f x∈P k:=by
    obtain ⟨j,s,h⟩:=((q k).bind x).witness
    have g:Rep j (Q k) (fun i=>{n | (s i).1.1.2 ((s i).1.2 n)}) :=
      (q k).rep_value _ _ _ h.1
    exact (p2 (· ∈ ·) h.2 g).trans
      (tr_mem h.1.1.1.2 h.1.1.2 (rep_ieval (tr_std _ ℕ) h.1.1.1.2 h.1.2 h.2)).symm
  obtain ⟨n,_,hn⟩:=sat_nat Q (fun a=>by
    obtain ⟨i,hi⟩:=h a
    obtain ⟨n,l,rfl⟩:=hf i
    exact ⟨n,l,fun k g=>(e _ _).mpr (hi k g)⟩)
  exact ⟨_,fun k=>(e _ _).mp (hn k)⟩
lemma testable_of_tiny {I:Obj} (hf:HFinite I) (hc:hcard I≤tinyHorizon):Testable I:=by
  refine ⟨hf,1,?_⟩
  have h:=hc.trans tinyHorizon_le
  obtain ⟨j,a,b,h₁,h₂⟩:=pair_rep_hy horizonN (hcard I)
  exact (rep_under h₁ h₂ 1).mpr (by simpa using (p2 (· ≤ ·) h₂ h₁).mp h)
abbrev ShelfGrid:=ProdObj (HFin horizonN) (HFin horizonN)
private lemma gridStandard (q:List (List Letter)) (n m:ℕ)
    (h:q.length ≤ m) (B:∀ a∈q,a.length≤n) (C:m≤n) :
    ∃ f:Fin n×Fin n→Letter, ∀ x∈q.flatten, ∃ i,f i=x:=by
    let default:Letter:=⟨0,(0:ℕ)⟩
    refine ⟨fun p=>(((q[p.1.val]?).getD [])[p.2.val]?).getD default,fun x hx => ?_⟩
    obtain ⟨m,hm,hx⟩:=List.mem_flatten.mp hx
    obtain ⟨i,hi,ri⟩:=List.getElem_of_mem hm
    obtain ⟨j,hj,rj⟩:=List.getElem_of_mem hx
    exact ⟨⟨⟨i,hi.trans_le (h.trans C)⟩,⟨j,hj.trans_le (B m hm)⟩⟩,
      by simp [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,ri,rj]⟩
set_option maxHeartbeats 400000 in
lemma shelf_cover:∃ f:(ℕ→ℕ)→Arr ShelfGrid (fixed Letter), ∀ x, ∃ k i,f k i=x:=by
  suffices aux:∀ k:Plane.Stage, ∃ f:Arr ShelfGrid (fixed Letter),
      ∀ x:Hy Letter,test (fun (x:Letter) (l:List (List Letter))=>x∈l.flatten) x (queue k) → ∃ i,f i=x by
    choose f h using aux
    exact ⟨f,fun x=>let ⟨k,g⟩:=queue_hits x;⟨k,h k x g⟩⟩
  intro k
  have g:capacity ≤ idx:=by
    have h:=capacity_small id
    rwa [show unary id capacity=capacity from (u1 id repr_capacity).unique repr_capacity] at h
  have c:capacity≤horizonN:=g.trans <|
    (p2 (· ≤ ·) repr_idx (u1 (fun i=>max i (horizonCount i)) repr_idx)).mpr
      (Eventually.of_forall fun _=>le_max_left ..)
  obtain ⟨j,s,r⟩:=(((SampleFrame.start.bind (queue k)).bind capacity).bind horizonN).witness
  have a:=r.1.1.2
  have b:=r.1.2
  have d:=r.2
  have grid:Rep j ShelfGrid (fun i=>Fin (s i).2×Fin (s i).2):=rep_prod (rep_hfin d) (rep_hfin d)
  refine (tr_ex _ _ _
    (fun t f=>∀ x:Letter,x∈(s t).1.1.2.flatten → ∃ i,f i=x)
    (rep_arr grid (tr_std _ Letter)) ?_).mpr ?_
  · intro f u F e
    refine tr_all _ _ _ _ (tr_std _ Letter) fun x v X w => ?_
    refine tr_arrow (test (fun (x:Letter) (l:List (List Letter))=>x∈l.flatten) x (queue k))
      (∃ i,f i=x) (fun i=>X i∈(s (u (v i))).1.1.2.flatten)
      (fun i=>∃ y,F (v i) y=X i) (p2 (fun (x:Letter) (l:List (List Letter))=>x∈l.flatten) w ((a.reidx u).reidx v)) ?_
    refine tr_ex _ _ _ _ ((grid.reidx u).reidx v) fun i z Y j => ?_
    exact tr_eq _ _ _ _ _ _
      (rep_ieval (((grid.reidx u).reidx v).reidx z) (tr_std _ Letter) ((e.reidx v).reidx z) j)
      (w.reidx z)
  · filter_upwards [(p2 (fun (l:List (List Letter)) (c:ℕ)=>l.length≤c) a b).mp (queue_short k),
      (p2 (fun (l:List (List Letter)) (h:ℕ)=>∀ m:List Letter,m∈l→m.length≤h) a d).mp (queue_bound k),
      (p2 (· ≤ ·) b d).mp c] with t h B C
    exact gridStandard _ _ _ h B C
end OAI.NumberTheory.RankCircuits.NSA
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K) [E.IsElliptic]
variable {H M:IntermediateField K (L K)} [NumberField M] {q:ℕ}
lemma tors_card (d:SplitData E q M H) :
    Finite (Tors E H q)∧Nat.card (Tors E H q)=q^2:=by
  obtain ⟨hf,hc⟩:=FieldDivisionGeometry K E q d.hm 0
  let f:Tors E H q → {x:B E // q•x=0}:=fun x =>
    ⟨embed E H.val x.val,by rw [← map_nsmul,show q•x.val=0 from x.property,map_zero]⟩
  have hb:Function.Bijective f:=by
    refine ⟨fun x y he=>Subtype.ext (Affine.Point.map_injective (W':=E.toAffine) H.val
      (congrArg Subtype.val he)),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩:=d.lift_division x ⟨0,by rw [hx,map_zero]⟩
    have hh:q•y=0:=by
      apply Affine.Point.map_injective (W':=E.toAffine) H.val
      rw [map_nsmul,hy,hx,map_zero]
    exact ⟨⟨y,hh⟩,Subtype.ext hy⟩
  exact ⟨Finite.of_injective f hb.1,(Nat.card_congr (Equiv.ofBijective f hb)).trans hc⟩
lemma avoid {V:Type} [Field V] [Algebra K V] [DecidableEq V] (ι:H →ₐ[K] V)
    (hq:4≤q) (d:SplitData E q M H) (P c:Pts E V) :
    ∃ t:Tors E H q,P≠embed E ι t.val∧P+embed E ι t.val≠c - embed E ι t.val:=by
  by_contra! bad
  have hm:∃ b:B E, ∀ t:Tors E H q,P≠embed E ι t.val →
      2•embed E H.val t.val=b:=by
    by_cases h:∃ t:Tors E H q,P≠embed E ι t.val
    · obtain ⟨t,ht⟩:=h
      refine ⟨2•embed E H.val t.val,fun s hs => ?_⟩
      have aux (v:Tors E H q) (hv:P≠embed E ι v.val) :
          2•embed E ι v.val=c - P:=by
        rw [eq_sub_iff_add_eq,show 2•embed E ι v.val+P =
          P+embed E ι v.val+embed E ι v.val by abel,bad v hv,sub_add_cancel]
      have he:2•s.val=2•t.val:=by
        apply Affine.Point.map_injective (W':=E.toAffine) ι
        rw [map_nsmul,map_nsmul]
        exact (aux s hs).trans (aux t ht).symm
      rw [← map_nsmul,← map_nsmul,he]
    · exact ⟨0,fun t ht=>(h ⟨t,ht⟩).elim⟩
  obtain ⟨b,hb⟩:=hm
  let D:={x:B E // 2•x=b}
  obtain ⟨hf,hc⟩:=FieldDivisionGeometry K E 2 le_rfl b
  letI:Fintype D:=Fintype.ofFinite _
  let f:Tors E H q→Option D:=fun t =>
    if h:P=embed E ι t.val then none else some ⟨_,hb t h⟩
  have inj:Function.Injective f:=by
    intro s t he
    unfold f at he
    split_ifs at he with hs ht ht
    · exact Subtype.ext (Affine.Point.map_injective (W':=E.toAffine) ι (hs.symm.trans ht))
    · exact Subtype.ext (Affine.Point.map_injective (W':=E.toAffine) H.val
        (congrArg Subtype.val (Option.some.inj he)))
  have hu:=Nat.card_le_card_of_injective f inj
  rw [(tors_card E d).2,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at hu
  change Nat.card D=2^2 at hc
  rw [hc] at hu
  nlinarith
end Witness
end
end PRank
end
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y g:K}
lemma Grow.ratio (h:Grow g x y):Grow g (x/y) 1:=by
  by_cases e:y=0
  · rw [e,div_zero]
    exact .zero _
  have a:=h.mul (Grow.refl y⁻¹)
  rwa [mul_inv_cancel₀ e, ← div_eq_mul_inv] at a
lemma Grow.fromRatio (h:Grow g (x/y) 1) (e:y≠0):Grow g x y:=by
  have a:=h.mul (Grow.refl y)
  rwa [div_mul_cancel₀ _ e,one_mul] at a
lemma Much.ratio (h:Much g x y):Much g (x/y) 1:=by
  intro q
  have a:=q.mul (Grow.refl y)
  rw [div_mul_cancel₀ _ h.nonzero,one_mul] at a
  exact h a
lemma Grow.belowSq (h:Grow g x y) (q:Much g 1 y):x≤y^2:=by
  have v:=q.mul_cancel_right q.nonzero
  rw [one_mul, ← pow_two] at v
  exact (v.lt_of_mod h (sq_nonneg _)).le
end OAI.NumberTheory.RankCircuits.Growth
end
