import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_MixedTate_Elliptic_J
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Shared_TatePeriod
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P002
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w:K}
lemma Grow.scale_of (h:Grow g x 1):Grow g (scale x) 1:=by
  rcases le_total 2 |x| with e|e
  · rw [scale,max_eq_right e]
    exact (Grow.of_abs_le (abs_abs x).le).trans h
  · rw [scale,max_eq_left e]
    exact ⟨1,by rw [pow_one,abs_one,mul_one,abs_of_pos zero_lt_two];exact two_le_scale _⟩
lemma Grow.change (h:Grow x y z) (e:Grow g x 1):Grow g y z :=
  h.mono_scale e.scale_of
lemma Grow.base_of_le (h : |x| ≤ |y|):Grow y x 1 :=
  ⟨1,by rw [pow_one,abs_one,mul_one];exact h.trans (le_max_right ..)⟩
lemma almost_shift {a b c d:K} (h:AlmostLE g a b) (j:AlmostLE g c d)
    (e:x - y=(a - b)+(c - d)):AlmostLE g x y:=by
  apply Grow.trans_much _ (Much.add h j)
  apply Grow.of_abs_le
  have u:=le_max_right (a-b) (0:K)
  have v:=le_max_right (c-d) (0:K)
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (add_nonneg u v),e]
  exact max_le (add_le_add (le_max_left ..) (le_max_left ..)) (add_nonneg u v)
end OAI.NumberTheory.RankCircuits.Growth
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter Growth
universe u v w
def scaleSetoid:Setoid (fixed Real) where
  r x y:=Grow y x 1∧Grow x y 1
  iseqv:=by
    constructor
    · intro x;exact ⟨Grow.base_of_le le_rfl,Grow.base_of_le le_rfl⟩
    · exact fun h=>h.symm
    · intro x y z h j;exact ⟨h.1.change j.1,j.2.change h.2⟩
def horizonH:fixed Real:=horizonN
lemma horizon_inf:0<horizonH∧Much 2 1 horizonH:=by
  have p:(0:Hy ℝ)<horizonH:=by
    have e:=(hnatCast_lt (α:=ℝ)).mpr (horizonN_gt 0)
    rw [hnatCast_std,Nat.cast_zero] at e
    exact e
  refine ⟨p,?_⟩
  rintro ⟨n,h⟩
  have e:=(hnatCast_lt (α:=ℝ)).mpr (horizonN_gt (2^n))
  rw [hnatCast_std,Nat.cast_pow,Nat.cast_ofNat] at e
  rw [abs_of_pos p,abs_one,mul_one,abs_of_pos zero_lt_two,max_self] at h
  exact not_le_of_gt e h
def BelowHorizon (x:fixed Real):=Much x 1 horizonH
structure Scale where
  cls:Quotient scaleSetoid
  bound:BelowHorizon cls.out
namespace Scale
variable {G H:Scale} {x y:Hy ℝ}
def of (x:fixed Real) (h:BelowHorizon x:=by assumption):Scale :=
  ⟨Quotient.mk _ x,by
    let y:=(Quotient.mk scaleSetoid x).out
    have r:Grow x y 1∧Grow y x 1 :=
      @Quotient.exact _ scaleSetoid _ _ (Quotient.out_eq _)
    exact fun k=>h (Grow.change k r.1)⟩
instance:Bot Scale:=⟨of 2 horizon_inf.2⟩
def v (G:Scale):fixed Real:=by
  classical
  exact if G = ⊥ then 2 else max 2 |G.cls.out|
lemma ext (e:G.cls=H.cls):G=H:=by
  cases G
  cases H
  congr
lemma ext_iff:G=H↔G.cls=H.cls :=
  ⟨congrArg Scale.cls,ext⟩
lemma of_eq_of {x y:Hy ℝ} {h:BelowHorizon x} {k:BelowHorizon y} :
    of x h=of y k↔Grow y x 1∧Grow x y 1 :=
  ⟨fun e=>Quotient.exact (congrArg Scale.cls e),fun e=>ext (Quotient.sound e)⟩
@[simp] theorem v_bot:v ⊥ = 2:=by simp [v]
lemma two_le (G:Scale):2≤G.v:=by
  unfold v
  split
  · exact le_rfl
  · exact le_max_left ..
lemma v_pos (G:Scale):0<G.v:=lt_of_lt_of_le zero_lt_two G.two_le
lemma below (G:Scale):BelowHorizon G.v:=by
  unfold v
  split
  · exact fun h=>G.bound (Growth.Grow.weaken h)
  · exact fun h=>G.bound (Growth.Grow.change h (Growth.Grow.scale_self _))
@[simp] theorem of_v (G:Scale):of G.v G.below=G:=by
  apply ext
  change Quotient.mk scaleSetoid G.v=G.cls
  by_cases e:G = ⊥
  · subst G
    rw [v_bot]
    rfl
  rw [v,ite_eq_right e]
  refine Eq.trans (b:=Quotient.mk scaleSetoid G.cls.out) (Quotient.sound ?_) (Quotient.out_eq _)
  exact ⟨Growth.Grow.scale_self _,Growth.Grow.base_of_le
    ((le_max_right 2 |G.cls.out|).trans (le_abs_self _))⟩
lemma v_of (x:Hy ℝ) (h:BelowHorizon x) :
    Grow x (of x h).v 1∧Grow (of x h).v x 1:=of_eq_of.mp (of_v _)
instance:LE Scale:=⟨fun G H=>Grow H.v G.v 1⟩
instance:LT Scale:=⟨fun G H=>Much G.v 1 H.v⟩
lemma le_def:G≤H↔Grow H.v G.v 1:=Iff.rfl
lemma lt_def:G<H↔Much G.v 1 H.v:=Iff.rfl
lemma eq_def:G=H↔Grow H.v G.v 1∧Grow G.v H.v 1:=by
  rw [← of_eq_of (h:=G.below) (k:=H.below),of_v,of_v]
private lemma total (G H:Scale):G≤H∨H≤G :=
  (le_total |G.v| |H.v|).imp Growth.Grow.base_of_le Growth.Grow.base_of_le
instance:LinearOrder Scale where
  le_refl G:=Growth.Grow.base_of_le le_rfl
  le_trans _ _ _ h k:=Growth.Grow.change h k
  le_antisymm _ _ f g:=eq_def.mpr ⟨f,g⟩
  le_total:=total
  lt:=(· < ·)
  lt_iff_le_not_ge G H :=
    ⟨fun h=>⟨(total G H).resolve_right h,h⟩,fun h=>h.2⟩
  toDecidableLE _ _:=Classical.propDecidable _
instance:OrderBot Scale where
  bot_le G:=by
    rw [le_def,v_bot]
    exact ⟨1,by rw [pow_one,abs_one,mul_one,abs_of_pos zero_lt_two];exact le_max_left ..⟩
instance:Inhabited Scale:=⟨⊥⟩
lemma v_strictMono:StrictMono v:=by
  intro G H h
  exact lt_of_not_ge fun e=>h (Growth.Grow.base_of_le (by
    rw [abs_of_pos H.v_pos,abs_of_pos G.v_pos]
    exact e))
def Mod (G:Scale) (x:fixed Real):Prop:=Grow G.v x 1
def Tiny (G:Scale) (x:fixed Real):Prop:=Much G.v x 1
lemma of_le {x:fixed Real} {h}:of x h≤G↔G.Mod x :=
  ⟨fun e=>Growth.Grow.change (v_of x h).2 e,fun e=>Growth.Grow.change (v_of x h).1 e⟩
lemma mod_iff {x:fixed Real}:G.Mod x ↔ ∃ n:ℕ, |x| ≤ G.v^n:=by
  unfold Mod Grow
  rw [abs_of_pos G.v_pos,max_eq_right G.two_le]
  simp
lemma tiny_iff {x:fixed Real}:G.Tiny x ↔ ∀ n:ℕ, |x| < (G.v^n)⁻¹:=by
  unfold Tiny Much Grow
  rw [abs_of_pos G.v_pos,max_eq_right G.two_le,abs_one]
  simp [← one_div,lt_div_iff₀' (pow_pos G.v_pos _)]
lemma Mod.mono (h:G.Mod x) (e:G≤H):H.Mod x:=Growth.Grow.change h e
lemma Tiny.mono (h:G.Tiny x) (e:H≤G):H.Tiny x:=fun k=>h (Growth.Grow.change k e)
lemma mod_one (G:Scale):G.Mod 1:=Grow.refl 1
lemma mod_zero (G:Scale):G.Mod 0:=Grow.zero 1
lemma Tiny.mod (h:G.Tiny x):G.Mod x:=Much.grow h
lemma Mod.mul (h:G.Mod x) (j:G.Mod y):G.Mod (x*y):=by unfold Mod;simpa only [mul_one] using Grow.mul h j
lemma Tiny.mul_mod (h:G.Tiny x) (j:G.Mod y):G.Tiny (x*y):=Much.mul_bounded h j
lemma Mod.neg (h:G.Mod x):G.Mod (-x):=Grow.trans (Grow.of_abs_le (abs_neg x).le) h
lemma Mod.abs (h:G.Mod x):G.Mod |x| := Grow.trans (Grow.of_abs_le (abs_abs x).le) h
lemma Mod.add (h:G.Mod x) (j:G.Mod y):G.Mod (x+y):=Grow.add h j
lemma Mod.sub (h:G.Mod x) (j:G.Mod y):G.Mod (x-y):=by rw [sub_eq_add_neg];exact h.add j.neg
lemma Mod.max (h:G.Mod x) (j:G.Mod y):G.Mod (max x y):=by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
lemma Mod.min (h:G.Mod x) (j:G.Mod y):G.Mod (min x y):=by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]
lemma tiny_zero (G:Scale):G.Tiny 0:=fun h=>one_ne_zero (Growth.Grow.eq_zero h)
lemma Tiny.neg (h:G.Tiny x):G.Tiny (-x):=Grow.trans_much (Grow.of_abs_le (abs_neg x).le) h
lemma Tiny.abs (h:G.Tiny x):G.Tiny |x| := Grow.trans_much (Grow.of_abs_le (abs_abs x).le) h
lemma Tiny.add (h:G.Tiny x) (j:G.Tiny y):G.Tiny (x+y):=Much.add h j
lemma Tiny.sub (h:G.Tiny x) (j:G.Tiny y):G.Tiny (x-y):=by
  rw [sub_eq_add_neg]
  exact h.add j.neg
lemma Tiny.max (h:G.Tiny x) (j:G.Tiny y):G.Tiny (max x y):=by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
lemma Tiny.min (h:G.Tiny x) (j:G.Tiny y):G.Tiny (min x y):=by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]
lemma Mod.pow (h:G.Mod x) (n:ℕ):G.Mod (x^n):=by
  induction n with
  | zero=>rw [pow_zero];exact mod_one G
  | succ n ih=>rw [pow_succ];exact ih.mul h
end Scale
lemma grow_std (x:ℝ):Grow 2 (std x) 1:=by
  obtain ⟨n,h⟩:=pow_unbounded_of_one_lt |x| (by norm_num:(1:ℝ)<2)
  refine ⟨n, ?_⟩
  rw [abs_one,mul_one,abs_of_pos (show (0:Hy ℝ)<2 from zero_lt_two),max_self,← std_abs]
  have ht:=std_le.mpr h.le
  rw [std_pow,std_ofNat] at ht
  exact ht
lemma trop_std (x:ℝ) :
    Grow 2 (std x) 1∧(std x=0∨Grow 2 1 (std x)):=by
  refine ⟨grow_std x, ?_⟩
  by_cases hx:std x=0
  · exact Or.inl hx
  have t:=grow_std x⁻¹
  rw [std_inv] at t
  exact Or.inr (by simpa only [inv_mul_cancel₀ hx,one_mul] using t.mul (Grow.refl (std x)))
lemma Scale.mod_std (G:Scale) (x:ℝ):G.Mod (std x):=Grow.weaken (grow_std x)
open Transfer Transfer.Prog ShelfModel
lemma trop_hsqrt (x:fixed Real) :
    0≤hsqrt x∧(hsqrt x)^2=max x 0:=by
  obtain ⟨j,a,hx⟩:=exists_rep_hy x
  have hs:Rep j (hsqrt x) (fun i=>Real.sqrt (a i)) :=
    rep_read _ (fun _:(_:PUnit.{1})×ℝ=>ℝ) (fun ρ=>Real.sqrt ρ.2) _
      (fixed ℝ) _ _ (models_push _ (fun _=>ℝ) (fixed ℝ) _ x _ _ models_empty hx)
  exact ⟨(ple (pz j) hs).mpr (Eventually.of_forall fun _=>Real.sqrt_nonneg _),
    ((pnp 2 hs).eq_iff (pmax hx (pz j))).mpr (Eventually.of_forall fun _=>Real.sq_sqrt')⟩
lemma trop_hnatCast (n:fixed Nat):0≤(n:fixed Real):=by
  obtain ⟨j,a,ha⟩:=exists_rep_hy n
  exact (ple (pz j) (phnat (α:=ℝ) ha)).mpr (Eventually.of_forall fun _=>Nat.cast_nonneg _)
lemma testable_iff_card (I:Obj) [fin:HFinite I] :
    Testable I↔Grow horizonH (hnatCast (hcard I)) 1:=by
  have e:=(hnatCast_lt (α:=ℝ)).mpr (horizonN_gt 2)
  rw [hnatCast_std,Nat.cast_ofNat] at e
  change 2<horizonH at e
  unfold Grow
  rw [abs_of_pos horizon_inf.1,max_eq_right e.le,abs_of_nonneg (trop_hnatCast _),abs_one]
  simp only [mul_one]
  have h (n:ℕ):(hnatCast (hcard I):Hy ℝ)≤horizonH^n↔underN horizonN (hcard I) n:=by
    change _≤(hnatCast horizonN:Hy ℝ)^n↔_
    rw [← hnatCast_pow,hnatCast_le]
    obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy (hcard I) horizonN
    exact (ple ha (pnp n hb)).trans (rep_under hb ha n).symm
  simp only [h]
  exact ⟨fun a=>a.card,fun t=>⟨fin,t⟩⟩
lemma testable_card (I:Obj) [Testable I]:Grow horizonH (hnatCast (hcard I)) 1 :=
  have:HFinite I:=Testable.finite
  (testable_iff_card I).mp inferInstance
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
open Growth Polynomial IntermediateField
namespace Scale
def IsModField (G:Scale) (K:Subfield (fixed Real)):Prop:=∀ x∈K,G.Mod x
def coefficientChoice (G:Scale):{K:Subfield (fixed Real) //
    (stdRingHom ℝ).fieldRange≤K∧Maximal G.IsModField K}:=by
  apply Classical.indefiniteDescription
  refine zorn_le_nonempty₀ {K | G.IsModField K} ?_ _ ?_
  · intro c h hc K hK
    have:Nonempty c:=⟨⟨K,hK⟩⟩
    refine ⟨⨆ x:c,x.val, ?_,fun x hx=>le_iSup (ι:=c) Subtype.val ⟨x,hx⟩⟩
    intro x hx
    obtain ⟨L,hL⟩:=(Subfield.mem_iSup_of_directed hc.directedOn.directed_val).mp hx
    exact h L.2 x hL
  · rintro _ ⟨x,rfl⟩
    exact mod_std _ x
def coefficient (G:Scale):Subfield (fixed Real):=G.coefficientChoice.val
lemma std_mem (G:Scale) (x:ℝ):std x∈G.coefficient :=
  G.coefficientChoice.property.1 ⟨x,rfl⟩
variable {G:Scale} {x y:(fixed Real)}
lemma mod_mem (h:x∈G.coefficient):G.Mod x :=
  G.coefficientChoice.property.2.1 x h
lemma nontiny_mem (h:x∈G.coefficient) (hx:x≠0):¬ G.Tiny x:=by
  have a:=mod_mem (G.coefficient.inv_mem h)
  intro e
  have q:=e.mul_mod a
  rw [mul_inv_cancel₀ hx] at q
  exact q (Grow.refl _)
private lemma mod_eval (hx:G.Mod x) (p:Polynomial G.coefficient):G.Mod (aeval x p):=by
  induction p using Polynomial.induction_on with
  | C a=>rw [aeval_C];exact mod_mem a.property
  | add p q h g=>rw [map_add];exact h.add g
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc,map_mul,aeval_X]
    exact h.mul hx
private lemma denominator (hx:G.Mod x) (hn:x∉G.coefficient) :
    ∃ p:Polynomial G.coefficient,aeval x p≠0∧G.Tiny (aeval x p):=by
  let L:=IntermediateField.adjoin G.coefficient {x}
  have:¬ G.IsModField L.toSubfield:=by
    intro h
    have hl:G.coefficient≤L.toSubfield :=
      fun z hz=>L.algebraMap_mem ⟨z,hz⟩
    have hl':=G.coefficientChoice.property.2.2 h hl
    exact hn (hl' (mem_adjoin_simple_self G.coefficient x))
  unfold IsModField at this
  push Not at this
  obtain ⟨z,hz,h⟩:=this
  obtain ⟨r,s,rfl⟩:=(mem_adjoin_simple_iff G.coefficient _).mp hz
  have hr:=mod_eval hx r
  refine ⟨s,?_⟩
  constructor
  · intro e
    rw [e,div_zero] at h
    exact h (mod_zero G)
  · intro e
    have he:Grow G.v 1 (aeval x s):=e
    have hs:=he.nonzero one_ne_zero
    have hi:G.Mod (aeval x s)⁻¹:=by
      unfold Mod
      simpa [hs] using he.mul (Grow.refl (aeval x s)⁻¹)
    rw [div_eq_mul_inv] at h
    exact h (hr.mul hi)
private lemma shift (hx:G.Mod x) {d:(fixed Real)} (hd:G.Mod d) (p:Polynomial G.coefficient) :
    ∃ m,G.Mod m∧aeval (x+d) p =
      aeval x p+d*(aeval x (derivative p)+d*m):=by
  induction p using Polynomial.induction_on with
  | C a=>exact ⟨0,G.mod_zero,by simp⟩
  | add p q h g =>
    obtain ⟨m,hm,e⟩:=h
    obtain ⟨n,hn,f⟩:=g
    refine ⟨m+n,hm.add hn,?_⟩
    simp only [map_add,e,f]
    ring
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a*X^n=p at *
    obtain ⟨m,hm,e⟩:=h
    refine ⟨aeval x (derivative p)+(x+d)*m,(mod_eval hx _).add ((hx.add hd).mul hm),?_⟩
    rw [derivative_mul,derivative_X,mul_one]
    simp only [map_add,map_mul,aeval_X,e]
    ring
def realContinuous (f:Arr (fixed ℝ) (fixed ℝ)):Prop :=
  readProp ((_:PUnit.{1})×(ℝ→ℝ)) (fun ρ=>Continuous ρ.2) (push PUnit.{1} (fun ρ=>ℝ→ℝ) (Arr (fixed ℝ) (fixed ℝ)) empty f)
set_option maxHeartbeats 1500000 in
lemma rep_realContinuous {j:Stage}
    {f:Arr (fixed ℝ) (fixed ℝ)} {af:(i:Sample)→ℝ→ℝ} (hf:Rep j f af) :
    Tr j (realContinuous f) (fun i=>Continuous (af i)) :=
  tr_readProp ((_:PUnit.{1})×(ℝ→ℝ)) (fun ρ=>Continuous ρ.2) (push PUnit.{1} (fun ρ=>ℝ→ℝ) (Arr (fixed ℝ) (fixed ℝ)) empty f) _ (models_push PUnit.{1} (fun ρ=>ℝ→ℝ) (Arr (fixed ℝ) (fixed ℝ)) _ f _ _ (models_empty (j:=j)) hf)
private lemma pfeval {j:Stage} {f:Arr (fixed ℝ) (fixed ℝ)} {F:Sample→ℝ→ℝ}
    {x:Hy ℝ} {a:Sample→ℝ} (hf:Rep j f F) (hx:Rep j x a) :
    Rep j (f x) (fun k=>F k (a k)) :=
  rep_ieval (rep_std j ℝ) (rep_std j ℝ) hf hx
private lemma eval_internal (p:Polynomial G.coefficient) :
    ∃ f:Arr (fixed ℝ) (fixed ℝ),realContinuous f ∧ ∀ x,aeval x p=f x:=by
  induction p using Polynomial.induction_on with
  | C a =>
    let b:Hy ℝ:=algebraMap G.coefficient (Hy ℝ) a
    obtain ⟨j,B,hB⟩:=exists_rep_hy b
    obtain ⟨f,hf⟩:=(rep_arr (rep_std j ℝ) (rep_std j ℝ)).exists_represented (fun k _=>B k)
    refine ⟨f,(rep_realContinuous hf).mpr (Eventually.of_forall fun _=>continuous_const),fun x => ?_⟩
    rw [aeval_C]
    obtain ⟨r,X,hx⟩:=(rep_std j ℝ).exists_rep x
    exact (hB.reidx r).unique (pfeval (hf.reidx r) hx)
  | add p q h g =>
    obtain ⟨f,hf,e⟩:=h
    obtain ⟨k,hk,s⟩:=g
    obtain ⟨r,F,hF⟩:=(rep_arr (rep_std .first ℝ) (rep_std .first ℝ)).exists_rep f
    obtain ⟨t,K,hK⟩:=(rep_arr (rep_std r.stage ℝ) (rep_std r.stage ℝ)).exists_rep k
    have h:=hF.reidx t
    obtain ⟨l,hl⟩:=(rep_arr (rep_std t.stage ℝ) (rep_std t.stage ℝ)).exists_represented
      (fun i x=>F (t i) x+K i x)
    refine ⟨l,(rep_realContinuous hl).mpr ?_,fun x => ?_⟩
    · exact (((rep_realContinuous h).mp hf).and ((rep_realContinuous hK).mp hk)).mono
        fun _ e=>e.1.add e.2
    · rw [map_add,e,s]
      obtain ⟨u,X,hx⟩:=(rep_std t.stage ℝ).exists_rep x
      have H:=pfeval (hl.reidx u) hx
      exact (pa (pfeval (h.reidx u) hx) (pfeval (hK.reidx u) hx)).unique H
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a*X^n=p at *
    obtain ⟨f,hf,e⟩:=h
    obtain ⟨r,F,hF⟩:=(rep_arr (rep_std .first ℝ) (rep_std .first ℝ)).exists_rep f
    obtain ⟨k,hk⟩:=(rep_arr (rep_std r.stage ℝ) (rep_std r.stage ℝ)).exists_represented
      (fun i x=>F i x*x)
    refine ⟨k,(rep_realContinuous hk).mpr ?_,fun x => ?_⟩
    · exact ((rep_realContinuous hF).mp hf).mono fun _ h=>h.mul continuous_id'
    · rw [map_mul,e,aeval_X]
      obtain ⟨u,Y,hy⟩:=(rep_std r.stage ℝ).exists_rep x
      have H:=pfeval (hk.reidx u) hy
      exact (pm (pfeval (hF.reidx u) hy) hy).unique H
private lemma iv (p:Polynomial G.coefficient) :
    (min (aeval x p) (aeval y p)≤0∧0 ≤ max (aeval x p) (aeval y p)) →
    ∃ z,(min x y≤z∧z ≤ max x y)∧aeval z p=0:=by
  obtain ⟨f,h,e⟩:=eval_internal p
  simp only [e]
  intro b
  obtain ⟨j,X,Y,hx,hy⟩:=pair_rep_hy x y
  obtain ⟨r,F,hF⟩:=(rep_arr (rep_std j ℝ) (rep_std j ℝ)).exists_rep f
  have hu:=hx.reidx r
  have hv:=hy.reidx r
  have hf:=pfeval hF hu
  have hg:=pfeval hF hv
  apply (tr_ex (fixed ℝ) _ (fun z=>(min x y≤z∧z ≤ max x y)∧f z=0)
    (fun i z=>(min (X (r i)) (Y (r i))≤z∧z ≤ max (X (r i)) (Y (r i)))∧F i z=0)
    (rep_std r.stage ℝ) ?_).mpr
  · filter_upwards [(rep_realContinuous hF).mp h,(ple (pmin hf hg) (pz r.stage)).mp b.1,
      (ple (pz r.stage) (pmax hf hg)).mp b.2] with i hi e₁ e₂
    exact intermediate_value_uIcc hi.continuousOn ⟨e₁,e₂⟩
  · intro z t Z hz
    exact tr_and _ _ _ _
      (tr_and _ _ _ _ (ple ((pmin hu hv).reidx t) hz) (ple hz ((pmax hu hv).reidx t)))
      ((pfeval (hF.reidx t) hz).eq_iff (pz t.stage))
set_option maxHeartbeats 1600000 in
private lemma newton (hx:G.Mod x) (p:Polynomial G.coefficient)
    (hp:G.Tiny (aeval x p)) (hder:¬ G.Tiny (aeval x (derivative p))) :
    ∃ z,AlmostEq G.v x z∧aeval z p=0:=by
  let v:=aeval x (derivative p)
  let t:=aeval x p
  have hv:Grow G.v 1 v:=Classical.byContradiction hder
  have hn:v≠0:=hv.nonzero one_ne_zero
  have hi:G.Mod v⁻¹:=by
    unfold Mod
    simpa [hn] using hv.mul (Grow.refl v⁻¹)
  let k := -(2:Hy ℝ)*v⁻¹
  let d := -(2*t)/v
  have hk:G.Mod k:=by
    have two:G.Mod 2:=by simpa only [one_add_one_eq_two] using (G.mod_one.add G.mod_one)
    exact two.neg.mul hi
  have e₀:d=t*k:=by dsimp [d,k];rw [div_eq_mul_inv];ring
  have hd:G.Tiny d:=e₀.symm ▸ hp.mul_mod hk
  obtain ⟨m,hm,e⟩:=shift hx hd.mod p
  have hd':d*v = -(2*t):=div_mul_cancel₀ _ hn
  change aeval (x+d) p=t+d*(v+d*m) at e
  have he:aeval (x+d) p=t*(d*(k*m)-1):=by
    rw [e,mul_add,hd']
    rw [e₀]
    ring
  have l:d*(k*m) - 1≤0:=by
    have H:=Much.abs_lt (hd.mul_mod (hk.mul hm))
    rw [abs_one] at H
    exact sub_nonpos.mpr ((le_abs_self _).trans H.le)
  obtain ⟨z,hz,h⟩:=iv (x:=x) (y:=x+d) p (by
    rw [he]
    rcases le_total t 0 with a | a
    · exact ⟨(min_le_left ..).trans a,(mul_nonneg_of_nonpos_of_nonpos a l).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (mul_nonpos_of_nonneg_of_nonpos a l),a.trans (le_max_left ..)⟩)
  refine ⟨z,Grow.trans_much (Grow.of_abs_le ?_) hd,h⟩
  apply abs_le.mpr
  have h1:=hz.1
  have h2:=hz.2
  have ll:x - |d| ≤ z:=(le_min (by linarith [abs_nonneg d]) (by linarith [neg_le_abs d])).trans h1
  have rr:z≤x + |d| := h2.trans (max_le (by linarith [abs_nonneg d]) (by linarith [le_abs_self d]))
  constructor <;> linarith
private lemma lift_induct (n:ℕ) :
    ∀ x,G.Mod x → ∀ p:Polynomial G.coefficient,p.natDegree=n→p≠0→G.Tiny (aeval x p) →
      ∃ z∈G.coefficient,AlmostEq G.v x z:=by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx p pn pne pe
    have pd:p.natDegree≠0:=by
      intro h0
      have eq:=eq_C_of_natDegree_eq_zero h0
      rw [eq,aeval_C] at pe
      have hc:(p.coeff 0:(fixed Real))≠0:=by
        intro h
        have:p.coeff 0=0:=Subtype.ext h
        exact pne (eq.trans (by rw [this,map_zero]))
      exact nontiny_mem (p.coeff 0).property hc pe
    subst n
    by_cases hd:G.Tiny (aeval x (derivative p))
    · exact ih _ (natDegree_derivative_lt pd) _ hx _ rfl (derivative_ne_zero.mpr pd) hd
    obtain ⟨z,e,hz⟩:=newton hx p pe hd
    by_cases h:z∈G.coefficient
    · exact ⟨z,h,e⟩
    have zm:G.Mod z:=by
      unfold Mod
      simpa using (Much.grow e.symm).add hx
    obtain ⟨q,qn,qt⟩:=denominator zm h
    have ev:aeval z q=aeval z (q % p):=by
      calc
        _=aeval z (q % p+p*(q/p)):=by rw [EuclideanDomain.mod_add_div]
        _=_:=by rw [map_add,map_mul,hz,zero_mul,add_zero]
    rw [ev] at qn qt
    have pn:q % p≠0:=fun h=>qn (by rw [h,map_zero])
    obtain ⟨w,hw,ew⟩:=ih _ (natDegree_mod_lt q pd) _ zm _ rfl pn qt
    exact ⟨w,hw,e.trans ew⟩
lemma coefficient_surj (hx:G.Mod x):∃ z∈G.coefficient,AlmostEq G.v x z:=by
  by_cases h:x∈G.coefficient
  · exact ⟨x,h,.refl _⟩
  obtain ⟨p,n,t⟩:=denominator hx h
  exact lift_induct _ x hx p rfl (fun h=>n (by rw [h,map_zero])) t
end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w:K}
lemma AlmostEq.bounded (h:AlmostEq g x y) (b:Grow g y 1):Grow g x 1:=by
  simpa using (Much.grow h).add b
lemma AlmostEq.neg (h:AlmostEq g x y):AlmostEq g (-x) (-y):=by
  unfold AlmostEq
  rw [neg_sub_neg]
  exact h.symm
lemma AlmostEq.sub (h:AlmostEq g x y) (k:AlmostEq g z w) :
    AlmostEq g (x-z) (y-w):=by
  simp only [sub_eq_add_neg]
  exact h.add k.neg
lemma AlmostEq.abs (h:AlmostEq g x y):AlmostEq g |x| |y| :=
  (Grow.of_abs_le (abs_abs_sub_abs_le x y)).trans_much h
lemma AlmostLE.max_right (h:AlmostLE g x y) (z:K):AlmostLE g x (max y z) :=
  h.trans (.of_le (le_max_left ..))
omit [IsStrictOrderedRing K] in
lemma AlmostLE.max_lub (h:AlmostLE g x z) (k:AlmostLE g y z) :
    AlmostLE g (max x y) z:=by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
lemma AlmostEq.max (h:AlmostEq g x y) (k:AlmostEq g z w) :
    AlmostEq g (max x z) (max y w) :=
  AlmostLE.antisymm
    ((h.le.max_right w).max_lub (k.le.trans (.of_le (le_max_right ..))))
    ((h.symm.le.max_right z).max_lub (k.symm.le.trans (.of_le (le_max_right ..))))
lemma AlmostEq.min (h:AlmostEq g x y) (k:AlmostEq g z w) :
    AlmostEq g (min x z) (min y w):=by
  have flip (a b:K) : -Max.max (-a) (-b)=Min.min a b:=by
    rcases le_total a b with e|e
    · rw [max_eq_left (neg_le_neg e),min_eq_left e,neg_neg]
    · rw [max_eq_right (neg_le_neg e),min_eq_right e,neg_neg]
  simpa only [flip] using (h.neg.max k.neg).neg
lemma AlmostEq.congr (h:AlmostEq g x y) (k:AlmostEq g z w) :
    AlmostEq g x z↔AlmostEq g y w :=
  ⟨fun e=>h.symm.trans (e.trans k),fun e=>h.trans (e.trans k.symm)⟩
lemma AlmostEq.congr_le (h:AlmostEq g x y) (k:AlmostEq g z w) :
    AlmostLE g x z↔AlmostLE g y w :=
  ⟨fun e=>h.symm.le.trans (e.trans k.le),fun e=>h.le.trans (e.trans k.symm.le)⟩
lemma AlmostLE.le_of_gap (h:AlmostLE g x y)
    (gap:AlmostEq g x y→x=y):x≤y:=by
  rcases le_total x y with e|e
  · exact e
  · exact (gap (h.antisymm (.of_le e))).le
lemma Grow.inv_bounded (h:Grow g 1 x):Grow g x⁻¹ 1:=by
  have hx:=h.nonzero one_ne_zero
  simpa [hx] using h.mul (Grow.refl x⁻¹)
end OAI.NumberTheory.RankCircuits.Growth
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter
open Growth
namespace Scale
def R (G:Scale) := ↥G.coefficient
variable {G:Scale}
instance:Field G.R:=inferInstanceAs (Field ↥G.coefficient)
instance:LinearOrder G.R:=inferInstanceAs (LinearOrder ↥G.coefficient)
instance:IsStrictOrderedRing G.R:=inferInstanceAs (IsStrictOrderedRing ↥G.coefficient)
instance:Inhabited G.R:=⟨0⟩
def R.val (x:G.R):(fixed Real):=Subtype.val x
instance:CoeHTCT G.R (fixed Real):=⟨R.val⟩
lemma R.val_injective:Function.Injective (val:G.R→_) :=
  fun _ _=>Subtype.ext
lemma R.mod (x:G.R):G.Mod x:=mod_mem x.property
variable {x y:(fixed Real)}
open Classical in
def res (G:Scale) (x:(fixed Real)):G.R :=
  if h:G.Mod x then ⟨_,(coefficient_surj h).choose_spec.1⟩ else 0
namespace R
@[simp] theorem val_zero :
    (0:G.R).val=0:=rfl
@[simp] theorem val_one :
    (1:G.R).val=1:=rfl
@[simp] theorem val_ofNat (n:ℕ) [n.AtLeastTwo] :
    (ofNat(n):G.R).val=ofNat(n):=rfl
@[simp] theorem val_natCast (n:ℕ) :
    (↑n:G.R).val = ↑n:=rfl
@[simp] theorem val_intCast (n:ℤ) :
    (↑n:G.R).val = ↑n:=rfl
@[simp] theorem val_ratCast (n:ℚ) :
    (↑n:G.R).val = ↑n:=rfl
@[simp] theorem val_add (x y:G.R) :
    (x+y:G.R).val=x.val+y.val:=rfl
@[simp] theorem val_mul (x y:G.R) :
    (x*y:G.R).val=x.val*y.val:=rfl
@[simp] theorem val_sub (x y:G.R) :
    (x-y:G.R).val=x.val-y.val:=rfl
@[simp] theorem val_div (x y:G.R) :
    (x/y:G.R).val=x.val/y.val:=rfl
@[simp] theorem val_neg (x:G.R) :
    (-x:G.R).val = -x.val:=rfl
@[simp] theorem val_inv (x:G.R) :
    (x⁻¹:G.R).val=x.val⁻¹:=rfl
@[simp] theorem val_pow (x:G.R) (n:ℕ) :
    (x^n:G.R).val=x.val^n:=rfl
@[simp] theorem val_zpow (x:G.R) (n:ℤ) :
    (x^n:G.R).val=x.val^n:=rfl
@[simp] theorem val_max (x y:G.R) :
    (max x y:G.R).val=max x.val y.val:=rfl
@[simp] theorem val_min (x y:G.R) :
    (min x y:G.R).val=min x.val y.val:=rfl
@[simp] theorem val_abs (x:G.R) :
    (|x| : G.R).val = |x.val| := rfl
@[simp] theorem val_eq {x y:G.R}:x.val=y.val↔x=y :=
  val_injective.eq_iff
@[simp] theorem val_le {x y:G.R}:x.val≤y.val↔x≤y := .rfl
@[simp] theorem val_lt {x y:G.R}:x.val<y.val↔x<y := .rfl
lemma gap (x y:G.R) :
    x.val≠y.val → ¬ G.Tiny (x.val-y.val) :=
  fun h=>nontiny_mem (x-y).property (sub_ne_zero.mpr h)
lemma eq_iff {x y:G.R}:x=y↔AlmostEq G.v x.val y.val:=by
  constructor
  · rintro rfl
    exact AlmostEq.refl _
  · exact fun h=>val_eq.mp (Classical.byContradiction fun e=>gap x y e h)
lemma le_iff {x y:G.R}:x≤y↔AlmostLE G.v x.val y.val :=
  by
    rw [← val_le]
    change x.val≤y.val↔Growth.AlmostLE G.v x.val y.val
    exact ⟨Growth.AlmostLE.of_le,fun h=>h.le_of_gap fun e =>
      (val_eq (x:=x) (y:=y)).mpr ((eq_iff (x:=x) (y:=y)).mpr e)⟩
lemma lt_iff {x y:G.R}:x<y ↔ ¬ AlmostLE G.v y.val x.val:=by
  rw [← le_iff,not_le]
end R
lemma res_approx (hx:G.Mod x):AlmostEq G.v x (G.res x).val:=by
  have e:G.res x=(⟨_,(coefficient_surj hx).choose_spec.1⟩:G.R):=dif_pos hx
  rw [e]
  exact (coefficient_surj hx).choose_spec.2
@[simp] theorem res_val (x:G.R):G.res x=x :=
  R.eq_iff.mpr (res_approx x.mod).symm
def ofReal (G:Scale) (x:ℝ):G.R:=⟨std x,G.std_mem x⟩
@[simp] theorem val_ofReal (x:ℝ) :
    (G.ofReal x).val=std x:=rfl
@[simp] theorem res_std (x:ℝ):G.res (std x)=G.ofReal x:=res_val (G.ofReal x)
@[simp] theorem res_zero:G.res 0=0:=res_val (0:G.R)
@[simp] theorem res_one:G.res 1=1:=res_val (1:G.R)
@[simp] theorem res_natCast (n:ℕ):G.res n=n:=res_val (n:G.R)
@[simp] theorem res_intCast (n:ℤ):G.res n=n:=res_val (n:G.R)
@[simp] theorem res_ratCast (n:ℚ):G.res n=n:=res_val (n:G.R)
@[simp] theorem res_ofNat (n:ℕ) [n.AtLeastTwo] :
    G.res (ofNat(n))=ofNat(n):=res_val (ofNat(n):G.R)
lemma mod_inv_of_nontiny (h:¬ G.Tiny x):G.Mod x⁻¹ :=
  Grow.inv_bounded (Classical.byContradiction h)
lemma res_eq_iff (hx:G.Mod x) (hy:G.Mod y) :
    G.res x=G.res y↔AlmostEq G.v x y :=
  R.eq_iff.trans (AlmostEq.congr (res_approx hx) (res_approx hy)).symm
lemma res_le_iff (hx:G.Mod x) (hy:G.Mod y) :
    G.res x≤G.res y↔AlmostLE G.v x y :=
  R.le_iff.trans (AlmostEq.congr_le (res_approx hx) (res_approx hy)).symm
lemma res_eq {z:G.R} (h:AlmostEq G.v x z.val):G.res x=z :=
  R.eq_iff.mpr (AlmostEq.trans (AlmostEq.symm (res_approx (AlmostEq.bounded h z.mod))) h)
lemma res_of_not_mod (h:¬ G.Mod x):G.res x=0:=by
  unfold res
  exact dite_eq_right h
lemma res_neg (x:Hy ℝ):G.res (-x) = -G.res x:=by
  by_cases h:G.Mod x
  · exact res_eq (AlmostEq.neg (res_approx h))
  · have hn:¬ G.Mod (-x):=fun hn=>h (by simpa using hn.neg)
    rw [res_of_not_mod hn,res_of_not_mod h,neg_zero]
lemma res_add (hx:G.Mod x) (hy:G.Mod y):G.res (x+y)=G.res x+G.res y :=
  res_eq (AlmostEq.add (res_approx hx) (res_approx hy))
lemma res_sub (hx:G.Mod x) (hy:G.Mod y):G.res (x-y)=G.res x - G.res y :=
  res_eq (AlmostEq.sub (res_approx hx) (res_approx hy))
lemma res_max (hx:G.Mod x) (hy:G.Mod y):G.res (max x y)=max (G.res x) (G.res y) :=
  res_eq (AlmostEq.max (res_approx hx) (res_approx hy))
lemma res_min (hx:G.Mod x) (hy:G.Mod y):G.res (min x y)=min (G.res x) (G.res y) :=
  res_eq (AlmostEq.min (res_approx hx) (res_approx hy))
lemma res_abs (hx:G.Mod x):G.res |x| = |G.res x| :=
  res_eq (AlmostEq.abs (res_approx hx))
lemma res_mul (hx:G.Mod x) (hy:G.Mod y):G.res (x*y)=G.res x*G.res y :=
  res_eq (AlmostEq.mul (res_approx hx) (res_approx hy) hx hy)
lemma res_pow (hx:G.Mod x) (n:ℕ):G.res (x^n)=G.res x^n :=
  res_eq (AlmostEq.pow (res_approx hx) hx n)
lemma res_inv (hx:G.Mod x) (h:¬ G.Tiny x):G.res x⁻¹=(G.res x)⁻¹:=by
  have hn:x≠0:=(not_not.mp (show ¬ ¬ Growth.Grow G.v 1 x from h)).nonzero one_ne_zero
  apply eq_inv_of_mul_eq_one_left
  rw [← res_mul (mod_inv_of_nontiny h) hx,inv_mul_cancel₀ hn,res_one]
lemma res_div (hx:G.Mod x) (hy:G.Mod y) (h:¬ G.Tiny y) :
    G.res (x/y)=G.res x/G.res y:=by
  rw [div_eq_mul_inv,div_eq_mul_inv,res_mul hx (mod_inv_of_nontiny h),res_inv hy h]
end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter
open Growth
namespace Scale
instance (G:Scale):Law G.R (Space.witness (internalSpace Dyn.{0})) :=
  Law.present (fun x y=>G.Mod x∧y=G.res x)
instance (G:Scale):AllLegal G.R :=
  ⟨fun x=>legal_present (legal_all x.val) ⟨x.mod,(res_val _).symm⟩⟩
variable {I:Obj} {G:Scale}
lemma legal_res_of_mod {f:I→(fixed Real)} (hf:Legal f) (hm:∀ i,G.Mod (f i)) :
    Legal (fun i=>G.res (f i)) :=
  legal_family_present _ _ _ hf fun i=>⟨hm i,rfl⟩
end Scale
variable {G:Scale}
lemma Legal.liftRes {I:Obj} [Testable I] {f:I→G.R} (hf:Legal f) :
    ∃ g:(Arr I (fixed Real)),(∀ i,G.Mod (g i))∧f=fun i=>G.res (g i):=by
  obtain ⟨g,hg,h⟩:=(legal_family_present_iff _ f).mp hf
  obtain ⟨g,rfl⟩:=hg.internal
  exact ⟨g,fun i=>(h i).1,funext fun i=>(h i).2⟩
lemma legal_of_approx {I:Obj} {f:I→G.R}
    (g:I→(fixed Real)) (hg:Legal g) (h:∀ i,AlmostEq G.v (g i) (f i).val) :
    Legal f :=
  legal_family_present _ _ _ hg fun i =>
    ⟨AlmostEq.bounded (h i) (f i).mod,(Scale.res_eq (h i)).symm⟩
lemma Legal.approxRes {I:Obj} [Testable I] {f:I→G.R} (hf:Legal f) :
    ∃ g:(Arr I (fixed Real)), ∀ i,AlmostEq G.v (g i) (f i).val:=by
  obtain ⟨g,h,rfl⟩:=hf.liftRes
  exact ⟨g,fun i=>Scale.res_approx (h i)⟩
namespace Scale
lemma plot_iff {J:Probe} {x:J→G.R} :
    Plot x ↔ ∃ w:J→Hy ℝ,Plot w ∧ ∀ i,G.Mod (w i)∧x i=G.res (w i) :=
  plot_present (fun _ (a:Hy ℝ) (b:G.R)=>G.Mod a∧b=G.res a) x
lemma legal_map₂ (g:ℝ→ℝ→ℝ):Legal (Lift.map₂ g) :=
  legal_fun fun _ _ hx=>plot_fun fun _ r _ hy=>Lift.plot_map₂ g (hx.reindex r) hy
def res' (G:Scale) (x:(fixed Real)) (_h:G.Mod x):=G.res x
lemma legal_res':Legal (res' G) :=
  legal_fun fun _ _ hx=>plot_fun fun _ r h _ =>
    plot_iff.mpr ⟨_,hx.reindex r,fun i=>⟨h i,rfl⟩⟩
lemma legal_binary {f:G.R→G.R→G.R} (g:Hy ℝ→Hy ℝ→Hy ℝ) (lg:Legal g)
    (h:∀ x y,G.Mod x→G.Mod y →
      G.Mod (g x y)∧G.res (g x y)=f (G.res x) (G.res y)):Legal f:=by
  apply legal_fun
  intro J x hx
  apply plot_fun
  intro K r y hy
  obtain ⟨a,ha,ea⟩:=plot_iff.mp (hx.reindex r)
  obtain ⟨b,hb,eb⟩:=plot_iff.mp hy
  refine plot_iff.mpr ⟨_,(lg.map ha).app hb,fun i => ?_⟩
  rw [(ea i).2,(eb i).2]
  exact (h _ _ (ea i).1 (eb i).1).imp id Eq.symm
lemma legal_add:Legal (fun x y:G.R=>x+y) :=
  legal_binary (· + ·) (legal_map₂ (fun x y:ℝ=>x+y))
    fun _ _ h k=>⟨h.add k,res_add h k⟩
lemma legal_sub:Legal (fun x y:G.R=>x-y) :=
  legal_binary (· - ·) (legal_map₂ (fun x y:ℝ=>x-y))
    fun _ _ h k=>⟨h.sub k,res_sub h k⟩
lemma legal_mul:Legal (fun x y:G.R=>x*y) :=
  legal_binary (· * ·) (legal_map₂ (fun x y:ℝ=>x*y))
    fun _ _ h k=>⟨h.mul k,res_mul h k⟩
lemma legal_max:Legal (fun x y:G.R=>max x y) :=
  legal_binary max (legal_map₂ (fun x y:ℝ=>max x y))
    fun _ _ h k=>⟨h.max k,res_max h k⟩
lemma legal_min:Legal (fun x y:G.R=>min x y) :=
  legal_binary min (legal_map₂ (fun x y:ℝ=>min x y))
    fun _ _ h k=>⟨h.min k,res_min h k⟩
lemma legal_neg:Legal (fun x:G.R => -x):=by
  simp_rw [← zero_sub]
  exact legal_sub.app (legal_auto _)
lemma legal_abs:Legal (fun x:G.R => |x|) :=
  legal_fun fun _ _ hx=>(legal_max.map hx).app (legal_neg.map hx)
lemma legal_pow (n:ℕ):Legal (fun x:G.R=>x^n):=by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact legal_fun fun _ _ _=>(legal_auto _).plot
  | succ n ih =>
    simp only [pow_succ]
    exact legal_fun fun _ _ hx=>(legal_mul.map (ih.map hx)).app hx
lemma legal_div_const (y:G.R):Legal (fun x:G.R=>x/y):=by
  simp_rw [div_eq_mul_inv]
  exact legal_fun fun _ _ hx=>(legal_mul.map hx).app (legal_auto y⁻¹).plot
def invNZ (x:G.R) (_h:x≠0):G.R:=x⁻¹
lemma legal_invNZ:Legal (invNZ (G:=G)):=by
  apply legal_fun
  intro J x hx
  apply plot_fun
  intro K r h _
  obtain ⟨a,ha,e⟩:=plot_iff.mp (hx.reindex r)
  refine plot_iff.mpr ⟨_,Lift.plot_map (fun t:ℝ=>t⁻¹) ha,fun i => ?_⟩
  have hi:¬ G.Tiny (a i):=by
    intro ht
    apply h i
    rw [(e i).2]
    apply res_eq
    change G.Tiny (a i - (0:G.R).val)
    rwa [R.val_zero,sub_zero]
  change G.Mod (a i)⁻¹∧(x (r i))⁻¹=G.res (a i)⁻¹
  rw [(e i).2,res_inv (e i).1 hi]
  exact ⟨mod_inv_of_nontiny hi,rfl⟩
class Small (G:Scale) (I:Obj.{u}):Prop where
  finite:HFinite I
  mod:G.Mod (hcard I)
lemma small_hFinite (G:Scale) (I:Obj.{u}) [G.Small I]:HFinite I :=
  Small.finite G
lemma small_mod (G:Scale) (I:Obj.{u}) [G.Small I]:G.Mod (hcard I) :=
  Small.mod
lemma testable_of_bound {I:Obj} [fin:HFinite I]
    (h:(hcard I:fixed Real)≤horizonH):Testable I:=by
  apply (testable_iff_card I).mpr
  apply Grow.trans _ (Grow.base_of_le (x:=horizonH) le_rfl)
  exact Grow.of_abs_le (by rw [abs_of_nonneg (trop_hnatCast _),abs_of_pos horizon_inf.1];exact h)
lemma Small.testable (G:Scale) (I:Obj) [G.Small I]:Testable I:=by
  have:HFinite I:=G.small_hFinite I
  apply testable_of_bound
  have b:=Much.abs_lt (Grow.trans_much (G.small_mod I) G.below)
  rw [abs_of_nonneg (trop_hnatCast _),abs_of_pos horizon_inf.1] at b
  exact b.le
private lemma mod_sqrt {x:Hy ℝ} (hx:G.Mod x):G.Mod (hsqrt x):=by
  have y:=(trop_hsqrt x).1
  have z:=(trop_hsqrt x).2
  have h:G.Mod (hsqrt x^2):=z.symm ▸ hx.max G.mod_zero
  rcases le_total (hsqrt x) 1 with e|e
  · exact Grow.of_abs_le (by rw [abs_of_nonneg y,abs_one];exact e)
  · exact Grow.trans (Grow.of_abs_le (by
      rw [abs_of_nonneg y,abs_of_nonneg (sq_nonneg _),pow_two]
      exact le_mul_of_one_le_right y e)) h
instance (priority:=6) (I:Obj) [(⊥ : Scale).Small I]:Testable I :=
  Small.testable ⊥ I
def R.sqrt (x:G.R):G.R:=G.res (hsqrt x.val)
lemma res_sqrt_props {x:(fixed Real)} (hx:G.Mod x) :
    0≤G.res (hsqrt x)∧(G.res (hsqrt x))^2=max (G.res x) 0:=by
  have h:=mod_sqrt hx
  constructor
  · rw [← G.res_zero,res_le_iff G.mod_zero h];exact AlmostLE.of_le (trop_hsqrt _).1
  · rw [← res_pow h,(trop_hsqrt _).2,res_max hx G.mod_zero,res_zero]
lemma R.sqrt_props (x:G.R):0≤x.sqrt∧x.sqrt^2=max x 0:=by
  simpa [sqrt] using res_sqrt_props x.mod
@[simp] theorem R.val_sqrt (x:G.R) :
    x.sqrt.val=hsqrt x.val:=by
  have t:0≤x.sqrt.val:=x.sqrt_props.1
  apply (sq_eq_sq₀ t (trop_hsqrt _).1).mp
  rw [(trop_hsqrt _).2, ← R.val_pow,x.sqrt_props.2]
  rfl
lemma res_sqrt {x:(fixed Real)} (hx:G.Mod x) :
    G.res (hsqrt x)=(G.res x).sqrt :=
  have h:=res_sqrt_props hx
  have k:=(G.res x).sqrt_props
  (sq_eq_sq₀ h.1 k.1).mp (h.2.trans k.2.symm)
lemma legal_sqrt:Legal (R.sqrt (G:=G)):=by
  apply legal_fun
  intro I x hx
  obtain ⟨a,ha,e⟩:=plot_iff.mp hx
  refine plot_iff.mpr ⟨fun i=>hsqrt (a i), ?_,fun i => ?_⟩
  · exact Transfer.Prog.plot_read ((_:PUnit.{1})×ℝ) (fun _=>ℝ) (fun ρ=>Real.sqrt ρ.2)
      (Transfer.Prog.plot_push PUnit.{1} (fun _=>ℝ) (legal_auto Transfer.Prog.empty I) ha)
  · exact ⟨mod_sqrt (e i).1,by rw [(e i).2,res_sqrt (e i).1]⟩
end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
section
section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter
open Growth Scale
namespace RTrop
variable {G:Scale}
lemma eq (x y:G.R):(x=y)↔x.val=y.val:=R.val_eq.symm
lemma le (x y:G.R):(x≤y)↔x.val≤y.val := .rfl
lemma lt (x y:G.R):(x<y)↔x.val<y.val := .rfl
lemma ge (x y:G.R):(x≥y)↔y.val≤x.val := .rfl
lemma gt (x y:G.R):(x>y)↔y.val<x.val := .rfl
lemma grow (g x y:G.R) :
    Grow g x y↔Grow g.val x.val y.val := .rfl
lemma val_nsmul (n:ℕ) (x:G.R):(n•x).val=n•x.val:=rfl
end RTrop
end OAI.NumberTheory.RankCircuits.NSA
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
open Growth
structure Obs (G:Scale) where
  q:Scale
  le:q≤G
  unit:G.R:=1
  pos:0<unit:=by exact zero_lt_one
variable {G:Scale}
lemma Obs.q_mod (s:Obs G):G.Mod s.q.v:=s.le
instance:Top (Obs G):=⟨{ q:=G,le:=le_rfl }⟩
@[simp] theorem Obs.top_q:(⊤ : Obs G).q=G:=rfl
@[simp] theorem Obs.top_unit:(⊤ : Obs G).unit=1:=rfl
def Obs.Vanish (s:Obs G) (x:G.R) :=
  Much s.q.v x.val s.unit.val
lemma Obs.vanish_iff (s:Obs G) (x:G.R) :
    s.Vanish x↔s.q.Tiny (x/s.unit).val:=by
  have hu:s.unit.val≠0:=ne_of_gt (show (0:Hy ℝ)<s.unit.val from s.pos)
  change (¬ Grow s.q.v s.unit.val x.val) ↔ ¬ Grow s.q.v 1 (x.val/s.unit.val)
  apply not_congr
  constructor
  · intro h
    simpa only [mul_inv_cancel₀ hu,div_eq_mul_inv] using h.mul (Grow.refl s.unit.val⁻¹)
  intro h
  simpa only [one_mul,div_mul_cancel₀ _ hu] using h.mul (Grow.refl s.unit.val)
@[simp] theorem vanish_top {x:G.R}:(⊤ : Obs G).Vanish x↔x=0:=by
  rw [Obs.vanish_iff,Obs.top_q,Obs.top_unit,div_one]
  constructor
  · intro h
    exact (Scale.R.val_eq (y:=(0:G.R))).mp (Classical.byContradiction fun e=>Scale.nontiny_mem x.property e h)
  · rintro rfl
    exact G.tiny_zero
lemma Obs.small (s:Obs G) (I:NSA.Obj) [s.q.Small I]:G.Small I :=
  ⟨s.q.small_hFinite I,(s.q.small_mod I).mono s.le⟩
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
class ObsOrder (L:Type*) (G:outParam Scale) [LE L] where
  holds:Obs G→L→L→Prop
  holdsTop (u v):holds ⊤ u v↔u≤v
  spec (s) {u v}:u≤v→holds s u v
  transitive (s) {u v w}:holds s u v→holds s v w→holds s u w
variable {L:Type*} {G:Scale} [PartialOrder L] [ObsOrder L G]
variable {s:Obs G} {u v w:L}
def LeAt (s:Obs G) (u v:L):Prop:=ObsOrder.holds s u v
def EqAt (s:Obs G) (u v:L):Prop:=LeAt s u v∧LeAt s v u
@[simp] theorem leAt_top:LeAt ⊤ u v↔u≤v:=ObsOrder.holdsTop ..
@[simp] theorem eqAt_top:EqAt ⊤ u v↔u=v:=by
  simp [EqAt,le_antisymm_iff]
lemma LeAt.of_le (h:u≤v):LeAt s u v:=ObsOrder.spec s h
@[simp] theorem LeAt.refl (u:L):LeAt s u u := .of_le le_rfl
lemma LeAt.trans (h:LeAt s u v) (g:LeAt s v w):LeAt s u w :=
  ObsOrder.transitive s h g
lemma LeAt.antisymm (h:LeAt s u v) (g:LeAt s v u):EqAt s u v:=⟨h,g⟩
@[simp] theorem EqAt.refl (u:L):EqAt s u u:=⟨.refl _,.refl _⟩
lemma EqAt.symm (h:EqAt s u v):EqAt s v u:=⟨h.2,h.1⟩
lemma EqAt.trans (h:EqAt s u v) (g:EqAt s v w):EqAt s u w :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩
instance:Trans (LeAt s) (LeAt s) (LeAt (L:=L) s):=⟨LeAt.trans⟩
instance:Trans (EqAt s) (EqAt s) (EqAt (L:=L) s):=⟨EqAt.trans⟩
instance:Trans (LeAt s) (EqAt s) (LeAt (L:=L) s):=⟨fun h g=>h.trans g.1⟩
instance:Trans (EqAt s) (LeAt s) (LeAt (L:=L) s):=⟨fun h g=>h.1.trans g⟩
instance:Trans (LeAt s) (· ≤ ·) (LeAt (L:=L) s):=⟨fun h g=>h.trans (.of_le g)⟩
instance:Trans (· ≤ ·) (LeAt s) (LeAt (L:=L) s):=⟨fun h g=>(LeAt.of_le h).trans g⟩
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter
namespace Scale
open Growth
private lemma dense_aux (G:Scale) (b:(fixed Real)) (hp:0<b)
    (h:Much G.v 1 b) (hb:Grow horizonH b 1) :
    ∃ H,G<H∧Much H.v 1 b:=by
    have g:1<G.v:=lt_of_lt_of_le one_lt_two G.two_le
    obtain ⟨t,ht⟩:=saturation
      (fun n t=>2≤t∧G.v^n<t∧t^n<b)
      (by
        intro n
        apply legal_fun
        intro I v hv
        have a:Plot (fun i=>2≤v i) :=
          legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) (legal_auto (2:Hy ℝ) I) hv)
        have z:Plot (fun i=>G.v^n<v i) :=
          legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y) (legal_auto (G.v^n) I) hv)
        have c:Plot (fun i=>v i^n<b) :=
          legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y)
            (Lift.plot_map (fun x:ℝ=>x^n) hv) (legal_auto b I))
        exact (legal_and.map a).app ((legal_and.map z).app c)) (by
        intro n
        refine ⟨G.v^(n+1),fun m hm=>⟨?_,pow_lt_pow_right₀ g (by omega),?_⟩⟩
        · exact G.two_le.trans (le_self_pow₀ g.le (by omega))
        · have z:=((show G.Mod G.v from Grow.base_of_le le_rfl).pow (n+1)).pow m
          have u:=Much.abs_lt (Grow.trans_much z h)
          rw [abs_of_pos hp] at u
          exact lt_of_le_of_lt (le_abs_self _) u)
    have u:Much t 1 b:=by
      have ht2:=(ht 0).1
      intro ⟨n,h⟩
      apply not_le_of_gt (ht n).2.2
      simpa [abs_of_pos (show 0<b from hp),abs_of_pos (show 0<t from lt_of_lt_of_le zero_lt_two ht2),
        max_eq_right ht2] using h
    have ht':BelowHorizon t:=fun e=>u (hb.change e)
    refine ⟨of t ht', ?_,fun k=>u (Grow.change k (v_of t ht').1)⟩
    · rw [← not_le,of_le,mod_iff]
      exact fun ⟨n,h⟩=>(not_lt_of_ge h) ((ht n).2.1.trans_le (le_abs_self _))
instance:DenselyOrdered Scale where
  dense G H h:=by
    obtain ⟨K,lo,hi⟩:=dense_aux G H.v H.v_pos h (Grow.base_of_le (le_of_not_ge fun e=>H.below (Grow.base_of_le e)))
    exact ⟨K,lo,hi⟩
instance:NoMaxOrder Scale where
  exists_gt G:=by
    obtain ⟨K,lo,_⟩:=dense_aux G horizonH horizon_inf.1 G.below (Grow.base_of_le le_rfl)
    exact ⟨K,lo⟩
def mid (G H:Scale):Scale:=if h:G<H then (exists_between h).choose else G
lemma mid_gap {G H} (h:G<H) :
    (Much G.v 1 (mid G H).v)∧(Much (mid G H).v 1 H.v):=by
  unfold mid
  rw [dite_eq_left h]
  exact (exists_between h).choose_spec
end Scale
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v
open ShelfModel
variable {j:Stage}
def opack {A:Obj.{u}} {B:Obj.{v}} (f:A→B):(Arr A B):=ipack f
lemma opack_apply {A:Obj} {B:Obj} [Testable A]
    {f:A→B} (h:Legal f) (a:A):opack f a=f a :=
  ipack_apply h a
lemma plot_opack {I:Probe} {A:I→Obj} {B:I→Obj} [∀ i,Testable (A i)]
    {f:∀ i,A i→B i} (hA:Plot A) (hB:Plot B) (hf:Plot f) :
    Plot (fun i=>opack (f i)):=plot_ipack hA hB hf
private lemma ieval_rep {A:Obj.{u}} {B:Obj.{v}}
    {a:Sample→Type u} {b:Sample→Type v} {f:(Arr A B)} {g:∀ i,a i→b i}
    {x:A} {y:∀ i,a i} (ha:Rep j A a) (hb:Rep j B b)
    (hf:Rep j f g) (hx:Rep j x y) :
    Rep j (f x) (fun i=>g i (y i)):=rep_ieval ha hb hf hx
private lemma opack_impl (A:Obj.{u}) (B:Obj.{v}) (f:A→B)
    (a:Sample→Type u) (b:Sample→Type v) (g:∀ i,a i→b i)
    (ha:Rep j A a) (hb:Rep j B b)
    (hf:∀ (x:A) (r:Reidx j) (y:∀ i,a (r i)),Rep r.stage x y →
      Rep r.stage (f x) (fun i=>g (r i) (y i))) :
    IsInternal f∧Rep j (opack f) g:=by
  have h:Rep j ((Arr A B)) (fun i=>a i→b i):=rep_arr ha hb
  obtain ⟨e,he⟩:=h.exists_represented g
  have eq:f=e:=by
    funext x
    obtain ⟨r,y,hx⟩:=ha.exists_rep x
    exact (hf x r y hx).unique (ieval_rep (ha.reidx r) (hb.reidx r) (he.reidx r) hx)
  have eq':opack f=e:=arr_ext fun x =>
    (ipack_apply_of_internal ⟨_,eq⟩ _).trans (congrFun eq x)
  exact ⟨⟨_,eq⟩,eq'.symm ▸ he⟩
lemma opack_rep (A:Obj.{u}) (B:Obj.{v}) (f:A→B)
    (a:Sample→Type u) (b:Sample→Type v) (g:∀ i,a i→b i)
    (ha:Rep j A a) (hb:Rep j B b)
    (hf:∀ (x:A) (r:Reidx j) (y:∀ i,a (r i)),Rep r.stage x y →
      Rep r.stage (f x) (fun i=>g (r i) (y i))) :
    Rep j (opack f) g:=(opack_impl A B f a b g ha hb hf).2
def opackOn {A:Obj.{u}} {B:Obj.{v}} (p:IPred A) (f:A→B):(Arr A B):=by
  classical
  exact if IsInternal f then opack f
    else if h:∃ g:(Arr A B), ∀ i∈p,g i=f i then h.choose
    else opack f
lemma opackOn_spec {A:Obj} {B:Obj} {p:IPred A} {f:A→B}
    (h:∃ g:(Arr A B), ∀ i∈p,g i=f i) (i:A) (hi:i∈p) :
    opackOn p f i=f i:=by
  unfold opackOn
  split
  · exact ipack_apply_of_internal ‹_› i
  exact h.choose_spec i hi
lemma opackOn_rep (A:Obj.{u}) (B:Obj.{v}) (f:A→B)
    (a:Sample→Type u) (b:Sample→Type v) (g:∀ i,a i→b i)
    (ha:Rep j A a) (hb:Rep j B b)
    (hf:∀ (x:A) (r:Reidx j) (y:∀ i,a (r i)),Rep r.stage x y →
      Rep r.stage (f x) (fun i=>g (r i) (y i)))
    (p:IPred A):Rep j (opackOn p f) g:=by
  obtain ⟨h,r⟩:=opack_impl A B f a b g ha hb hf
  rwa [opackOn,ite_eq_left h]
lemma opack_arr {A:Obj} {B:Obj} (f:(Arr A B)) :
    opack (fun i=>f i)=f:=arr_ext fun x=>ipack_apply_of_internal (isInternal_arr f) x
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer Transfer.Prog
open Growth
lemma Scale.exists_tiny (G:Scale):∃ ε,0<ε∧G.Tiny ε:=by
  let v:=G.v
  have p:1<v:=lt_of_lt_of_le (by norm_num) G.two_le
  refine ⟨(v^(idx+1))⁻¹, ?_,tiny_iff.mpr fun n => ?_⟩
  · obtain ⟨j,a,b,hv,hi⟩:=pair_rep_hy v idx
    apply (plt (pz j) (pii (ppow hv (pa hi (po j))))).mpr
    filter_upwards [(plt (po j) hv).mp p] with i e
    exact inv_pos.mpr (pow_pos (zero_lt_one.trans e) _)
  · obtain ⟨j,a,b,hv,hi⟩:=pair_rep_hy v idx
    have u:=pii (ppow hv (pa hi (po j)))
    apply (plt (pmax u (pn u)) (pii (pnp n hv))).mpr
    filter_upwards [(plt (po j) hv).mp p,(ple (rep_std j n) hi).mp (idx_large n)] with i e h
    have w:=zero_lt_one.trans e
    change |(a i^(b i+1))⁻¹| < (a i^n)⁻¹
    rw [abs_of_pos (by positivity)]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ e (by omega))
variable {I:Obj.{u}}
private lemma max_real {α:Type u} [e:Nonempty α] (f:α→ℝ)
    {ε:ℝ} (p:0<ε) (hb:∃ b, ∀ x,f x≤b) :
    ∃ y, ∀ x,f x≤f y+ε:=by
  have h:BddAbove (Set.range f):=by
    obtain ⟨b,h⟩:=hb
    exact ⟨b,by rintro _ ⟨x,rfl⟩;exact h _⟩
  obtain ⟨_,⟨y,rfl⟩,hy⟩:=exists_lt_of_lt_csSup (Set.range_nonempty f) (sub_lt_self _ p)
  exact ⟨y,fun x=>(le_csSup h ⟨x,rfl⟩).trans (sub_lt_iff_lt_add.mp hy).le⟩
lemma nearMax_exists [e:Nonempty I] (f:(Arr I (fixed Real))) {ε:(fixed Real)} (p:0<ε)
    (hb:∃ b, ∀ x,f x≤b) :
    ∃ y, ∀ x,f x≤f y+ε:=by
  obtain ⟨b,hb⟩:=hb
  obtain ⟨j,a,d,ha,hd⟩:=pair_rep_hy I ε
  obtain ⟨r,B,hB⟩:=(rep_std j ℝ).exists_rep b
  obtain ⟨s,F,hF⟩:=(rep_arr (ha.reidx r) (rep_std r.stage ℝ)).exists_rep f
  have hi:=(ha.reidx r).reidx s
  have he:=(hd.reidx r).reidx s
  have h₁:=(tr_all I _ (fun x=>f x≤b) (fun k x=>F k x≤B (s k)) hi
    (fun x t y hy=>ple (rep_ieval (hi.reidx t) (rep_std t.stage ℝ) (hF.reidx t) hy)
      ((hB.reidx s).reidx t))).mp hb
  apply (tr_ex I _ (fun y=>∀ x,f x≤f y+ε)
    (fun k y=>∀ x,F k x≤F k y+d (r (s k))) hi ?_).mpr
  · filter_upwards [h₁,(tr_nonempty _ _ hi).mp e,(plt (pz s.stage) he).mp p] with k hk ne hp
    exact max_real (F k) hp ⟨_,hk⟩
  · intro y t Y hY
    have H:=hi.reidx t
    have U:=hF.reidx t
    have w:=pa (rep_ieval H (rep_std t.stage ℝ) U hY) (he.reidx t)
    apply tr_all _ _ _ _ H
    intro x q X hX
    exact ple (rep_ieval (H.reidx q) (rep_std q.stage ℝ) (U.reidx q) hX) (w.reidx q)
variable {G:Scale}
lemma mod_bdd {f:I→fixed Real} (h:∀ x,G.Mod (f x)) :
    ∃ b, ∀ x,f x≤b:=by
  obtain ⟨ε,p,t⟩:=G.exists_tiny
  refine ⟨ε⁻¹,fun x => ?_⟩
  have u:=Much.abs_lt (t.mul_mod (h x))
  rw [abs_one,abs_mul,abs_of_pos p] at u
  rw [← one_div,le_div_iff₀' p]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) p.le).trans u.le
lemma Legal.exists_mod_bound {f:I→(fixed Real)} (hf:Legal f)
    (h:∀ x,G.Mod (f x)) :
    ∃ b,G.Mod b∧0≤b ∧ ∀ x, |f x| ≤ b:=by
  have p:1≤G.v:=one_le_two.trans G.two_le
  suffices t:∃ n:ℕ, ∀ x, |f x| ≤ G.v^n by
    obtain ⟨n,k⟩:=t
    exact ⟨_,(show G.Mod G.v from Grow.base_of_le le_rfl).pow n,pow_nonneg (zero_le_one.trans p) _,k⟩
  by_contra! ht
  obtain ⟨x,k⟩:=saturation (fun n x=>G.v^n < |f x|) (by
    intro n
    exact legal_fun fun J _ hx=>legal_truth.map
      (Lift.plot_map₂ (fun x y:ℝ=>x<y) (legal_auto (G.v^n) J) (legal_abs.map (hf.map hx))))
    (fun n=>by obtain ⟨x,e⟩:=ht n;exact ⟨x,fun _ l=>lt_of_le_of_lt (pow_le_pow_right₀ p l) e⟩)
  obtain ⟨n,e⟩:=Scale.mod_iff.mp (h x)
  exact (k n).not_ge e
set_option maxHeartbeats 1600000 in
lemma Legal.exists_tiny_bound [Testable I] {f:I→(fixed Real)} (hf:Legal f)
    (h:∀ x,G.Tiny (f x)) :
    ∃ b,G.Tiny b∧0<b ∧ ∀ x, |f x| ≤ b:=by
  obtain ⟨ε,p,t⟩:=G.exists_tiny
  by_cases e:Nonempty I
  · let g:=ipack fun x => |f x|
    have eg (x):g x = |f x| := ipack_apply (f:=fun k => |f k|) (legal_fun fun _ _ hx=>(legal_abs (α:=ℝ)).map (hf.map hx)) x
    have m x:G.Tiny (g x):=eg x ▸ (h x).abs
    obtain ⟨y,hy⟩:=nearMax_exists g p (mod_bdd (fun x=>(m x).mod))
    refine ⟨g y+ε,(m y).add t,by rw [eg];positivity,fun x => ?_⟩
    rw [← eg];exact hy _
  · exact ⟨ε,t,p,fun x=>(e ⟨x⟩).elim⟩
lemma Scale.res_near {x y ε:Hy ℝ} (hx:G.Mod x) (hy:G.Mod y)
    (hε:G.Tiny ε) (h:x≤y+ε):G.res x≤G.res y:=by
  apply (Scale.res_le_iff hx hy).mpr
  apply (AlmostLE.of_le h).trans
  apply AlmostEq.le
  unfold AlmostEq
  rw [add_sub_cancel_left]
  exact hε
lemma Legal.exists_max [Testable I] [Nonempty I] {f:I→G.R} (hf:Legal f) :
    ∃ y, ∀ x,f x≤f y:=by
  obtain ⟨f,h,rfl⟩:=hf.liftRes
  obtain ⟨ε,p,t⟩:=G.exists_tiny
  obtain ⟨y,hy⟩:=nearMax_exists f p (mod_bdd h)
  exact ⟨y,fun x=>Scale.res_near (h x) (h y) t (hy x)⟩
lemma Legal.exists_min [Testable I] [Nonempty I] {f:I→G.R} (hf:Legal f) :
    ∃ y, ∀ x,f y≤f x:=by
  simpa using Legal.exists_max (f:=fun x => -f x) (legal_fun fun _ _ hx=>Scale.legal_neg.map (hf.map hx))
variable {J:I→Obj.{v}} {f:∀ i,J i→G.R}
def curryISigma {I:Obj.{u}} {B:Arr I (fixed (Type v))} {C:Obj.{w}} (g:Arr (ISigma B) C) (k:I):Arr (B k) C :=
  Prog.read ((ρ:((ρ:((_:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(Type w)))×(Sigma ρ.1.2→ρ.2)))×(ρ.1.1.1.2)) (fun ρ=>ρ.1.1.1.2 ρ.2→ρ.1.1.2) (fun ρ=>fun y=>ρ.1.2 ⟨ρ.2,y⟩) (push _ _ I (push _ _ (Arr (ISigma B) C) (push _ _ (fixed (Type w)) (push _ _ (Arr I (fixed (Type v))) (push _ _ (fixed (Type u)) empty I) B) C) g) k) (Arr (B k) C) (by
    obtain ⟨j,aI,hI⟩:=exists_rep_hy I
    obtain ⟨r1,aA,hA⟩:=(rep_arr hI (rep_std j (Type v))).exists_rep B
    obtain ⟨r2,aC,hC⟩:=(rep_std r1.stage (Type w)).exists_rep C
    obtain ⟨r3,ag,hg⟩:=(rep_arr (rep_sigma ((hI.reidx r1).reidx r2) (hA.reidx r2)) hC).exists_rep g
    obtain ⟨r4,ak,hk⟩:=((((hI.reidx r1).reidx r2).reidx r3)).exists_rep k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r4.stage)) ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)) (((hA.reidx r2).reidx r3).reidx r4)) ((hC.reidx r3).reidx r4)) (hg.reidx r4)) hk) (rep_arr (rep_ieval ((((hI.reidx r1).reidx r2).reidx r3).reidx r4) (rep_std r4.stage (Type v)) (((hA.reidx r2).reidx r3).reidx r4) hk) ((hC.reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_curry {j:Stage}
    {I:Obj.{u}} {aI:(i:Sample)→Type u} (hI:Rep j I aI)
    {B:Arr I (fixed (Type v))} {aA:(i:Sample)→(aI i)→Type v} (hA:Rep j B aA)
    {C:Obj.{w}} {aC:(i:Sample)→Type w} (hC:Rep j C aC)
    {g:Arr (ISigma B) C} {ag:(i:Sample)→Sigma (aA i)→(aC i)} (hg:Rep j g ag)
    {k:I} {ak:(i:Sample)→(aI i)} (hk:Rep j k ak) :
    Rep j (curryISigma g k) (fun i=>fun y=>(ag i) ⟨(ak i),y⟩) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hI) hA) hC) hg) hk)
set_option maxHeartbeats 1500000 in
lemma legal_curry {B:Arr I (fixed (Type v))} {C:Obj.{w}} (g:Arr (ISigma B) C) :
    Legal (curryISigma g) :=
  legal_fun fun W k hk=>plot_read ((ρ:((ρ:((_:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(Type w)))×(Sigma ρ.1.2→ρ.2)))×(ρ.1.1.1.2)) (fun ρ=>ρ.1.1.1.2 ρ.2→ρ.1.1.2) (fun ρ=>fun y=>ρ.1.2 ⟨ρ.2,y⟩) (plot_push ((ρ:((_:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(Type w)))×(Sigma ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.1.2) (plot_push ((_:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×(Type w)) (fun ρ=>Sigma ρ.1.2→ρ.2) (plot_push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)) (fun ρ=>Type w) (plot_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (plot_push PUnit.{1} (fun ρ=>Type u) (legal_auto empty W) (legal_auto I W)) (legal_auto B W)) (legal_auto C W)) (legal_auto g W)) hk)
lemma eval_curry {B:Arr I (fixed (Type v))} {C:Obj.{w}} (g:Arr (ISigma B) C)
    (k:I) (y:B k):curryISigma g k y=g (ISigma.mk k y):=by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_arr hI (rep_std j (Type v))).exists_rep B
  obtain ⟨r2,aC,hC⟩:=(rep_std r1.stage (Type w)).exists_rep C
  obtain ⟨r3,ag,hg⟩:=(rep_arr (rep_sigma ((hI.reidx r1).reidx r2) (hA.reidx r2)) hC).exists_rep g
  obtain ⟨r4,ak,hk⟩:=((((hI.reidx r1).reidx r2).reidx r3)).exists_rep k
  have ha:=((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hb:=(((hA.reidx r2).reidx r3).reidx r4)
  have hc:=((hC.reidx r3).reidx r4)
  have hu:=hk
  have hf:=(hg.reidx r4)
  have he:=rep_curry ha hb hc hf hu
  obtain ⟨r,Y,hy⟩:=(rep_ieval ha (rep_std r4.stage (Type v)) hb hu).exists_rep y
  have ix:=ha.reidx r
  have ax:=hb.reidx r
  have cx:=hc.reidx r
  have kx:=hu.reidx r
  exact ((rep_ieval (rep_ieval ix (rep_std r.stage (Type v)) ax kx) cx (he.reidx r) hy).eq_iff
    (rep_ieval (rep_sigma ix ax) cx (hf.reidx r) (rep_smk ix ax kx hy))).mpr (Eventually.of_forall fun _=>rfl)
variable [Testable I] [∀ i,Testable (J i)]
lemma Legal.approxRes2 (hf:Legal f) (hJ:Legal J) :
    ∃ g:∀ i,Arr (J i) (fixed Real),Legal g ∧ ∀ i j,AlmostEq G.v (g i j) (f i j).val:=by
  obtain ⟨J,rfl⟩:=hJ.internal
  have l:Legal (fun p:ISigma J=>f (ISigma.fst p) (ISigma.snd p)):=by
    apply legal_fun
    intro W p hp
    have h:=plot_push ((ρ:(_:PUnit.{1})×Type u)×(ρ.2→Type v)) (fun ρ=>Sigma ρ.2)
      (legal_auto (push ((_:PUnit.{1})×Type u) (fun ρ=>ρ.2→Type v) (Arr I (fixed (Type v)))
        (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty I) J) W) hp
    exact (hf.map (plot_read ((ρ:(ρ:(_:PUnit.{1})×Type u)×(ρ.2→Type v))×Sigma ρ.2)
      (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.1) h)).app
      (plot_read ((ρ:(ρ:(_:PUnit.{1})×Type u)×(ρ.2→Type v))×Sigma ρ.2)
        (fun ρ=>ρ.1.2 ρ.2.1) (fun ρ=>ρ.2.2) h)
  obtain ⟨g,hg⟩:=l.approxRes
  refine ⟨curryISigma g,legal_curry g,fun i j => ?_⟩
  rw [eval_curry]
  simpa only [ISigma.apply_mk] using hg (ISigma.mk i j)
lemma Legal.liftRes2 (hf:Legal f) (hJ:Legal J) :
    ∃ g:∀ i,Arr (J i) (fixed Real),Legal g∧(∀ i j,G.Mod (g i j)) ∧
      f=fun i j=>G.res (g i j):=by
  obtain ⟨g,lg,h⟩:=hf.approxRes2 hJ
  exact ⟨g,lg,fun i j=>AlmostEq.bounded (h i j) (f i j).mod,
    funext fun i=>funext fun j=>(Scale.res_eq (h i j)).symm⟩
lemma tr_near {j:Stage} {K:Obj.{v}} {a:Sample→Type v} (hK:Rep j K a)
    {g:Arr K (fixed ℝ)} {u:∀ i,a i→ℝ} (hg:Rep j g u)
    {e:Hy ℝ} {b:Sample→ℝ} (he:Rep j e b) :
    Tr j (∃ y, ∀ x,g x≤g y+e) (fun i=>∃ y, ∀ x,u i x≤u i y+b i):=by
  apply tr_ex _ _ _ _ hK
  intro y s Y hy
  have hv:=pa (rep_ieval (hK.reidx s) (rep_std s.stage ℝ) (hg.reidx s) hy) (he.reidx s)
  apply tr_all _ _ _ _ (hK.reidx s)
  intro x t X hx
  exact ple (rep_ieval ((hK.reidx s).reidx t) (rep_std t.stage ℝ) ((hg.reidx s).reidx t) hx) (hv.reidx t)
def pickNear {K:Obj.{v}} (g:Arr K (fixed ℝ)) (e:Hy ℝ) (h:∃ y, ∀ x,g x≤g y+e):K :=
  Prog.read { ρ:((_:((ρ:((_:PUnit.{1})×(Type v)))×(ρ.2→ℝ)))×(ℝ)) // ∃ y, ∀ x,ρ.1.2 x≤ρ.1.2 y+ρ.2 } (fun ρ=>ρ.1.1.1.2) (fun ρ=>ρ.2.choose) (assumeProof ((_:((ρ:((_:PUnit.{1})×(Type v)))×(ρ.2→ℝ)))×(ℝ)) (fun ρ=>∃ y, ∀ x,ρ.1.2 x≤ρ.1.2 y+ρ.2) (∃ y, ∀ x,g x≤g y+e) (push _ _ (fixed ℝ) (push _ _ (Arr K (fixed ℝ)) (push _ _ (fixed (Type v)) empty K) g) e) h) K (by
    obtain ⟨j,aK,hK⟩:=exists_rep_hy K
    obtain ⟨r1,ag,hg⟩:=(rep_arr hK (rep_std j ℝ)).exists_rep g
    obtain ⟨r2,ae,he⟩:=(rep_std r1.stage ℝ).exists_rep e
    obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((tr_near ((hK.reidx r1).reidx r2) (hg.reidx r2) he).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_:((ρ:((_:PUnit.{1})×(Type v)))×(ρ.2→ℝ)))×(ℝ)) (fun ρ=>∃ y, ∀ x,ρ.1.2 x≤ρ.1.2 y+ρ.2) (∃ y, ∀ x,g x≤g y+e) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hK.reidx r1).reidx r2).reidx r3)) ((hg.reidx r2).reidx r3)) (he.reidx r3))) (((hK.reidx r1).reidx r2).reidx r3))
set_option maxHeartbeats 1500000 in
lemma rep_pick {j:Stage}
    {K:Obj.{v}} {aK:(i:Sample)→Type v} (hK:Rep j K aK)
    {g:Arr K (fixed ℝ)} {ag:(i:Sample)→(aK i)→ℝ} (hg:Rep j g ag)
    {e:Hy ℝ} {ae:(i:Sample)→ℝ} (he:Rep j e ae)
    (h:∃ y, ∀ x,g x≤g y+e) (ah:∀ i, ∃ y, ∀ x,(ag i) x≤(ag i) y+(ae i)) :
    Rep j (pickNear g e h) (fun i=>(ah i).choose) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_:((ρ:((_:PUnit.{1})×(Type v)))×(ρ.2→ℝ)))×(ℝ)) (fun ρ=>∃ y, ∀ x,ρ.1.2 x≤ρ.1.2 y+ρ.2) (∃ y, ∀ x,g x≤g y+e) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hK) hg) he))
lemma pickNear_spec {K:Obj.{v}} (g:Arr K (fixed ℝ)) (e:Hy ℝ)
    (h:∃ y, ∀ x,g x≤g y+e) (x:K):g x≤g (pickNear g e h)+e:=by
  obtain ⟨j,aK,hK⟩:=exists_rep_hy K
  obtain ⟨r1,ag,hg⟩:=(rep_arr hK (rep_std j ℝ)).exists_rep g
  obtain ⟨r2,ae,he⟩:=(rep_std r1.stage ℝ).exists_rep e
  obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((tr_near ((hK.reidx r1).reidx r2) (hg.reidx r2) he).mp h)
  have ht:=rep_pick (((hK.reidx r1).reidx r2).reidx r3) ((hg.reidx r2).reidx r3) (he.reidx r3) h ah
  have hk:=(((hK.reidx r1).reidx r2).reidx r3)
  have hu:=((hg.reidx r2).reidx r3)
  have m:=pa (rep_ieval hk (rep_std r3.stage ℝ) hu ht) (he.reidx r3)
  obtain ⟨s,X,hx⟩:=hk.exists_rep x
  exact (ple (rep_ieval (hk.reidx s) (rep_std s.stage ℝ) (hu.reidx s) hx) (m.reidx s)).mpr
    (Eventually.of_forall fun i=>(ah (s i)).choose_spec (X i))
lemma Legal.choose_max [∀ i,Nonempty (J i)] (hf:Legal f) (hJ:Legal J) :
    ∃ y:∀ i,J i,Legal y ∧ ∀ i x,f i x≤f i (y i):=by
  obtain ⟨g,lg,h,rfl⟩:=hf.liftRes2 hJ
  obtain ⟨ε,p,t⟩:=G.exists_tiny
  have e i:=nearMax_exists (g i) p (mod_bdd (h i))
  let y i:=pickNear (g i) ε (e i)
  refine ⟨y,?_,fun i x=>Scale.res_near (h i x) (h i (y i)) t (pickNear_spec ..)⟩
  apply legal_fun
  intro W k hk
  exact plot_read { ρ:((_:((ρ:((_:PUnit.{1})×(Type v)))×(ρ.2→ℝ)))×(ℝ)) // ∃ y, ∀ x,ρ.1.2 x≤ρ.1.2 y+ρ.2 } (fun ρ=>ρ.1.1.1.2) (fun ρ=>ρ.2.choose) (plot_assumeProof ((_:((ρ:((_:PUnit.{1})×(Type v)))×(ρ.2→ℝ)))×(ℝ)) (fun ρ=>∃ y, ∀ x,ρ.1.2 x≤ρ.1.2 y+ρ.2) (plot_push ((ρ:((_:PUnit.{1})×(Type v)))×(ρ.2→ℝ)) (fun ρ=>ℝ) (plot_push ((_:PUnit.{1})×(Type v)) (fun ρ=>ρ.2→ℝ) (plot_push PUnit.{1} (fun ρ=>Type v) (legal_auto empty W) (hJ.map hk)) (lg.map hk)) (legal_auto ε W)))
lemma Legal.choose_min [∀ i,Nonempty (J i)] (hf:Legal f) (hJ:Legal J) :
    ∃ y:∀ i,J i,Legal y ∧ ∀ i x,f i (y i)≤f i x:=by
  simpa using Legal.choose_max (f:=fun i j => -f i j)
    (legal_fun fun _ _ hi=>plot_fun fun _ r _ hj =>
      Scale.legal_neg.map ((hf.map (hi.reindex r)).app hj)) hJ
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter
open Classical
structure FMeasure (I:Type u) where
  eval:(I→ℝ)→ℝ
  eval_add (f g):eval (fun i=>f i+g i)=eval f+eval g
  eval_mul (a:ℝ) (f):eval (fun i=>a*f i)=a*eval f
  mono {f g}:(∀ i,f i≤g i)→eval f≤eval g
  finite_support:∃ s:Finset I, ∀ f g,(∀ i∈s,f i=g i)→eval f=eval g
variable {I:Type u} {J:Type v}
namespace FMeasure
section
variable (μ:FMeasure I)
def mass:=μ.eval (fun _=>1)
@[simp] theorem eval_one:μ.eval (fun _=>1)=μ.mass:=rfl
lemma eval_const (c:ℝ):μ.eval (fun _=>c)=μ.mass*c:=by
  rw [mul_comm]
  simpa using μ.eval_mul c (fun _=>1)
@[simp] theorem eval_zero:μ.eval (fun _=>0)=0:=by rw [eval_const,mul_zero]
lemma nonneg {f} (hf:∀ i,0≤f i):0≤μ.eval f :=
  μ.eval_zero ▸ μ.mono (f:=fun _=>0) hf
lemma mass_nonneg:0≤μ.mass:=μ.nonneg (fun _=>zero_le_one)
lemma eval_neg (f):μ.eval (fun i => -f i) = -μ.eval f:=by
  simpa using μ.eval_mul (-1) f
lemma eval_sub (f g):μ.eval (fun i=>f i - g i)=μ.eval f - μ.eval g:=by
  simp only [sub_eq_add_neg,eval_add,eval_neg]
lemma eval_sum (s:Finset J) (f:I→J→ℝ) :
    μ.eval (fun i => ∑ j∈s,f i j) = ∑ j∈s,μ.eval (fun i=>f i j):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s na ih=>simp [na,eval_add,ih]
def weight (i:I):=μ.eval fun x=>if i=x then 1 else 0
lemma weight_nonneg (i:I):0≤μ.weight i :=
  μ.nonneg (fun _=>by split;exact zero_le_one;exact le_rfl)
def supp:Finset I:=μ.finite_support.choose.filter (fun i=>μ.weight i≠0)
lemma mem_supp_iff {i}:i∈μ.supp↔μ.weight i≠0:=by
  rw [supp,Finset.mem_filter,and_iff_right_iff_imp]
  contrapose!
  intro h
  rw [weight,μ.finite_support.choose_spec _ (fun _=>0),eval_zero]
  intro j hj
  exact ite_eq_right (fun e:i=j=>h (e ▸ hj))
lemma mem_supp_iff_pos {i}:i∈μ.supp↔0<μ.weight i:=by
  rw [mem_supp_iff,(μ.weight_nonneg i).lt_iff_ne,ne_comm]
lemma spike (i:I) (c:ℝ) :
    μ.eval (fun x=>if i=x then c else 0)=μ.weight i*c:=by
  rw [mul_comm,weight, ← eval_mul]
  simp [mul_ite]
lemma eval_eq (f):μ.eval f = ∑ i∈μ.supp,μ.weight i*f i:=by
  let s:=μ.finite_support.choose
  suffices μ.eval f = ∑ i∈s,μ.weight i*f i by
    rw [this,supp,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _=>by split <;> simp_all only [not_not,zero_mul])
  simp_rw [← μ.spike]
  rw [← μ.eval_sum s (fun x i=>if i=x then f i else 0)]
  refine μ.finite_support.choose_spec _ _ ?_
  intro x hx
  simp [s,hx]
lemma eval_eq_of_subset {s:Finset I} (hs:μ.supp ⊆ s) (f) :
    μ.eval f = ∑ i∈s,μ.weight i*f i:=by
  rw [eval_eq]
  exact Finset.sum_subset hs fun i _ hi=>by
    rw [mem_supp_iff,not_not] at hi;rw [hi,zero_mul]
lemma mono_on {f g} (h:∀ i∈μ.supp,f i≤g i):μ.eval f≤μ.eval g:=by
  rw [eval_eq,eval_eq]
  exact Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))
lemma mono_on_strict {f g} (h:∀ i∈μ.supp,f i≤g i)
    (s:∃ i∈μ.supp,f i<g i):μ.eval f<μ.eval g:=by
  rw [eval_eq,eval_eq]
  obtain ⟨j,hj,v⟩:=s
  exact Finset.sum_lt_sum (fun i hi=>mul_le_mul_of_nonneg_left (h i hi) (μ.weight_nonneg i))
    ⟨j,hj,mul_lt_mul_of_pos_left v (μ.mem_supp_iff_pos.mp hj)⟩
lemma congr {f g} (h:∀ i∈μ.supp,f i=g i):μ.eval f=μ.eval g :=
  (μ.mono_on fun i hi=>(h i hi).le).antisymm (μ.mono_on fun i hi=>(h i hi).ge)
lemma supp_nonempty_iff:μ.supp.Nonempty↔0<μ.mass:=by
  constructor
  · rintro ⟨i,hi⟩
    rw [← μ.eval_zero, ← μ.eval_one]
    exact μ.mono_on_strict (fun _ _=>zero_le_one) ⟨i,hi,zero_lt_one⟩
  · intro h
    contrapose! h
    rw [mass,eval_eq,h]
    simp
lemma eval_comm (ν:FMeasure J) (f:I→J→ℝ) :
    μ.eval (fun i=>ν.eval (f i))=ν.eval (fun j=>μ.eval (fun i=>f i j)):=by
  simp_rw [μ.eval_eq,ν.eval_sum,ν.eval_mul]
lemma cs (f g:I→ℝ) :
    μ.eval (fun i=>f i*g i)^2 ≤
      μ.eval (fun i=>f i^2)*μ.eval (fun i=>g i^2):=by
  simp_rw [eval_eq]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _=>mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _=>mul_nonneg (μ.weight_nonneg i) (sq_nonneg _))
    (fun i _=>le_of_eq (by ring))
end
lemma ext {μ ν:FMeasure I} (h:μ.eval=ν.eval):μ=ν:=by
  cases μ
  cases ν
  congr
lemma eq_of_weight {μ ν:FMeasure I} (h:∀ i,μ.weight i=ν.weight i):μ=ν:=by
  have e:μ.supp=ν.supp:=Finset.ext fun i=>by simp only [mem_supp_iff,h]
  apply FMeasure.ext
  funext f
  rw [eval_eq,eval_eq,e]
  simp_rw [h]
def count (s:Finset I):FMeasure I where
  eval f := ∑ i∈s,f i
  eval_add _ _:=Finset.sum_add_distrib
  eval_mul _ _:=(Finset.mul_sum ..).symm
  mono h:=Finset.sum_le_sum (fun i _=>h i)
  finite_support:=⟨s,fun _ _=>Finset.sum_congr rfl⟩
@[simp] theorem eval_count (s:Finset I) (f) :
    (count s).eval f = ∑ i∈s,f i:=rfl
@[simp] theorem mass_count (s:Finset I):(count s).mass=s.card:=by simp [mass]
lemma weight_count (s:Finset I) (i:I) :
    (count s).weight i=if i∈s then 1 else 0:=by simp [weight]
@[simp] theorem supp_count (s:Finset I):(count s).supp=s:=by
  ext;simp [mem_supp_iff,weight_count]
def dirac (i:I):FMeasure I where
  eval f:=f i
  eval_add _ _:=rfl
  eval_mul _ _:=rfl
  mono h:=h i
  finite_support:=⟨{i},fun _ _ h=>h i (by simp)⟩
@[simp] theorem eval_dirac (i:I) (f):(dirac i).eval f=f i:=rfl
@[simp] theorem mass_dirac (i:I):(dirac i).mass=1:=rfl
def bind (μ:FMeasure I) (ν:I→FMeasure J):FMeasure J where
  eval f:=μ.eval (fun i=>(ν i).eval f)
  eval_add _ _:=by simp only [eval_add]
  eval_mul _ _:=by simp only [eval_mul]
  mono h:=μ.mono fun i=>(ν i).mono h
  finite_support :=
    ⟨μ.supp.biUnion fun i=>(ν i).supp,
     fun _ _ h=>μ.congr fun i hi=>(ν i).congr fun j hj =>
       h j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)⟩
@[simp] theorem eval_bind (μ:FMeasure I) (ν:I→FMeasure J) (f) :
    (μ.bind ν).eval f=μ.eval (fun i=>(ν i).eval f):=rfl
lemma weight_bind (μ:FMeasure I) (ν:I→FMeasure J) (j:J) :
    (μ.bind ν).weight j=μ.eval fun i=>(ν i).weight j:=rfl
@[simp] theorem mass_bind (μ:FMeasure I) (ν:I→FMeasure J) :
    (μ.bind ν).mass=μ.eval fun i=>(ν i).mass:=rfl
def map (μ:FMeasure I) (g:I→J):FMeasure J:=μ.bind fun i=>dirac (g i)
@[simp] theorem eval_map (μ:FMeasure I) (g:I→J) (f) :
    (μ.map g).eval f=μ.eval (fun i=>f (g i)):=rfl
@[simp] theorem mass_map (μ:FMeasure I) (g:I→J):(μ.map g).mass=μ.mass:=rfl
def prod (μ:FMeasure I) (ν:FMeasure J):FMeasure (I×J) :=
  μ.bind fun i=>ν.map (Prod.mk i)
@[simp] theorem eval_prod (μ:FMeasure I) (ν:FMeasure J) (f) :
    (μ.prod ν).eval f=μ.eval (fun i=>ν.eval (fun j=>f (i,j))):=rfl
@[simp] theorem mass_prod (μ:FMeasure I) (ν:FMeasure J) :
    (μ.prod ν).mass=μ.mass*ν.mass:=by simp [prod,eval_const]
def density (μ:FMeasure I) (w:I→ℝ) (h:∀ i∈μ.supp,0≤w i):FMeasure I where
  eval f:=μ.eval (fun i=>w i*f i)
  eval_add _ _:=by simp only [mul_add,eval_add]
  eval_mul _ _:=by rw [← eval_mul];exact congrArg _ (funext fun _=>mul_left_comm ..)
  mono k:=μ.mono_on fun i hi=>mul_le_mul_of_nonneg_left (k i) (h i hi)
  finite_support:=⟨μ.supp,fun _ _ e=>μ.congr fun i hi=>by rw [e i hi]⟩
@[simp] theorem eval_density (μ:FMeasure I) (w) (h) (f) :
    (μ.density w h).eval f=μ.eval (fun i=>w i*f i):=rfl
@[simp] theorem mass_density (μ:FMeasure I) (w) (h) :
    (μ.density w h).mass=μ.eval w:=by simp [mass]
lemma weight_density (μ:FMeasure I) (w) (h) (i) :
    (μ.density w h).weight i=μ.weight i*w i:=by
  rw [← spike,weight,eval_density]
  refine congrArg _ (funext fun j => ?_)
  by_cases e:i=j <;> simp [e]
end FMeasure
structure FProb (I:Type u) extends FMeasure I where
  mass_eq_one:toFMeasure.mass=1
def FMeasure.normalize (μ:FMeasure I) (h:0<μ.mass):FProb I where
  toFMeasure:=μ.density (fun _=>μ.mass⁻¹) (fun _ _=>(inv_pos.mpr h).le)
  mass_eq_one:=by rw [mass_density,eval_const,mul_inv_cancel₀ h.ne']
lemma FMeasure.eval_normalize (μ:FMeasure I) (h:0<μ.mass) (f) :
    (μ.normalize h).eval f=μ.eval f/μ.mass:=by
  rw [div_eq_inv_mul]
  exact μ.eval_mul _ _
namespace FProb
@[simp] theorem eval_const (P:FProb I) (c:ℝ) :
    P.eval (fun _=>c)=c:=by rw [FMeasure.eval_const,mass_eq_one,one_mul]
lemma supp_nonempty (P:FProb I):P.supp.Nonempty :=
  P.supp_nonempty_iff.mpr (by simp [FProb.mass_eq_one])
def dirac (i:I):FProb I:=⟨.dirac i,rfl⟩
def map (P:FProb I) (g:I→J):FProb J :=
  ⟨P.toFMeasure.map g,P.mass_eq_one⟩
def bind (P:FProb I) (Q:I→FProb J):FProb J :=
  ⟨P.toFMeasure.bind (fun i=>(Q i).toFMeasure),by simp [FProb.mass_eq_one]⟩
def prod (P:FProb I) (Q:FProb J):FProb (I×J) :=
  ⟨P.toFMeasure.prod Q.toFMeasure,by simp [FProb.mass_eq_one]⟩
def uniform (s:Finset I) (h:s.Nonempty):FProb I :=
  (FMeasure.count s).normalize <| by
    rw [FMeasure.mass_count]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr h)
lemma eval_uniform (s:Finset I) (h:s.Nonempty) (f) :
    (uniform s h).eval f=(∑ i∈s,f i)/s.card:=by
  rw [uniform,FMeasure.eval_normalize,FMeasure.eval_count,FMeasure.mass_count]
end FProb
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Function
def Z:=ℝ×ℝ
namespace Z
instance:NormedAddCommGroup Z:=inferInstanceAs (NormedAddCommGroup (ℝ×ℝ))
instance:NormedSpace ℝ Z:=inferInstanceAs (NormedSpace ℝ (ℝ×ℝ))
instance:NormedSpace ℚ Z:=inferInstanceAs (NormedSpace ℚ (ℝ×ℝ))
instance:IsAddTorsionFree Z:=inferInstanceAs (IsAddTorsionFree (ℝ×ℝ))
instance:Module.IsTorsionFree ℕ Z:=inferInstanceAs (Module.IsTorsionFree ℕ (ℝ×ℝ))
instance:Infinite Z:=inferInstanceAs (Infinite (ℝ×ℝ))
instance:ProperSpace Z:=inferInstanceAs (ProperSpace (ℝ×ℝ))
def coord:Z ≃ₗᵢ[ℝ] ℝ×ℝ :=
  LinearIsometryEquiv.refl _ _
def mk (u v:ℝ):Z:=(u,v)
def u:Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap
def v:Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap
@[simp] lemma u_mk (a b:ℝ):u (mk a b)=a:=rfl
@[simp] lemma v_mk (a b:ℝ):v (mk a b)=b:=rfl
@[simp] lemma mk_eta (z:Z):mk (u z) (v z)=z:=rfl
@[simp] lemma mk_zero:mk 0 0=0:=rfl
lemma ext {x y:Z} (hu:u x=u y) (hv:v x=v y):x=y :=
  Prod.ext hu hv
lemma norm_def (z:Z) : ‖z‖ = max ‖u z‖ ‖v z‖ := rfl
def frac (n:ℕ):Z →+ Z where
  toFun z:=(n:ℚ)⁻¹•z
  map_zero':=smul_zero _
  map_add':=smul_add _
@[simp] lemma nsmul_frac (n:ℕ) [NeZero n] (z):n•frac n z=z:=by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) z
@[simp] lemma frac_nsmul (n:ℕ) [NeZero n] (z):frac n (n•z)=z:=by
  rw [map_nsmul,nsmul_frac]
lemma frac_mul (n m:ℕ) (z):frac (n*m) z=frac n (frac m z):=by
  change ((n*m:ℕ):ℚ)⁻¹•z=(n:ℚ)⁻¹•(m:ℚ)⁻¹•z
  rw [Nat.cast_mul,mul_inv,mul_smul]
end Z
def Pt:=UnitAddCircle×UnitAddCircle
instance:NormedAddCommGroup Pt :=
  inferInstanceAs (NormedAddCommGroup (UnitAddCircle×UnitAddCircle))
namespace Pt
def coord:Pt ≃+ UnitAddCircle×UnitAddCircle :=
  AddEquiv.refl _
instance:CompactSpace Pt:=inferInstanceAs (CompactSpace (UnitAddCircle×UnitAddCircle))
instance:ConnectedSpace Pt:=inferInstanceAs (ConnectedSpace (UnitAddCircle×UnitAddCircle))
instance:DivisibleBy Pt ℤ:=inferInstanceAs (DivisibleBy (UnitAddCircle×UnitAddCircle) ℤ)
lemma norm_coord (x:Pt) : ‖coord x‖ = ‖x‖ := rfl
lemma norm_le (x:Pt) : ‖x‖ ≤ 1/2:=by
  have hh (a:UnitAddCircle) : ‖a‖ ≤ 1/2:=by
    simpa only [abs_one] using AddCircle.norm_le_half_period (x:=a) 1 one_ne_zero
  rw [← norm_coord,Prod.norm_def]
  exact max_le (hh _) (hh _)
end Pt
def pr:Z →+ Pt :=
  let q:ℝ →+ UnitAddCircle:=QuotientAddGroup.mk' _
  Pt.coord.symm.toAddMonoidHom.comp (q.prodMap q)
lemma coord_pr (z:Z):Pt.coord (pr z)=(↑(Z.u z), ↑(Z.v z)):=rfl
lemma norm_pr {z:Z} (hz : ‖z‖ ≤ 1/2) : ‖pr z‖ = ‖z‖ := by
  rw [Z.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hz
  rw [← Pt.norm_coord,coord_pr,Prod.norm_def,Z.norm_def]
  simp only [Real.norm_eq_abs]
  congr 1
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one];exact hz.1)
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one];exact hz.2)
lemma norm_pr_le (z:Z) : ‖pr z‖ ≤ ‖z‖ :=
  (le_total ‖z‖ _).elim (fun h↦(norm_pr h).le) ((pr z).norm_le.trans)
lemma continuous_pr:Continuous pr :=
  AddMonoidHomClass.continuous_of_bound pr 1 fun z↦by rw [one_mul];exact norm_pr_le z
lemma pr_eq_zero_iff (z:Z) :
    pr z=0 ↔ ∃ i j:ℤ,z=Z.mk i j:=by
  rw [← Pt.coord.injective.eq_iff,coord_pr,map_zero,Prod.ext_iff]
  simp only [Prod.fst_zero,Prod.snd_zero,AddCircle.coe_eq_zero_iff,zsmul_eq_mul,mul_one]
  constructor
  · rintro ⟨⟨i,h⟩,⟨j,e⟩⟩
    exact ⟨i,j,Z.ext h.symm e.symm⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
lemma half_lt_norm {z:Z} (hz:pr z=0) (hne:z≠0):1/2 < ‖z‖ :=
  lt_of_not_ge fun h↦hne <| norm_eq_zero.mp <| by rw [← norm_pr h,hz,norm_zero]
def Pt.up (x:Pt):Z :=
  let f:=AddCircle.equivIco (1:ℝ) (- (1/2))
  Z.mk (f (Pt.coord x).1) (f (Pt.coord x).2)
@[simp]
lemma pr_up (x:Pt):pr x.up=x :=
  Pt.coord.injective (Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco)
lemma pr_surjective:Surjective pr:=fun x↦⟨_,pr_up x⟩
@[simp]
lemma Pt.norm_up (x:Pt) : ‖x.up‖ = ‖x‖ := by
  have hf (y:UnitAddCircle) :
      ‖((AddCircle.equivIco (1:ℝ) (- (1/2)) y).val)‖ ≤ 1/2:=by
    let u:=AddCircle.equivIco (1:ℝ) (- (1/2)) y
    exact abs_le.mpr ⟨u.property.1,u.property.2.le.trans (by norm_num)⟩
  have hu : ‖x.up‖ ≤ 1/2:=by
    rw [Z.norm_def]
    exact max_le (hf _) (hf _)
  rw [← norm_pr hu,pr_up]
@[simp]
lemma Pt.up_zero:(0:Pt).up=0:=by rw [← norm_eq_zero,norm_up,norm_zero]
lemma isOpenMap_pr:IsOpenMap pr :=
  let hc:IsOpenMap ((↑):ℝ→UnitAddCircle):=QuotientAddGroup.isOpenMap_coe
  hc.prodMap hc
lemma isQuotientMap_pr:Topology.IsQuotientMap pr :=
  isOpenMap_pr.isQuotientMap continuous_pr pr_surjective
instance:DivisibleBy Pt ℕ:=AddGroup.divisibleByNatOfDivisibleByInt Pt
def grid (n:ℕ):AddSubgroup Pt:=(nsmulAddMonoidHom n).ker
abbrev Grid (n:ℕ) := ↥(grid n)
variable {n m:ℕ}
lemma mem_grid {x:Pt}:x∈grid n↔n•x=0:=Iff.rfl
lemma grid_mono (h:n ∣ m):grid n≤grid m:=by
  obtain ⟨k,rfl⟩:=h
  intro x hx
  rw [mem_grid,mul_comm,mul_smul,mem_grid.mp hx,smul_zero]
lemma one_le_norm {z:Z} (hz:pr z=0) (hne:z≠0):1 ≤ ‖z‖ := by
  obtain ⟨i,j,rfl⟩:=(pr_eq_zero_iff z).mp hz
  rw [Z.norm_def,le_max_iff,Z.u_mk,Z.v_mk]
  simp only [Real.norm_eq_abs]
  rcases ne_or_eq i 0 with hi|rfl
  · left;exact_mod_cast (Int.one_le_abs hi)
  · right
    have hj:j≠0:=by rintro rfl;exact hne (by simp)
    exact_mod_cast (Int.one_le_abs hj)
lemma norm_grid [NeZero n] {x:Pt} (hx:x∈grid n) (hne:x≠0) :
    1≤n * ‖x‖ := by
  have h:n•x.up≠0:=by
    apply smul_ne_zero (NeZero.ne n)
    rwa [← norm_pos_iff,Pt.norm_up,norm_pos_iff]
  rw [← Pt.norm_up, ← Real.norm_natCast, ← norm_smul,Nat.cast_smul_eq_nsmul]
  exact one_le_norm (by rw [map_nsmul,pr_up];exact hx) h
namespace Grid
def inc (h:n ∣ m):Grid n →+ Grid m:=AddSubgroup.inclusion (grid_mono h)
@[simp]
lemma coe_inc (h:n ∣ m) (x:Grid n):(inc h x:Pt)=x:=rfl
lemma val_killed (x:Grid n):n•(x:Pt)=0:=x.property
lemma killed (x:Grid n):n•x=0:=Subtype.ext x.val_killed
variable [NeZero n]
def pair:ZMod n×ZMod n →+ Grid n :=
  let q:ZMod n×ZMod n →+ Pt :=
    Pt.coord.symm.toAddMonoidHom.comp (ZMod.toAddCircle.prodMap ZMod.toAddCircle)
  q.codRestrict (grid n) fun (x,y)↦by
    rw [mem_grid, ← map_nsmul,Prod.smul_mk]
    have hh (z:ZMod n):n•z=0:=by rw [nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
    rw [hh,hh]
    exact map_zero q
lemma coord_pair (x:ZMod n×ZMod n) :
    Pt.coord (pair x)=(ZMod.toAddCircle x.1,ZMod.toAddCircle x.2):=rfl
lemma pair_intCast (i j:ℤ) :
    (pair ((i:ZMod n),j):Pt)=pr (Z.mk (i/(n:ℝ)) (j/(n:ℝ))):=by
  apply Pt.coord.injective
  rw [coord_pair,coord_pr,Z.u_mk,Z.v_mk]
  simp only [ZMod.toAddCircle_intCast]
lemma pair_bijective:Bijective (pair (n:=n)):=by
  constructor
  · intro x y h
    replace h:=congrArg (fun z:Grid n↦Pt.coord z) h
    simp only [coord_pair,Prod.mk.injEq,(ZMod.toAddCircle_injective n).eq_iff] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩:=pr_surjective x
    rw [mem_grid, ← map_nsmul,pr_eq_zero_iff] at hx
    obtain ⟨i,j,h⟩:=hx
    refine ⟨(i,j),Subtype.ext ?_⟩
    rw [pair_intCast]
    change _=pr z
    apply congrArg pr
    rw [← smul_right_inj (NeZero.ne n),h]
    have hn:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne n)
    apply Z.ext <;> simp <;> field_simp
def ofPair:ZMod n×ZMod n ≃+ Grid n:=AddEquiv.ofBijective pair pair_bijective
instance:Fintype (Grid n):=Fintype.ofEquiv _ ofPair.toEquiv
lemma card:Fintype.card (Grid n)=n^2:=by
  rw [← Fintype.card_congr (ofPair (n:=n)).toEquiv,Fintype.card_prod,ZMod.card,sq]
end Grid
lemma period (i j:ℤ):pr (Z.mk i j)=0 :=
  (pr_eq_zero_iff _).mpr ⟨_,_,rfl⟩
lemma exists_order (n:ℕ) (hn:0<n):∃ x:Pt,addOrderOf x=n:=by
  refine ⟨Pt.coord.symm (↑((1:ℝ)/n),0), ?_⟩
  rw [AddEquiv.addOrderOf_eq,Prod.addOrderOf_mk,AddCircle.addOrderOf_period_div hn,
    addOrderOf_zero,Nat.lcm_one_right]
instance:Infinite Pt:=by
  choose f hf using fun n:ℕ↦exists_order (n+1) (Nat.succ_pos _)
  refine Infinite.of_injective f fun {a b} h ↦ ?_
  exact Nat.succ.inj ((hf a).symm.trans (h ▸ hf b))
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
open WeierstrassCurve
variable {F:Type*} [Field F] {E:WeierstrassCurve F}
def Pt (E:WeierstrassCurve F):=E.toAffine.Point
namespace Pt
open Affine
open scoped Classical in
instance:AddCommGroup (Pt E):=inferInstanceAs (AddCommGroup E.toAffine.Point)
def x:Pt E→F
  | Point.zero=>0
  | Point.some u _ _=>u
def y:Pt E→F
  | Point.zero=>0
  | Point.some _ v _=>v
@[simp] lemma x_zero:(0:Pt E).x=0:=rfl
@[simp] lemma y_zero:(0:Pt E).y=0:=rfl
variable {u v:F} {P Q:Pt E}
def ofNS (h:E.toAffine.Nonsingular u v):Pt E :=
  Point.some u v h
@[simp] lemma x_ofNS (h:E.toAffine.Nonsingular u v):(ofNS h).x=u:=rfl
@[simp] lemma y_ofNS (h:E.toAffine.Nonsingular u v):(ofNS h).y=v:=rfl
@[simp] lemma ofNS_ne (h:E.toAffine.Nonsingular u v):ofNS h≠0:=Point.some_ne_zero h
lemma ns (hp:P≠0):E.toAffine.Nonsingular P.x P.y:=by
  rcases P with _ | ⟨_,_,h⟩
  · exact (hp rfl).elim
  · exact h
lemma ofNS_ns (hp:P≠0):ofNS (ns hp)=P:=by
  cases P
  · exact (hp rfl).elim
  · rfl
lemma eqn (hp:P≠0) :
    P.y^2+E.a₁*P.x*P.y+E.a₃*P.y=P.x^3+E.a₂*P.x^2+E.a₄*P.x+E.a₆ :=
  (equation_iff ..).mp (ns hp).1
section
variable (E) [E.IsElliptic]
def mk (u v:F)
    (h:v^2+E.a₁*u*v+E.a₃*v=u^3+E.a₂*u^2+E.a₄*u+E.a₆):Pt E :=
  ofNS (equation_iff_nonsingular.mp ((equation_iff ..).mpr h))
variable (u v) (h:v^2+E.a₁*u*v+E.a₃*v=u^3+E.a₂*u^2+E.a₄*u+E.a₆)
@[simp] lemma mk_ne:mk E u v h≠0:=ofNS_ne _
@[simp] lemma x_mk:(mk E u v h).x=u:=rfl
@[simp] lemma y_mk:(mk E u v h).y=v:=rfl
end
lemma eq_of_xy (hp:P≠0) (hq:Q≠0) (hx:P.x=Q.x) (hy:P.y=Q.y):P=Q:=by
  rw [← ofNS_ns hp, ← ofNS_ns hq]
  change Point.some _ _ (ns hp)=Point.some _ _ (ns hq)
  rw [Point.some.injEq]
  exact ⟨hx,hy⟩
lemma ext (hz:P=0↔Q=0) (hx:P.x=Q.x) (hy:P.y=Q.y):P=Q:=by
  by_cases hp:P=0
  · exact hp.trans (hz.mp hp).symm
  exact eq_of_xy hp (hz.not.mp hp) hx hy
lemma x_eq_iff (hp:P≠0) (hq:Q≠0):P.x=Q.x↔P=Q∨P = -Q:=by
  rw [← ofNS_ns hp, ← ofNS_ns hq]
  exact Point.X_eq_iff
@[simp] lemma x_neg (P:Pt E):(-P).x=P.x:=by cases P <;> rfl
lemma y_neg (hp:P≠0):(-P).y = -P.y - E.a₁*P.x - E.a₃:=by
  rw [← ofNS_ns hp];rfl
lemma add_eq_zero_iff (hp:P≠0) (hq:Q≠0) :
    P+Q=0↔P.x=Q.x∧P.y = -Q.y - E.a₁*Q.x - E.a₃:=by
  rw [add_eq_zero_iff_eq_neg, ← y_neg hq, ← x_neg Q]
  exact ⟨fun h=>⟨congrArg x h,congrArg y h⟩,
    fun h=>eq_of_xy hp (neg_ne_zero.mpr hq) h.1 h.2⟩
def dx (P:Pt E):F:=3*P.x^2+2*E.a₂*P.x+E.a₄ - E.a₁*P.y
def dy (P:Pt E):F:=2*P.y+E.a₁*P.x+E.a₃
lemma gradient (hp:P≠0):P.dx≠0∨P.dy≠0:=by
  rcases ((nonsingular_iff' ..).mp (ns hp)).2 with h | h
  · exact .inl (sub_ne_zero.mpr (sub_ne_zero.mp h).symm)
  · exact .inr h
lemma dy_eq_sub (hp:P≠0):P.dy=P.y - (-P).y:=by rw [dy,y_neg hp];ring
lemma dy_eq_zero_iff (hp:P≠0):P.dy=0↔P+P=0:=by
  rw [dy_eq_sub hp,sub_eq_zero,y_neg hp,add_eq_zero_iff hp hp,and_iff_right rfl]
structure Chord (P Q:Pt E) (m:F):Prop where
  left:P≠0
  right:Q≠0
  through:m*(P.x - Q.x)=P.y - Q.y
  cross:m*(P.y+Q.y+E.a₁*P.x+E.a₃) =
    P.x^2+P.x*Q.x+Q.x^2+E.a₂*(P.x+Q.x)+E.a₄ - E.a₁*Q.y
namespace Chord
variable {m n:F}
lemma secant (hp:P≠0) (hq:Q≠0) (hne:P.x≠Q.x)
    (hm:m*(P.x - Q.x)=P.y - Q.y):Chord P Q m:=by
  refine ⟨hp,hq,hm,mul_right_cancel₀ (sub_ne_zero.mpr hne) ?_⟩
  rw [mul_right_comm,hm]
  linear_combination eqn hp - eqn hq
lemma tangent_iff (hp:P≠0):Chord P P m↔m*P.dy=P.dx:=by
  unfold dx dy
  refine ⟨fun h => ?_,fun ht=>⟨hp,hp,by simp,?_⟩⟩
  · linear_combination h.cross
  · linear_combination ht
lemma tangent (hp:P≠0) (ht:m*P.dy=P.dx):Chord P P m :=
  (tangent_iff hp).mpr ht
lemma tangent_eq (h:Chord P P m):m*P.dy=P.dx :=
  (tangent_iff h.left).mp h
lemma eq_of_x (h:Chord P Q m) (hx:P.x=Q.x):P=Q :=
  eq_of_xy h.left h.right hx (sub_eq_zero.mp (by rw [← h.through,hx,sub_self,mul_zero]))
lemma ne (h:Chord P Q m):P+Q≠0:=by
  intro hz
  obtain rfl:=h.eq_of_x ((add_eq_zero_iff h.left h.right).mp hz).1
  have hy:=(dy_eq_zero_iff h.left).mpr hz
  apply (gradient h.left).elim
  · intro hx;apply hx;rw [← h.tangent_eq,hy,mul_zero]
  · exact fun h=>h hy
lemma unique (h:Chord P Q m) (h':Chord P Q n):m=n:=by
  by_cases hx:P.x=Q.x
  · obtain rfl:=h.eq_of_x hx
    exact mul_right_cancel₀ ((dy_eq_zero_iff h.left).not.mpr h.ne)
      (h.tangent_eq.trans h'.tangent_eq.symm)
  · exact mul_right_cancel₀ (sub_ne_zero.mpr hx) (h.through.trans h'.through.symm)
lemma symm (h:Chord P Q m):Chord Q P m:=by
  refine ⟨h.right,h.left,?_,?_⟩
  · linear_combination -h.through
  · linear_combination h.cross - E.a₁*h.through
end Chord
open scoped Classical in
def slope (P Q:Pt E):F:=E.toAffine.slope P.x Q.x P.y Q.y
private lemma not_opp (hp:P≠0) (hq:Q≠0) (ha:P+Q≠0) :
    ¬(P.x=Q.x∧P.y=E.toAffine.negY Q.x Q.y) :=
  (add_eq_zero_iff hp hq).not.mp ha
lemma chord (hp:P≠0) (hq:Q≠0) (ha:P+Q≠0):Chord P Q (slope P Q):=by
  classical
  unfold slope
  by_cases hx:P.x=Q.x
  · obtain rfl:=((x_eq_iff hp hq).mp hx).resolve_right
      (add_eq_zero_iff_eq_neg.not.mp ha)
    apply Chord.tangent hp
    have hy:P.y≠E.toAffine.negY P.x P.y:=fun h=>not_opp hp hq ha ⟨rfl,h⟩
    rw [slope_of_Y_ne rfl hy,dy_eq_sub hp,y_neg hp]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
  · apply Chord.secant hp hq hx
    rw [slope_of_X_ne hx]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
lemma exists_chord (hp:P≠0) (hq:Q≠0) (ha:P+Q≠0) :
    ∃ m,Chord P Q m:=⟨_,chord hp hq ha⟩
open scoped Classical in
private lemma add_def (hp:P≠0) (hq:Q≠0) (ha:P+Q≠0) :
    P+Q=ofNS (nonsingular_add (ns hp) (ns hq) (not_opp hp hq ha)):=by
  calc P+Q=ofNS (ns hp)+ofNS (ns hq):=by rw [ofNS_ns hp,ofNS_ns hq]
       _=ofNS (nonsingular_add (ns hp) (ns hq) (not_opp hp hq ha)):=Point.add_some (not_opp hp hq ha)
namespace Chord
variable {m:F}
lemma eq_slope (h:Chord P Q m):m=slope P Q :=
  h.unique (chord h.left h.right h.ne)
lemma x_add (h:Chord P Q m) :
    (P+Q).x=m^2+E.a₁*m - E.a₂ - P.x - Q.x:=by
  rw [h.eq_slope,add_def h.left h.right h.ne]
  rfl
lemma y_add (h:Chord P Q m) :
    (P+Q).y = -(m*((P+Q).x - P.x)+P.y) - E.a₁*(P+Q).x - E.a₃:=by
  rw [h.eq_slope,add_def h.left h.right h.ne]
  rfl
lemma third (h:Chord P Q m):(-(P+Q)).y=m*((P+Q).x - P.x)+P.y:=by
  rw [y_neg h.ne,h.y_add];ring
lemma derivative (h:Chord P Q m) :
    (P.x-Q.x)*(P.x-(P+Q).x)=P.dx - m*P.dy:=by
  rw [dx,dy,h.x_add]
  linear_combination h.cross - (m+E.a₁)*h.through
end Chord
instance [Finite F]:Finite (Pt E) :=
  Finite.of_equiv (Option {xy:F×F // E.toAffine.Nonsingular xy.1 xy.2})
    E.toAffine.nonsingularPointEquiv.symm
end Pt
end OAI.NumberTheory.RankCircuits.XL.Reef
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair
variable {f g:ℂ→ℂ} {x y z:ℂ} {L M:PeriodPair}
def ExtHol (f:ℂ→ℂ) (x:ℂ):Prop :=
  ∃ g,AnalyticAt ℂ g x∧f =ᶠ[𝓝[≠] x] g
def fill (f:ℂ→ℂ) (x:ℂ):ℂ :=
  limUnder (𝓝[≠] x) f
lemma fill_of_eq (hg:ContinuousAt g x) (h:f =ᶠ[𝓝[≠] x] g) :
    fill f x=g x :=
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm).limUnder_eq
lemma fill_apply (h:ContinuousAt f x):fill f x=f x :=
  fill_of_eq h .rfl
namespace ExtHol
lemma analytic (h:AnalyticAt ℂ f x):ExtHol f x:=⟨_,h, .rfl⟩
lemma congr (hf:ExtHol f x) (h:f =ᶠ[𝓝[≠] x] g):ExtHol g x :=
  let ⟨_,ha,he⟩:=hf;⟨_,ha,h.symm.trans he⟩
lemma fill_eq (hf:ExtHol f x):fill f =ᶠ[𝓝[≠] x] f:=by
  obtain ⟨g,hg,e⟩:=hf
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr e,e,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y ey hy hay
  rw [hy]
  exact fill_of_eq hay.continuousAt (ey.filter_mono nhdsWithin_le_nhds)
lemma hol (hf:ExtHol f x):AnalyticAt ℂ (fill f) x:=by
  obtain ⟨g,hg,e⟩:=id hf
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hf.fill_eq.trans e)
    (fill_of_eq hg.continuousAt e)).symm
lemma add (hf:ExtHol f x) (hg:ExtHol g x):ExtHol (fun t=>f t+g t) x :=
  ⟨_,hf.hol.add hg.hol,hf.fill_eq.symm.add hg.fill_eq.symm⟩
lemma sub (hf:ExtHol f x) (hg:ExtHol g x):ExtHol (fun t=>f t - g t) x :=
  ⟨_,hf.hol.sub hg.hol,hf.fill_eq.symm.sub hg.fill_eq.symm⟩
lemma mul (hf:ExtHol f x) (hg:ExtHol g x):ExtHol (fun t=>f t*g t) x :=
  ⟨_,hf.hol.mul hg.hol,hf.fill_eq.symm.mul hg.fill_eq.symm⟩
lemma comp (hf:ExtHol f (g x)) (hg:AnalyticAt ℂ g x)
    (h:Tendsto g (𝓝[≠] x) (𝓝[≠] g x)) :
    ExtHol (fun t=>f (g t)) x :=
  ⟨_,hf.hol.comp hg,hf.fill_eq.symm.comp_tendsto h⟩
end ExtHol
lemma punct_inj (hf:ContinuousAt f x) (hi:Function.Injective f) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) :=
  hf.continuousWithinAt.tendsto_nhdsWithin fun _ h=>hi.ne h
lemma punct_add (x y:ℂ):Tendsto (· + y) (𝓝[≠] x) (𝓝[≠] (x+y)) :=
  punct_inj (by fun_prop) (add_left_injective y)
lemma punct_sub (x y:ℂ):Tendsto (· - y) (𝓝[≠] x) (𝓝[≠] (x-y)) :=
  punct_add x (-y)
def Per (f:ℂ→ℂ) (z:ℂ):Prop :=
  ∀ x,(fun y=>f (y+z)) =ᶠ[𝓝[≠] x] f
namespace Per
lemma of_periodic (h:Function.Periodic f z):Per f z:=fun _ => .of_forall h
lemma add (hx:Per f x) (hy:Per f y):Per f (x+y):=by
  intro t
  simp_rw [← add_assoc]
  exact ((hy _).comp_tendsto (punct_add t x)).trans (hx t)
lemma neg (hz:Per f z):Per f (-z):=by
  intro t
  filter_upwards [(punct_add t (-z)).eventually (hz _)] with u hu
  simpa using hu.symm
lemma lattice (h₁:Per f L.ω₁) (h₂:Per f L.ω₂) {w} (hw:w∈L.lattice):Per f w :=
        let S:AddSubgroup ℂ:={
          carrier:={w | Per f w}
          zero_mem':=of_periodic (by simp [Function.Periodic]),add_mem':=add
          neg_mem':=neg
        }
        have h:L.lattice≤S.toIntSubmodule :=
          Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁,h₂⟩)
        h hw
lemma translate (h:Per f z) (hx:ExtHol f (x+z)):ExtHol f x :=
  (hx.comp (g:=(· + z)) (by fun_prop) (punct_add x z)).congr (h x)
lemma fill_periodic (h:Per f z) (hf:∀ x,ExtHol f x):Function.Periodic (fill f) z :=
  fun t=>(fill_of_eq ((hf _).hol.continuousAt.comp (by fun_prop))
    ((h t).symm.trans ((hf _).fill_eq.symm.comp_tendsto (punct_add t z)))).symm
end Per
lemma elliptic_const (L:PeriodPair) (h₁:Per f L.ω₁) (h₂:Per f L.ω₂)
    (hf:∀ x,ExtHol f x) (x y):fill f x=fill f y:=by
  have hd:Differentiable ℂ (fill f):=fun z=>(hf z).hol.differentiableAt
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous fun t _ hz =>
      (Per.lattice h₁ h₂ hz).fill_periodic hf t).isBounded x y
lemma ext_lattice (h₁:Per f L.ω₁) (h₂:Per f L.ω₂) (h0:ExtHol f 0)
    (h:∀ x,x∉L.lattice→ExtHol f x) (x):ExtHol f x:=by
  by_cases hx:x∈L.lattice
  · exact (Per.lattice h₁ h₂ hx).neg.translate (by simpa using h0)
  · exact h x hx
lemma off_lat (h:x∉L.lattice):∀ᶠ t in 𝓝 x,t∉L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds h
lemma punct_off (L:PeriodPair) (x:ℂ):∀ᶠ t in 𝓝[≠] x,t∉L.lattice:=by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with y hy hne hmem
  exact hy ⟨hmem,hne⟩
lemma ana_X (h:x∉L.lattice):AnalyticAt ℂ ℘[L] x :=
  L.analyticOnNhd_weierstrassP x h
lemma ana_Y (h:x∉L.lattice):AnalyticAt ℂ ℘'[L] x :=
  L.analyticOnNhd_derivWeierstrassP x h
lemma deriv_X (h:x∉L.lattice):HasDerivAt ℘[L] (℘'[L] x) x:=by
  simpa using (ana_X h).differentiableAt.hasDerivAt
lemma expand_X (L:PeriodPair) (z:ℂ) : ℘[L] z=L.weierstrassPExcept 0 z+1/z^2:=by
  simpa using (L.weierstrassPExcept_add 0 z).symm
lemma expand_Y (L:PeriodPair) (z:ℂ) : ℘'[L] z=L.derivWeierstrassPExcept 0 z - 2/z^3:=by
  simpa using (L.derivWeierstrassPExcept_sub 0 z).symm
lemma per_X (h:z∈L.lattice):Function.Periodic ℘[L] z :=
  L.periodic_weierstrassP ⟨_,h⟩
lemma per_Y (h:z∈L.lattice):Function.Periodic ℘'[L] z :=
  L.periodic_derivWeierstrassP ⟨_,h⟩
lemma meromorphic_id (hf:Meromorphic f) (hg:Meromorphic g)
    (h:f =ᶠ[𝓝[≠] x] g) (z):f =ᶠ[𝓝[≠] z] g:=by
  rw [eventuallyEq_iff_sub] at h ⊢
  have h:=(meromorphicOrderAt_eq_top_iff (f:=f - g)).mpr h
  exact (meromorphicOrderAt_eq_top_iff (f:=f - g)).mp <|
    not_not.mp fun hn=>(hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ x) hn h
lemma pole_X (h:x∈L.lattice):¬ ExtHol ℘[L] x:=by
  rintro ⟨g,hg,e⟩
  have:0 ≤ meromorphicOrderAt ℘[L] x:=by
    rw [meromorphicOrderAt_congr e]
    exact hg.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP x h] at this
  exact (by decide:¬ (0:WithTop ℤ) ≤ -2) this
set_option maxHeartbeats 800000 in
lemma surj_X (L:PeriodPair) (c:ℂ):∃ z,z∉L.lattice ∧ ℘[L] z=c:=by
  by_contra! h
  let f z:=1/(℘[L] z - c)
  have hp z (hz:z∈L.lattice):Per f z :=
    .of_periodic fun t=>by simp only [f,per_X hz t]
  have h₁:=hp _ L.ω₁_mem_lattice
  have h₂:=hp _ L.ω₂_mem_lattice
  have hf z (hz:z∉L.lattice):AnalyticAt ℂ f z :=
    analyticAt_const.div ((ana_X hz).sub analyticAt_const) (sub_ne_zero.mpr (h z hz))
  let g z:=z^2/(1+z^2*(L.weierstrassPExcept 0 z - c))
  have hg:AnalyticAt ℂ g 0:=by
    unfold g
    have:=L.analyticAt_weierstrassPExcept 0
    fun_prop (disch:=simp)
  have e:f =ᶠ[𝓝[≠] 0] g:=by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z≠0 at hz
    have he:1+z^2*(L.weierstrassPExcept 0 z - c)=z^2*(℘[L] z - c):=by
      rw [expand_X];field_simp;ring
    rw [show f z=1/(℘[L] z - c) from rfl,
      ← mul_div_mul_left _ _ (pow_ne_zero 2 hz), ← he,mul_one]
  obtain ⟨z,hz⟩:=(punct_off L 0).exists
  have he:=elliptic_const L h₁ h₂
    (ext_lattice (L:=L) h₁ h₂ ⟨g,hg,e⟩ fun t ht => .analytic (hf t ht)) z 0
  rw [fill_of_eq hg.continuousAt e,fill_apply (hf z hz).continuousAt] at he
  simp [f,g,sub_ne_zero.mpr (h z hz)] at he
lemma cubic_surj (L:PeriodPair) (h:y^2=4*x^3 - L.g₂*x - L.g₃) :
    ∃ z,z∉L.lattice ∧ ℘[L] z=x ∧ ℘'[L] z=y:=by
  obtain ⟨z,hz,rfl⟩:=surj_X L x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((L.derivWeierstrassP_sq z hz).trans h.symm)
      with he | he
  · exact ⟨z,hz,rfl,he⟩
  · exact ⟨-z,by simpa,L.weierstrassP_neg z,by rw [derivWeierstrassP_neg,he,neg_neg]⟩
lemma punct_Y (L:PeriodPair) (x:ℂ):∀ᶠ t in 𝓝[≠] x, ℘'[L] t≠0:=by
  refine (L.meromorphic_derivWeierstrassP x).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have hc c:0=4*c^3 - L.g₂*c - L.g₃:=by
    obtain ⟨z,hz,rfl⟩:=surj_X L c
    rw [← L.derivWeierstrassP_sq z hz, ← fill_apply (ana_Y hz).continuousAt]
    have e:=meromorphic_id L.meromorphic_derivWeierstrassP
      (hg:=show Meromorphic (fun _=>(0:ℂ)) from fun _=>analyticAt_const.meromorphicAt) h z
    rw [fill_of_eq continuousAt_const e];norm_num
  have:(0:ℂ)=24:=by linear_combination hc 2 - 2*hc 1+hc 0
  norm_num at this
lemma deriv_Y (h:x∉L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] x^2 - L.g₂/2) x:=by
  suffices e:deriv ℘'[L] x=6 * ℘[L] x^2 - L.g₂/2 by
    rw [← e]
    exact (ana_Y h).differentiableAt.hasDerivAt
  rw [← fill_apply (ana_Y h).deriv.continuousAt]
  refine fill_of_eq (g:=fun z=>6 * ℘[L] z^2 - L.g₂/2) ?_ ?_
  · have:=(ana_X h).continuousAt;fun_prop
  filter_upwards [punct_off L x,punct_Y L x] with z hz hn
  have dx:=deriv_X hz
  have hc:=(((dx.pow 3).const_mul 4).sub (dx.const_mul L.g₂)).sub_const L.g₃
  have e:=((ana_Y hz).differentiableAt.hasDerivAt.pow 2).unique
    (hc.congr_of_eventuallyEq ((off_lat hz).mono (fun t ht=>L.derivWeierstrassP_sq t ht)))
  norm_num at e
  apply mul_left_cancel₀ hn
  linear_combination e/2
private lemma linear_ode {h:ℂ→ℂ} (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x)
    (hh:AnalyticAt ℂ h x) (ef:f x=0) (eg:g x=0)
    (hd:∀ᶠ t in 𝓝 x,HasDerivAt f (g t) t∧HasDerivAt g (f t*h t) t) :
    f =ᶠ[𝓝 x] 0:=by
  have df:deriv f =ᶠ[𝓝 x] g:=hd.mono fun _ ht=>ht.1.deriv
  have dg:deriv g =ᶠ[𝓝 x] f*h:=hd.mono fun _ ht=>ht.2.deriv
  have af:=hf.analyticOrderAt_deriv_add_one
  have ag:=hg.analyticOrderAt_deriv_add_one
  simp only [ef,eg,sub_zero] at af ag
  rw [analyticOrderAt_congr df] at af
  rw [analyticOrderAt_congr dg,analyticOrderAt_mul hf hh] at ag
  have e:analyticOrderAt f x+(analyticOrderAt h x+1+1) =
      analyticOrderAt f x+0:=by rw [← add_assoc, ← add_assoc,ag,af,add_zero]
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have:=ENat.add_right_injective_of_ne_top hn e
  simp at this
private lemma compare_lat (he:L.g₂=M.g₂) (hx:x∉L.lattice) (hy:y∉M.lattice)
    (e : ℘[L] x = ℘[M] y) (d : ℘'[L] x = ℘'[M] y)
    (hz:z∈L.lattice):z+(y-x)∈M.lattice:=by
  obtain ⟨a,rfl⟩:∃ a,y=x+a:=⟨y-x,by abel⟩
  rw [add_sub_cancel_left]
  have add (t:ℂ):AnalyticAt ℂ (· + a) t:=by fun_prop
  have eq : ℘[L] =ᶠ[𝓝 x] fun t => ℘[M] (t+a):=by
    rw [eventuallyEq_iff_sub]
    have h:=(ana_X hy).fun_comp (f:=(· + a)) (add x)
    refine linear_ode ((ana_X hx).sub h)
      ((ana_Y hx).sub ((ana_Y hy).fun_comp (f:=(· + a)) (add x)))
      (((ana_X hx).add h).mul (analyticAt_const (v:=(6:ℂ))))
      (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) ?_
    filter_upwards [off_lat hx,(add x).continuousAt.eventually (off_lat hy)] with t ht ha
    refine ⟨(deriv_X ht).sub ((deriv_X ha).comp_add_const t a), ?_⟩
    convert! (deriv_Y ht).sub ((deriv_Y ha).comp_add_const t a) using 1
    simp [he]
    ring
  have hm:Meromorphic (fun t => ℘[M] (t+a)) :=
    fun _=>(M.meromorphic_weierstrassP _).comp_analyticAt (add _)
  by_contra hn
  exact pole_X hz ⟨_,(ana_X hn).fun_comp (f:=(· + a)) (add z),
    meromorphic_id L.meromorphic_weierstrassP hm (eq.filter_mono nhdsWithin_le_nhds) z⟩
lemma lattice_ext (he:L.g₂=M.g₂) (hd:L.g₃=M.g₃):L.lattice=M.lattice:=by
  suffices ∀ {L M:PeriodPair},L.g₂=M.g₂→L.g₃=M.g₃→L.lattice≤M.lattice from
    le_antisymm (this he hd) (this he.symm hd.symm)
  intro L M he hd z hz
  obtain ⟨x,hx⟩:=(punct_off L 0).exists
  have h:=L.derivWeierstrassP_sq _ hx
  rw [he,hd] at h
  obtain ⟨y,hy,e,d⟩:=cubic_surj M h
  simpa using M.lattice.sub_mem (compare_lat he hx hy e.symm d.symm hz)
    (compare_lat he hx hy e.symm d.symm L.lattice.zero_mem)
lemma cubic_inj (hx:x∉L.lattice) (hy:y∉L.lattice)
    (e : ℘[L] x = ℘[L] y) (d : ℘'[L] x = ℘'[L] y) :
    x - y∈L.lattice:=by
  simpa using compare_lat rfl hy hx e.symm d.symm L.lattice.zero_mem
lemma X_eq (h:x-y∈L.lattice) : ℘[L] x = ℘[L] y:=by
  simpa using (per_X h).sub_eq x |>.symm
lemma Y_eq (h:x-y∈L.lattice) : ℘'[L] x = ℘'[L] y:=by
  simpa using (per_Y h).sub_eq x |>.symm
lemma X_eq_iff (hx:x∉L.lattice) (hy:y∉L.lattice) :
    ℘[L] x = ℘[L] y↔x-y∈L.lattice∨x+y∈L.lattice:=by
  refine ⟨fun e => ?_, ?_⟩
  · have he : ℘'[L] x^2 = ℘'[L] y^2:=by
      rw [L.derivWeierstrassP_sq _ hx,L.derivWeierstrassP_sq _ hy,e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with d | d
    · exact .inl (cubic_inj hx hy e d)
    · right
      rw [← sub_neg_eq_add]
      exact cubic_inj hx (by simpa) (by rw [L.weierstrassP_neg,e])
        (by rw [L.derivWeierstrassP_neg,d])
  · rintro (h | h)
    · exact X_eq h
    · rw [← L.weierstrassP_neg y]
      exact X_eq (by simpa)
lemma Y_zero (L:PeriodPair) (z:ℂ) : ℘'[L] z=0↔2*z∈L.lattice:=by
  rw [two_mul, ← sub_neg_eq_add, ← CharZero.eq_neg_self_iff, ← L.derivWeierstrassP_neg]
  refine ⟨fun d => ?_,Y_eq⟩
  by_cases h:z∈L.lattice
  · exact sub_mem h (neg_mem h)
  · exact cubic_inj h (by simpa) (L.weierstrassP_neg z).symm d
structure LatticeScale (L M:PeriodPair) (a:ℂ):Prop where
  ne:a≠0
  mem (z:ℂ):a*z∈M.lattice↔z∈L.lattice
variable {a:ℂ}
def scalePair (L:PeriodPair) (a:ℂ) (ha:a≠0):PeriodPair where
  ω₁:=a*L.ω₁
  ω₂:=a*L.ω₂
  indep:=by
    rw [LinearIndependent.pair_iff]
    intro r s h
    refine LinearIndependent.pair_iff.mp L.indep r s ?_
    simp only [Complex.real_smul] at h ⊢
    apply mul_left_cancel₀ ha
    linear_combination h
lemma scalePair_scale (L:PeriodPair) (a:ℂ) (ha:a≠0) :
    LatticeScale L (scalePair L a ha) a where
  ne:=ha
  mem z:=by
    rw [mem_lattice,mem_lattice]
    refine exists_congr fun m=>exists_congr fun n => ?_
    simpa only [scalePair,mul_add,mul_left_comm a] using
      (mul_right_inj' ha (b:=(m:ℂ)*L.ω₁+n*L.ω₂) (c:=z))
namespace LatticeScale
lemma of_eq (h:L.lattice=M.lattice):LatticeScale L M 1 :=
  ⟨one_ne_zero,fun _=>by rw [one_mul,h]⟩
lemma inv (s:LatticeScale L M a):LatticeScale M L a⁻¹ :=
  ⟨inv_ne_zero s.ne,fun z=>by rw [← s.mem,mul_inv_cancel_left₀ s.ne]⟩
lemma trans {N b} (s:LatticeScale L M a) (t:LatticeScale M N b) :
    LatticeScale L N (b*a) :=
  ⟨mul_ne_zero t.ne s.ne,fun z=>by rw [mul_assoc,t.mem,s.mem]⟩
def equiv (s:LatticeScale L M a):L.lattice ≃ M.lattice :=
  (Equiv.mulLeft₀ a s.ne).subtypeEquiv (fun z=>(s.mem z).symm)
lemma equiv_coe (s:LatticeScale L M a) (z:L.lattice) :
    (s.equiv z:ℂ)=a*z:=rfl
lemma X (s:LatticeScale L M a) (z:ℂ) : ℘[M] (a*z) = ℘[L] z/a^2:=by
  unfold weierstrassP
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, ← mul_sub]
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring
lemma Y (s:LatticeScale L M a) (z:ℂ) : ℘'[M] (a*z) = ℘'[L] z/a^3:=by
  unfold derivWeierstrassP
  rw [← s.equiv.tsum_eq,neg_div, ← tsum_div_const]
  refine congrArg Neg.neg (tsum_congr fun w => ?_)
  rw [s.equiv_coe, ← mul_sub,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]
lemma G (s:LatticeScale L M a) (n:ℕ):M.G n=L.G n/a^n:=by
  unfold PeriodPair.G
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe,mul_pow,mul_inv_rev,div_eq_mul_inv]
lemma g₂ (s:LatticeScale L M a):M.g₂=L.g₂/a^4:=by
  rw [PeriodPair.g₂,s.G,PeriodPair.g₂,mul_div_assoc]
lemma g₃ (s:LatticeScale L M a):M.g₃=L.g₃/a^6:=by
  rw [PeriodPair.g₃,s.G,PeriodPair.g₃,mul_div_assoc]
lemma of_coeffs (ha:a≠0) (h₂:M.g₂=L.g₂/a^4) (h₃:M.g₃=L.g₃/a^6) :
    LatticeScale L M a:=by
  have s:=scalePair_scale L a ha
  simpa using s.trans (of_eq (lattice_ext (s.g₂.trans h₂.symm) (s.g₃.trans h₃.symm)))
end LatticeScale
variable {K:Type*} [Field K]
def disc (p q:K):K:=p^3 - 27*q^2
def invariant (p q:K):K:=1728*p^3/disc p q
def pairJ (L:PeriodPair):ℂ:=invariant L.g₂ L.g₃
variable {p q r s:K}
lemma disc_scale (t:K):disc (p/t^4) (q/t^6)=disc p q/t^12:=by
  unfold disc;ring
lemma invariant_scale {t:K} (ht:t≠0) :
    invariant (p/t^4) (q/t^6)=invariant p q:=by
  rw [invariant,disc_scale,invariant,div_pow, ← pow_mul, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (pow_ne_zero 12 ht) _ _
variable [CharZero K]
lemma nonsingular (h:disc p q≠0) {u:K} (hu:4*u^3 - p*u - q=0) :
    6*u^2 - p/2≠0:=by
  intro e
  have hp:p=12*u^2:=by linear_combination -2*e
  rw [hp] at h hu
  have hq:q = -8*u^3:=by linear_combination -hu
  exact h (by rw [hq,disc];ring)
lemma singular (h:disc p q=0) :
    ∃ u:K,4*u^3 - p*u - q=0∧6*u^2 - p/2=0:=by
  unfold disc at h
  by_cases hp:p=0
  · simp [hp] at h
    exact ⟨0,by simp [h],by simp [hp]⟩
  let u := -(3*q)/(2*p)
  have hu:(2*p)*u = -(3*q):=by unfold u;field_simp
  have e:6*u^2 - p/2=0:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination 3/2*(2*p*u - 3*q)*hu - h/2
  refine ⟨u, ?_,e⟩
  linear_combination (2*u/3)*e - hu/3
lemma disc_ne (L:PeriodPair):disc L.g₂ L.g₃≠0:=by
  intro h
  obtain ⟨u,hu,e⟩:=singular h
  obtain ⟨z,hz,rfl,d⟩:=cubic_surj L (x:=u) (y:=0) (by rw [hu];norm_num)
  have he : ℘[L] =ᶠ[𝓝 z] fun _ => ℘[L] z:=by
    rw [eventuallyEq_iff_sub]
    refine linear_ode ((ana_X hz).sub analyticAt_const) (ana_Y hz)
      (((ana_X hz).add (analyticAt_const (v := ℘[L] z))).mul
        (analyticAt_const (v:=(6:ℂ)))) (sub_self _) d ?_
    filter_upwards [off_lat hz] with t ht
    refine ⟨(deriv_X ht).sub_const _, ?_⟩
    convert! deriv_Y ht using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
    linear_combination -e
  exact pole_X L.lattice.zero_mem ⟨_,analyticAt_const,
    meromorphic_id L.meromorphic_weierstrassP (fun _=>analyticAt_const.meromorphicAt)
      (he.filter_mono nhdsWithin_le_nhds) 0⟩
lemma invariant_zero (h:disc p q≠0):invariant p q=0↔p=0:=by
  simp [invariant,h]
lemma invariant_special (h:disc p q≠0):invariant p q=1728↔q=0:=by
  rw [invariant,div_eq_iff h,mul_right_inj' (by norm_num:(1728:K)≠0)]
  simp [disc,sub_eq_add_neg]
lemma inv_inj_right (hp:p≠0) (h:invariant p q=invariant p s):q^2=s^2:=by
  have hd:disc p q=disc p s:=by
    rw [invariant,invariant,div_eq_mul_inv,div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)) h)
  rw [disc,disc] at hd
  linear_combination -hd/27
variable [IsAlgClosed K]
lemma invariant_surj (c:K):∃ p q,disc p q≠0∧invariant p q=c:=by
  obtain ⟨p,hp⟩:=IsAlgClosed.exists_pow_nat_eq (c/1728) (by decide:0<3)
  obtain ⟨q,hq⟩:=IsAlgClosed.exists_pow_nat_eq ((p^3-1)/27) (by decide:0<2)
  have h:disc p q=1:=by rw [disc,hq];ring
  exact ⟨p,q,by rw [h];simp,by rw [invariant,h,hp];ring⟩
lemma scale_of_invariant (hpq:disc p q≠0) (hrs:disc r s≠0)
    (h:invariant p q=invariant r s) :
    ∃ t:K,t≠0∧r=p/t^4∧s=q/t^6:=by
  have step {x y:K} (hx:x≠0) (hy:y≠0) {n:ℕ} (hn:0<n) :
      ∃ t,t≠0∧y=x/t^n:=by
    obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq (x/y) hn
    refine ⟨t,fun e=>div_ne_zero hx hy ?_, ?_⟩
    · rw [← ht,e,zero_pow hn.ne']
    · rw [ht];field_simp
  have iff:p=0↔r=0:=by rw [← invariant_zero hpq,h,invariant_zero hrs]
  by_cases hp:p=0
  · subst p
    obtain rfl:=iff.mp rfl
    simp [disc] at hpq hrs
    obtain ⟨t,ht,e⟩:=step hpq hrs (by decide:0<6)
    exact ⟨t,ht,by simp,e⟩
  have hr:=iff.not.mp hp
  obtain ⟨t,ht,rfl⟩:=step hp hr (by decide:0<4)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (inv_inj_right hr
    (h.symm.trans (invariant_scale ht).symm)) with e | e
  · exact ⟨t,ht,rfl,e⟩
  obtain ⟨i,hi⟩:=IsAlgClosed.exists_pow_nat_eq (-1:K) (by decide:0<2)
  have i4:i^4=1:=by rw [show 4=2*2 from rfl,pow_mul,hi];ring
  have i6:i^6 = -1:=by rw [show 6=4+2 from rfl,pow_add,i4,hi,one_mul]
  exact ⟨t*i,mul_ne_zero ht (by rintro rfl;simp at i4),
    by rw [mul_pow,i4,mul_one],by rw [mul_pow,i6,mul_neg_one,div_neg, ← e]⟩
lemma LatticeScale.pairJ_eq (s:LatticeScale L M a):pairJ M=pairJ L:=by
  rw [pairJ,s.g₂,s.g₃,invariant_scale s.ne,pairJ]
lemma pairJ_eq:pairJ L=pairJ M ↔ ∃ a,LatticeScale L M a:=by
  refine ⟨fun e => ?_,fun ⟨_,s⟩=>s.pairJ_eq.symm⟩
  obtain ⟨a,ha,hp,hq⟩:=scale_of_invariant (disc_ne L) (disc_ne M) e
  exact ⟨a,.of_coeffs ha hp hq⟩
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
section
namespace OAI.NumberTheory.RankCircuits
noncomputable section
namespace NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v w z
structure Context (Γ:Type u) where
 e:Env Γ
 valid:Stage→(Sample→Γ)→Prop
 ok:∃ j s,valid j s
 sound:∀ {j s},valid j s→Models j e s
 ext:∀ {j s},valid j s → ∀ r:Reidx j,valid r.stage (fun i=>s (r i))
def start:Context Unit where
 e:=empty
 valid _ s:=s=fun _=>()
 ok:=⟨.first,_,rfl⟩
 sound:=by rintro j s rfl;exact models_empty
 ext:=by rintro j s rfl r;rfl
variable {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {a:Γ→Type v}
structure Val (C:Context Γ) {I:Obj.{v}} (x:I) {a:Γ→Type v} (f:∀ t,a t):Prop where
 get:∀ {j s},C.valid j s→Rep j x (fun i=>f (s i))
structure Rel (C:Context Γ) (p:Prop) (q:Γ→Prop):Prop where
 get:∀ {j s},C.valid j s→Tr j p (fun i=>q (s i))
structure Model (C:Context Γ) {Δ:Type v} (e:Env Δ) (f:Γ→Δ):Prop where
 get:∀ {j s},C.valid j s→Models j e (fun i=>f (s i))
def extend (C:Context Γ) {I:Obj.{v}} (x:I)
   {a:Γ→Type v} (h:Val C I a):Context (Sigma a) where
 e:=push Γ a I C.e x
 valid j s:=C.valid j (fun i=>(s i).1)∧Rep j x (fun i=>(s i).2)
 ok:=by
   obtain ⟨j,s,g⟩:=C.ok
   obtain ⟨r,y,t⟩:=(h.get g).exists_rep x
   exact ⟨r.stage,fun i=>⟨s (r i),y i⟩,C.ext g r,t⟩
 sound:=fun h=>models_push _ _ _ _ _ _ _ (C.sound h.1) h.2
 ext:=fun g r=>⟨C.ext g.1 r,g.2.reidx r⟩
lemma here {x:I} {h:Val C I a}:
   Val (extend C x h) x (a:=fun z=>a z.1) (fun z=>z.2):=
 ⟨fun g=>g.2⟩
lemma prev {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Γ→Type w} {f:∀ t,b t} (r:Val C y f):
   Val (extend C x h) y (a:=fun z=>b z.1) (fun z=>f z.1):=
 ⟨fun g=>r.get g.1⟩
lemma constV {α:Type v} {x:α}:
   Val C (std x) (a:=fun _=>α) (fun _=>x):=⟨fun _=>rep_std ..⟩
lemma emptyV:Model C empty (fun _=>()):=⟨fun _=>models_empty⟩
lemma pushV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {x:I}
   {s:Γ→Δ} {y:∀ t,A (s t)} (he:Model C e s)
   (hx:Val C x (a:=fun t=>A (s t)) y):
   Model C (push Δ A I e x) (fun t=>⟨s t,y t⟩):=
 ⟨fun g=>models_push _ _ _ _ _ _ _ (he.get g) (hx.get g)⟩
lemma typeV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
   (he:Model C e s):Val C (readType Δ A e) (a:=fun _=>Type v) (fun t=>A (s t)):=
 ⟨fun g=>rep_readType _ _ _ _ (he.get g)⟩
lemma dataV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
   {f:∀ t,A t} {h:Fits Δ A f e I} (he:Model C e s):
   Val C (read Δ A f e I h) (a:=fun t=>A (s t)) (fun t=>f (s t)):=
 ⟨fun g=>rep_read _ _ _ _ _ _ _ (he.get g)⟩
lemma propV {Δ:Type w} {p:Δ→Prop} {e:Env Δ} {s:Γ→Δ}
   (he:Model C e s):Rel C (readProp Δ p e) (fun t=>p (s t)):=
 ⟨fun g=>tr_readProp _ _ _ _ (he.get g)⟩
lemma eqV {x y:I} {f g:∀ t,a t} (h:Val C x f) (k:Val C y g):
   Rel C (x=y) (fun t=>f t=g t):=
 ⟨fun w=>(h.get w).eq_iff (k.get w)⟩
lemma andV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p∧q) (fun t=>f t∧g t):=
 ⟨fun w=>tr_and _ _ _ _ (h.get w) (k.get w)⟩
lemma orV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p∨q) (fun t=>f t∨g t):=
 ⟨fun w=>tr_or _ _ _ _ (h.get w) (k.get w)⟩
lemma iffV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p↔q) (fun t=>f t↔g t):=
 ⟨fun w=>tr_iff _ _ _ _ (h.get w) (k.get w)⟩
lemma impV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p→q) (fun t=>f t → g t):=
 ⟨fun w=>tr_arrow _ _ _ _ (h.get w) (k.get w)⟩
lemma negV {p:Prop} {f:Γ→Prop} (h:Rel C p f):
   Rel C (¬ p) (fun t=>¬ f t):=
 ⟨fun w=>tr_not _ _ (h.get w)⟩
lemma factV {p:Prop} {f:Γ→Prop} (h:Rel C p f):
   Rel C (Fact p) f:=⟨fun w=>tr_fact _ _ (h.get w)⟩
lemma inhabitedV (h:Val C I a):
   Rel C (Nonempty I) (fun t=>Nonempty (a t)):=
 ⟨fun w=>tr_nonempty _ _ (h.get w)⟩
lemma everyV {p:I→Prop} {q:Sigma a→Prop} (h:Val C I a)
   (k:∀ x,Rel (extend C x h) (p x) q):
   Rel C (∀ x,p x) (fun t=>∀ x,q ⟨t,x⟩):=by
 constructor
 intro j s w
 exact tr_all _ _ _ (fun i x=>q ⟨s i,x⟩) (h.get w)
   (fun x r y g=>(k x).get (s:=fun i=>⟨s (r i),y i⟩) ⟨C.ext w r,g⟩)
lemma someV {p:I→Prop} {q:Sigma a→Prop} (h:Val C I a)
   (k:∀ x,Rel (extend C x h) (p x) q):
   Rel C (∃ x,p x) (fun t=>∃ x,q ⟨t,x⟩):=by
 constructor
 intro j s w
 exact tr_ex _ _ _ (fun i x=>q ⟨s i,x⟩) (h.get w)
   (fun x r y g=>(k x).get (s:=fun i=>⟨s (r i),y i⟩) ⟨C.ext w r,g⟩)
structure Image (C:Context Γ) (I:Obj.{v}) where
 ty:Γ→Type v
 val:Val C I ty
structure Claim (C:Context Γ) (p:Prop) where
 test:Γ→Prop
 val:Rel C p test
lemma Claim.use {p:Prop} (d:Claim C p) (proof:∀ s,d.test s):p:=by
 obtain ⟨j,s,g⟩:=C.ok
 exact finish _ _ (d.val.get g) fun i=>proof (s i)
lemma here1 {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Sigma a→Type w} {g:Val (extend C x h) J b}:
   Val (extend (extend C x h) y g) x (a:=fun z=>a z.1.1) (fun z=>z.1.2):=
 ⟨fun s=>s.1.2⟩
lemma here2 {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Sigma a→Type w} {g:Val (extend C x h) J b} {K:Obj.{z}} {k:K}
   {c:Sigma b→Type z} {l:Val (extend (extend C x h) y g) K c}:
   Val (extend (extend (extend C x h) y g) k l) x (a:=fun z=>a z.1.1.1) (fun z=>z.1.1.2):=
 ⟨fun s=>s.1.1.2⟩
lemma laterV {p:Prop} {q r:Γ→Prop} (h:Rel C p r) (e:r=q):Rel C p q:=
 e ▸ h
lemma backV {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Γ→Type w} {f:∀ t,b t} {d:Sigma a→Type w} {z:∀ t,d t}
   (r:Val C y f) (e:(fun t:Sigma a=>b t.1)=d)
   (u:HEq (fun t:Sigma a=>f t.1) z):Val (extend C x h) y z:=by
 subst d
 obtain rfl:=eq_of_heq u
 exact prev r
lemma mapV {α:Type v} {β:Type w} {x:Hy α} {f:Γ→α} {u:α→β}
   (h:Val C x (a:=fun _=>α) f):
   Val C (Lift.map u x) (a:=fun _=>β) (fun t=>u (f t)):=⟨fun g=>Lift.rep_map u (h.get g)⟩
lemma mapV₂ {α:Type v} {β:Type w} {δ:Type z} {x:Hy α} {y:Hy β}
   {f:Γ→α} {k:Γ→β} {u:α→β→δ}
   (h:Val C x (a:=fun _=>α) f) (r:Val C y (a:=fun _=>β) k):
   Val C (Lift.map₂ u x y) (a:=fun _=>δ) (fun t=>u (f t) (k t)):=
 ⟨fun g=>Lift.rep_map₂ u (h.get g) (r.get g)⟩
lemma dataD {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {Δ:Type w} {A:Δ→Type v}
   {e:Env Δ} {s:Γ→Δ} {f:∀ t,A t} {h:Fits Δ A f e I} {b:Γ→Type v} {g:∀ t,b t}
   (he:Model C e s) (q:(fun t=>A (s t))=b) (p:HEq (fun t=>f (s t)) g):
   Val C (read Δ A f e I h) g:=by
 subst b
 obtain rfl:=eq_of_heq p
 exact dataV he
lemma hereD {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {a:Γ→Type v} {x:I} {h:Val C I a}
   {b:Sigma a→Type v} {g:∀ t,b t} (e:(fun t:Sigma a=>a t.1)=b)
   (p:HEq (fun t:Sigma a=>t.2) g):Val (extend C x h) x g:=by
 subst b
 obtain rfl:=eq_of_heq p
 exact here
abbrev im (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp only;rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
abbrev ask (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
abbrev ad (C:Context Γ) {I:Obj.{v}} (x:I)
   (d:Image C I:=by exact im _ _):=extend C x d.val
def obj (C:Context Γ) (F:Γ→Type v):Obj.{v}:=readType _ F C.e
def pred (C:Context Γ) (F:Γ→Prop):Prop:=readProp _ F C.e
def Image.pick {I:Obj.{v}} (d:Image C I)
   (f:∀ t,d.ty t):I:=
 read Γ d.ty f C.e I (by
   obtain ⟨j,s,g⟩:=C.ok
   exact fits _ _ _ _ _ _ (C.sound g) (d.val.get g))
end NSA.Pin21
end
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
structure Hamel where
  proj:Z →+ Z
  period:∀ z,pr z=0→proj z=z
  tors:∀ z, ∃ n:ℕ,0<n∧pr (n•proj z)=0
lemma hamel_exists:Nonempty Hamel:=by
  obtain ⟨f,hf⟩:=Module.Projective.exists_dual_eq_one ℚ (show (1:ℝ)≠0 from one_ne_zero)
  let g:Z →+ Z:={
    toFun z:=Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero':=by simp
    map_add':=by intros;apply Z.ext <;> simp
  }
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩:=(pr_eq_zero_iff z).mp hz
    have hh (a:ℤ):f a=a:=by
      simpa [hf] using map_zsmul f a (1:ℝ)
    simp [g,hh]
  · intro z
    change ∃ n:ℕ,0<n∧pr (n•Z.mk (f (Z.u z)) (f (Z.v z)))=0
    generalize f (Z.u z)=a,f (Z.v z)=b
    refine ⟨a.den*b.den,Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num*b.den,a.den*b.num, ?_⟩
    have ha:=congrArg (fun t:ℚ↦(t:ℝ)) a.den_mul_eq_num
    have hb:=congrArg (fun t:ℚ↦(t:ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    apply Z.ext <;> simp [← ha, ← hb] <;> ring
def bar:Z →+ Z:=hamel_exists.some.proj
lemma bar_period {z} (hz:pr z=0):bar z=z :=
  hamel_exists.some.period z hz
lemma bar_tors (z):∃ n:ℕ,0<n∧pr (n•bar z)=0 :=
  hamel_exists.some.tors z
lemma bar_grid {z:Z} {n:ℕ} (hn:n≠0) (hz:pr z∈grid n):bar z=z:=by
  rw [mem_grid, ← map_nsmul] at hz
  rw [← smul_right_inj hn, ← map_nsmul,bar_period hz]
@[simp] lemma bar_bar (z):bar (bar z)=bar z:=by
  obtain ⟨n,hn,e⟩:=bar_tors z
  rw [← smul_right_inj hn.ne', ← map_nsmul,bar_period e]
def turn:AddChar ℝ ℂ where
  toFun x:=Complex.exp ((x:ℂ)*(Real.pi*Complex.I))
  map_zero_eq_one':=by simp
  map_add_eq_mul':=by simp [add_mul,Complex.exp_add]
lemma turn_one:turn 1 = -1:=by simp [turn]
lemma turn_ne (x):turn x≠0:=Complex.exp_ne_zero _
lemma turn_sq (x):turn x^2=1 ↔ ∃ n:ℤ,x=n:=by
  rw [sq, ← AddChar.map_add_eq_mul]
  simp only [turn,AddChar.coe_mk,Complex.exp_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  push_cast
  have hp:2*(Real.pi:ℂ)*Complex.I≠0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [show ((x:ℂ)+x)*(Real.pi*Complex.I) =
    x*(2*Real.pi*Complex.I) by ring,mul_left_inj' hp]
  norm_cast
def Z.area (x y:Z):ℝ:=u x*v y - v x*u y
def phase:Bichar Z ℂ where
  toFun x y:=turn (Z.area (bar x) (bar y))
  nz _ _:=turn_ne _
  left x y z:=by
    rw [← AddChar.map_add_eq_mul]
    congr 1;simp only [map_add,Z.area];ring
  right x y z:=by
    rw [← AddChar.map_add_eq_mul]
    congr 1;simp only [map_add,Z.area];ring
lemma phase_def (x y):phase x y=turn (Z.area (bar x) (bar y)):=rfl
@[simp] lemma phase_self (x):phase x x=1:=by
  simp [phase_def,Z.area,mul_comm,AddChar.map_zero_eq_one]
lemma phase_swap (x y):phase x y=(phase y x)⁻¹ :=
  phase.swap_of_alternating phase_self x y
@[simp] lemma phase_bar_left (x y):phase (bar x) y=phase x y:=by simp [phase_def]
@[simp] lemma phase_bar_right (x y):phase x (bar y)=phase x y:=by simp [phase_def]
lemma phase_sq_period {x y} (hx:pr x=0) (hy:pr y=0):phase x y^2=1:=by
  rw [phase_def,bar_period hx,bar_period hy,turn_sq]
  obtain ⟨i,j,rfl⟩:=(pr_eq_zero_iff _).mp hx
  obtain ⟨k,l,rfl⟩:=(pr_eq_zero_iff _).mp hy
  exact ⟨i*l-j*k,by simp [Z.area]⟩
lemma bar_period_of_phase (x) (h:∀ y,pr y=0→phase x y^2=1):pr (bar x)=0:=by
  have a (i j:ℤ):∃ k:ℤ,Z.u (bar x)*j - Z.v (bar x)*i=k:=by
    specialize h _ (period i j)
    rw [phase_def,bar_period (period i j),turn_sq] at h
    exact h
  obtain ⟨i,hi⟩:=a 0 1
  obtain ⟨j,hj⟩:=a (-1) 0
  simp at hi hj
  exact (pr_eq_zero_iff _).mpr ⟨i,j,Z.ext hi hj⟩
lemma phase_pow_one {x y} {m n:ℕ} (hx:pr (m•bar x)=0) (hy:pr (n•bar y)=0) :
    phase x y^(n*m*2)=1:=by
  simpa only [phase.nsmul_left,phase.nsmul_right,phase_bar_left,phase_bar_right,pow_mul]
    using phase_sq_period hx hy
lemma phase_tors (x y):∃ n:ℕ,0<n∧phase x y^n=1:=by
  obtain ⟨m,hm,hx⟩:=bar_tors x
  obtain ⟨n,hn,hy⟩:=bar_tors y
  exact ⟨_,by positivity,phase_pow_one hx hy⟩
namespace Grid
def up {n} (x:Grid n):Z:=Pt.up x
@[simp] lemma pr_up {n} (x:Grid n):pr x.up=(x:Pt):=EC.pr_up x
variable {n:ℕ}
lemma phase_sq_congr_left {x x' t:Z} (h:pr x=pr x') (ht:pr t∈grid n) :
    phase x t^(n*2)=phase x' t^(n*2):=by
  have a:phase (x-x') (n•t)^2=1 :=
    phase_sq_period (by rw [map_sub,h,sub_self]) (by rw [map_nsmul];exact ht)
  rw [phase.nsmul_right, ← pow_mul,phase.sub_left,div_pow] at a
  exact (div_eq_one_iff_eq (pow_ne_zero _ (phase.ne_zero _ _))).mp a
lemma phase_sq_congr_right {x x' t:Z} (h:pr x=pr x') (ht:pr t∈grid n) :
    phase t x^(n*2)=phase t x'^(n*2):=by
  rw [phase_swap t x,phase_swap t x',inv_pow,inv_pow,phase_sq_congr_left h ht]
lemma up_mem (x:Grid n):pr x.up∈grid n:=by rw [pr_up];exact x.property
def chi (n:ℕ):Bichar (Grid n) ℂ where
  toFun x t:=phase t.up x.up^(n*2)
  nz _ _:=pow_ne_zero _ (phase.ne_zero _ _)
  left x y z:=by
    rw [← mul_pow, ← phase.add_right]
    exact phase_sq_congr_right (by simp) z.up_mem
  right x y z:=by
    rw [← mul_pow, ← phase.add_left]
    exact phase_sq_congr_left (by simp) x.up_mem
lemma chi_def (x t:Grid n):chi n x t=phase t.up x.up^(n*2):=rfl
lemma chi_eq {x t:Grid n} {z w:Z} (hz:pr z=(x:Pt)) (hw:pr w=(t:Pt)) :
    chi n x t=phase w z^(n*2):=by
  rw [chi_def,phase_sq_congr_left ((pr_up t).trans hw.symm) x.up_mem]
  exact phase_sq_congr_right ((pr_up x).trans hz.symm) (by rw [hw];exact t.property)
@[simp] lemma chi_self (x:Grid n):chi n x x=1:=by simp [chi_def]
lemma chi_swap (x t:Grid n):chi n x t=(chi n t x)⁻¹ :=
  (chi n).swap_of_alternating chi_self x t
lemma chi_pow (x t:Grid n):chi n x t^n=1:=by
  rw [← (chi n).nsmul_left,x.killed,Bichar.zero_left]
lemma perfect (n:ℕ) [NeZero n]:(chi n).Perfect where
  self:=chi_self
  detect x h:=by
    apply Subtype.ext
    change (x:Pt)=0
    rw [← pr_up, ← bar_grid (NeZero.ne n) x.up_mem]
    apply bar_period_of_phase
    intro y hy
    let z:=(n:ℚ)⁻¹•y
    have hz:n•z=y:=by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) y
    let t:Grid n:=⟨pr z,mem_grid.mpr (by rw [← map_nsmul,hz,hy])⟩
    rw [← hz,phase.nsmul_right, ← pow_mul,
      ← chi_eq (x:=t) rfl (pr_up x),chi_swap t x,h,inv_one]
end Grid
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
open WeierstrassCurve
variable {F K L:Type*} [Field F] [Field K] [Field L]
variable {E:WeierstrassCurve F} {B:WeierstrassCurve K} {D:WeierstrassCurve L}
namespace Pt
section Map
variable (f:F →+* K) (h:E.map f=B)
open scoped Classical in
def map (f:F →+* K) (h:E.map f=B):Pt E →+ Pt B :=
  h ▸ (letI:=f.toAlgebra;Affine.Point.baseChange F K (W':=E.toAffine))
lemma map_injective:Function.Injective (map f h):=by
  classical
  subst B
  let:=f.toAlgebra
  exact Affine.Point.map_injective (W':=E.toAffine) (Algebra.ofId F K)
@[simp] lemma map_eq_zero (P:Pt E):map f h P=0↔P=0 :=
  map_eq_zero_iff _ (map_injective f h)
lemma map_ne_zero {P:Pt E} (hp:P≠0):map f h P≠0 :=
  (map_eq_zero ..).not.mpr hp
@[simp] lemma map_inj {P Q:Pt E}:map f h P=map f h Q↔P=Q :=
  (map_injective f h).eq_iff
@[simp] lemma x_map (P:Pt E):(map f h P).x=f P.x:=by
  subst B;cases P
  · exact (map_zero f).symm
  · rfl
@[simp] lemma y_map (P:Pt E):(map f h P).y=f P.y:=by
  subst B;cases P
  · exact (map_zero f).symm
  · rfl
@[simp] lemma dy_map (P:Pt E):(map f h P).dy=f P.dy:=by
  subst B
  simp [dy,map_ofNat]
lemma exists_map {Q:Pt B} (hx:Q.x∈Set.range f) (hy:Q.y∈Set.range f) :
    ∃ P,map f h P=Q:=by
  by_cases hq:Q=0
  · exact ⟨0,by rw [map_zero,hq]⟩
  subst B
  obtain ⟨u,hu⟩:=hx;obtain ⟨v,hv⟩:=hy
  have hns:E.toAffine.Nonsingular u v :=
    (Affine.map_nonsingular _ f.injective u v).mp (by rw [hu,hv];exact ns hq)
  refine ⟨ofNS hns,eq_of_xy (map_ne_zero _ _ (ofNS_ne hns)) hq ?_ ?_⟩
  · rw [x_map,x_ofNS,hu]
  · rw [y_map,y_ofNS,hv]
lemma map_surjective (hf:Function.Surjective f):Function.Surjective (map f h) :=
  fun _=>exists_map f h (hf _) (hf _)
lemma map_map (g:K →+* L) (hg:B.map g=D) (P:Pt E) :
    map g hg (map f h P) =
      map (g.comp f) (by rw [← E.map_map,h,hg]) P:=by
  apply ext <;> simp
end Map
section Change
variable [E.IsElliptic]
variable {E':WeierstrassCurve F} (c:VariableChange F) (h:c•E=E')
open scoped Classical in
def change (c:VariableChange F) (h:c•E=E'):Pt E ≃+ Pt E' :=
  h ▸ (HW.VC.equiv E c).symm
lemma x_change_symm {P:Pt E'} (hp:P≠0) :
    ((change c h).symm P).x=(c.u:F)^2*P.x+c.r:=by
  subst E';rw [← ofNS_ns hp];rfl
lemma y_change_symm {P:Pt E'} (hp:P≠0) :
    ((change c h).symm P).y=(c.u:F)^3*P.y+c.s*(c.u:F)^2*P.x+c.t:=by
  subst E';rw [← ofNS_ns hp];rfl
lemma x_change {P:Pt E} (hp:P≠0) :
    (change c h P).x=(P.x - c.r)/(c.u:F)^2:=by
  have H:change c h P≠0:=by simpa using hp
  have hx:=x_change_symm c h H
  rw [AddEquiv.symm_apply_apply] at hx
  rw [hx,add_sub_cancel_right,mul_div_cancel_left₀ _ (pow_ne_zero _ c.u.ne_zero)]
lemma y_change {P:Pt E} (hp:P≠0) :
    (change c h P).y=(P.y - c.s*(P.x - c.r) - c.t)/(c.u:F)^3:=by
  have H:change c h P≠0:=by simpa using hp
  have hx:=x_change_symm c h H
  have hy:=y_change_symm c h H
  rw [AddEquiv.symm_apply_apply] at hx hy
  rw [hy,hx,eq_div_iff (pow_ne_zero _ c.u.ne_zero)]
  ring
lemma map_change [B.IsElliptic] {B':WeierstrassCurve K} (d:VariableChange K)
    (hd:d•B=B') (f:F →+* K) (hf:E.map f=B) (hf':E'.map f=B')
    (hc:c.map f=d) (P:Pt E) :
    map f hf' (change c h P)=change d hd (map f hf P):=by
  by_cases hp:P=0
  · simp [hp]
  subst d
  apply ext
  · simp
  · rw [x_map,x_change _ _ hp,x_change _ _ (map_ne_zero _ _ hp),x_map]
    rw [map_div₀,map_sub,map_pow];rfl
  · rw [y_map,y_change _ _ hp,y_change _ _ (map_ne_zero _ _ hp),x_map,y_map]
    rw [map_div₀,map_sub,map_sub,map_mul,map_sub,map_pow];rfl
end Change
end Pt
variable [CharZero F] [CharZero K] [CharZero L]
abbrev spread (A:WeierstrassCurve ℚ) (F:Type*) [Field F] [CharZero F] :=
  A.map (Rat.castHom F)
lemma spread_map (A:WeierstrassCurve ℚ) (f:F →+* K) :
    (spread A F).map f=spread A K:=by
  rw [spread,spread,WeierstrassCurve.map_map]
  exact congrArg A.map (Subsingleton.elim ..)
namespace Pt
variable {A:WeierstrassCurve ℚ} (f:F →+* K)
def act:Pt (spread A F) →+ Pt (spread A K) :=
  map f (spread_map A f)
variable (P:Pt (spread A F))
@[simp] lemma act_eq_zero:act f P=0↔P=0:=map_eq_zero ..
@[simp] lemma x_act:(act f P).x=f P.x:=x_map ..
@[simp] lemma y_act:(act f P).y=f P.y:=y_map ..
@[simp] lemma act_id:act (RingHom.id F) P=P:=by apply ext <;> simp
lemma act_act (g:K →+* L):act g (act f P)=act (g.comp f) P:=by apply ext <;> simp
lemma act_injective:Function.Injective (act (A:=A) f) :=
  map_injective ..
@[simp] lemma act_inj {P Q:Pt (spread A F)}:act f P=act f Q↔P=Q :=
  (act_injective f).eq_iff
lemma exists_act {Q:Pt (spread A K)} (hx:Q.x∈Set.range f) (hy:Q.y∈Set.range f) :
    ∃ P:Pt (spread A F),act f P=Q :=
  exists_map f _ hx hy
section
variable [A.IsElliptic] {A':WeierstrassCurve ℚ}
abbrev spreadChange (c:VariableChange ℚ) (h:c•A=A') :
    Pt (spread A F) ≃+ Pt (spread A' F) :=
  change (c.map (Rat.castHom F)) (by rw [spread,spread,map_variableChange,h])
lemma spreadChange_act (c:VariableChange ℚ) (h:c•A=A') :
    spreadChange c h (act f P)=act f (spreadChange c h P):=by
  symm
  apply map_change
  rw [VariableChange.map_map]
  exact congrArg c.map (Subsingleton.elim ..)
end
end Pt
end OAI.NumberTheory.RankCircuits.XL.Reef
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
lemma emptyPlot (I:Probe):Plot (fun _:I=>Transfer.Prog.empty) :=
  legal_auto Transfer.Prog.empty I
universe u v w z
lemma constMap {α:Sort u} {β:Type v} {S:Space} {T:Space} [Law α S] [Law β T]
    {f:α→β} (hf:Legal f) {I:Probe} {x:I→α} (hx:Plot x) :
    Plot (fun i=>f (x i)):=Legal.map (β:=fun _=>β) hf hx
lemma constMap₂ {α:Sort u} {β:Type v} {γ:Type w} {S:Space} {T:Space} {U:Space}
    [Law α S] [Law β T] [Law γ U] {f:α→β→γ} (hf:Legal f)
    {I:Probe} {x:I→α} {y:I→β} (hx:Plot x) (hy:Plot y) :
    Plot (fun i=>f (x i) (y i)) :=
  Plot.app (β:=fun _ _=>γ) (constMap hf hx) hy
lemma constMap₃ {α:Sort u} {β:Type v} {γ:Type w} {δ:Type z}
    {S:Space} {T:Space} {U:Space} {V:Space}
    [Law α S] [Law β T] [Law γ U] [Law δ V] {f:α→β→γ→δ} (hf:Legal f)
    {I:Probe} {x:I→α} {y:I→β} {z:I→γ} (hx:Plot x) (hy:Plot y) (hz:Plot z) :
    Plot (fun i=>f (x i) (y i) (z i)) :=
  Plot.app (β:=fun _ _=>δ) (constMap₂ hf hx hy) hz
lemma quick {I:Probe} {α:I→Sort u} {S:Space.{v}} [∀ i,Law (α i) S] (x:∀ i,α i)
    (h:Plot x:=by
      try dsimp only [Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start,Pin21.im]
      repeat' first
        | (with_reducible assumption)
        | (with_reducible apply Transfer.Prog.plot_push)
        | (with_reducible exact emptyPlot _)
        | (with_reducible (apply constMap₃;assumption))
        | (with_reducible (apply constMap₂;assumption))
        | (with_reducible (apply constMap;assumption))
        | (apply Transfer.Prog.plot_read)
        | (with_reducible (apply Legal.plot;assumption))):Plot x:=h
lemma runOne {α:Sort u} {S:Space.{v}} [Law α S] (f:α)
    (h:Legal f:=by
      apply legal_fun
      intro J x a
      exact quick _):Legal f:=h
lemma runTwo {α:Sort u} {S:Space.{v}} [Law α S] (f:α)
    (h:Legal f:=by
      apply legal_fun
      intro J x a
      apply plot_fun
      intro K t y b
      have:=a.reindex t
      exact quick _):Legal f:=h
lemma runThree {α:Sort u} {S:Space.{v}} [Law α S] (f:α)
    (h:Legal f:=by
      apply legal_fun
      intro J x a
      apply plot_fun
      intro K t y b
      apply plot_fun
      intro M s z c
      have ax:=(a.reindex t).reindex s
      have by':=b.reindex s
      exact quick _):Legal f:=h
lemma runFour {α:Sort u} {S:Space.{v}} [Law α S] (f:α)
    (h:Legal f:=by
      apply legal_fun
      intro J x a
      apply plot_fun
      intro K t y b
      apply plot_fun
      intro M s z c
      apply plot_fun
      intro N r w d
      have ax:=((a.reindex t).reindex s).reindex r
      have by':=(b.reindex s).reindex r
      have cz:=c.reindex r
      exact quick _):Legal f:=h
end
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
section
namespace OAI.NumberTheory.RFS.Param
variable (u:Param)
lemma span_bound :
    u.P^210+u.P^210+u.P+2*u.P^103≤u.P^212:=by
  have h:=u.coefP (a:=1) (b:=212) (c:=3) (by decide) (by norm_num)
  rw [pow_one] at h
  linarith only [h,u.coefP (a:=210) (b:=212) (c:=6) (by decide) (by norm_num),
    u.coefP (a:=103) (b:=212) (c:=6) (by decide) (by norm_num)]
set_option maxRecDepth 8192 in
lemma patch_bound :
    2*u.P^103+(u.P+(⌊u.P^210⌋₊ : ℝ)*(2*u.P+u.P))+u.P^212≤u.P^214:=by
  have h:=u.coefP (a:=1) (b:=214) (c:=4) (by decide) (by norm_num)
  rw [pow_one] at h
  have p:=u.P_pos
  have t:(⌊u.P^210⌋₊ : ℝ)*(2*u.P+u.P)≤u.P^210*(2*u.P+u.P) :=
    mul_le_mul_of_nonneg_right (Nat.floor_le (pow_nonneg p.le 210))
      (show 0≤2*u.P+u.P by positivity)
  rw [show u.P^210*(2*u.P+u.P)=3*u.P^211 by rw [pow_succ u.P 210];ring] at t
  linarith only [h,t,u.coefP (a:=211) (b:=214) (c:=12) (by decide) (by norm_num),
    u.coefP (a:=103) (b:=214) (c:=8) (by decide) (by norm_num),
    u.coefP (a:=212) (b:=214) (c:=4) (by decide) (by norm_num)]
end OAI.NumberTheory.RFS.Param
end
