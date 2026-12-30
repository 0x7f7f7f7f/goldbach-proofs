import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureDotPort02.NSARuntimePure
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_NSA_Shelf
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Tally_Finset
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_NSA_RootCount
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K]
def Grow (g x y:K):Prop:=∃ n:ℕ, |x| ≤ max 2 |g| ^ n * |y|
def Much (g x y:K):Prop:=¬ Grow g y x
def AlmostLE (g x y:K):Prop:=Much g (max (x - y) 0) 1
def AlmostEq (g x y:K):Prop:=Much g (x - y) 1
end OAI.NumberTheory.RankCircuits.Growth
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K]
def scale (g:K):=max 2 |g|
variable [IsStrictOrderedRing K] {x y z w g g':K}
omit [IsStrictOrderedRing K] in
lemma two_le_scale (g:K):2 ≤ scale g:=le_max_left _ _
lemma scale_pos (g:K):0<scale g:=lt_of_lt_of_le zero_lt_two (two_le_scale g)
namespace Grow
omit [IsStrictOrderedRing K] in
lemma of_abs_le (h : |x| ≤ |y|):Grow g x y:=⟨0,by simpa using h⟩
omit [IsStrictOrderedRing K] in
lemma refl (x:K):Grow g x x:=of_abs_le le_rfl
omit [IsStrictOrderedRing K] in
lemma rfl:Grow g x x:=refl x
lemma trans (h:Grow g x y) (h':Grow g y z):Grow g x z:=by
  obtain ⟨m,hm⟩:=h
  obtain ⟨n,hn⟩:=h'
  refine ⟨m+n,hm.trans ?_⟩
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (scale_pos g).le _)
lemma zero (y:K):Grow g 0 y:=of_abs_le <| by simp
lemma eq_zero (h:Grow g x 0):x=0:=by
  obtain ⟨_,h⟩:=h;simpa using h
lemma nonzero (h:Grow g x y) (hx:x≠0):y≠0:=by
  intro e;subst y;exact hx h.eq_zero
lemma mul (h:Grow g x y) (h':Grow g z w):Grow g (x*z) (y*w):=by
  obtain ⟨m,hm⟩:=h
  obtain ⟨n,hn⟩:=h'
  refine ⟨m+n, ?_⟩
  rw [abs_mul,abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul hm hn (abs_nonneg z) ((abs_nonneg x).trans hm)
lemma pow (h:Grow g x y) (n:ℕ):Grow g (x^n) (y^n):=by
  induction n with
  | zero=>simpa using (refl (g:=g) 1)
  | succ n ih=>simpa only [pow_succ] using ih.mul h
lemma scale_self (g:K):Grow g (scale g) (1) :=
  ⟨1,by rw [abs_of_pos (scale_pos g),pow_one,abs_one,mul_one];exact le_refl _⟩
lemma mono_scale (h:Grow g x y) (hs:Grow g' (scale g) (1)):Grow g' x y:=by
  obtain ⟨n,hn⟩:=h
  have : |x| ≤ |scale g^n*y| := by
    rwa [abs_mul,abs_of_pos (pow_pos (scale_pos g) n)]
  exact (of_abs_le this).trans (by simpa using (hs.pow n).mul (refl y))
lemma weaken (h:Grow 2 x y):Grow g x y :=
  h.mono_scale (by
    have : |scale 2| ≤ |scale g| := by
      rw [abs_of_pos (scale_pos _),abs_of_pos (scale_pos _)]
      simp [scale]
    exact (of_abs_le this).trans (scale_self g))
lemma add_of_abs_le (h : |x| ≤ |y|):Grow g (x+y) (y):=by
  refine ⟨1, ?_⟩;rw [pow_one]
  apply (abs_add_le x y).trans
  apply (add_le_add_left h _).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_scale g) (abs_nonneg y)
lemma add (h:Grow g x z) (h':Grow g y z):Grow g (x+y) (z):=by
  rcases le_total |x| |y| with e | e
  · exact (add_of_abs_le e).trans h'
  · rw [add_comm];exact (add_of_abs_le e).trans h
lemma nsmul (x:K) (n:ℕ):Grow g (n•x) (x):=by
  induction n with
  | zero=>simpa using (zero (g:=g) x)
  | succ n ih=>simpa only [succ_nsmul] using ih.add rfl
end Grow
omit [IsStrictOrderedRing K] in
lemma Much.abs_lt (h:Much g x y) : |x| < |y| := lt_of_not_ge fun e=>h (.of_abs_le e)
omit [IsStrictOrderedRing K] in
lemma Much.grow (h:Much g x y):Grow g x y := .of_abs_le h.abs_lt.le
lemma Much.nonzero (h:Much g x y):y≠0:=fun e=>h (e ▸ Grow.zero x)
lemma Grow.trans_much (h:Grow g x y) (h':Much g y z):Much g x z :=
  fun e=>h' (e.trans h)
lemma Much.trans_grow (h:Much g x y) (h':Grow g y z):Much g x z :=
  fun e=>h (h'.trans e)
lemma Much.trans (h:Much g x y) (h':Much g y z):Much g x z:=h.trans_grow h'.grow
lemma Much.add (h:Much g x z) (h':Much g y z):Much g (x+y) z:=by
  rcases le_total |x| |y| with e | e
  · exact (Grow.add_of_abs_le e).trans_much h'
  · rw [add_comm];exact (Grow.add_of_abs_le e).trans_much h
end OAI.NumberTheory.RankCircuits.Growth
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w:K}
lemma Grow.of_nonneg_le (hx:0≤x) (h:x≤y):Grow g x y :=
  Grow.of_abs_le (by rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)])
lemma Much.zero_one (g:K):Much g (0:K) 1 :=
  fun h=>one_ne_zero h.eq_zero
lemma Much.mul_bounded (h:Much g x y) (b:Grow g z 1):Much g (x*z) y :=
  Grow.trans_much (by simpa using (Grow.refl x).mul b) h
lemma AlmostLE.of_le (h:x≤y):AlmostLE g x y:=by
  unfold AlmostLE
  rw [max_eq_right (sub_nonpos.mpr h)]
  exact Much.zero_one g
lemma AlmostLE.refl (x:K):AlmostLE g x x := .of_le le_rfl
lemma AlmostLE.relax (h:Much g z 1) (hz:0≤z) (he:x - y≤z):AlmostLE g x y :=
  (Grow.of_nonneg_le (le_max_right _ _) (max_le he hz)).trans_much h
lemma AlmostLE.trans (h:AlmostLE g x y) (j:AlmostLE g y z):AlmostLE g x z:=by
  unfold AlmostLE at h j
  refine AlmostLE.relax (h.add j) (add_nonneg (le_max_right _ _) (le_max_right _ _)) ?_
  rw [← sub_add_sub_cancel x y z]
  exact add_le_add (le_max_left _ _) (le_max_left _ _)
lemma AlmostLE.antisymm (h:AlmostLE g x y) (j:AlmostLE g y x):AlmostEq g x y:=by
  rcases le_total y x with hx|hx
  · unfold AlmostLE at h
    rw [max_eq_left (sub_nonneg.mpr hx)] at h
    exact h
  · unfold AlmostLE at j
    rw [max_eq_left (sub_nonneg.mpr hx)] at j
    exact (Grow.of_abs_le (abs_sub_comm x y).le).trans_much j
lemma AlmostEq.refl (x:K):AlmostEq g x x:=AlmostLE.antisymm (.refl x) (.refl x)
lemma AlmostEq.symm (h:AlmostEq g x y):AlmostEq g y x :=
  (Grow.of_abs_le (abs_sub_comm y x).le).trans_much h
lemma AlmostEq.trans (h:AlmostEq g x y) (j:AlmostEq g y z):AlmostEq g x z:=by
  unfold AlmostEq at *
  simpa only [sub_add_sub_cancel] using h.add j
lemma AlmostEq.le (h:AlmostEq g x y):AlmostLE g x y:=by
  rcases le_total x y with hxy|hxy
  · exact .of_le hxy
  unfold AlmostLE
  rw [max_eq_left (sub_nonneg.mpr hxy)]
  exact h
lemma AlmostLE.add (h:AlmostLE g x y) (j:AlmostLE g z w):AlmostLE g (x+z) (y+w):=by
  unfold AlmostLE at h j
  refine AlmostLE.relax (h.add j) (add_nonneg (le_max_right _ _) (le_max_right _ _)) ?_
  rw [add_sub_add_comm]
  exact add_le_add (le_max_left _ _) (le_max_left _ _)
lemma AlmostEq.add (h:AlmostEq g x y) (j:AlmostEq g z w):AlmostEq g (x+z) (y+w) :=
  (h.le.add j.le).antisymm (h.symm.le.add j.symm.le)
lemma AlmostLE.mul_right_nonneg (h:AlmostLE g x y) (p:0≤z) (b:Grow g z 1) :
    AlmostLE g (x*z) (y*z):=by
  unfold AlmostLE at h
  refine AlmostLE.relax (h.mul_bounded b) (mul_nonneg (le_max_right _ _) p) ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) p
lemma AlmostLE.mul_left_nonneg (h:AlmostLE g x y) (p:0≤z) (b:Grow g z 1) :
    AlmostLE g (z*x) (z*y):=by
  rw [mul_comm z,mul_comm z]
  exact h.mul_right_nonneg p b
lemma AlmostEq.mul_right (h:AlmostEq g x y) (b:Grow g z 1) :
    AlmostEq g (x*z) (y*z):=by
  unfold AlmostEq at *
  rw [← sub_mul]
  exact h.mul_bounded b
lemma AlmostEq.mul_left (h:AlmostEq g x y) (b:Grow g z 1) :
    AlmostEq g (z*x) (z*y):=by
  rw [mul_comm z,mul_comm z]
  exact h.mul_right b
lemma AlmostEq.grow (h:AlmostEq g x y) (a:Grow g x 1):Grow g y 1:=by
  have e:=h.symm
  unfold AlmostEq at e
  simpa only [sub_add_cancel] using e.grow.add a
lemma AlmostEq.mul (h:AlmostEq g x y) (j:AlmostEq g z w) (a:Grow g x 1) (b:Grow g z 1) :
    AlmostEq g (x*z) (y*w) :=
  (h.mul_right b).trans (j.mul_left (h.grow a))
lemma AlmostEq.pow (h:AlmostEq g x y) (a:Grow g x 1) (n:ℕ) :
    AlmostEq g (x^n) (y^n):=by
  induction n with
  | zero=>rw [pow_zero,pow_zero];exact .refl _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h (by simpa using a.pow n) a
scoped instance:Trans (Grow g) (Grow g) (Grow g):=⟨Grow.trans⟩
scoped instance:Trans (Grow g) (Much g) (Much g):=⟨Grow.trans_much⟩
scoped instance:Trans (Much g) (Grow g) (Much g):=⟨Much.trans_grow⟩
scoped instance:Trans (Much g) (Much g) (Much g):=⟨Much.trans⟩
scoped instance:Trans (AlmostLE g) (AlmostLE g) (AlmostLE g):=⟨AlmostLE.trans⟩
scoped instance:Trans (AlmostEq g) (AlmostEq g) (AlmostEq g):=⟨AlmostEq.trans⟩
scoped instance:Trans (AlmostLE g) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j=>h.trans j.le⟩
scoped instance:Trans (AlmostEq g) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j=>h.le.trans j⟩
scoped instance:Trans ((· ≤ ·):K→K→Prop) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j=>(AlmostLE.of_le h).trans j⟩
scoped instance:Trans (AlmostLE g) ((· ≤ ·):K→K→Prop) (AlmostLE g) :=
  ⟨fun h j=>h.trans (.of_le j)⟩
scoped instance:Trans ((· ≤ ·):K→K→Prop) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j=>(AlmostLE.of_le h).trans j.le⟩
scoped instance:Trans (AlmostEq g) ((· ≤ ·):K→K→Prop) (AlmostLE g) :=
  ⟨fun h j=>h.le.trans (.of_le j)⟩
end OAI.NumberTheory.RankCircuits.Growth
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z g a:K}
lemma Grow.selfBound (g:K):Grow g g 1:=by
  refine ⟨1, ?_⟩
  rw [abs_one,pow_one,mul_one]
  exact le_max_right ..
lemma Grow.twoBound (g:K):Grow g 2 1:=by
  refine ⟨1, ?_⟩
  rw [abs_one,abs_of_pos zero_lt_two,pow_one,mul_one]
  exact le_max_left ..
lemma Grow.absLeft (h:Grow g x y):Grow g |x| y:=by
  exact (Grow.of_abs_le (by rw [abs_abs])).trans h
lemma Grow.negLeft (h:Grow g x y):Grow g (-x) y:=by
  exact (Grow.of_abs_le (by rw [abs_neg])).trans h
lemma Grow.maxLeft (h:Grow g x z) (j:Grow g y z):Grow g (max x y) z:=by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
lemma Grow.minLeft (h:Grow g x z) (j:Grow g y z):Grow g (min x y) z:=by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]
lemma Grow.expand (h:Grow g x y) (e:Grow a g 1):Grow a x y :=
  h.mono_scale ((Grow.twoBound a).maxLeft e.absLeft)
lemma Much.shrink (h:Much g x y) (e:Grow g a 1):Much a x y :=
  fun j=>h (Grow.expand j e)
lemma Grow.totalBound (x y:K):Grow y x 1∨Grow x y 1:=by
  rcases le_total |x| |y| with e | e
  · exact Or.inl ((Grow.of_abs_le e).trans (Grow.selfBound y))
  · exact Or.inr ((Grow.of_abs_le e).trans (Grow.selfBound x))
lemma Grow.of_not_flip (h:Much x 1 y):Grow y x 1 :=
  (Grow.totalBound x y).resolve_right h
lemma Much.lt_of_mod (h:Much g x y) (b:Grow g z x) (p:0≤y):z<y:=by
  have q:=(b.trans_much h).abs_lt
  rw [abs_of_nonneg p] at q
  exact lt_of_le_of_lt (le_abs_self _) q
lemma Grow.mulOne (h:Grow g x 1) (k:Grow g y 1):Grow g (x*y) 1:=by
  simpa only [mul_one] using h.mul k
lemma Grow.inverse (h:Grow g x⁻¹ 1) (e:x≠0):Grow g 1 x:=by
  simpa only [inv_mul_cancel₀ e,one_mul] using h.mul (Grow.refl x)
lemma Much.absLeft (h:Much g x y):Much g |x| y :=
  (Grow.absLeft (Grow.refl x)).trans_much h
lemma Much.negLeft (h:Much g x y):Much g (-x) y :=
  (Grow.negLeft (Grow.refl x)).trans_much h
lemma Much.maxLeft (h:Much g x z) (j:Much g y z):Much g (max x y) z:=by
  rcases le_total x y with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]
lemma Much.minLeft (h:Much g x z) (j:Much g y z):Much g (min x y) z:=by
  rcases le_total x y with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]
end OAI.NumberTheory.RankCircuits.Growth
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z g a:K}
lemma Much.le_two_abs (h:Much g 1 y):2 ≤ |y| := by
  have q:=((Grow.twoBound g).trans_much h).abs_lt.le
  rwa [abs_of_pos zero_lt_two] at q
lemma Much.le_two (h:Much g 1 y) (p:0<y):2≤y :=
  (abs_of_pos p) ▸ h.le_two_abs
lemma Much.le_one (h:Much g 1 y) (p:0<y):1≤y :=
  one_le_two.trans (h.le_two p)
lemma Much.gt_one (h:Much g 1 y) (p:0<y):1<y :=
  one_lt_two.trans_le (h.le_two p)
lemma Much.lt_bound (h:Much g x y) (p:0<y):x<y :=
  h.lt_of_mod Grow.rfl p.le
lemma Much.scale_lt (h:Much g 1 y) (p:0<y):g<y :=
  h.lt_of_mod (Grow.selfBound g) p.le
lemma Much.scale_le (h:Much g 1 y) (p:0<y):g≤y :=
  (h.scale_lt p).le
lemma Much.mul_lt (h:Much g x y) (b:Grow g z 1) (p:0<y):z*x<y:=by
  rw [mul_comm]
  exact (h.mul_bounded b).lt_bound p
lemma Much.lower (h:Much g 1 y) (b:Grow g x 1):Much g x y:=b.trans_much h
lemma Much.toWeaker (h:Much g x y):Much 2 x y :=
  fun e=>h (Grow.weaken e)
lemma Much.scaleLess (h:Much g 1 y):Much 2 g y :=
  (h.lower (Grow.selfBound _)).toWeaker
lemma Much.mul_cancel_right (h:Much g x y) (e:z≠0):Much g (x*z) (y*z):=by
  intro t
  have a:=Grow.mul t (Grow.refl z⁻¹)
  rw [mul_assoc,mul_assoc,mul_inv_cancel₀ e,mul_one,mul_one] at a
  exact h a
lemma Grow.leftOne (h:Grow g x 1) (y:K):Grow g (x*y) y:=by
  simpa only [one_mul] using h.mul (Grow.refl y)
lemma Grow.rightOne (h:Grow g x 1) (y:K):Grow g (y*x) y:=by
  rw [mul_comm]
  exact h.leftOne y
lemma Grow.subOne (h:Grow g x 1) (j:Grow g y 1):Grow g (x-y) 1:=by
  rw [sub_eq_add_neg];exact h.add j.negLeft
lemma Grow.powOne (h:Grow g x 1) (n:ℕ):Grow g (x^n) 1:=by
  simpa only [one_pow] using h.pow n
lemma Grow.divOne (h:Grow g x 1) (a:1≤y):Grow g (x/y) 1:=by
  rw [div_eq_mul_inv]
  exact h.mulOne (of_nonneg_le (inv_nonneg.mpr (le_trans zero_le_one a)) (inv_le_one_of_one_le₀ a))
lemma AlmostEq.fromEq (h:x=y):AlmostEq g x y:=h ▸ AlmostEq.refl _
lemma AlmostLE.shrink (h:AlmostLE g x y) (e:Grow g a 1):AlmostLE a x y :=
  Much.shrink h e
lemma AlmostEq.shrink (h:AlmostEq g x y) (e:Grow g a 1):AlmostEq a x y :=
  Much.shrink h e
end OAI.NumberTheory.RankCircuits.Growth
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z w g:K}
lemma Grow.invBound (h:Grow g 1 x):Grow g x⁻¹ 1:=by
  have a:=h.mul (Grow.refl x⁻¹)
  rw [one_mul,mul_inv_cancel₀ (h.nonzero one_ne_zero)] at a
  exact a
lemma Grow.invNotTiny (h:¬ Much g x 1):Grow g x⁻¹ 1 :=
  Grow.invBound (Classical.byContradiction h)
lemma Grow.nonzeroNotTiny (h:¬ Much g x 1):x≠0 :=
  (Classical.byContradiction h:Grow g 1 x).nonzero one_ne_zero
lemma Grow.sqrtBound (hx:Grow g x 1) (p:0≤y) (e:y^2=max x 0) :
    Grow g y 1:=by
  rcases le_total y 1 with a | a
  · exact Grow.of_nonneg_le p a
  · have f:y ≤ max x 0:=by
      rw [← e,sq]
      exact le_mul_of_one_le_right p a
    exact (Grow.of_nonneg_le p f).trans (hx.maxLeft (Grow.zero _))
lemma AlmostEq.moveEq (h:AlmostEq g x y) (j:AlmostEq g z w) :
    AlmostEq g y w↔AlmostEq g x z :=
  ⟨fun l=>(h.trans l).trans j.symm,fun l=>(h.symm.trans l).trans j⟩
lemma AlmostEq.moveLe (h:AlmostEq g x y) (j:AlmostEq g z w) :
    AlmostLE g y w↔AlmostLE g x z :=
  ⟨fun l=>(h.le.trans l).trans j.symm.le,fun l=>(h.symm.le.trans l).trans j.le⟩
lemma AlmostEq.congrNeg (h:AlmostEq g x y):AlmostEq g (-x) (-y):=by
  unfold AlmostEq
  rw [neg_sub_neg]
  exact h.symm
lemma AlmostEq.congrSub (h:AlmostEq g x y) (j:AlmostEq g z w) :
    AlmostEq g (x-z) (y-w):=by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add j.congrNeg
lemma AlmostLE.congrMax (h:AlmostLE g x y) (j:AlmostLE g z w) :
    AlmostLE g (max x z) (max y w):=by
  rcases max_choice x z with e | e <;> rw [e]
  · exact h.trans (AlmostLE.of_le (le_max_left ..))
  · exact j.trans (AlmostLE.of_le (le_max_right ..))
lemma AlmostLE.congrMin (h:AlmostLE g x y) (j:AlmostLE g z w) :
    AlmostLE g (min x z) (min y w):=by
  rcases min_choice y w with e | e <;> rw [e]
  · exact (AlmostLE.of_le (min_le_left ..)).trans h
  · exact (AlmostLE.of_le (min_le_right ..)).trans j
lemma AlmostEq.congrMax (h:AlmostEq g x y) (j:AlmostEq g z w) :
    AlmostEq g (max x z) (max y w) :=
  AlmostLE.antisymm (h.le.congrMax j.le) (h.symm.le.congrMax j.symm.le)
lemma AlmostEq.congrMin (h:AlmostEq g x y) (j:AlmostEq g z w) :
    AlmostEq g (min x z) (min y w) :=
  AlmostLE.antisymm (h.le.congrMin j.le) (h.symm.le.congrMin j.symm.le)
lemma AlmostEq.congrAbs (h:AlmostEq g x y):AlmostEq g |x| |y| := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  exact h.congrMax h.congrNeg
lemma AlmostEq.between (h:Much g y 1) (a:min x (x+y)≤z∧z ≤ max x (x+y)) :
    AlmostEq g x z:=by
  have e:AlmostEq g (x+y) x:=by unfold AlmostEq;rw [add_sub_cancel_left];exact h
  apply AlmostLE.antisymm
  · have f:=(AlmostEq.refl x).congrMin e
    rw [min_self] at f
    exact f.symm.le.trans (.of_le a.1)
  · have f:=(AlmostEq.refl x).congrMax e
    rw [max_self] at f
    exact (AlmostLE.of_le a.2).trans f.le
lemma AlmostEq.gapEq (h:x≠y → ¬ Much g (x-y) 1) :
    x=y↔AlmostEq g x y :=
  ⟨AlmostEq.fromEq,fun e=>Classical.byContradiction fun ne=>h ne e⟩
lemma AlmostEq.gapLe (h:x≠y → ¬ Much g (x-y) 1) :
    x≤y↔AlmostLE g x y:=by
  refine ⟨AlmostLE.of_le,fun e=>le_of_not_gt ?_⟩
  intro lt
  apply h lt.ne'
  unfold AlmostLE at e
  rwa [max_eq_left (sub_nonneg.mpr lt.le)] at e
end OAI.NumberTheory.RankCircuits.Growth
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Growth
structure Pack where
  mass:Nat
  pos:Nat
  neg:Nat
namespace Pack
def plus (x y:Pack):Pack :=
  ⟨Nat.add x.mass y.mass,Nat.add x.pos y.pos,Nat.add x.neg y.neg⟩
def swap (x:Pack):Pack:=⟨x.mass,x.neg,x.pos⟩
def times (x:Pack) (n:Nat):Pack :=
  ⟨Nat.mul n x.mass,Nat.mul n x.pos,Nat.mul n x.neg⟩
def zero:Pack:=⟨0,0,0⟩
def spot (w:Nat):Pack:=⟨1,w,0⟩
def check (base:Nat) (x:Pack):Bool :=
  Nat.beq x.pos x.neg && !(Nat.ble base x.mass)
end Pack
section
variable {A:Type*} [AddCommGroup A]
inductive Decode (b:Nat):(Nat→A)→Pack→A→Prop
  | nil (env):Decode b env Pack.zero 0
  | cons (env:Nat→A) (p n:Nat) {t x}
      (next:Decode b (fun i=>env (i+1)) t x) :
      Decode b env ⟨p+n+t.mass,p+b*t.pos,n+b*t.neg⟩
        (p•env 0 - n•env 0+x)
variable {b:Nat} {f:Nat→A} {c d:Pack} {x y:A}
lemma Decode.plus (hx:Decode b f c x) (hy:Decode b f d y) :
    Decode b f (c.plus d) (x+y):=by
  change Decode b f ⟨c.mass+d.mass,c.pos+d.pos,c.neg+d.neg⟩ (x+y)
  induction hx generalizing d y with
  | nil =>
    rw [zero_add]
    simpa only [Pack.zero,zero_add] using hy
  | cons env p n next ih =>
    cases hy with
    | nil=>rw [add_zero];exact .cons env p n next
    | cons _ q m next' =>
      simpa only [mul_add,add_nsmul,sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm]
        using Decode.cons env (p+q) (n+m) (ih next')
lemma Decode.swap (hx:Decode b f c x):Decode b f c.swap (-x):=by
  change Decode b f ⟨c.mass,c.neg,c.pos⟩ (-x)
  induction hx with
  | nil=>rw [neg_zero];exact .nil _
  | cons env p n _ ih =>
    simpa only [neg_add_rev,neg_sub,add_comm] using Decode.cons env n p ih
lemma Decode.times (hx:Decode b f c x) (n:Nat) :
    Decode b f (c.times n) (n•x):=by
  change Decode b f ⟨n*c.mass,n*c.pos,n*c.neg⟩ (n•x)
  induction n with
  | zero =>
    rw [zero_mul,zero_mul,zero_mul,zero_nsmul]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,succ_nsmul]
    exact ih.plus hx
lemma Decode.spot (i:Nat):Decode b f (.spot (b^i)) (f i):=by
  induction i generalizing f with
  | zero =>
    simpa [one_nsmul,Pack.spot,Pack.zero] using Decode.cons f 1 0 (.nil (b:=b) _)
  | succ i ih =>
    simpa [Pack.spot,pow_succ'] using Decode.cons f 0 0 ih
lemma Decode.eq_zero (hx:Decode b f c x) (h:c.check b=true):x=0:=by
  have hp:c.pos=c.neg:=Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have hm:c.mass<b:=by
    apply Nat.lt_of_not_ge
    rw [ge_iff_le, ← Nat.ble_eq]
    intro e
    have:=(Bool.and_eq_true _ _ |>.mp h).2
    rw [e] at this;contradiction
  clear h
  induction hx with
  | nil=>rfl
  | @cons env p n t z _ ih =>
    change p+n+t.mass<b at hm
    change p+b*t.pos=n+b*t.neg at hp
    have e:=congrArg (· % b) hp
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p<b by omega),Nat.mod_eq_of_lt (show n<b by omega)] at e
    subst n
    rw [sub_self,zero_add]
    exact ih (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hp)) (by omega)
end
structure Kit where
  K:Type*
  [field:Field K]
  [order:LinearOrder K]
  [strict:IsStrictOrderedRing K]
scoped instance (k:Kit):Field k.K:=k.field
scoped instance (k:Kit):LinearOrder k.K:=k.order
scoped instance (k:Kit):IsStrictOrderedRing k.K:=k.strict
structure Basis (k:Kit) where
  base:Nat
  env:Nat→k.K
variable (k:Kit) (b:Basis k)
def fork (cut:Nat) (l r:Nat→k.K) (i:Nat):k.K :=
  cond (Nat.ble i cut) (l i) (r i)
def Spot (c:Pack) (x:k.K):Prop :=
  ∃ i,c=Pack.spot (b.base^i)∧b.env i=x
lemma spot_intro (i:Nat) (x:k.K) (q:Nat)
    (hx:b.env i=x) (hq:q=b.base):Spot k b (.spot (Nat.pow q i)) x :=
  ⟨i,by rw [hq];rfl,hx⟩
def Checked (c:Pack):Prop:=c.check b.base=true
lemma checked (c:Pack) (q:Nat) (hq:q=b.base) (hc:c.check q=true) :
    Checked k b c:=by subst q;exact hc
end OAI.NumberTheory.RankCircuits.Tropic
end
end
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Growth
variable (k:Kit)
def Good (signed minus:Bool) (x:k.K):Prop :=
  cond signed (cond minus (x≤0) (0≤x)) (x=0)
def Cmp (g x y:k.K):Prop:=Growth.Grow g x y
def Promo (minus:Bool) (t x:k.K):Prop:=(Growth.Grow 2 t x) ∧ ¬ Good k true minus x
namespace Lin
variable (b:Basis k)
def Zero (c:Pack):Prop:=Decode b.base b.env c 0
private lemma atSpot {c:Pack} {x:k.K} (h:Spot k b c x) :
    Decode b.base b.env c x:=by
  rcases h with ⟨i,rfl,rfl⟩
  exact Decode.spot _
lemma rz (x:k.K) (c:Pack) (h:Spot k b c x) (hx:x=0):Zero k b c:=by
  subst x;exact atSpot k b h
lemma req (x:k.K) (c:Pack) (hx:Spot k b c x) (y:k.K) (d:Pack)
    (hy:Spot k b d y) (e:x=y):Zero k b (c.plus d.swap):=by
  simpa only [Zero,e,add_neg_cancel] using (atSpot k b hx).plus (atSpot k b hy).swap
lemma radd (x:k.K) (c:Pack) (hx:Spot k b c x) (y:k.K) (d:Pack)
    (hy:Spot k b d y) (z:k.K) (f:Pack) (hz:Spot k b f z) (e:x+y=z) :
    Zero k b ((c.plus d).plus f.swap):=by
  simpa only [Zero,e,add_neg_cancel]
    using ((atSpot k b hx).plus (atSpot k b hy)).plus (atSpot k b hz).swap
lemma rscale (x:k.K) (c:Pack) (hx:Spot k b c x) (y:k.K) (d:Pack)
    (hy:Spot k b d y) (n m:Nat) (e:n•x=m•y) :
    Zero k b ((c.times n).plus (d.times m).swap):=by
  simpa only [Zero,e,add_neg_cancel]
    using ((atSpot k b hx).times n).plus ((atSpot k b hy).times m).swap
lemma rzNeg (c:Pack) (h:Zero k b c):Zero k b c.swap:=by
  simpa only [Zero,neg_zero] using Decode.swap h
lemma rzTimes (c:Pack) (h:Zero k b c) (n:Nat):Zero k b (c.times n):=by
  simpa [Zero] using Decode.times h n
lemma rzPlus (c:Pack) (h:Zero k b c) (d:Pack) (g:Zero k b d) :
    Zero k b (c.plus d):=by
  simpa only [Zero,add_zero] using Decode.plus h g
variable (signed:Bool) (t:k.K)
def Ok (x:k.K):Prop:=Good k signed false x∨Growth.Much 2 x t
def NN (c:Pack):Prop:=∃ x:k.K,Decode b.base b.env c x∧Ok k signed t x
lemma ofZero (c:Pack) (h:Zero k b c):NN k b signed t c :=
  ⟨0,h,Or.inl (by cases signed <;> simp [Good])⟩
private lemma mixed {x y:k.K} (hx:Good k signed false x) (hy:Growth.Much 2 y t) :
    Ok k signed t (x+y):=by
  cases signed with
  | false =>
    change x=0 at hx
    rw [hx,zero_add]
    exact Or.inr hy
  | true =>
    change 0≤x at hx
    rcases le_total 0 (x+y) with h | h
    · exact Or.inl h
    · have : |x+y| ≤ |y| := by
        rw [abs_of_nonpos h]
        exact (neg_le_neg (le_add_of_nonneg_left hx)).trans (neg_le_abs _)
      exact Or.inr ((Grow.of_abs_le this).trans_much hy)
lemma plus (c:Pack) (h:NN k b signed t c) (d:Pack) (g:NN k b signed t d) :
    NN k b signed t (c.plus d):=by
  obtain ⟨x,ex,hx⟩:=h
  obtain ⟨y,ey,hy⟩:=g
  refine ⟨x+y,ex.plus ey,?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    cases signed with
    | false =>
      change x=0 at hx;change y=0 at hy
      show x+y=0;rw [hx,hy,add_zero]
    | true=>exact add_nonneg hx hy
  · exact mixed k signed t hx hy
  · rw [add_comm]
    exact mixed k signed t hy hx
  · exact Or.inr (hx.add hy)
lemma times (c:Pack) (h:NN k b signed t c) (n:Nat) :
    NN k b signed t (c.times n):=by
  obtain ⟨x,e,hx⟩:=h
  refine ⟨n•x,e.times n,?_⟩
  rcases hx with hx | hx
  · left
    cases signed with
    | false =>
      change x=0 at hx
      show n•x=0;simp [hx]
    | true =>
      show 0≤n•x;rw [nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hx
  · exact Or.inr ((Grow.nsmul x n).trans_much hx)
variable (minus:Bool)
private lemma good_iff (x:k.K) :
    Good k signed minus x↔Good k signed false (cond minus (-x) x):=by
  cases signed <;> cases minus <;> simp [Good]
private lemma ofSpot (x:k.K) (c:Pack) (h:Spot k b c x) :
    Decode b.base b.env (cond minus c.swap c) (cond minus (-x) x):=by
  cases minus with
  | false=>exact atSpot k b h
  | true=>exact (atSpot k b h).swap
lemma ofGood (x:k.K) (c:Pack) (h:Spot k b c x) (hx:Good k signed minus x) :
    NN k b signed t (cond minus c.swap c) :=
  ⟨_,ofSpot k b minus x c h,Or.inl ((good_iff k signed minus x).mp hx)⟩
lemma ofSmall (x:k.K) (c:Pack) (h:Spot k b c x) (hx:¬ Cmp k 2 t x) :
    NN k b signed t (cond minus c.swap c):=by
  have g:Growth.Grow 2 (cond minus (-x) x) x:=Grow.of_abs_le (by cases minus <;> simp)
  exact ⟨_,ofSpot k b minus x c h,Or.inr (g.trans_much hx)⟩
lemma ofNotPromo (x:k.K) (c:Pack) (h:Spot k b c x) (hx:¬ Promo k minus t x) :
    NN k b true t (cond minus c.swap c):=by
  by_cases g:Good k true minus x
  · exact ofGood k b true t minus x c h g
  · exact ofSmall k b true t minus x c h (fun e=>hx ⟨e,g⟩)
private lemma ok_elim (n:Nat) (hx:¬ Good k signed minus t) :
    ¬ Ok k signed t ((n+1)•cond minus (-t) t):=by
  let x:=cond minus (-t) t
  have h:¬ Good k signed false x:=(good_iff k signed minus t).not.mp hx
  have c:(1:k.K)≤((n+1:Nat):k.K):=by simp
  have p:=zero_lt_one.trans_le c
  show ¬ Ok k signed t ((n+1)•x)
  rw [nsmul_eq_mul]
  intro g
  rcases g with g | g
  · apply h
    cases signed with
    | false=>exact (mul_eq_zero.mp g).resolve_left p.ne'
    | true=>exact nonneg_of_mul_nonneg_right g p
  · apply g
    apply Grow.of_abs_le
    have : |t| = |x| := by cases minus <;> simp [x]
    rw [this,abs_mul,abs_of_pos p]
    exact le_mul_of_one_le_left (abs_nonneg x) c
lemma finish (c:Pack) (h:Spot k b c t)
    (d:Pack) (g:NN k b signed t d) (n:Nat)
    (check:Checked k b (d.plus (((cond minus c.swap c).times (n+1)).swap)))
    (hx:¬ Good k signed minus t):False:=by
  obtain ⟨x,e,good⟩:=g
  have z:=(e.plus (((ofSpot k b minus t c h).times (n+1)).swap)).eq_zero check
  rw [← sub_eq_add_neg,sub_eq_zero] at z
  exact ok_elim k signed t minus n hx (z ▸ good)
end Lin
end OAI.NumberTheory.RankCircuits.Tropic
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tropic.Mag
open OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K]
def unitOf (x:K):Kˣ:=by
  classical
  exact if h:x=0 then 1 else Units.mk0 x h
private lemma unitOf_val {x:K} (h:x≠0):(unitOf x:K)=x:=by
  rw [unitOf,dite_eq_right h]
  rfl
variable (k:Kit)
def Mark (G g:k.K):Prop:=Growth.Grow G (scale g) 1
def join (g h:k.K):k.K:=if scale g ≤ scale h then h else g
lemma rootMark (G:k.K):Mark k G G:=Grow.scale_self _
lemma twoMark (G:k.K):Mark k G 2:=(Grow.scale_self 2).weaken
private lemma viaLe {G g h:k.K} (m:Mark k G h) (l:scale g ≤ scale h) :
    Mark k G g :=
  (Grow.of_abs_le (by simpa only [abs_of_pos (scale_pos (K:=k.K) _)] using l)).trans m
lemma leftMark (G g h:k.K) (m:Mark k G (join k g h)):Mark k G g:=by
  apply viaLe k m
  unfold join;split
  · assumption
  · exact le_rfl
lemma rightMark (G g h:k.K) (m:Mark k G (join k g h)):Mark k G h:=by
  apply viaLe k m
  unfold join;split
  · exact le_rfl
  · exact le_of_not_ge ‹_›
def Out (G g:k.K):Prop:=g≠G
lemma joinOut (G g h:k.K) (l:Out k G g) (r:Out k G h):Out k G (join k g h):=by
  unfold join;split <;> assumption
lemma finish (G:k.K) (p:Out k G G):False:=p rfl
variable (b:Basis k)
def Val (c:Pack) (x:k.K):Prop :=
  ∃ u:k.Kˣ,(u:k.K)=x ∧
    Decode b.base (fun i=>Additive.ofMul (unitOf (b.env i))) c (Additive.ofMul u)
section
variable {c d:Pack} {x y:k.K}
private lemma spotVal (h:Spot k b c x) (nz:x≠0):Val k b c x:=by
  obtain ⟨i,rfl,rfl⟩:=h
  exact ⟨_,unitOf_val nz,Decode.spot _⟩
variable {k b}
private lemma Val.one:Val k b Pack.zero 1:=⟨1,rfl,.nil _⟩
private lemma Val.mul (p:Val k b c x) (q:Val k b d y) :
    Val k b (c.plus d) (x*y):=by
  obtain ⟨u,rfl,h⟩:=p;obtain ⟨v,rfl,g⟩:=q
  exact ⟨u*v,rfl,h.plus g⟩
private lemma Val.inv (p:Val k b c x):Val k b c.swap x⁻¹:=by
  obtain ⟨u,rfl,h⟩:=p
  exact ⟨u⁻¹,Units.val_inv_eq_inv_val _,h.swap⟩
private lemma Val.pow (p:Val k b c x) (n:Nat):Val k b (c.times n) (x^n):=by
  obtain ⟨u,rfl,h⟩:=p
  exact ⟨u^n,Units.val_pow_eq_pow_val _ _,h.times n⟩
private lemma Val.eq_one (p:Val k b c x) (check:Checked k b c):x=1:=by
  obtain ⟨u,rfl,h⟩:=p
  have:u=1:=Additive.ofMul.injective (h.eq_zero check)
  rw [this];rfl
end
def UnitEq (c:Pack):Prop:=Val k b c 1
lemma ofOne (c:Pack) (h:Spot k b c 1):UnitEq k b c :=
  spotVal k b h one_ne_zero
lemma ofMul (x:k.K) (c:Pack) (hx:Spot k b c x)
    (y:k.K) (d:Pack) (hy:Spot k b d y)
    (z:k.K) (e:Pack) (hz:Spot k b e z) (h:x*y=z) (nz:z≠0) :
    UnitEq k b ((c.plus d).plus e.swap):=by
  subst z
  obtain ⟨xn,yn⟩:=mul_ne_zero_iff.mp nz
  simpa only [UnitEq,mul_inv_cancel₀ nz]
    using ((spotVal k b hx xn).mul (spotVal k b hy yn)).mul (spotVal k b hz nz).inv
lemma ofInv (x:k.K) (c:Pack) (hx:Spot k b c x)
    (y:k.K) (d:Pack) (hy:Spot k b d y) (h:x⁻¹=y) (nz:x≠0) :
    UnitEq k b (c.plus d):=by
  subst y
  simpa only [UnitEq,mul_inv_cancel₀ nz]
    using (spotVal k b hx nz).mul (spotVal k b hy (inv_ne_zero nz))
lemma ofPow (x:k.K) (c:Pack) (hx:Spot k b c x)
    (y:k.K) (d:Pack) (hy:Spot k b d y) (n:Nat) (h:x^n=y) (nz:x≠0) :
    UnitEq k b ((c.times n).plus d.swap):=by
  subst y
  have ny:=pow_ne_zero n nz
  simpa only [UnitEq,mul_inv_cancel₀ ny]
    using ((spotVal k b hx nz).pow n).mul (spotVal k b hy ny).inv
lemma negUnit (c:Pack) (h:UnitEq k b c):UnitEq k b c.swap:=by
  simpa only [UnitEq,inv_one] using Val.inv h
variable (G:k.K)
def LB (c:Pack):Prop:=∃ x:k.K,Val k b c x∧Growth.Grow G 1 x
lemma ofUnit (c:Pack) (h:UnitEq k b c):LB k b G c :=
  ⟨_,h,.rfl⟩
lemma zero:LB k b G Pack.zero:=ofUnit k b G _ Val.one
lemma plus (c:Pack) (p:LB k b G c) (d:Pack) (q:LB k b G d) :
    LB k b G (c.plus d):=by
  obtain ⟨x,hx,h⟩:=p;obtain ⟨y,hy,g⟩:=q
  exact ⟨_,hx.mul hy,by simpa using h.mul g⟩
lemma times (c:Pack) (p:LB k b G c) (n:Nat):LB k b G (c.times n):=by
  obtain ⟨x,hx,h⟩:=p
  exact ⟨_,hx.pow n,by simpa using h.pow n⟩
lemma scaleLB (g:k.K) (c:Pack) (hc:Spot k b c (scale g)):LB k b G c:=by
  refine ⟨_,spotVal k b hc (scale_pos g).ne',.of_abs_le ?_⟩
  rw [abs_one,abs_of_pos (scale_pos _)]
  exact one_le_two.trans (two_le_scale g)
lemma marked (g:k.K) (c:Pack) (hc:Spot k b c (scale g)) (m:Mark k G g) :
    LB k b G c.swap:=by
  have nz:=(scale_pos g).ne'
  refine ⟨_,(spotVal k b hc nz).inv,?_⟩
  simpa [mul_inv_cancel₀ nz] using Grow.mul m (Grow.refl (scale g)⁻¹)
private lemma ofGrow {x y:k.K} {c d:Pack} (hx:Spot k b c x)
    (hy:Spot k b d y) (h:Growth.Grow G x y) (nz:x≠0):LB k b G (d.plus c.swap) :=
  ⟨_,(spotVal k b hy (h.nonzero nz)).mul (spotVal k b hx nz).inv,
    by simpa [mul_inv_cancel₀ nz] using h.mul (Grow.refl x⁻¹)⟩
lemma weak (g:k.K) (x:k.K) (c:Pack) (hx:Spot k b c x)
    (y:k.K) (d:Pack) (hy:Spot k b d y) (h:Cmp k g x y) (nz:x≠0)
    (m:Mark k G g):LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (Grow.mono_scale h m) nz
lemma strong (g:k.K) (x:k.K) (c:Pack) (hx:Spot k b c x)
    (y:k.K) (d:Pack) (hy:Spot k b d y) (h:¬ Cmp k g y x) (nz:x≠0) :
    LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (.of_abs_le (Much.abs_lt h).le) nz
private lemma upper {c d:Pack} {x:k.K} (hx:Val k b c x)
    (l:LB k b G d) (check:Checked k b (c.plus d)):Growth.Grow G x 1:=by
  obtain ⟨_,hy,h⟩:=l
  simpa only [mul_one,(hx.mul hy).eq_one check] using (Grow.refl x).mul h
lemma forceMark (g:k.K) (c:Pack) (hc:Spot k b c (scale g))
    (d:Pack) (l:LB k b G d) (check:Checked k b (c.plus d)):Mark k G g :=
  upper k b G (spotVal k b hc (scale_pos _).ne') l check
lemma forceOut (g:k.K) (x:k.K) (c:Pack) (hx:Spot k b c x)
    (y:k.K) (d:Pack) (hy:Spot k b d y) (h:¬ Cmp k g y x) (nz:x≠0)
    (e:Pack) (l:LB k b G e) (check:Checked k b ((d.plus c.swap).plus e)) :
    Out k G g:=by
  intro he;subst g
  apply h
  have v:=(spotVal k b hy (Much.nonzero h)).mul (spotVal k b hx nz).inv
  unfold Cmp
  simpa [mul_assoc,inv_mul_cancel₀ nz] using (upper k b G v l check).mul (Grow.refl x)
end OAI.NumberTheory.RankCircuits.Tropic.Mag
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic.Step
open OAI.NumberTheory.RankCircuits.Growth
variable (k:Kit)
def zero:k.K:=0
def one:k.K:=1
def two:k.K:=2
def cost (g:k.K):=scale g
variable (x y z:k.K)
lemma sign_cover:¬ 0≤x→x≤0:=le_of_not_ge
lemma sign_zero:0≤x→x≤0→x=0:=fun h g=>le_antisymm g h
lemma of_zero (m:Bool):x=0→Good k true m x:=by
  intro h;rw [h];cases m <;> exact le_rfl
lemma pos_one:¬ (1:k.K)≤0:=not_le.mpr zero_lt_one
lemma prod_links (h:x*y=z):z=0↔x=0∨y=0 :=
  h ▸ mul_eq_zero
lemma prod_left (h:x*y=z):x=0→z=0 :=
  fun e=>(prod_links k x y z h).mpr (.inl e)
lemma prod_right (h:x*y=z):y=0→z=0 :=
  fun e=>(prod_links k x y z h).mpr (.inr e)
lemma prod_nz (h:x*y=z):¬ x=0 → ¬ y=0 → ¬ z=0:=by
  rw [← h];exact mul_ne_zero
lemma prod_sign (h:x*y=z) (m n:Bool) :
    Good k true m x→Good k true n y→Good k true (m ^^ n) z:=by
  rw [← h];cases m <;> cases n
  · exact mul_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonneg_of_nonpos_of_nonpos
lemma square (h:x*x=y):0≤y:=h ▸ mul_self_nonneg _
lemma inv_good (h:x⁻¹=y) (s m:Bool):Good k s m y↔Good k s m x:=by
  rw [← h]
  cases s with
  | false=>exact inv_eq_zero
  | true =>
    cases m
    · exact inv_nonneg
    · exact inv_nonpos
lemma pow_zero_link (n:Nat) (h:x^(n+1)=y):y=0↔x=0:=by
  rw [← h];exact pow_eq_zero_iff (Nat.succ_ne_zero _)
lemma pow_even (n:Nat) (h:x^(n+n)=y):0≤y :=
  h ▸ Even.pow_nonneg ⟨n,rfl⟩ _
lemma pow_odd (n:Nat) (h:x^(2*n+1)=y) (m:Bool) :
    Good k true m y↔Good k true m x:=by
  rw [← h]
  have o:Odd (2*n+1):=⟨n,rfl⟩
  cases m
  · exact o.pow_nonneg_iff
  · exact o.pow_nonpos_iff
lemma cmp_z (g x y:k.K) (h:¬ Cmp k g x y):¬ x=0:=Much.nonzero h
lemma cmp_link (g x y:k.K) (h:Cmp k g x y):¬ x=0 → ¬ y=0:=Grow.nonzero h
lemma promo_cmp (m:Bool) (p:Promo k m x y):Cmp k 2 x y:=p.1
lemma promo_sign (m:Bool) (p:Promo k m x y):¬ Good k true m y:=p.2
lemma promo_intro (m:Bool):Cmp k 2 x y → ¬ Good k true m y→Promo k m x y :=
  fun p q=>⟨p,q⟩
lemma cost_pos:¬ cost k x≤0:=not_le.mpr (scale_pos _)
lemma cost_lb:Cmp k 2 x (cost k x) :=
  Grow.of_abs_le (by rw [cost,abs_of_pos (scale_pos x)];exact le_max_right _ _)
lemma cost_ub:¬ Cmp k 2 (cost k x) 1→Cmp k 2 (cost k x) x:=by
  intro h
  rcases le_total |x| 2 with h' | h'
  · exfalso;apply h
    have:cost k x=scale 2:=by simp [cost,scale,max_eq_left h']
    rw [this]
    exact Grow.scale_self _
  · exact Grow.of_abs_le (by simp [cost,scale,max_eq_right h'])
end OAI.NumberTheory.RankCircuits.Tropic.Step
end
end
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic.Op
open OAI.NumberTheory.RankCircuits.Growth
abbrev Strict (K:Type*) [Field K] [LinearOrder K]:=IsStrictOrderedRing K
variable (k:Kit)
abbrev add:k.K→k.K→k.K:=HAdd.hAdd
abbrev sub:k.K→k.K→k.K:=HSub.hSub
abbrev neg:k.K→k.K:=Neg.neg
abbrev mul:k.K→k.K→k.K:=HMul.hMul
abbrev inv:k.K→k.K:=Inv.inv
abbrev div:k.K→k.K→k.K:=HDiv.hDiv
abbrev pow:k.K→Nat→k.K:=HPow.hPow
abbrev zpow:k.K→Int→k.K:=HPow.hPow
abbrev sup:k.K→k.K→k.K:=max
abbrev inf:k.K→k.K→k.K:=min
abbrev absolute:k.K→k.K:=abs
abbrev natCast:Nat→k.K:=Nat.cast
abbrev natural (p:Nat):k.K:=OfNat.ofNat (p+2)
abbrev zero:k.K:=0
abbrev one:k.K:=1
abbrev nsmul:Nat→k.K→k.K:=HSMul.hSMul
abbrev le:k.K→k.K→Prop:=LE.le
abbrev lt:k.K→k.K→Prop:=LT.lt
abbrev ge:k.K→k.K→Prop:=GE.ge
abbrev gt:k.K→k.K→Prop:=GT.gt
abbrev cmp:k.K→k.K→k.K→Prop:=Grow
variable (x y:k.K)
lemma subRow:(x-y)+y=x:=sub_add_cancel _ _
lemma negRow : -x+x=0:=neg_add_cancel _
lemma divRow:x*y⁻¹=x/y:=(div_eq_mul_inv _ _).symm
lemma absRow : |x| = max x (-x):=rfl
lemma powZero:x^(0:Nat)=1:=pow_zero _
lemma powOne:x^(1:Nat)=x:=pow_one _
lemma powSplit (m n:Nat):x^m*x^n=x^(m+n):=(pow_add _ _ _).symm
lemma zpowNat (n:Nat):x^(Int.ofNat n)=x^n:=zpow_natCast _ _
lemma zpowNeg (n:Nat):x^(Int.negSucc n)=(x^(n+1))⁻¹:=zpow_negSucc _ _
lemma powTwo:x*x=x^(2:Nat):=(pow_two _).symm
lemma castRow (n:Nat):(1:Nat)•(n:k.K)=n•(1:k.K):=by
  simp [nsmul_eq_mul]
lemma oneRow:(1:Nat)•(1:k.K)=(1:Nat)•(1:k.K):=rfl
lemma zeroRow:(1:Nat)•(0:k.K)=(0:Nat)•(1:k.K):=by simp
lemma nsmulRow (n:Nat):(1:Nat)•(n•x)=n•x:=one_nsmul _
lemma scalePos (n m:Nat) (h:(n+1)•x=(m+1)•(1:k.K)):¬ x≤0:=by
  intro hx
  simp only [nsmul_eq_mul,mul_one] at h
  have:(((m+1:Nat):k.K))≤0 :=
    h ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  exact not_le.mpr (Nat.cast_pos.mpr (Nat.succ_pos _)) this
lemma scaleZero (n:Nat) (h:(n+1)•x=(0:Nat)•(1:k.K)):x=0:=by
  rw [zero_nsmul,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
lemma aliasEq (h:x=y):(1:Nat)•x=(1:Nat)•y:=by rw [h]
lemma scaleMul (z:k.K) (n m:Nat) (e:x*y=z)
    (h:n•x=m•(1:k.K)):n•z=m•y:=by
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  rw [nsmul_eq_mul,nsmul_eq_mul, ← e, ← mul_assoc,h]
lemma flipMul (z:k.K) (e:x*y=z):y*x=z:=(mul_comm ..).trans e
lemma chain (n m p q:Nat) (e:n•x=m•y)
    (h:p•y=q•(1:k.K)):(n*p)•x=(m*q)•(1:k.K):=by
  simp only [nsmul_eq_mul,Nat.cast_mul,mul_one] at *
  rw [mul_comm (n:k.K),mul_assoc,e,mul_left_comm (p:k.K),h]
lemma scaleInv (n m:Nat) (h:(n+1)•x=(m+1)•(1:k.K)) :
    (m+1)•x⁻¹=(n+1)•(1:k.K):=by
  have p:=lt_of_not_ge (scalePos k x n m h)
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  rw [nsmul_eq_mul,nsmul_eq_mul, ← h,mul_assoc,mul_inv_cancel₀ p.ne']
lemma invZero (h:x=0):(1:Nat)•x⁻¹=(0:Nat)•(1:k.K):=by
  simp [h]
lemma eqSub:(x=y)↔x-y=0:=sub_eq_zero.symm
lemma eqZero:((0:k.K)=x)↔x=0:=eq_comm
lemma leSub:x≤y↔x-y≤0:=sub_nonpos.symm
lemma ltNot:x<y ↔ ¬ y≤x:=not_le.symm
lemma maxX:0 ≤ max x y - x:=sub_nonneg.mpr (le_max_left ..)
lemma maxY:0 ≤ max x y - y:=sub_nonneg.mpr (le_max_right ..)
lemma minX:0≤x - min x y:=sub_nonneg.mpr (min_le_left ..)
lemma minY:0≤y - min x y:=sub_nonneg.mpr (min_le_right ..)
lemma maxComp (h:max x y - x≠0):max x y - y=0:=by
  rcases le_total x y with g | g
  · rw [max_eq_right g,sub_self]
  · rw [max_eq_left g,sub_self] at h;exact (h rfl).elim
lemma minComp (h:x - min x y≠0):y - min x y=0:=by
  rcases le_total y x with g | g
  · rw [min_eq_right g,sub_self]
  · rw [min_eq_left g,sub_self] at h;exact (h rfl).elim
variable (p q:Prop)
lemma orElim (h:p∨q) (n:¬p):q:=h.resolve_left n
lemma impLeft (h:¬p):p→q:=fun x=>(h x).elim
lemma impRight (h:q):p→q:=fun _=>h
lemma impApp (h:p→q) (x:p):q:=h x
lemma iffPos (h:p) (g:q):p↔q:=⟨fun _=>g,fun _=>h⟩
lemma iffNeg (h:¬p) (g:¬q):p↔q:=⟨impLeft p q h,impLeft q p g⟩
end OAI.NumberTheory.RankCircuits.Tropic.Op
end
end
end
section
namespace OAI.NumberTheory.RankCircuits.Tropic.Expand
section
variable (k:Kit) (x y z t r v:k.K)
lemma insOne:1*x=x:=one_mul _
lemma insNil:x*1=x:=mul_one _
lemma insSwap (h:x*t=v):x*(y*t)=y*v:=by rw [← h,mul_left_comm]
lemma insComm:x*y=y*x:=mul_comm _ _
lemma root (h:x*y=z) (g:x*y=v):z=v:=h.symm.trans g
lemma add (h:x+y=z) (hx:x*t=r) (hy:y*t=v) :
    r+v=z*t:=by rw [← hx, ← hy, ← h,add_mul]
lemma sub (h:z+y=x) (hx:x*t=r) (hy:y*t=v) :
    z*t+v=r:=by rw [← hx, ← hy, ← h,add_mul]
lemma mul (h:x*y=z) (hy:y*t=r) (hx:x*r=v) :
    z*t=v:=by rw [← h,mul_assoc,hy,hx]
lemma scale (n m:Nat) (h:n•z=m•x) (hx:x*t=v) :
    n•(z*t)=m•v:=by
  simp only [nsmul_eq_mul] at *
  rw [← mul_assoc,h,mul_assoc,hx]
end
end OAI.NumberTheory.RankCircuits.Tropic.Expand
end
section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u
def sealImpl {α:Sort u} (a:α):{x // x=a}:=⟨a,rfl⟩
def sealOp {α:Sort u} (a:α):α:=(sealImpl a).val
lemma sealOp_eq {α:Sort u} (a:α):sealOp a=a:=(sealImpl a).property
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w
lemma exists_rep_hy {α:Type u} (x:Hy α) :
    ∃ j, ∃ y:Sample→α,Rep j x y :=
  let ⟨_,_,h⟩:=g_surj _ (germEquiv _ x)
  ⟨_,_,rep_hy.mpr h.symm⟩
lemma pair_rep_hy {α:Type u} {β:Type v} (x:Hy α) (y:Hy β) :
    ∃ j, ∃ a:Sample→α, ∃ b:Sample→β,Rep j x a∧Rep j y b :=
  let ⟨_,_,_,h,g⟩:=pair_surj (germEquiv _ x) (germEquiv _ y)
  ⟨_,_,_,rep_hy.mpr h.symm,rep_hy.mpr g.symm⟩
lemma Rep.unique {j:Stage} {I:Obj.{u}} {x z:I} {α:Sample→Type u} {y:∀ i,α i}
    (hx:Rep j x y) (hz:Rep j z y) :
    x=z :=
  payload_inj (hx.trans hz.symm)
def Arr (A:Obj.{u}) (B:Obj.{v}):Obj :=
  readType ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2→ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B)
set_option maxHeartbeats 1500000 in
lemma rep_arr {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB) :
    Rep j (Arr A B) (fun i=>(aA i)→(aB i)) :=
  rep_readType ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2→ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB)
def ieval {A:Obj.{u}} {B:Obj.{v}} (f:Arr A B) (x:A):B :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2→ρ.2)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) A (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2→ρ.2) (Arr A B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) f) x) B (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,af,hf⟩:=(rep_arr (hA.reidx r1) hB).exists_rep f
    obtain ⟨r3,ax,hx⟩:=(((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) A _ x _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2→ρ.2) (Arr A B) _ f _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hf.reidx r3)) hx) ((hB.reidx r2).reidx r3))
set_option maxHeartbeats 1500000 in
lemma rep_ieval {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {f:Arr A B} {af:(i:Sample)→(aA i)→(aB i)} (hf:Rep j f af)
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax) :
    Rep j (ieval f x) (fun i=>(af i) (ax i)) :=
  rep_read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2→ρ.2)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.1.2 ρ.2) (push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) A (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2→ρ.2) (Arr A B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) f) x) B _ _ (models_push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.2) A _ x _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2→ρ.2) (Arr A B) _ f _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB) hf) hx)
instance {A:Obj.{u}} {B:Obj.{v}}:CoeFun (Arr A B) (fun _=>A→B):=⟨ieval⟩
lemma arr_ext {A:Obj.{u}} {B:Obj.{v}} {f g:Arr A B}:(∀ x,f x=g x)→f=g:=by
  intro h
  obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy A B
  obtain ⟨r,F,hf⟩:=(rep_arr ha hb).exists_rep f
  obtain ⟨s,G,hg⟩:=((rep_arr ha hb).reidx r).exists_rep g
  have ha':=(ha.reidx r).reidx s
  have hb':=(hb.reidx r).reidx s
  apply ((hf.reidx s).eq_iff hg).mpr
  have e:=tr_all A _ (fun x=>f x=g x) (fun i x=>F (s i) x=G i x) ha' (by
    intro x t y hy
    exact (rep_ieval (ha'.reidx t) (hb'.reidx t) ((hf.reidx s).reidx t) hy).eq_iff
      (rep_ieval (ha'.reidx t) (hb'.reidx t) (hg.reidx t) hy))
  exact (e.mp h).mono fun _ hx=>funext hx
def iid (A:Obj.{u}):Arr A A :=
  Prog.read ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→ρ.2) (fun ρ => @id ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) (Arr A A) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) (rep_arr hA hA))
set_option maxHeartbeats 1500000 in
lemma rep_iid {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA) :
    Rep j (iid A) (fun i => @id (aA i)) :=
  rep_read ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→ρ.2) (fun ρ => @id ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) (Arr A A) _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA)
def icomp {A:Obj.{u}} {B:Obj.{v}} {C:Obj.{w}} (g:Arr B C) (f:Arr A B):Arr A C :=
  Prog.read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)))×(ρ.1.2→ρ.2)))×(ρ.1.1.1.2→ρ.1.1.2)) (fun ρ=>ρ.1.1.1.1.2→ρ.1.1.2) (fun ρ=>ρ.1.2 ∘ ρ.2) (push ((ρ:((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.1.2→ρ.1.1.2) (Arr A B) (push ((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)) (fun ρ=>ρ.1.2→ρ.2) (Arr B C) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun _=>Type w) (fixed (Type w)) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) C) g) f) (Arr A C) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,aC,hC⟩:=(rep_std r1.stage (Type w)).exists_rep C
    obtain ⟨r3,ag,hg⟩:=(rep_arr (hB.reidx r2) hC).exists_rep g
    obtain ⟨r4,af,hf⟩:=(rep_arr (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3)).exists_rep f
    exact fits _ _ _ _ _ _ (models_push ((ρ:((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.1.2→ρ.1.1.2) (Arr A B) _ f _ _ (models_push ((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)) (fun ρ=>ρ.1.2→ρ.2) (Arr B C) _ g _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun _=>Type w) (fixed (Type w)) _ C _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r4.stage)) ((((hA.reidx r1).reidx r2).reidx r3).reidx r4)) (((hB.reidx r2).reidx r3).reidx r4)) ((hC.reidx r3).reidx r4)) (hg.reidx r4)) hf) (rep_arr ((((hA.reidx r1).reidx r2).reidx r3).reidx r4) ((hC.reidx r3).reidx r4)))
set_option maxHeartbeats 1500000 in
lemma rep_icomp {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {C:Obj.{w}} {aC:(i:Sample)→Type w} (hC:Rep j C aC)
    {g:Arr B C} {ag:(i:Sample)→(aB i)→(aC i)} (hg:Rep j g ag)
    {f:Arr A B} {af:(i:Sample)→(aA i)→(aB i)} (hf:Rep j f af) :
    Rep j (icomp g f) (fun i=>(ag i) ∘ (af i)) :=
  rep_read ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)))×(ρ.1.2→ρ.2)))×(ρ.1.1.1.2→ρ.1.1.2)) (fun ρ=>ρ.1.1.1.1.2→ρ.1.1.2) (fun ρ=>ρ.1.2 ∘ ρ.2) (push ((ρ:((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.1.2→ρ.1.1.2) (Arr A B) (push ((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)) (fun ρ=>ρ.1.2→ρ.2) (Arr B C) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun _=>Type w) (fixed (Type w)) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) C) g) f) (Arr A C) _ _ (models_push ((ρ:((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)))×(ρ.1.2→ρ.2)) (fun ρ=>ρ.1.1.1.2→ρ.1.1.2) (Arr A B) _ f _ _ (models_push ((_:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(Type w)) (fun ρ=>ρ.1.2→ρ.2) (Arr B C) _ g _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun _=>Type w) (fixed (Type w)) _ C _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB) hC) hg) hf)
def iconst {B:Obj.{v}} (A:Obj.{u}) (y:B):Arr A B :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.2)) (fun ρ=>ρ.1.1.2→ρ.1.2) (fun ρ=>fun _:ρ.1.1.2=>ρ.2) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.2) B (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) y) (Arr A B) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,ay,hy⟩:=hB.exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.2) B _ y _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r2.stage)) ((hA.reidx r1).reidx r2)) (hB.reidx r2)) hy) (rep_arr ((hA.reidx r1).reidx r2) (hB.reidx r2)))
set_option maxHeartbeats 1500000 in
lemma rep_iconst {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {y:B} {ay:(i:Sample)→(aB i)} (hy:Rep j y ay) :
    Rep j (iconst A y) (fun i=>fun _:(aA i)=>(ay i)) :=
  rep_read ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.2)) (fun ρ=>ρ.1.1.2→ρ.1.2) (fun ρ=>fun _:ρ.1.1.2=>ρ.2) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.2) B (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) y) (Arr A B) _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.2) B _ y _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB) hy)
section
variable {A:Obj.{u}} {B:Obj.{v}} {C:Obj.{w}}
@[simp] theorem iid_apply (x:A):iid A x=x:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ax,hx⟩:=hA.exists_rep x
  exact ((rep_ieval (hA.reidx r1) (hA.reidx r1) (rep_iid (hA.reidx r1)) hx).eq_iff hx).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem icomp_apply (g:Arr B C) (f:Arr A B) (x:A):icomp g f x=g (f x):=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,aC,hC⟩:=(rep_std r1.stage (Type w)).exists_rep C
  obtain ⟨r3,ag,hg⟩:=(rep_arr (hB.reidx r2) hC).exists_rep g
  obtain ⟨r4,af,hf⟩:=(rep_arr (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3)).exists_rep f
  obtain ⟨r5,ax,hx⟩:=(((((hA.reidx r1).reidx r2).reidx r3).reidx r4)).exists_rep x
  exact ((rep_ieval (((((hA.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (((hC.reidx r3).reidx r4).reidx r5) (rep_icomp (((((hA.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((((hB.reidx r2).reidx r3).reidx r4).reidx r5) (((hC.reidx r3).reidx r4).reidx r5) ((hg.reidx r4).reidx r5) (hf.reidx r5)) hx).eq_iff (rep_ieval ((((hB.reidx r2).reidx r3).reidx r4).reidx r5) (((hC.reidx r3).reidx r4).reidx r5) ((hg.reidx r4).reidx r5) (rep_ieval (((((hA.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((((hB.reidx r2).reidx r3).reidx r4).reidx r5) (hf.reidx r5) hx))).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem iconst_apply (y:B) (x:A):iconst A y x=y:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,ay,hy⟩:=hB.exists_rep y
  obtain ⟨r3,ax,hx⟩:=(((hA.reidx r1).reidx r2)).exists_rep x
  exact ((rep_ieval (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (rep_iconst (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (hy.reidx r3)) hx).eq_iff (hy.reidx r3)).mpr (Eventually.of_forall fun _=>rfl)
end
def ProdObj (A:Obj.{u}) (B:Obj.{v}):Obj :=
  readType ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B)
set_option maxHeartbeats 1500000 in
lemma rep_prod {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB) :
    Rep j (ProdObj A B) (fun i=>(aA i)×(aB i)) :=
  rep_readType ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB)
def ipair {A:Obj.{u}} {B:Obj.{v}} (x:A) (y:B):ProdObj A B :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2)))×(ρ.1.2)) (fun ρ=>ρ.1.1.1.2×ρ.1.1.2) (fun ρ=>(ρ.1.2,ρ.2)) (push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2)) (fun ρ=>ρ.1.2) B (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2) A (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) x) y) (ProdObj A B) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,ax,hx⟩:=((hA.reidx r1)).exists_rep x
    obtain ⟨r3,ay,hy⟩:=((hB.reidx r2)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2)) (fun ρ=>ρ.1.2) B _ y _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2) A _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hx.reidx r3)) hy) (rep_prod (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_ipair {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax)
    {y:B} {ay:(i:Sample)→(aB i)} (hy:Rep j y ay) :
    Rep j (ipair x y) (fun i=>((ax i),(ay i))) :=
  rep_read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2)))×(ρ.1.2)) (fun ρ=>ρ.1.1.1.2×ρ.1.1.2) (fun ρ=>(ρ.1.2,ρ.2)) (push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2)) (fun ρ=>ρ.1.2) B (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2) A (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) x) y) (ProdObj A B) _ _ (models_push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2)) (fun ρ=>ρ.1.2) B _ y _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2) A _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB) hx) hy)
def ifst {A:Obj.{u}} {B:Obj.{v}} (z:ProdObj A B):A :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2×ρ.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.1) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) z) A (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,az,hz⟩:=(rep_prod (hA.reidx r1) hB).exists_rep z
    exact fits _ _ _ _ _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) _ z _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r2.stage)) ((hA.reidx r1).reidx r2)) (hB.reidx r2)) hz) ((hA.reidx r1).reidx r2))
set_option maxHeartbeats 1500000 in
lemma rep_ifst {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {z:ProdObj A B} {az:(i:Sample)→(aA i)×(aB i)} (hz:Rep j z az) :
    Rep j (ifst z) (fun i=>(az i).1) :=
  rep_read ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2×ρ.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.1) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) z) A _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) _ z _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB) hz)
def isnd {A:Obj.{u}} {B:Obj.{v}} (z:ProdObj A B):B :=
  Prog.read ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2×ρ.2)) (fun ρ=>ρ.1.2) (fun ρ=>ρ.2.2) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) z) B (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
    obtain ⟨r2,az,hz⟩:=(rep_prod (hA.reidx r1) hB).exists_rep z
    exact fits _ _ _ _ _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) _ z _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r2.stage)) ((hA.reidx r1).reidx r2)) (hB.reidx r2)) hz) (hB.reidx r2))
set_option maxHeartbeats 1500000 in
lemma rep_isnd {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{v}} {aB:(i:Sample)→Type v} (hB:Rep j B aB)
    {z:ProdObj A B} {az:(i:Sample)→(aA i)×(aB i)} (hz:Rep j z az) :
    Rep j (isnd z) (fun i=>(az i).2) :=
  rep_read ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Type v)))×(ρ.1.2×ρ.2)) (fun ρ=>ρ.1.2) (fun ρ=>ρ.2.2) (push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) z) B _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Type v)) (fun ρ=>ρ.1.2×ρ.2) (ProdObj A B) _ z _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type v) (fixed (Type v)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB) hz)
section
variable {A:Obj.{u}} {B:Obj.{v}}
@[simp] theorem ifst_ipair (x:A) (y:B):ifst (ipair x y)=x:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,ax,hx⟩:=((hA.reidx r1)).exists_rep x
  obtain ⟨r3,ay,hy⟩:=((hB.reidx r2)).exists_rep y
  exact ((rep_ifst (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (rep_ipair (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (hx.reidx r3) hy)).eq_iff (hx.reidx r3)).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem isnd_ipair (x:A) (y:B):isnd (ipair x y)=y:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,ax,hx⟩:=((hA.reidx r1)).exists_rep x
  obtain ⟨r3,ay,hy⟩:=((hB.reidx r2)).exists_rep y
  exact ((rep_isnd (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (rep_ipair (((hA.reidx r1).reidx r2).reidx r3) ((hB.reidx r2).reidx r3) (hx.reidx r3) hy)).eq_iff hy).mpr (Eventually.of_forall fun _=>rfl)
@[simp] theorem ipair_eta (z:ProdObj A B):ipair (ifst z) (isnd z)=z:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,aB,hB⟩:=(rep_std j (Type v)).exists_rep B
  obtain ⟨r2,az,hz⟩:=(rep_prod (hA.reidx r1) hB).exists_rep z
  exact ((rep_ipair ((hA.reidx r1).reidx r2) (hB.reidx r2) (rep_ifst ((hA.reidx r1).reidx r2) (hB.reidx r2) hz) (rep_isnd ((hA.reidx r1).reidx r2) (hB.reidx r2) hz)).eq_iff hz).mpr (Eventually.of_forall fun _=>rfl)
def prodEquiv:(A×B) ≃ (ProdObj A B).El where
  toFun z:=ipair z.1 z.2
  invFun z:=(ifst z,isnd z)
  left_inv _:=by simp
  right_inv _:=by simp
end
def Truth (p:Hy Prop):Prop :=
  readProp ((_:PUnit.{1})×(Prop)) (fun ρ=>ρ.2) (push PUnit.{1} (fun _=>Prop) (fixed Prop) empty p)
set_option maxHeartbeats 1500000 in
lemma rep_truth {j:Stage}
    {p:Hy Prop} {ap:(i:Sample)→Prop} (hp:Rep j p ap) :
    Tr j (Truth p) (fun i=>(ap i)) :=
  tr_readProp ((_:PUnit.{1})×(Prop)) (fun ρ=>ρ.2) (push PUnit.{1} (fun _=>Prop) (fixed Prop) empty p) _ (models_push PUnit.{1} (fun _=>Prop) (fixed Prop) _ p _ _ (models_empty (j:=j)) hp)
@[simp] theorem truth_std (p:Prop):Truth (std p)↔p :=
  (rep_truth (rep_std .first p)).trans eventually_const
lemma truth_ext {p q:Hy Prop}:(Truth p↔Truth q)→p=q:=by
  intro h
  obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy p q
  apply (ha.eq_iff hb).mpr
  exact ((tr_iff _ _ _ _ (rep_truth ha) (rep_truth hb)).mp h).mono fun _ h=>propext h
@[simp] theorem std_truth (p:Hy Prop):std (Truth p)=p:=truth_ext (truth_std _)
abbrev IPred (A:Obj):Obj:=Arr A (fixed Prop)
instance {A:Obj}:Membership A (IPred A):=⟨fun p x=>Truth (p x)⟩
lemma ipred_ext {A:Obj} {p q:IPred A}:(∀ x,x∈p↔x∈q)→p=q :=
  fun h=>arr_ext fun x=>truth_ext (h x)
def IsHFinite (A:Obj.{u}):Prop :=
  readProp ((_:PUnit.{1})×(Type u)) (fun ρ=>Finite ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A)
set_option maxHeartbeats 1500000 in
lemma rep_finite {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA) :
    Tr j (IsHFinite A) (fun i=>Finite (aA i)) :=
  tr_readProp ((_:PUnit.{1})×(Type u)) (fun ρ=>Finite ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA)
abbrev HFinite (A:Obj):=Fact (IsHFinite A)
instance (α:Type u) [Finite α]:HFinite (fixed α) :=
  ⟨(rep_finite (rep_std .first α)).mpr (Eventually.of_forall fun _=>inferInstance)⟩
instance {A:Obj.{u}} {B:Obj.{v}} [a:HFinite A] [b:HFinite B]:HFinite (ProdObj A B):=by
  obtain ⟨j,α,β,hA,hB⟩:=pair_rep_hy A B
  refine ⟨(rep_finite (rep_prod hA hB)).mpr ?_⟩
  filter_upwards [(rep_finite hA).mp a.out,(rep_finite hB).mp b.out] with i hi hj
  exact inferInstanceAs (Finite (α i×β i))
instance {A:Obj.{u}} {B:Obj.{v}} [a:HFinite A] [b:HFinite B]:HFinite (Arr A B):=by
  obtain ⟨j,α,β,hA,hB⟩:=pair_rep_hy A B
  refine ⟨(rep_finite (rep_arr hA hB)).mpr ?_⟩
  filter_upwards [(rep_finite hA).mp a.out,(rep_finite hB).mp b.out] with i hi hj
  exact inferInstanceAs (Finite (α i→β i))
def hcard (A:Obj.{u}):fixed ℕ :=
  Prog.read ((_:PUnit.{1})×(Type u)) (fun _=>ℕ) (fun ρ=>Nat.card ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) (fixed ℕ) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) (rep_std j ℕ))
set_option maxHeartbeats 1500000 in
lemma rep_hcard {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA) :
    Rep j (hcard A) (fun i=>Nat.card (aA i)) :=
  rep_read ((_:PUnit.{1})×(Type u)) (fun _=>ℕ) (fun ρ=>Nat.card ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) (fixed ℕ) _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA)
def ISub {A:Obj.{u}} (p:IPred A):Obj :=
  readType ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p)
set_option maxHeartbeats 1500000 in
lemma rep_isubtype {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {p:IPred A} {ap:(i:Sample)→(aA i)→Prop} (hp:Rep j p ap) :
    Rep j (ISub p) (fun i=>Subtype (ap i)) :=
  rep_readType ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p) _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hp)
instance {A:Obj.{u}} [h:HFinite A] (p:IPred A):HFinite (ISub p):=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ap,hp⟩:=(rep_arr hA (rep_std j Prop)).exists_rep p
  refine ⟨(rep_finite (rep_isubtype (hA.reidx r1) hp)).mpr ?_⟩
  filter_upwards [(rep_finite (hA.reidx r1)).mp h.out] with i hi
  exact inferInstanceAs (Finite (Subtype (ap i)))
def ival {A:Obj.{u}} {p:IPred A} (x:ISub p):A :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(Subtype ρ.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.val) (push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (ISub p) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p) x) A (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,ap,hp⟩:=(rep_arr hA (rep_std j Prop)).exists_rep p
    obtain ⟨r2,ax,hx⟩:=(rep_isubtype (hA.reidx r1) hp).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (ISub p) _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r2.stage)) ((hA.reidx r1).reidx r2)) (hp.reidx r2)) hx) ((hA.reidx r1).reidx r2))
set_option maxHeartbeats 1500000 in
lemma rep_ival {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {p:IPred A} {ap:(i:Sample)→(aA i)→Prop} (hp:Rep j p ap)
    {x:ISub p} {ax:(i:Sample)→Subtype (ap i)} (hx:Rep j x ax) :
    Rep j (ival x) (fun i=>(ax i).val) :=
  rep_read ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(Subtype ρ.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>ρ.2.val) (push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (ISub p) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p) x) A _ _ (models_push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (ISub p) _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hp) hx)
lemma ival_mem {A:Obj.{u}} {p:IPred A} (x:ISub p):ival x∈p:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ap,hp⟩:=(rep_arr hA (rep_std j Prop)).exists_rep p
  obtain ⟨r2,ax,hx⟩:=(rep_isubtype (hA.reidx r1) hp).exists_rep x
  apply (rep_truth (rep_ieval ((hA.reidx r1).reidx r2) (rep_std r2.stage Prop) (hp.reidx r2) (rep_ival ((hA.reidx r1).reidx r2) (hp.reidx r2) hx))).mpr
  exact Eventually.of_forall fun i=>(ax i).property
lemma ival_inj {A:Obj.{u}} {p:IPred A} {x y:ISub p}:ival x=ival y→x=y:=by
  intro e
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ap,hp⟩:=(rep_arr hA (rep_std j Prop)).exists_rep p
  obtain ⟨r2,ax,hx⟩:=(rep_isubtype (hA.reidx r1) hp).exists_rep x
  obtain ⟨r3,ay,hy⟩:=(rep_isubtype ((hA.reidx r1).reidx r2) (hp.reidx r2)).exists_rep y
  apply ((hx.reidx r3).eq_iff hy).mpr
  exact (((rep_ival (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) (hx.reidx r3)).eq_iff (rep_ival (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) hy)).mp e).mono fun i he=>Subtype.ext he
def isub {A:Obj.{u}} {p:IPred A} (x:A) (h:x∈p):ISub p :=
  Prog.read { ρ:((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(ρ.1.2)) // ρ.1.2 ρ.2 } (fun ρ=>Subtype ρ.1.1.2) (fun ρ => @Subtype.mk ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.2 ρ.2) (x∈p) (push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>ρ.1.2) A (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p) x) h) (ISub p) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,ap,hp⟩:=(rep_arr hA (rep_std j Prop)).exists_rep p
    obtain ⟨r2,ax,hx⟩:=((hA.reidx r1)).exists_rep x
    obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((rep_truth (rep_ieval ((hA.reidx r1).reidx r2) (rep_std r2.stage Prop) (hp.reidx r2) hx)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.2 ρ.2) (x∈p) _ h _ ah (models_push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>ρ.1.2) A _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hp.reidx r2).reidx r3)) (hx.reidx r3))) (rep_isubtype (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3)))
set_option maxHeartbeats 1500000 in
lemma rep_isub {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {p:IPred A} {ap:(i:Sample)→(aA i)→Prop} (hp:Rep j p ap)
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax)
    (h:x∈p) (ah:∀ i,(ap i) (ax i)) :
    Rep j (isub x h) (fun i => @Subtype.mk (aA i) (ap i) (ax i) (ah i)) :=
  rep_read { ρ:((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(ρ.1.2)) // ρ.1.2 ρ.2 } (fun ρ=>Subtype ρ.1.1.2) (fun ρ => @Subtype.mk ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.2 ρ.2) (x∈p) (push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>ρ.1.2) A (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p) x) h) (ISub p) _ _ (models_assumeProof ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.2 ρ.2) (x∈p) _ h _ ah (models_push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Prop)) (fun ρ=>ρ.1.2) A _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Prop) (IPred A) _ p _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hp) hx))
@[simp] theorem ival_isub {A:Obj.{u}} {p:IPred A} (x:A) (h:x∈p):ival (isub x h)=x:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ap,hp⟩:=(rep_arr hA (rep_std j Prop)).exists_rep p
  obtain ⟨r2,ax,hx⟩:=((hA.reidx r1)).exists_rep x
  obtain ⟨r3,_,ah⟩:=reindex_of_eventually ((rep_truth (rep_ieval ((hA.reidx r1).reidx r2) (rep_std r2.stage Prop) (hp.reidx r2) hx)).mp h)
  exact ((rep_ival (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) (rep_isub (((hA.reidx r1).reidx r2).reidx r3) ((hp.reidx r2).reidx r3) (hx.reidx r3) h ah)).eq_iff (hx.reidx r3)).mpr (Eventually.of_forall fun _=>rfl)
def subEquiv {A:Obj.{u}} (p:IPred A):{x:A // x∈p} ≃ (ISub p).El where
  toFun x:=isub _ x.2
  invFun y:=⟨_,ival_mem y⟩
  left_inv _:=Subtype.ext (ival_isub ..)
  right_inv _:=ival_inj (ival_isub ..)
def HFin (n:fixed ℕ):Obj :=
  readType ((_:PUnit.{1})×(ℕ)) (fun ρ=>Fin ρ.2) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty n)
set_option maxHeartbeats 1500000 in
lemma rep_hfin {j:Stage}
    {n:Hy ℕ} {an:(i:Sample)→ℕ} (hn:Rep j n an) :
    Rep j (HFin n) (fun i=>Fin (an i)) :=
  rep_readType ((_:PUnit.{1})×(ℕ)) (fun ρ=>Fin ρ.2) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty n) _ (models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ n _ _ (models_empty (j:=j)) hn)
def hval {n:fixed ℕ} (x:HFin n):fixed ℕ :=
  Prog.read ((ρ:((_:PUnit.{1})×(ℕ)))×(Fin ρ.2)) (fun _=>ℕ) (fun ρ=>ρ.2.val) (push ((_:PUnit.{1})×(ℕ)) (fun ρ=>Fin ρ.2) (HFin n) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty n) x) (fixed ℕ) (by
    obtain ⟨j,an,hn⟩:=exists_rep_hy n
    obtain ⟨r1,ax,hx⟩:=(rep_hfin hn).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((_:PUnit.{1})×(ℕ)) (fun ρ=>Fin ρ.2) (HFin n) _ x _ _ (models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ n _ _ (models_empty (j:=r1.stage)) (hn.reidx r1)) hx) (rep_std r1.stage ℕ))
set_option maxHeartbeats 1500000 in
lemma rep_hval {j:Stage}
    {n:Hy ℕ} {an:(i:Sample)→ℕ} (hn:Rep j n an)
    {x:HFin n} {ax:(i:Sample)→Fin (an i)} (hx:Rep j x ax) :
    Rep j (hval x) (fun i=>(ax i).val) :=
  rep_read ((ρ:((_:PUnit.{1})×(ℕ)))×(Fin ρ.2)) (fun _=>ℕ) (fun ρ=>ρ.2.val) (push ((_:PUnit.{1})×(ℕ)) (fun ρ=>Fin ρ.2) (HFin n) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty n) x) (fixed ℕ) _ _ (models_push ((_:PUnit.{1})×(ℕ)) (fun ρ=>Fin ρ.2) (HFin n) _ x _ _ (models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ n _ _ (models_empty (j:=j)) hn) hx)
instance (n:fixed ℕ):HFinite (HFin n):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy n
  exact ⟨(rep_finite (rep_hfin h)).mpr (Eventually.of_forall fun _=>inferInstance)⟩
@[simp] theorem hcard_hFin (n:fixed ℕ):hcard (HFin n)=n:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy n
  exact ((rep_hcard (rep_hfin h)).eq_iff h).mpr (Eventually.of_forall fun i=>by simp)
def DArr {A:Obj.{u}} (B:Arr A (fixed (Type v))):Obj :=
  readType ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)) (fun ρ=>(x:ρ.1.2)→ρ.2 x) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B)
set_option maxHeartbeats 1500000 in
lemma rep_darr {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Arr A (fixed (Type v))} {aB:(i:Sample)→(aA i)→Type v} (hB:Rep j B aB) :
    Rep j (DArr B) (fun i=>(x:(aA i))→(aB i) x) :=
  rep_readType ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)) (fun ρ=>(x:ρ.1.2)→ρ.2 x) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (Arr A (fixed (Type v))) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB)
def deval {A:Obj.{u}} {B:Arr A (fixed (Type v))} (f:DArr B) (x:A):B x :=
  Prog.read ((ρ:((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×((x:ρ.1.2)→ρ.2 x)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2 ρ.2) (fun ρ=>ρ.1.2 ρ.2) (push ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×((x:ρ.1.2)→ρ.2 x)) (fun ρ=>ρ.1.1.2) A (push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)) (fun ρ=>(x:ρ.1.2)→ρ.2 x) (DArr B) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) f) x) (B x) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_arr hA (rep_std j (Type v))).exists_rep B
    obtain ⟨r2,af,hf⟩:=(rep_darr (hA.reidx r1) hB).exists_rep f
    obtain ⟨r3,ax,hx⟩:=(((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×((x:ρ.1.2)→ρ.2 x)) (fun ρ=>ρ.1.1.2) A _ x _ _ (models_push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)) (fun ρ=>(x:ρ.1.2)→ρ.2 x) (DArr B) _ f _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (Arr A (fixed (Type v))) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3)) (hf.reidx r3)) hx) (rep_ieval (((hA.reidx r1).reidx r2).reidx r3) (rep_std r3.stage (Type v)) ((hB.reidx r2).reidx r3) hx))
set_option maxHeartbeats 1500000 in
lemma rep_deval {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Arr A (fixed (Type v))} {aB:(i:Sample)→(aA i)→Type v} (hB:Rep j B aB)
    {f:DArr B} {af:(i:Sample)→(x:(aA i))→(aB i) x} (hf:Rep j f af)
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax) :
    Rep j (deval f x) (fun i=>(af i) (ax i)) :=
  rep_read ((ρ:((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×((x:ρ.1.2)→ρ.2 x)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2 ρ.2) (fun ρ=>ρ.1.2 ρ.2) (push ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×((x:ρ.1.2)→ρ.2 x)) (fun ρ=>ρ.1.1.2) A (push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)) (fun ρ=>(x:ρ.1.2)→ρ.2 x) (DArr B) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (Arr A (fixed (Type v))) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) f) x) (B x) _ _ (models_push ((ρ:((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)))×((x:ρ.1.2)→ρ.2 x)) (fun ρ=>ρ.1.1.2) A _ x _ _ (models_push ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2→Type v)) (fun ρ=>(x:ρ.1.2)→ρ.2 x) (DArr B) _ f _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→Type v) (Arr A (fixed (Type v))) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB) hf) hx)
instance {A:Obj.{u}} {B:Arr A (fixed (Type v))}:CoeFun (DArr B) (fun _=>∀ x,B x):=⟨deval⟩
lemma darr_ext {A:Obj.{u}} {B:Arr A (fixed (Type v))} {f g:DArr B} :
    (∀ x,f x=g x)→f=g:=by
  intro h
  obtain ⟨j,a,ha⟩:=exists_rep_hy A
  obtain ⟨t,b,hb⟩:=(rep_arr ha (rep_std j (Type v))).exists_rep B
  obtain ⟨r,F,hf⟩:=(rep_darr (ha.reidx t) hb).exists_rep f
  obtain ⟨s,G,hg⟩:=((rep_darr (ha.reidx t) hb).reidx r).exists_rep g
  have ha':=((ha.reidx t).reidx r).reidx s
  have hb':=(hb.reidx r).reidx s
  apply ((hf.reidx s).eq_iff hg).mpr
  have e:=tr_all A _ (fun x=>f x=g x) (fun i x=>F (s i) x=G i x) ha' (by
    intro x r' y hy
    exact (rep_deval (ha'.reidx r') (hb'.reidx r') ((hf.reidx s).reidx r') hy).eq_iff
      (rep_deval (ha'.reidx r') (hb'.reidx r') (hg.reidx r') hy))
  exact (e.mp h).mono fun _ hx=>funext hx
instance (α:Type u) [Nonempty α]:Nonempty (Hy α):=⟨std (Classical.arbitrary α)⟩
def itransport (A B:Obj.{u}) (h:A=B) (x:A):B :=
  Prog.read ((ρ:{ ρ:((_:((_:PUnit.{1})×(Type u)))×(Type u)) // ρ.1.2=ρ.2 })×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>cast ρ.1.2 ρ.2) (push { ρ:((_:((_:PUnit.{1})×(Type u)))×(Type u)) // ρ.1.2=ρ.2 } (fun ρ=>ρ.1.1.2) A (assumeProof ((_:((_:PUnit.{1})×(Type u)))×(Type u)) (fun ρ=>ρ.1.2=ρ.2) (A=B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type u) (fixed (Type u)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) h) x) B (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,aB,hB⟩:=(rep_std j (Type u)).exists_rep B
    obtain ⟨r2,_,ah⟩:=reindex_of_eventually (((hA.reidx r1).eq_iff hB).mp h)
    obtain ⟨r3,ax,hx⟩:=(((hA.reidx r1).reidx r2)).exists_rep x
    exact fits _ _ _ _ _ _ (models_push { ρ:((_:((_:PUnit.{1})×(Type u)))×(Type u)) // ρ.1.2=ρ.2 } (fun ρ=>ρ.1.1.2) A _ x _ _ (models_assumeProof ((_:((_:PUnit.{1})×(Type u)))×(Type u)) (fun ρ=>ρ.1.2=ρ.2) (A=B) _ h _ (fun i=>ah (r3 i)) (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type u) (fixed (Type u)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hB.reidx r2).reidx r3))) hx) ((hB.reidx r2).reidx r3))
set_option maxHeartbeats 1500000 in
lemma rep_itransport {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {B:Obj.{u}} {aB:(i:Sample)→Type u} (hB:Rep j B aB)
    (h:A=B) (ah:∀ i,(aA i)=(aB i))
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax) :
    Rep j (itransport A B h x) (fun i=>cast (ah i) (ax i)) :=
  rep_read ((ρ:{ ρ:((_:((_:PUnit.{1})×(Type u)))×(Type u)) // ρ.1.2=ρ.2 })×(ρ.1.1.2)) (fun ρ=>ρ.1.1.2) (fun ρ=>cast ρ.1.2 ρ.2) (push { ρ:((_:((_:PUnit.{1})×(Type u)))×(Type u)) // ρ.1.2=ρ.2 } (fun ρ=>ρ.1.1.2) A (assumeProof ((_:((_:PUnit.{1})×(Type u)))×(Type u)) (fun ρ=>ρ.1.2=ρ.2) (A=B) (push ((_:PUnit.{1})×(Type u)) (fun _=>Type u) (fixed (Type u)) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) B) h) x) B _ _ (models_push { ρ:((_:((_:PUnit.{1})×(Type u)))×(Type u)) // ρ.1.2=ρ.2 } (fun ρ=>ρ.1.1.2) A _ x _ _ (models_assumeProof ((_:((_:PUnit.{1})×(Type u)))×(Type u)) (fun ρ=>ρ.1.2=ρ.2) (A=B) _ h _ ah (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Type u) (fixed (Type u)) _ B _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hB)) hx)
lemma itransport_eq (A B:Obj.{u}) (h:A=B) (x:A):itransport A B h x=(h ▸ x:B):=by
  subst B
  change itransport A A rfl x=x
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ax,hx⟩:=hA.exists_rep x
  exact ((rep_itransport (hA.reidx r1) (hA.reidx r1) rfl (fun i=>rfl) hx).eq_iff hx).mpr (Eventually.of_forall fun _=>rfl)
open Classical
def icond {A:Obj.{u}} (p:Hy Prop) (x y:A):A :=
  Prog.read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Prop)))×(ρ.1.2)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.1.2) (fun ρ=>if ρ.1.1.2 then ρ.1.2 else ρ.2) (push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.1.2) A (push ((_:((_:PUnit.{1})×(Type u)))×(Prop)) (fun ρ=>ρ.1.2) A (push ((_:PUnit.{1})×(Type u)) (fun _=>Prop) (fixed Prop) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p) x) y) A (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,ap,hp⟩:=(rep_std j Prop).exists_rep p
    obtain ⟨r2,ax,hx⟩:=((hA.reidx r1)).exists_rep x
    obtain ⟨r3,ay,hy⟩:=(((hA.reidx r1).reidx r2)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.1.2) A _ y _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Prop)) (fun ρ=>ρ.1.2) A _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Prop) (fixed Prop) _ p _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r3.stage)) (((hA.reidx r1).reidx r2).reidx r3)) ((hp.reidx r2).reidx r3)) (hx.reidx r3)) hy) (((hA.reidx r1).reidx r2).reidx r3))
set_option maxHeartbeats 1500000 in
lemma rep_icond {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {p:Hy Prop} {ap:(i:Sample)→Prop} (hp:Rep j p ap)
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax)
    {y:A} {ay:(i:Sample)→(aA i)} (hy:Rep j y ay) :
    Rep j (icond p x y) (fun i=>if (ap i) then (ax i) else (ay i)) :=
  rep_read ((ρ:((ρ:((_:((_:PUnit.{1})×(Type u)))×(Prop)))×(ρ.1.2)))×(ρ.1.1.2)) (fun ρ=>ρ.1.1.1.2) (fun ρ=>if ρ.1.1.2 then ρ.1.2 else ρ.2) (push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.1.2) A (push ((_:((_:PUnit.{1})×(Type u)))×(Prop)) (fun ρ=>ρ.1.2) A (push ((_:PUnit.{1})×(Type u)) (fun _=>Prop) (fixed Prop) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) p) x) y) A _ _ (models_push ((ρ:((_:((_:PUnit.{1})×(Type u)))×(Prop)))×(ρ.1.2)) (fun ρ=>ρ.1.1.2) A _ y _ _ (models_push ((_:((_:PUnit.{1})×(Type u)))×(Prop)) (fun ρ=>ρ.1.2) A _ x _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun _=>Prop) (fixed Prop) _ p _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hp) hx) hy)
lemma ite_internal {A:Obj} (p:Prop) [Decidable p] (x y:A) :
    (if p then x else y)=icond (truthData p) x y:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ax,hx⟩:=hA.exists_rep x
  obtain ⟨r2,ay,hy⟩:=((hA.reidx r1)).exists_rep y
  have e:=rep_icond ((hA.reidx r1).reidx r2) (rep_std r2.stage p) (hx.reidx r2) hy
  change (if p then x else y)=icond (std p) x y
  by_cases hp:p
  · rw [if_pos hp]
    exact ((hx.reidx r2).eq_iff e).mpr (Eventually.of_forall fun i=>(if_pos hp).symm)
  · rw [if_neg hp]
    exact (hy.eq_iff e).mpr (Eventually.of_forall fun i=>(if_neg hp).symm)
def idx:fixed ℕ:=germ .first Sample.idx
def atIndex (p:ℕ→Prop) (n:fixed ℕ):Prop :=
  readProp ((_:PUnit.{1})×(ℕ)) (fun ρ=>p ρ.2) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty n)
lemma atIndex_idx (p:ℕ→Prop):atIndex p idx ↔ ∀ᶠ i in full,p i.idx:=by
  have h:Rep .first idx Sample.idx:=rep_germ _ _
  exact tr_readProp _ (fun ρ:(_:PUnit.{1})×ℕ=>p ρ.2) _ _
    (models_push _ (fun _=>ℕ) (fixed ℕ) _ idx _ _ models_empty h)
def horizonN:fixed ℕ :=
  Prog.read ((_:PUnit.{1})×(ℕ)) (fun _=>ℕ) (fun ρ=>max ρ.2 (horizonCount ρ.2)) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty idx) (fixed ℕ) (by
    obtain ⟨j,aidx,hidx⟩:=exists_rep_hy idx
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ idx _ _ (models_empty (j:=j)) hidx) (rep_std j ℕ))
def underN (δ b:fixed ℕ) (n:ℕ):Prop :=
  readProp ((_:((_:PUnit.{1})×(ℕ)))×(ℕ)) (fun ρ=>ρ.1.2≤ρ.2^n) (push ((_:PUnit.{1})×(ℕ)) (fun _=>ℕ) (fixed ℕ) (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty b) δ)
class Testable (A:Obj):Prop where
  finite:HFinite A
  card:∃ n:ℕ,underN horizonN (hcard A) n
structure Probe where
  obj:Obj.{3}
  test:Testable obj
instance:Coe Probe Obj:=⟨Probe.obj⟩
instance:CoeSort Probe (Type 3):=⟨fun I=>I.obj.El⟩
instance Probe.testInst (I:Probe):Testable I.obj:=I.test
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w
def IsInternal {A:Obj.{u}} {B:Obj.{v}} (f:A→B):Prop :=
  ∃ g:Arr A B,f=g
lemma isInternal_arr {A:Obj.{u}} {B:Obj.{v}} (f:Arr A B) :
    IsInternal (fun i=>f i):=⟨f,rfl⟩
structure Space where
  Carrier:Type u
  plot {I:Probe}:(I→Carrier)→Prop
  empty {I:Probe} (h:¬Nonempty I) (x:I→Carrier):plot x
  reindex {I J:Probe} {x:I→Carrier} (h:plot x)
    (r:Arr J I):plot (fun j=>x (r j))
  patch {I:Probe} (p:IPred I) {x y z:I→Carrier}
    (hx:plot x) (hy:plot y)
    (hl:∀ i,i∈p→z i=x i)
    (hr:∀ i,i∉p→z i=y i):plot z
instance:CoeSort Space (Type u):=⟨Space.Carrier⟩
lemma switch_exists {A:Obj.{u}} {B:Obj.{v}} (p:IPred A) (f g:Arr A B) :
    ∃ h:Arr A B,(∀ i,i∈p→h i=f i)∧(∀ i,i∉p→h i=g i):=by
  classical
  obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy A B
  obtain ⟨r,P,hp⟩:=(rep_arr ha (rep_std j Prop)).exists_rep p
  obtain ⟨s,F,hf⟩:=((rep_arr ha hb).reidx r).exists_rep f
  obtain ⟨t,G,hg⟩:=(((rep_arr ha hb).reidx r).reidx s).exists_rep g
  have hA:=((ha.reidx r).reidx s).reidx t
  have hB:=((hb.reidx r).reidx s).reidx t
  have hP:=(hp.reidx s).reidx t
  obtain ⟨h,hh⟩:=(rep_arr hA hB).exists_represented
    (fun k i=>if P (s (t k)) i then F (t k) i else G k i)
  refine ⟨h,?_,?_⟩
  · intro i hi
    obtain ⟨q,y,hy⟩:=hA.exists_rep i
    have hq:=rep_truth (rep_ieval (hA.reidx q) (rep_std q.stage Prop) (hP.reidx q) hy)
    apply ((rep_ieval (hA.reidx q) (hB.reidx q) (hh.reidx q) hy).eq_iff
      (rep_ieval (hA.reidx q) (hB.reidx q) ((hf.reidx t).reidx q) hy)).mpr
    exact (hq.mp hi).mono fun k e=>if_pos e
  · intro i hi
    obtain ⟨q,y,hy⟩:=hA.exists_rep i
    have hq:=rep_truth (rep_ieval (hA.reidx q) (rep_std q.stage Prop) (hP.reidx q) hy)
    apply ((rep_ieval (hA.reidx q) (hB.reidx q) (hh.reidx q) hy).eq_iff
      (rep_ieval (hA.reidx q) (hB.reidx q) (hg.reidx q) hy)).mpr
    exact ((tr_not _ _ hq).mp hi).mono fun k e=>if_neg e
lemma Space.locality (S:Space) {I:Probe} (p:IPred I)
    {x:I→S}
    (yes:∀ r:Arr I I,(∀ i,r i∈p)→S.plot (fun i=>x (r i)))
    (no:∀ r:Arr I I,(∀ i,r i∉p)→S.plot (fun i=>x (r i))) :
    S.plot x:=by
  by_cases h:∀ i,i∈p
  · simpa using yes (iid I) (fun _=>h _)
  by_cases g:∀ i,i∉p
  · simpa using no (iid I) (fun _=>g _)
  classical
  obtain ⟨a,ha⟩:=not_forall.mp h
  obtain ⟨b,hb⟩:=not_forall.mp g
  have hb':=not_not.mp hb
  obtain ⟨ry,hy,ey⟩:=switch_exists p (iid I) (iconst I b)
  obtain ⟨rn,hn,en⟩:=switch_exists p (iconst I a) (iid I)
  apply S.patch p (yes ry ?_) (no rn ?_)
  · intro i hi
    rw [hy i hi,iid_apply]
  · intro i hi
    rw [en i hi,iid_apply]
  · intro i
    by_cases hi:i∈p
    · rwa [hy i hi,iid_apply]
    · simpa only [ey i hi,iconst_apply] using hb'
  · intro i
    by_cases hi:i∈p
    · simpa only [hn i hi,iconst_apply] using ha
    · rwa [en i hi,iid_apply]
class Law (α:Sort u) (S:outParam Space.{v}) where
  code:α→S
def Plot {I:Probe} {α:I→Sort u} {S:Space.{v}} [∀ i,Law (α i) S]
    (x:∀ i,α i):Prop:=S.plot (fun i=>Law.code (x i))
def Legal {α:Sort u} {S:Space.{v}} [Law α S] (x:α):Prop :=
  ∀ (I:Probe),Plot (fun _:I=>x)
class AllLegal (α:Sort u) {S:Space.{v}} [Law α S]:Prop where
  legal_all:∀ x:α,Legal x
export AllLegal (legal_all)
lemma Legal.plot {α:Sort u} {S:Space} [Law α S] {x:α} (h:Legal x)
    {I:Probe}:Plot (fun _:I=>x):=h I
section
variable {I:Probe} {α:I→Sort u} {S:Space} [∀ i,Law (α i) S]
lemma Plot.reindex {x:∀ i,α i} (hx:Plot x) {J:Probe} (r:Arr J I) :
    Plot (fun j=>x (r j)):=S.reindex hx r
lemma Plot.legal {x:∀ i,α i} (hx:Plot x) (i:I):Legal (x i):=by
  intro J
  have h:=S.reindex hx (iconst J i)
  have eq:(fun j:J=>Law.code (x (iconst J i j))) =
      fun _=>Law.code (x i) :=
    funext fun j=>congrArg (fun k=>Law.code (x k)) (iconst_apply ..)
  exact (congrArg S.plot eq).mp h
lemma plot_locality (p:IPred I) {x:∀ i,α i}
    (yes:∀ r:Arr I I,(∀ i,r i∈p)→Plot (fun i=>x (r i)))
    (no:∀ r:Arr I I,(∀ i,r i∉p)→Plot (fun i=>x (r i))) :
    Plot x :=
  S.locality p (x:=fun i=>Law.code (x i)) yes no
end
def trivialSpace (α:Type u):Space where
  Carrier:=α
  plot _:=True
  empty _ _:=trivial
  reindex _ _:=trivial
  patch:=by intros;trivial
abbrev Law.trivial (α:Sort u):Law α (trivialSpace Unit):=⟨fun _=>()⟩
instance (p:Prop):Law p (trivialSpace Unit):=Law.trivial p
instance (p:Prop):AllLegal p:=⟨fun _ _=>trivial⟩
lemma plot_proof {I:Probe} {p:I→Prop} (h:∀ i,p i):Plot h:=trivial
abbrev Law.pull {α:Sort u} {β:Sort v} {S:Space}
    [Law β S] (f:α→β):Law α S :=
  ⟨fun x=>Law.code (f x)⟩
instance {α:Sort u} {S:Space} [Law α S] (p:α→Prop) :
    Law (Subtype p) S:=Law.pull Subtype.val
instance {α:Sort u} {S:Space} [Law α S] [AllLegal α] (p:α→Prop) :
    AllLegal (Subtype p):=⟨fun x=>legal_all x.val⟩
instance {α:Sort u} {S:Space} [Law α S] :
    AllLegal {x:α // Legal x}:=⟨fun x=>x.property⟩
def Space.prod (S:Space.{u}) (T:Space.{v}):Space where
  Carrier:=S×T
  plot x:=S.plot (fun i=>(x i).1)∧T.plot (fun i=>(x i).2)
  empty h _:=⟨S.empty h _,T.empty h _⟩
  reindex h r:=⟨S.reindex h.1 r,T.reindex h.2 r⟩
  patch:=by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h=>congrArg Prod.fst (hl _ h))
        (fun _ h=>congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h=>congrArg Prod.snd (hl _ h))
        (fun _ h=>congrArg Prod.snd (hr _ h))⟩
instance {α:Type u} {β:Type v} {S:Space} {T:Space} [Law α S] [Law β T] :
    Law (α×β) (S.prod T):=⟨fun x=>(Law.code x.1,Law.code x.2)⟩
instance {α:Type u} {β:Type v} {S:Space} {T:Space}
    [Law α S] [Law β T] [AllLegal α] [AllLegal β] :
    AllLegal (α×β) :=
  ⟨fun x I=>⟨legal_all x.1 I,legal_all x.2 I⟩⟩
instance {α:Type u} {β:α→Type v} {S:Space} {T:Space}
    [Law α S] [∀ x,Law (β x) T] :
    Law (Sigma β) (S.prod T):=⟨fun x=>(Law.code x.1,Law.code x.2)⟩
instance {α:Type u} {β:α→Type v} {S:Space} {T:Space}
    [Law α S] [∀ x,Law (β x) T] [AllLegal α] [∀ x,AllLegal (β x)] :
    AllLegal (Sigma β) :=
  ⟨fun x I=>⟨legal_all x.1 I,legal_all x.2 I⟩⟩
def Space.hom (S:Space.{u}) (T:Space.{v}):Space where
  Carrier:=S→T→Prop
  plot {I} f :=
    ∀ (J:Probe) (r:Arr J I) (x:J→S) (y:J→T),
      S.plot x→(∀ j,f (r j) (x j) (y j))→T.plot y
  empty h _ _ r _ _ _ _:=T.empty (fun ⟨j⟩=>h ⟨r j⟩) _
  reindex h r J e x y hx hxy :=
    h J (icomp r e) x y hx (fun j=>by rw [icomp_apply];exact hxy j)
  patch:=by
    intro I p f g h hf hg hl hr J r x y hx hxy
    apply T.locality (icomp p r)
    · intro e he
      refine hf J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy:r (e j)∈p:=by
        change Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hl _ hy]
      exact hxy _
    · intro e he
      refine hg J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy:r (e j)∉p:=by
        change ¬Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hr _ hy]
      exact hxy _
instance {α:Sort u} {β:α→Type v} {S:Space} {T:Space}
    [Law α S] [∀ x,Law (β x) T] :
    Law (∀ x,β x) (S.hom T) :=
  ⟨fun f a b=>∃ x,Law.code x=a∧Law.code (f x)=b⟩
section
variable {I:Probe} {α:I→Sort u} {β:∀ i,α i→Type v}
variable {S:Space} {T:Space}
variable [∀ i,Law (α i) S] [∀ i x,Law (β i x) T]
lemma plot_fun {f:∀ i x,β i x}
    (h:∀ (J:Probe) (r:Arr J I) (x:∀ j,α (r j)),Plot x →
      Plot (fun j=>f (r j) (x j))) :
    Plot f:=by
  intro J r a b ha hab
  change ∀ j, ∃ x,Law.code x=a j∧Law.code (f (r j) x)=b j at hab
  have hs:∃ x:∀ j,α (r j),(∀ j,Law.code (x j)=a j) ∧
      (∀ j,Law.code (f (r j) (x j))=b j):=by
    choose x hx hy using hab
    exact ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩:=hs
  rw [← funext hx] at ha
  rw [← funext hy]
  exact h J r x ha
lemma Plot.app {f:∀ i x,β i x} (hf:Plot f) {x:∀ i,α i} (hx:Plot x) :
    Plot (fun i=>f i (x i)) :=
  hf I (iid I) _ _ hx (by
    intro i
    rw [iid_apply]
    exact ⟨_,rfl,rfl⟩)
end
section
variable {α:Sort u} {β:α→Type v} {S:Space} {T:Space}
variable [Law α S] [∀ x,Law (β x) T]
lemma legal_fun {f:∀ x,β x}
    (h:∀ (I:Probe) (x:I→α),Plot x→Plot (fun i=>f (x i))) :
    Legal f :=
  fun _=>plot_fun (fun J _=>h J)
lemma Legal.app {f:∀ x,β x} (hf:Legal f) {x:α} (hx:Legal x) :
    Legal (f x) :=
  fun _=>Plot.app hf.plot hx.plot
lemma Legal.map {f:∀ x,β x} (hf:Legal f) {I:Probe} {x:I→α} (hx:Plot x) :
    Plot (fun i=>f (x i)) :=
  Plot.app hf.plot hx
end
def Space.witness (S:Space.{u}):Space where
  Carrier:=S→Prop
  plot {I} c:=∃ w:I→S,S.plot w ∧ ∀ i,c i (w i)
  empty h _ :=
    ⟨fun i=>(h ⟨i⟩).elim,S.empty h _,fun i=>(h ⟨i⟩).elim⟩
  reindex h r :=
    let ⟨_,hw,hc⟩:=h
    ⟨_,S.reindex hw r,fun _=>hc _⟩
  patch:=by
    classical
    rintro I p x y z ⟨a,ha,hxa⟩ ⟨b,hb,hyb⟩ hl hr
    refine ⟨fun i=>if i∈p then a i else b i,
      S.patch p ha hb (fun _ h=>ite_eq_left h) (fun _ h=>ite_eq_right h),fun i => ?_⟩
    dsimp
    split
    · rename_i h
      rw [hl _ h]
      exact hxa _
    · rename_i h
      rw [hr _ h]
      exact hyb _
abbrev Law.present {α:Sort u} {β:Sort v}
    {S:Space} [Law α S] (R:α→β→Prop):Law β S.witness :=
  ⟨fun b w=>∃ a,Law.code a=w∧R a b⟩
lemma plot_present {I:Probe} {α:I→Sort u} {β:I→Sort v}
    {S:Space} [∀ i,Law (α i) S] (R:∀ i,α i→β i→Prop) (b:∀ i,β i) :
    @Plot I β _ (fun i=>Law.present (R i)) b ↔
      ∃ a,Plot a ∧ ∀ i,R i (a i) (b i):=by
  constructor
  · rintro ⟨w,hw,h⟩
    change ∀ i, ∃ x,Law.code x=w i∧R i x (b i) at h
    choose a ha hab using h
    rw [← funext ha] at hw
    exact ⟨_,hw,hab⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,ha,fun i=>⟨a i,rfl,h i⟩⟩
lemma legal_present {α:Sort u} {β:Sort v} {S:Space} [Law α S]
    {R:α→β→Prop} {a b} (ha:Legal a) (h:R a b) :
    @Legal β _ (Law.present R) b :=
  fun _=>(plot_present (fun _=>R) _).mpr ⟨_,ha.plot,fun _=>h⟩
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Transfer Transfer.Prog GermKit
universe u v w
lemma IsInternal.comp {A:Obj.{u}} {B:Obj.{v}} {C:Obj.{w}}
    {f:B→C} (hf:IsInternal f) {g:A→B} (hg:IsInternal g) :
    IsInternal (fun x=>f (g x)):=by
  rcases hf with ⟨f,rfl⟩
  rcases hg with ⟨g,rfl⟩
  exact ⟨icomp f g,funext fun _=>(icomp_apply ..).symm⟩
lemma isInternal_const (A:Obj.{u}) {B:Obj.{v}} (y:B) :
    IsInternal (fun _:A=>y) :=
  ⟨iconst A y,funext fun _=>(iconst_apply ..).symm⟩
def internalSpace (A:Obj.{u}):Space where
  Carrier:=A
  plot:=IsInternal
  empty {I} h _:=by
    obtain ⟨f⟩:Nonempty (Arr I A):=by
      obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy I.obj A
      apply (tr_nonempty _ _ (rep_arr ha hb)).mpr
      exact ((tr_not _ _ (tr_nonempty _ _ ha)).mp h).mono fun k e=>⟨fun i=>(e ⟨i⟩).elim⟩
    exact ⟨f,funext fun i=>(h ⟨i⟩).elim⟩
  reindex h r:=h.comp (isInternal_arr r)
  patch:=by
    rintro I p x y z ⟨f,rfl⟩ ⟨g,rfl⟩ hl hr
    obtain ⟨h,hf,hg⟩:=switch_exists p f g
    refine ⟨h,funext fun i => ?_⟩
    by_cases hi:i∈p
    · exact (hl i hi).trans (hf i hi).symm
    · exact (hr i hi).trans (hg i hi).symm
abbrev Dyn:=fixed GermKit.D
def ibox {A:Obj.{u}} (x:A):Dyn.{u} :=
  Prog.read ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2)) (fun ρ=>GermKit.D.{u}) (fun ρ=>GermKit.D.mk ρ.1.2 ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2) A (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) x) Dyn.{u} (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    obtain ⟨r1,ax,hx⟩:=hA.exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2) A _ x _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=r1.stage)) (hA.reidx r1)) hx) (rep_std r1.stage GermKit.D.{u}))
set_option maxHeartbeats 1500000 in
lemma rep_ibox {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA)
    {x:A} {ax:(i:Sample)→(aA i)} (hx:Rep j x ax) :
    Rep j (ibox x) (fun i=>GermKit.D.mk (aA i) (ax i)) :=
  rep_read ((ρ:((_:PUnit.{1})×(Type u)))×(ρ.2)) (fun ρ=>GermKit.D.{u}) (fun ρ=>GermKit.D.mk ρ.1.2 ρ.2) (push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2) A (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) x) Dyn.{u} _ _ (models_push ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2) A _ x _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) hx)
def iboxFn (A:Obj.{u}):Arr A Dyn.{u} :=
  Prog.read ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→GermKit.D.{u}) (fun ρ=>GermKit.D.mk ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) (Arr A Dyn.{u}) (by
    obtain ⟨j,aA,hA⟩:=exists_rep_hy A
    exact fits _ _ _ _ _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA) (rep_arr hA (rep_std j GermKit.D.{u})))
set_option maxHeartbeats 1500000 in
lemma rep_iboxFn {j:Stage}
    {A:Obj.{u}} {aA:(i:Sample)→Type u} (hA:Rep j A aA) :
    Rep j (iboxFn A) (fun i=>GermKit.D.mk (aA i)) :=
  rep_read ((_:PUnit.{1})×(Type u)) (fun ρ=>ρ.2→GermKit.D.{u}) (fun ρ=>GermKit.D.mk ρ.2) (push PUnit.{1} (fun _=>Type u) (fixed (Type u)) empty A) (Arr A Dyn.{u}) _ _ (models_push PUnit.{1} (fun _=>Type u) (fixed (Type u)) _ A _ _ (models_empty (j:=j)) hA)
lemma ibox_inj {A:Obj.{u}} {x y:A}:ibox x=ibox y→x=y:=by
  intro e
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ax,hx⟩:=hA.exists_rep x
  obtain ⟨r2,ay,hy⟩:=((hA.reidx r1)).exists_rep y
  apply ((hx.reidx r2).eq_iff hy).mpr
  exact (((rep_ibox ((hA.reidx r1).reidx r2) (hx.reidx r2)).eq_iff (rep_ibox ((hA.reidx r1).reidx r2) hy)).mp e).mono fun _ h=>GermKit.dyn_inj h
lemma ibox_apply {A:Obj.{u}} (x:A):ibox x=iboxFn A x:=by
  obtain ⟨j,aA,hA⟩:=exists_rep_hy A
  obtain ⟨r1,ax,hx⟩:=hA.exists_rep x
  exact ((rep_ibox (hA.reidx r1) hx).eq_iff (rep_ieval (hA.reidx r1) (rep_std r1.stage GermKit.D.{u}) (rep_iboxFn (hA.reidx r1)) hx)).mpr (Eventually.of_forall fun _=>rfl)
lemma unbox_arr {A:Obj.{u}} {B:Obj.{v}} (g:Arr A Dyn.{v})
    (h:∀ i, ∃ y:B,ibox y=g i) :
    ∃ f:Arr A B, ∀ i,ibox (f i)=g i:=by
  obtain ⟨j,α,β,hα,hβ⟩:=pair_rep_hy A B
  obtain ⟨r,G,hg⟩:=(rep_arr hα (rep_std j GermKit.D.{v})).exists_rep g
  have ha:=hα.reidx r
  have hb:=hβ.reidx r
  have ht:=tr_all A _ (fun i=>∃ y:B,ibox y=g i)
      (fun k x=>∃ y:β (r k),GermKit.D.mk _ y=G k x) ha (by
    intro i t x hx
    have hi:=hb.reidx t
    apply tr_ex _ _ _ _ hi
    intro y s Y hy
    exact (rep_ibox (hi.reidx s) hy).eq_iff
      (rep_ieval ((ha.reidx t).reidx s) (rep_std s.stage GermKit.D.{v})
        ((hg.reidx t).reidx s) (hx.reidx s)))
  obtain ⟨t,_,ht'⟩:=reindex_of_eventually (ht.mp h)
  choose F hF using ht'
  obtain ⟨f,hf⟩:=(rep_arr (ha.reidx t) (hb.reidx t)).exists_represented F
  refine ⟨f,fun i => ?_⟩
  obtain ⟨s,x,hx⟩:=(ha.reidx t).exists_rep i
  have hs:=(ha.reidx t).reidx s
  have hs':=(hb.reidx t).reidx s
  apply ((rep_ibox hs' (rep_ieval hs hs' (hf.reidx s) hx)).eq_iff
    (rep_ieval hs (rep_std s.stage GermKit.D.{v}) ((hg.reidx t).reidx s) hx)).mpr
  exact Eventually.of_forall fun k=>hF (s k) (x k)
lemma unbox_dep {A:Obj.{u}} {B:Arr A (fixed (Type v))} (g:Arr A Dyn.{v})
    (h:∀ i, ∃ y:B i,ibox y=g i) :
    ∃ f:DArr B, ∀ i,ibox (f i)=g i:=by
  obtain ⟨j,α,hα⟩:=exists_rep_hy A
  obtain ⟨q,β,hβ⟩:=(rep_arr hα (rep_std j (Type v))).exists_rep B
  obtain ⟨r,G,hg⟩:=(rep_arr (hα.reidx q) (rep_std q.stage GermKit.D.{v})).exists_rep g
  have ha:=(hα.reidx q).reidx r
  have hb:=hβ.reidx r
  have ht:=tr_all A _ (fun i=>∃ y:B i,ibox y=g i)
      (fun k x=>∃ y:β (r k) x,GermKit.D.mk _ y=G k x) ha (by
    intro i t x hx
    have hi:=rep_ieval (ha.reidx t) (rep_std t.stage (Type v)) (hb.reidx t) hx
    apply tr_ex _ _ _ _ hi
    intro y s Y hy
    exact (rep_ibox (hi.reidx s) hy).eq_iff
      (rep_ieval ((ha.reidx t).reidx s) (rep_std s.stage GermKit.D.{v})
        ((hg.reidx t).reidx s) (hx.reidx s)))
  obtain ⟨t,_,ht'⟩:=reindex_of_eventually (ht.mp h)
  choose F hF using ht'
  obtain ⟨f,hf⟩:=(rep_darr (ha.reidx t) (hb.reidx t)).exists_represented F
  refine ⟨f,fun i => ?_⟩
  obtain ⟨s,x,hx⟩:=(ha.reidx t).exists_rep i
  have hs:=(ha.reidx t).reidx s
  have hs':=(hb.reidx t).reidx s
  apply ((rep_ibox (rep_ieval hs (rep_std s.stage (Type v)) hs' hx) (rep_deval hs hs' (hf.reidx s) hx)).eq_iff
    (rep_ieval hs (rep_std s.stage GermKit.D.{v}) ((hg.reidx t).reidx s) hx)).mpr
  exact Eventually.of_forall fun k=>hF (s k) (x k)
instance (A:Obj.{u}):Law A (internalSpace Dyn.{u}):=⟨ibox⟩
instance (A:Obj):AllLegal A :=
  ⟨fun x I=>isInternal_const I (ibox x)⟩
lemma plot_internal {I:Probe} {A:Obj.{u}} (x:I→A) :
    Plot x↔IsInternal x:=by
  change IsInternal (fun i=>ibox (x i))↔_
  constructor
  · rintro ⟨g,hg⟩
    have h:∀ i, ∃ a:A,ibox a=g i:=fun i=>⟨x i,congrFun hg i⟩
    obtain ⟨f,hf⟩:∃ f:Arr I A, ∀ i,ibox (f i)=g i:=by
      exact unbox_arr g h
    exact ⟨f,funext fun i=>ibox_inj ((congrFun hg i).trans (hf i).symm)⟩
  · intro h
    apply IsInternal.comp _ h
    exact ⟨iboxFn A,funext fun x=>ibox_apply x⟩
lemma Plot.internal {I:Probe} {A:Obj.{u}} {x:I→A}
    (h:Plot x):IsInternal x :=
  (plot_internal x).mp h
lemma plot_arr {I:Probe} {A:Obj.{u}} (x:Arr I A) :
    Plot (fun i=>x i) :=
  (plot_internal _).mpr (isInternal_arr x)
lemma plot_id (I:Probe):Plot (fun i:I=>i) :=
  (plot_internal _).mpr ⟨iid I,funext fun _=>(iid_apply ..).symm⟩
lemma IsInternal.legal {A:Obj.{u}} {B:Obj.{v}} {f:A→B}
    (hf:IsInternal f):Legal f :=
  legal_fun fun _ _ hx=>(plot_internal _).mpr (hf.comp hx.internal)
lemma plot_iff_legal {I:Probe} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
    {x:∀ i,α i}:Plot x↔Legal x:=by
  constructor
  · intro h
    apply legal_fun
    intro J r hr
    obtain ⟨r,rfl⟩:=hr.internal
    exact h.reindex r
  · exact fun h=>h.map (plot_id I)
lemma Plot.asLegal {I:Probe} {α:I→Type u} {S:Space} [∀ i,Law (α i) S]
    {x:∀ i,α i} (h:Plot x):Legal x :=
  plot_iff_legal.mp h
lemma Testable.exists_retract {A:Obj} [h:Testable A] :
    ∃ (I:Probe) (r:Arr I A) (s:Arr A I), ∀ a,r (s a)=a:=by
  obtain ⟨ha,h⟩:=h
  obtain ⟨I,fin,eq,b⟩:∃ I:Obj.{3},HFinite I∧hcard I=hcard A ∧
      ∃ (r:Arr I A) (s:Arr A I), ∀ a,r (s a)=a:=by
    obtain ⟨j,a,hA⟩:=exists_rep_hy A
    obtain ⟨r,_,hr⟩:=reindex_of_eventually ((rep_finite hA).mp ha.out)
    letI:∀ i,Finite (a (r i)):=hr
    letI:∀ i,Fintype (a (r i)):=fun i=>Fintype.ofFinite _
    let T:=fun i=>ULift.{3} (Fin (Fintype.card (a (r i))))
    let e:∀ i,a (r i) ≃ T i:=fun i=>(Fintype.equivFin _).trans Equiv.ulift.symm
    let I:Obj.{3}:=germ r.stage T
    have hi:Rep r.stage I T:=rep_germ _ _
    have hA':=hA.reidx r
    have hf:HFinite I:=⟨(rep_finite hi).mpr (Eventually.of_forall fun i=>inferInstanceAs (Finite (T i)))⟩
    have hc:=((rep_hcard hi).eq_iff (rep_hcard hA')).mpr
      (Eventually.of_forall fun i=>Nat.card_congr (e i).symm)
    obtain ⟨f,hf'⟩:=(rep_arr hi hA').exists_represented (fun i=>(e i).symm)
    obtain ⟨g,hg'⟩:=(rep_arr hA' hi).exists_represented (fun i=>e i)
    refine ⟨I,hf,hc,f,g,fun x => ?_⟩
    obtain ⟨t,y,hy⟩:=hA'.exists_rep x
    apply ((rep_ieval (hi.reidx t) (hA'.reidx t) (hf'.reidx t)
      (rep_ieval (hA'.reidx t) (hi.reidx t) (hg'.reidx t) hy)).eq_iff hy).mpr
    exact Eventually.of_forall fun i=>(e (t i)).left_inv (y i)
  exact ⟨⟨I,fin,eq ▸ h⟩,b⟩
lemma Legal.internal {A:Obj.{u}} {B:Obj.{v}} [Testable A] {f:A→B}
    (h:Legal f):IsInternal f:=by
  obtain ⟨I,r,s,e⟩:=Testable.exists_retract (A:=A)
  have:=(h.map (plot_arr r)).internal.comp (isInternal_arr s)
  simpa [e] using this
instance:Law Prop (internalSpace (fixed Prop)):=⟨std⟩
instance:AllLegal Prop:=⟨fun p I=>isInternal_const I (std p)⟩
def IsPredicate {A:Obj} (p:A→Prop):Prop :=
  ∃ q:IPred A, ∀ a,p a↔a∈q
lemma predicate_iff {A:Obj} (p:A→Prop) :
    IsPredicate p↔IsInternal (fun a=>std (p a)):=by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,funext fun a=>truth_ext ((truth_std _).trans (h a))⟩
  · rintro ⟨q,h⟩
    exact ⟨q,fun a=>(truth_std _).symm.trans
      (iff_of_eq (congrArg Truth (congrFun h a)))⟩
lemma plot_prop {I:Probe} (p:I→Prop) :
    Plot p↔IsPredicate p :=
  (predicate_iff p).symm
lemma legal_std_prop:Legal (fun p:Prop=>std p) :=
  legal_fun fun _ _ h=>(plot_internal _).mpr h
lemma legal_truth:Legal Truth :=
  legal_fun fun _ x h =>
    show IsInternal (fun i=>std (Truth (x i))) from by simpa using h.internal
lemma Legal.predicate {A:Obj} [Testable A] {p:A→Prop} (h:Legal p) :
    IsPredicate p :=
  (predicate_iff p).mpr <| Legal.internal <|
    legal_fun fun _ _ hx=>legal_std_prop.map (h.map hx)
lemma IsPredicate.legal {A:Obj} {p:A→Prop} (h:IsPredicate p):Legal p :=
  legal_fun fun _ _ hx=>((predicate_iff p).mp h).comp hx.internal
lemma plot_ibox {I:Probe} {A:I→Obj} {x:∀ i,A i} (h:Plot x) :
    Plot (fun i=>ibox (x i)) :=
  (plot_internal _).mpr h
lemma Legal.dinternal {A:Obj.{u}} [Testable A] {B:Arr A (fixed (Type v))}
    {x:∀ a,B a} (h:Legal x) :
    ∃ g:DArr B,x=g:=by
  have hx:Legal (fun a=>ibox (x a)) :=
    legal_fun fun _ _ hr=>plot_ibox (h.map hr)
  obtain ⟨f,hf⟩:=hx.internal
  have t:∀ a, ∃ y:B a,ibox y=f a:=fun a=>⟨x a,congrFun hf a⟩
  obtain ⟨g,hg⟩:∃ g:DArr B, ∀ a,ibox (g a)=f a:=by
    exact unbox_dep f t
  exact ⟨g,funext fun a=>ibox_inj ((congrFun hf a).trans (hg a).symm)⟩
lemma legal_auto {α:Sort u} {S:Space} [Law α S] [AllLegal α]
    (x:α):Legal x:=legal_all x
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter
structure Param where
  t:ℕ
  t_big:Real.exp 1e100≤t
set_option maxRecDepth 8192 in
def large:Filter Param:=comap Param.t atTop
namespace Param
set_option maxRecDepth 8192 in
def a:ℕ:=200
set_option maxRecDepth 8192 in
def A:ℕ:=2000
set_option maxRecDepth 8192 in
def C:ℕ:=20000000
set_option maxRecDepth 8192 in
def B:ℕ:=200000000
set_option maxRecDepth 8192 in
def pow2Aux (n:ℕ):{ x:ℕ // x=2^n }:=Classical.choice ⟨⟨_,rfl⟩⟩
set_option maxRecDepth 8192 in
def r (u:Param):ℕ:=pow2Aux u.t
set_option maxRecDepth 8192 in
lemma r_eq (u:Param):u.r=2^u.t:=(pow2Aux _).2
set_option maxRecDepth 8192 in
def X (u:Param):ℝ:=u.r
set_option maxRecDepth 8192 in
def P (u:Param):ℝ:=u.X^100
set_option maxRecDepth 8192 in
def h (u:Param):ℝ:=Real.log u.X
set_option maxRecDepth 8192 in
def L (u:Param):ℝ:=u.h*100
variable (u:Param)
set_option maxRecDepth 8192 in
lemma t_pos:0<u.t:=by have e:=lt_of_lt_of_le (Real.exp_pos _) u.t_big;exact_mod_cast e
set_option maxRecDepth 8192 in
lemma r_pos:0<u.r:=by rw [r_eq];exact Nat.two_pow_pos _
set_option maxRecDepth 8192 in
instance:NeZero u.r:=⟨u.r_pos.ne'⟩
set_option maxRecDepth 8192 in
def D (u:Param):ℕ:=pow2Aux ((100*B)*u.t)
set_option maxRecDepth 8192 in
lemma D_dyadic:u.D=2^((100*B)*u.t):=(pow2Aux _).2
set_option maxRecDepth 8192 in
lemma D_eq:u.D=u.r^(100*B):=by
  rw [r_eq, ← pow_mul,D_dyadic]
  exact congrArg _ (Nat.mul_comm ..)
set_option maxRecDepth 8192 in
lemma D_real:(u.D:ℝ)=u.X^((100*B):ℕ):=by
  rw [D_eq,Nat.cast_pow]
  rfl
set_option maxRecDepth 8192 in
lemma D_pos:0<u.D:=by rw [D_dyadic];exact Nat.two_pow_pos _
set_option maxRecDepth 8192 in
instance:NeZero u.D:=⟨u.D_pos.ne'⟩
set_option maxRecDepth 8192 in
def d (u:Param):ℕ:=pow2Aux (10000*u.t)
set_option maxRecDepth 8192 in
lemma d_dyadic:u.d=2^(10000*u.t):=(pow2Aux _).2
set_option maxRecDepth 8192 in
lemma d_eq:u.d=u.r^10000:=by
  rw [r_eq, ← pow_mul,d_dyadic]
  exact congrArg _ (Nat.mul_comm ..)
set_option maxRecDepth 8192 in
lemma d_real:(u.d:ℝ)=u.X^(10000:ℕ):=by
  rw [d_eq,Nat.cast_pow]
  rfl
set_option maxRecDepth 8192 in
lemma d_pos:0<u.d:=by rw [d_dyadic];exact Nat.two_pow_pos _
set_option maxRecDepth 8192 in
instance:NeZero u.d:=⟨u.d_pos.ne'⟩
set_option maxRecDepth 8192 in
def W (u:Param):ℕ:=pow2Aux (6000100*u.t)
set_option maxRecDepth 8192 in
lemma W_dyadic:u.W=2^(6000100*u.t):=(pow2Aux _).2
set_option maxRecDepth 8192 in
lemma W_eq:u.W=u.r^6000100:=by
  rw [r_eq, ← pow_mul,W_dyadic]
  exact congrArg _ (Nat.mul_comm ..)
set_option maxRecDepth 8192 in
lemma W_real:(u.W:ℝ)=u.X^(6000100:ℕ):=by
  rw [W_eq,Nat.cast_pow]
  rfl
set_option maxRecDepth 8192 in
lemma W_pos:0<u.W:=by rw [W_dyadic];exact Nat.two_pow_pos _
set_option maxRecDepth 8192 in
instance:NeZero u.W:=⟨u.W_pos.ne'⟩
set_option maxRecDepth 8192 in
abbrev Γ (u:Param):=ZMod u.D×ZMod u.D
set_option maxRecDepth 8192 in
abbrev Box (u:Param):=Fin u.d→Fin u.W
set_option maxRecDepth 8192 in
lemma card_Γ:Nat.card u.Γ=u.D^2:=by
  rw [Γ,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
set_option maxRecDepth 8192 in
def g (u:Param):ℝ:=Real.log (Nat.card u.Γ)
set_option maxRecDepth 8192 in
lemma g_eq:u.g=(200*(B:ℝ))*u.h:=by
  rw [g,card_Γ,Nat.cast_pow,D_real,Real.log_pow,Real.log_pow,h]
  push_cast
  ring
set_option maxRecDepth 8192 in
lemma X_pos:0<u.X:=by unfold X;exact_mod_cast u.r_pos
set_option maxRecDepth 8192 in
lemma P_pos:0<u.P:=pow_pos u.X_pos _
set_option maxRecDepth 8192 in
lemma h_pos:0<u.h:=by rw [h,X,r_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];exact mul_pos (by exact_mod_cast u.t_pos) (Real.log_pos (by norm_num))
set_option maxRecDepth 8192 in
lemma L_pos:0<u.L:=mul_pos u.h_pos (by norm_num)
set_option maxRecDepth 8192 in
lemma g_pos:0<u.g:=by rw [g_eq];exact mul_pos (by unfold B;norm_num) u.h_pos
set_option maxRecDepth 8192 in
lemma tendsto_t:Tendsto t large atTop:=tendsto_comap
set_option maxRecDepth 8192 in
lemma tendsto_r:Tendsto r large atTop:=by
  rw [show r=(fun n:ℕ=>2^n) ∘ t from funext r_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide:1<(2:ℕ))).comp tendsto_t
set_option maxRecDepth 8192 in
lemma tendsto_X:Tendsto X large atTop:=tendsto_natCast_atTop_atTop.comp tendsto_r
set_option maxRecDepth 8192 in
lemma tendsto_h:Tendsto h large atTop:=Real.tendsto_log_atTop.comp tendsto_X
set_option maxRecDepth 8192 in
lemma tendsto_P:Tendsto P large atTop :=
  (tendsto_pow_atTop (by decide:100≠0)).comp tendsto_X
set_option maxRecDepth 8192 in
lemma tendsto_L:Tendsto L large atTop :=
  tendsto_h.atTop_mul_const' (by norm_num)
end Param
variable {u:Param}
set_option maxRecDepth 8192 in
def IsEdge (e:Fin u.d→ℤ):Prop:=(∀ i, |e i| ≤ 1)∧e≠0
set_option maxRecDepth 8192 in
def tag (q:Fin u.d→u.Γ) (e:Fin u.d→ℤ) (x:u.Box) (z:u.Γ) (b:Fin u.r):u.Γ :=
  (∑ i,((x i:ℤ)+b*e i)•q i)+z
set_option maxRecDepth 8192 in
def horiz (q:Fin u.d→u.Γ) (x:u.Box):u.Γ := ∑ i,(x i:ℤ)•q i
end OAI.NumberTheory.RFS
namespace OAI.NumberTheory.RFS.Param
variable (u:Param)
set_option maxRecDepth 8192 in
lemma ubh:1e95≤u.h:=by
  have u1:=(Real.add_one_le_exp 1e100).trans u.t_big
  have u2:=mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) u.t)
  rw [h,X,r_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  linarith only [u1,u2]
set_option maxRecDepth 8192 in
lemma ubL:1e95≤u.L:=by rw [L];linarith only [u.ubh]
set_option maxRecDepth 8192 in
lemma L1:1<u.L:=lt_of_lt_of_le (by norm_num) u.ubL
set_option maxRecDepth 8192 in
lemma L0:1≤u.L:=u.L1.le
set_option maxRecDepth 8192 in
lemma logLlim:1e40*Real.log u.L≤u.h:=by
  have p:=Real.sqrt_pos_of_pos u.L_pos
  have e:=Real.sq_sqrt u.L_pos.le
  have q:=Real.log_le_sub_one_of_pos p
  have r:1e44≤Real.sqrt u.L:=by
    rw [Real.le_sqrt (by norm_num) u.L_pos.le]
    linarith only [u.ubL]
  have y:1e44*Real.sqrt u.L≤u.L:=by
    simpa only [← sq,e] using mul_le_mul_of_nonneg_right r p.le
  rw [Real.log_sqrt u.L_pos.le] at q
  have j:u.L=u.h*100:=rfl
  linarith only [j,p,q,y]
set_option maxRecDepth 8192 in
lemma LpowX {n:ℕ} (hn:n≤10^40):u.L^n≤u.X:=by
  apply (Real.log_le_log_iff (pow_pos u.L_pos n) u.X_pos).mp
  rw [Real.log_pow]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg u.L0)) u.logLlim
  have z:(n:ℝ)≤10^40:=by exact_mod_cast hn
  linarith only [z]
set_option maxRecDepth 8192 in
lemma LX:u.L≤u.X:=by simpa only [pow_one] using u.LpowX (n:=1) (by norm_num)
set_option maxRecDepth 8192 in
lemma X1:1<u.X:=u.L1.trans_le u.LX
set_option maxRecDepth 8192 in
lemma X0:1≤u.X:=u.X1.le
set_option maxRecDepth 8192 in
lemma XP:u.X≤u.P:=le_self_pow₀ u.X0 (by decide:100≠0)
set_option maxRecDepth 8192 in
lemma LP:u.L≤u.P:=u.LX.trans u.XP
set_option maxRecDepth 8192 in
lemma P1:1<u.P:=u.X1.trans_le u.XP
set_option maxRecDepth 8192 in
lemma P0:1≤u.P:=u.P1.le
set_option maxRecDepth 8192 in
lemma ubX:1e95≤u.X:=u.ubL.trans u.LX
set_option maxRecDepth 8192 in
lemma ubP:1e95≤u.P:=u.ubL.trans u.LP
set_option maxRecDepth 8192 in
lemma LpowP {n:ℕ} (hn:n≤10^40):u.L^n≤u.P:=(u.LpowX hn).trans u.XP
set_option maxRecDepth 8192 in
lemma LpowP' {n:ℕ} (hn:n≤10^40):u.L^n<u.P:=by
  exact lt_of_le_of_lt (u.LpowX hn) (lt_self_pow₀ u.X1 (by decide:1<100))
set_option maxRecDepth 8192 in
lemma hL:u.h≤u.L:=le_mul_of_one_le_right u.h_pos.le (by norm_num)
set_option maxRecDepth 8192 in
lemma logL:Real.log u.L≤u.h:=by
  exact le_trans (le_mul_of_one_le_left (Real.log_nonneg u.L0) (by norm_num)) u.logLlim
end OAI.NumberTheory.RFS.Param
namespace OAI.NumberTheory.RFS.Param
variable (u:Param)
set_option maxRecDepth 8192 in
lemma logL_big:1e100≤Real.log u.L:=by
  have h:(u.t:ℝ)≤u.L:=by
    rw [L,h,X,r_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) u.t),Nat.cast_nonneg (α:=ℝ) u.t]
  exact (Real.le_log_iff_exp_le u.L_pos).mpr (u.t_big.trans h)
set_option maxRecDepth 8192 in
lemma coefL {a c:ℝ} (ha:1e-20≤a) (hc:c≤1e75):c≤u.L^a:=by
  rw [Real.rpow_def_of_pos u.L_pos]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h:=mul_le_mul u.logL_big ha (by norm_num:(0:ℝ)≤1e-20)
    (Real.log_nonneg u.L0)
  linarith only [h,hc]
set_option maxRecDepth 8192 in
lemma slackL {x:ℝ} (hx:0≤x) (a b c:ℝ)
    (hab:1e-20≤b - a) (hc:c≤1e75) :
    c*(x*u.L^a)≤x*u.L^b:=by
  have h:=u.coefL hab hc
  rw [Real.rpow_sub u.L_pos] at h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.rpow_pos_of_pos u.L_pos _)).mp h) hx
set_option maxRecDepth 8192 in
lemma slackDivL {x:ℝ} (hx:0≤x) (a b c:ℝ)
    (hab:1e-20≤a - b) (hc:c≤1e75) :
    c*(x/u.L^a)≤x/u.L^b:=by
  simpa only [Real.rpow_neg u.L_pos.le,div_eq_mul_inv] using
    u.slackL hx (-a) (-b) c (by linarith) hc
set_option maxRecDepth 8192 in
lemma coefPow {x c:ℝ} (hx:1e95≤x) {a b:ℕ}
    (ha:a<b) (hc:c≤1e95):c*x^a≤x^b:=by
  have hp:1≤x:=le_trans (by norm_num) hx
  refine (mul_le_mul_of_nonneg_right (hc.trans hx) (pow_nonneg (by linarith) _)).trans ?_
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ hp ha
set_option maxRecDepth 8192 in
lemma coefP {a b:ℕ} {c:ℝ}
    (ha:a<b) (hc:c≤1e95):c*u.P^a≤u.P^b:=coefPow u.ubP ha hc
set_option maxRecDepth 8192 in
lemma coefX {a b:ℕ} {c:ℝ}
    (ha:a<b) (hc:c≤1e95):c*u.X^a≤u.X^b:=coefPow u.ubX ha hc
set_option maxRecDepth 8192 in
lemma coefLN {a b:ℕ} {c:ℝ}
    (ha:a<b) (hc:c≤1e95):c*u.L^a≤u.L^b:=coefPow u.ubL ha hc
set_option maxRecDepth 8192 in
lemma divP {a b:ℕ} {c:ℝ}
    (ha:b<a) (hc:c≤1e95):c/u.P^a≤1/u.P^b:=by
  rw [div_le_div_iff₀ (pow_pos u.P_pos _) (pow_pos u.P_pos _),one_mul]
  exact u.coefP ha hc
set_option maxRecDepth 8192 in
lemma divX {a b:ℕ} {c:ℝ}
    (ha:b<a) (hc:c≤1e95):c/u.X^a≤1/u.X^b:=by
  rw [div_le_div_iff₀ (pow_pos u.X_pos _) (pow_pos u.X_pos _),one_mul]
  exact u.coefX ha hc
set_option maxRecDepth 8192 in
lemma divLN {a b:ℕ} {c:ℝ}
    (ha:b<a) (hc:c≤1e95):c/u.L^a≤1/u.L^b:=by
  rw [div_le_div_iff₀ (pow_pos u.L_pos _) (pow_pos u.L_pos _),one_mul]
  exact u.coefLN ha hc
set_option maxRecDepth 8192 in
lemma logP_eq:Real.log u.P=u.L:=by
  rw [P,Real.log_pow,L,h,Nat.cast_ofNat,mul_comm]
set_option maxRecDepth 8192 in
lemma g_real:u.g=4e10*u.h:=by
  rw [g_eq];norm_num [B]
end OAI.NumberTheory.RFS.Param
end
section
abbrev rankInstanceType {α:Sort _} (_:α):=α
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z w g a b:K}
lemma AlmostLE.balance (h:AlmostLE g x y) (e:z-w≤x-y):AlmostLE g z w :=
  Grow.trans_much (Grow.of_nonneg_le (le_max_right _ _) (max_le_max e le_rfl)) h
lemma AlmostEq.balance (h:AlmostEq g x y) (e:z-w=x-y):AlmostEq g z w:=by
  unfold AlmostEq
  rw [e]
  exact h
lemma AlmostLE.absorb (h:AlmostLE g x y) (f:AlmostLE g a b) (e:z-w≤x-y+(a-b)) :
    AlmostLE g z w :=
  h.add f |>.balance (by rwa [show x+a-(y+b)=x-y+(a-b) by ring])
lemma AlmostEq.absorb (h:AlmostEq g x y) (f:AlmostEq g a b) (e:z-w=x-y+(a-b)) :
    AlmostEq g z w :=
  h.add f |>.balance (by rwa [show x+a-(y+b)=x-y+(a-b) by ring])
lemma AlmostEq.ofTiny (h:Much g x 1):AlmostEq g x 0:=by
  unfold AlmostEq;rw [sub_zero];exact h
lemma Grow.boundedBy (h:Grow g y 1) (hx:0≤x) (e:x≤y):Grow g x 1 :=
  (Grow.of_nonneg_le hx e).trans h
lemma Grow.boundedAbs (h:Grow g y 1) (e : |x| ≤ y):Grow g x 1 :=
  (Grow.of_abs_le (e.trans (le_abs_self _))).trans h
lemma Grow.expandVia (h:Grow g x y) (e:Much g 1 a):Grow a x y :=
  h.expand (Grow.of_not_flip e)
lemma Grow.flat (h:Grow g 1 y) (m:Grow g x 1):Grow g x y:=m.trans h
lemma Grow.le_diff (h:Grow g y 1) (hx:0≤x) (e:x≤y):Grow g (y-x) 1 :=
  h.boundedBy (sub_nonneg.mpr e) (sub_le_self _ hx)
lemma Grow.of_abs_eq (h : |x| = |y|):Grow g x y:=Grow.of_abs_le h.le
lemma Grow.notSmall (h:1≤x):Grow g 1 x:=Grow.of_nonneg_le zero_le_one h
lemma Grow.divBound (h:Grow g x 1) (m:Grow g 1 y):Grow g (x/y) 1:=by
  rw [div_eq_mul_inv];exact h.mulOne m.invBound
lemma Grow.of_le_one (p:0≤x) (e:x≤1):Grow g x 1:=Grow.of_nonneg_le p e
lemma Grow.orOne (x:K):Grow g x 1∨Grow g 1 x:=by
  rcases le_total |x| |(1:K)| with h|h
  · exact .inl (Grow.of_abs_le h)
  · exact .inr (Grow.of_abs_le h)
lemma Much.smaller (h:Much g x y) (e:Grow g z x):Much g z y:=e.trans_much h
lemma Much.of_bound (h:Much g x y) (p:0≤z) (e:z≤x):Much g z y :=
  (Grow.of_nonneg_le p e).trans_much h
lemma Much.of_abs_bound (h:Much g x y) (e : |z| ≤ x):Much g z y :=
  (Grow.of_abs_le (e.trans (le_abs_self _))).trans_much h
lemma Much.weakBound (h:Much g 1 a) (m:Grow g x 1):Grow a x 1 :=
  Grow.expandVia m h
lemma Much.leftDrop (h:Much g 1 x) (hy:Grow g y 1) (hx:0<x):y≤x :=
  (h.lt_of_mod hy hx.le).le
lemma Much.stepLower (h:Much g 1 x) (hy:Grow g y 1):Much y 1 x :=
  Much.shrink h hy
lemma Much.invTiny (h:Much g 1 x):Much g x⁻¹ 1 :=
  by intro h';apply h;simpa only [inv_inv] using Grow.invBound h'
lemma Much.divTiny (h:Much g 1 x) (b:Grow g y 1):Much g (y/x) 1:=by
  rw [div_eq_mul_inv,mul_comm]
  exact h.invTiny.mul_bounded b
lemma Much.invLarge (h:Much g x 1) (nz:x≠0):Much g 1 x⁻¹ :=
  fun hx=>h (Grow.inverse hx nz)
lemma Much.tinyBound (h:Much g x 1) : -1<x∧x<1 :=
  by have l : |x| < 1:=by simpa using h.abs_lt
     exact ⟨neg_lt.mp ((neg_le_abs x).trans_lt l),(le_abs_self x).trans_lt l⟩
lemma Much.tinyLE (h:Much g x 1):x≤1:=h.tinyBound.2.le
lemma Much.tiny_by (h:Much g x 1) (h':Grow g y 1):Much g (y*x) 1:=by
  rw [mul_comm];exact h.mul_bounded h'
end OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tropic.Steps
open Growth Lin Mag
def kb (K:Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]:Kit:=Kit.mk K
variable {k:Kit}
def tab (q:Nat) (xs:List k.K):Basis k:=⟨q,fun i=>xs.getD i 0⟩
variable (b:Basis k)
def digit (i:Nat):=Pack.spot (Nat.pow b.base i)
lemma tok (i:Nat):Spot k b (digit b i) (b.env i):=spot_intro k b i _ _ rfl rfl
variable {c d:Pack} {s:Bool} {t G:k.K}
def ap (i j m:Nat) (h:b.env i+b.env j=b.env m) :=
  radd k b _ _ (tok b i) _ _ (tok b j) _ _ (tok b m) h
def subp (i j m:Nat) (h:b.env i=b.env m - b.env j) :=
  ap b i j m (by rw [h,sub_add_cancel])
def eqp (i j:Nat) (h:b.env i=b.env j) :=
  req k b _ _ (tok b i) _ _ (tok b j) h
def zrp (i:Nat) (h:b.env i=0):=rz k b _ _ (tok b i) h
def scp (i j n m:Nat) (h:n•b.env i=m•b.env j) :=
  rscale k b _ _ (tok b i) _ _ (tok b j) n m h
def go (i:Nat) (m:Bool) (h:Good k s m (b.env i)) :=
  ofGood k b s t m _ _ (tok b i) h
def sm (i:Nat) (m:Bool) (h:¬ Cmp k 2 t (b.env i)) :=
  ofSmall k b s t m _ _ (tok b i) h
def np (i:Nat) (m:Bool) (h:¬ Promo k m t (b.env i)) :=
  ofNotPromo k b t m _ _ (tok b i) h
lemma lf (i:Nat) (l m:Bool) (n:Nat) (h:NN k b l (b.env i) c)
    (hc:Checked k b (c.plus (((cond m (digit b i).swap (digit b i)).times (n+1)).swap)))
    (hx:¬ Good k l m (b.env i)):False :=
  Lin.finish k b l _ m _ (tok b i) c h n hc hx
def mpw (i j m:Nat) (h:b.env i*b.env j=b.env m) (nz:b.env m≠0) :=
  ofMul k b _ _ (tok b i) _ _ (tok b j) _ _ (tok b m) h nz
def miw (i j:Nat) (h:(b.env i)⁻¹=b.env j) (nz:b.env i≠0) :=
  ofInv k b _ _ (tok b i) _ _ (tok b j) h nz
def mww (i j n:Nat) (h:(b.env i)^n=b.env j) (nz:b.env i≠0) :=
  ofPow k b _ _ (tok b i) _ _ (tok b j) n h nz
def m1w (i:Nat) (h:b.env i=1):=ofOne k b _ (h ▸ tok b i:Spot k b (digit b i) 1)
def msw (i:Nat) (g:k.K) (h:b.env i=scale g) :=
  scaleLB k b G g _ (h ▸ tok b i:Spot k b (digit b i) (scale g))
def mmw (i:Nat) (g:k.K) (h:b.env i=scale g) (p:Mark k G g) :=
  marked k b G g _ (h ▸ tok b i:Spot k b (digit b i) (scale g)) p
def wk (i j:Nat) (g:k.K) (h:Cmp k g (b.env i) (b.env j)) (nz:b.env i≠0) (a:Mark k G g) :=
  weak k b G g _ _ (tok b i) _ _ (tok b j) h nz a
def sg (i j:Nat) (g:k.K) (h:¬ Cmp k g (b.env j) (b.env i)) (nz:b.env i≠0) :=
  strong k b G g _ _ (tok b i) _ _ (tok b j) h nz
def fm (i:Nat) (g:k.K) (h:b.env i=scale g) (l:LB k b G d)
    (hc:Checked k b ((digit b i).plus d)) :=
  forceMark k b G g _ (h ▸ tok b i:Spot k b (digit b i) (scale g)) d l hc
def fo (i j:Nat) (g:k.K) (h:¬ Cmp k g (b.env j) (b.env i)) (nz:b.env i≠0)
    (l:LB k b G d) (hc:Checked k b (((digit b j).plus (digit b i).swap).plus d)) :=
  forceOut k b G g _ _ (tok b i) _ _ (tok b j) h nz d l hc
variable {b}
def zz (h:Zero k b c) (j:Zero k b d):=rzPlus k b _ h _ j
def ng (h:Zero k b c):=rzNeg k b _ h
def zt (h:Zero k b c) (n:Nat):=rzTimes k b _ h n
def oz (h:Zero k b c):=ofZero k b s t c h
def lp (h:NN k b s t c) (j:NN k b s t d):=Lin.plus k b s t _ h _ j
def ltN (h:NN k b s t c) (n:Nat):=Lin.times k b s t _ h n
def nu (h:UnitEq k b c):=negUnit k b _ h
def ou (h:UnitEq k b c):=ofUnit k b G c h
def ma (h:LB k b G c) (j:LB k b G d):=Mag.plus k b G _ h _ j
def mt (h:LB k b G c) (n:Nat):=Mag.times k b G _ h n
end OAI.NumberTheory.RankCircuits.Tropic.Steps
end
end
section
namespace OAI.NumberTheory.RFS.Param
private lemma three_squares {w x y z:ℝ} (hw:0≤w) (h:w≤x+y+z) :
    w^2≤3*(x^2+y^2+z^2):=by
  refine (pow_le_pow_left₀ hw h 2).trans ?_
  linarith only [sq_nonneg (x - y),sq_nonneg (y - z),sq_nonneg (x - z)]
variable (u:Param) {m D w x y z:ℝ}
lemma after_clipping (hm:0 ≤ m) (hD:0≤D) (hw:0≤w)
    (h:w≤x+y+z)
    (hx:x^2≤8*u.L^(0.1:ℝ)*(2*D+m/u.L^(0.79:ℝ)))
    (hy:y^2 ≤ m/u.L^(0.5:ℝ)) (hz:z^2 ≤ m/u.L^(0.5:ℝ)) :
    w^2 ≤ m/u.L^(0.49:ℝ)+u.L^(0.2:ℝ)*D:=by
  have hp:=u.L_pos
  rw [mul_add,show 8*u.L^(0.1:ℝ)*(m/u.L^(0.79:ℝ)) =
      8*(m*u.L^(-0.69:ℝ)) by
    rw [show (-0.69:ℝ)=0.1 - 0.79 by norm_num,Real.rpow_sub hp]
    ring] at hx
  rw [div_eq_mul_inv, ← Real.rpow_neg hp.le] at hy hz ⊢
  linarith only [three_squares hw h,hx,hy,hz,
    u.slackL hm (-0.69) (-0.49) 48 (by norm_num) (by norm_num),
    u.slackL hm (-0.5) (-0.49) 12 (by norm_num) (by norm_num),
    u.slackL hD 0.1 0.2 48 (by norm_num) (by norm_num)]
lemma move_estimate (hm:0 ≤ m) (hD:0≤D) (hw:0≤w)
    (h:w≤x+y+2*z)
    (hx:x^2 ≤ m/u.L^(0.15:ℝ))
    (hy:y^2 ≤ m/u.L^(0.49:ℝ)+u.L^(0.2:ℝ)*D)
    (hz:z^2 ≤ m/u.L^(0.2:ℝ)+u.L^(0.8:ℝ)*D) :
    w^2 ≤ m/u.L^(0.14:ℝ)+u.L*D:=by
  have hp:=u.L_pos
  rw [div_eq_mul_inv, ← Real.rpow_neg hp.le] at hx hy hz ⊢
  have a:=u.slackL hD 0.2 1 6 (by norm_num) (by norm_num)
  have b:=u.slackL hD 0.8 1 24 (by norm_num) (by norm_num)
  rw [Real.rpow_one] at a b
  linarith only [three_squares hw h,hx,hy,hz,a,b,
    u.slackL hm (-0.15) (-0.14) 9 (by norm_num) (by norm_num),
    u.slackL hm (-0.49) (-0.14) 9 (by norm_num) (by norm_num),
    u.slackL hm (-0.2) (-0.14) 36 (by norm_num) (by norm_num)]
end OAI.NumberTheory.RFS.Param
end
section
namespace OAI.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g a x y z:K}
lemma Much.boundedAt (h:Much g x y):Grow a x y :=
  Grow.of_abs_le h.abs_lt.le
lemma AlmostEq.transferGrow (h:AlmostEq g x y) (b:Grow a x 1):Grow a y 1:=by
  have d:Much g (y - x) 1:=h.symm
  simpa only [sub_add_cancel] using (d.boundedAt (a:=a)).add b
lemma AlmostLE.upperGrow (h:AlmostLE g x y) (p:0≤x) (b:Grow a y 1) :
    Grow a x 1:=by
  have d:Much g (max (x-y) 0) 1:=h
  apply ((d.boundedAt (a:=a)).add b).boundedBy p
  exact sub_le_iff_le_add.mp (le_max_left _ _)
lemma AlmostLE.false_lt (h:¬ AlmostLE g x y):y<x :=
  lt_of_not_ge fun e=>h (AlmostLE.of_le e)
lemma AlmostEq.changeLE (h:AlmostEq g x y):AlmostLE g x z↔AlmostLE g y z :=
  ⟨fun k=>h.symm.le.trans k,fun k=>h.le.trans k⟩
lemma AlmostEq.changeGE (h:AlmostEq g x y):AlmostLE g z x↔AlmostLE g z y :=
  ⟨fun k=>k.trans h.le,fun k=>k.trans h.symm.le⟩
lemma Much.div_shift (h:Much g 1 x) (b:Grow g y 1) (p:0<x) :
    y/x<1:=by
  exact (div_lt_one p).mpr (h.lt_of_mod b p.le)
lemma AlmostEq.zero_of_abs (h:Much g |x| 1):AlmostEq g x 0 :=
  AlmostEq.ofTiny (h.smaller (Grow.of_abs_le (by rw [abs_abs])))
end OAI.NumberTheory.RankCircuits.Growth
end
section
namespace OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {K:Type*} [Field K] [LinearOrder K]
def Much (g x y:K):Prop:=¬ OAI.NumberTheory.RankCircuits.Growth.Grow g y x
def AlmostLE (g x y:K):Prop:=Much g (max (x - y) 0) 1
def AlmostEq (g x y:K):Prop:=Much g (x - y) 1
lemma much_eq (g x y:K):Much g x y=OAI.NumberTheory.RankCircuits.Growth.Much g x y:=rfl
lemma almostLE_eq (g x y:K):AlmostLE g x y=OAI.NumberTheory.RankCircuits.Growth.AlmostLE g x y:=rfl
lemma almostEq_eq (g x y:K):AlmostEq g x y=OAI.NumberTheory.RankCircuits.Growth.AlmostEq g x y:=rfl
end OAI_S2Pin.NumberTheory.RankCircuits.Growth
end
