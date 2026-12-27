import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V034
/- SPDX-License-Identifier: Apache-2.0
  Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
-- OAI.NumberTheory.RankCircuits.Cash.L.Law
section
namespace OAI.NumberTheory.RankCircuits.Cash.L
open Proof
local instance __u01_field {A:Type*} [Setup A]:Field A:=Setup.f
local instance __u01_order {A:Type*} [Setup A]:LinearOrder A:=Setup.o
universe u
variable {K:Type u} [Setup K]
local instance __u01_strict:IsStrictOrderedRing K:=Setup.h
class Law (K:Type u) [Field K] [LinearOrder K] where
 log:K→K
 zero:log 0=0
 one:log 1=0
 neg:∀ x,log (-x)=log x
 strict:∀ x y,0 < x→x < y→log x < log y
 prod:∀ x y,x ≠ 0→y ≠ 0→log (x*y)=log x + log y
 tangent:∀ x,0 < x→x ≠ 1→log x < x - 1
 two:69314718/100000000 < log 2∧log 2 < 69314719/100000000
variable [Law K]
open Law (log)
def Link (x l:K):=log x=l
noncomputable def Lg (x:K):=log x
lemma linkZero:Link z (z:K):=Law.zero
lemma linkOne:Link (leaf ⟨1,0,0⟩ eps) (z:K):=by
 rw [← normOne];exact Law.one
lemma linkNeg (x y l:K) (h:Link x l) (e:AddOK x y z):Link y l:=by
 unfold Link
 rw [← neg_eq_of_add_eq_zero_right e,Law.neg]
 exact h
lemma linkAtom (x:K) :
  Link x (leaf ⟨1,0,0⟩ (pre (Lg x) 1 eps)) :=
 normAtom (Lg x)
lemma linkGiven (a x l:K) (h:a=x) (e:log a=l):Link x l :=
 h ▸ e
def Diff (a b d:K):=AddOK d b a
omit [Law K] in
lemma diffEq {a b d:K} (h:Diff a b d):d=a-b :=
 eq_sub_of_add_eq h
lemma linkSame (x l m d:K)
  (h:Link x l) (g:Link x m) (e:Diff l m d):Holds .eq d:=by
 change d=0
 unfold Link at *
 rw [diffEq e,← h,← g,sub_self]
lemma prodLinked (x y t l m n s d:K)
  (hx:Link x l) (hy:Link y m) (ht:Link t n)
  (h:MulOK x y t) (e:AddOK l m s) (ed:Diff n s d) :
  Holds .eq t ∨ Holds .eq d:=by
 change t=0 ∨ d=0
 unfold MulOK at h
 unfold Link at *
 subst t
 rcases eq_or_ne x 0 with rfl|p
 · exact Or.inl (zero_mul _)
 rcases eq_or_ne y 0 with rfl|q
 · exact Or.inl (mul_zero _)
 right
 rw [diffEq ed,← ht,Law.prod x y p q,hx,hy,e,sub_self]
lemma sqLinked (x t l n s d:K)
  (hx:Link x l) (ht:Link t n)
  (h:MulOK x x t) (e:AddOK l l s) (ed:Diff n s d) :
  Holds .eq d:=by
 rcases prodLinked x x t l l n s d hx hx ht h e ed with r|r
 swap;exact r
 change d=0
 change t=0 at r
 have g:x=0:=by
  have:x*x=0:=Eq.trans h r
  exact (mul_eq_zero.mp this).elim id id
 unfold AddOK at e
 unfold Link at *
 rw [diffEq ed,← e,← hx,← ht,r,g,Law.zero,add_zero,sub_self]
lemma atZero (x l:K) (h:Link x l)
  (a:D x 4) (b:D l 3):False:=by
 have e:x=0:=unpackD x .eq a
 subst x
 unfold Link at h
 rw [Law.zero] at h
 subst l
 have q:D (0:K) 4:=packD _ .eq rfl
 exact botD _ (intersect _ _ _ b q)
namespace OrderBox
def xRow:Row:=⟨583,440,1664⟩
def yRow:Row:=⟨391,632,1344⟩
def dRow:Row:=⟨585,402,1060⟩
def eRow:Row:=⟨977,970,2020⟩
lemma sat (x y:K) :
  xRow.obs x &&& yRow.obs y &&& dRow.obs (x-y) &&&
  eRow.obs (log x - log y) ≠ 0:=by
 unfold Row.obs
 simp only [sub_pos,sub_neg]
 rcases lt_trichotomy x y with h | rfl | h
 · rw [ite_eq_right h.not_gt,ite_eq_left h]
   rcases lt_or_ge 0 x with xp | xp
   · have g:=Law.strict x y xp h
     rw [ite_eq_left xp,ite_eq_left (xp.trans h),ite_eq_right g.not_gt,ite_eq_left g]
     decide
   rw [ite_eq_right xp.not_gt]
   rcases lt_or_ge y 0 with yn | yn
   · have g:=Law.strict (-y) (-x) (neg_pos.mpr yn) (neg_lt_neg h)
     rw [Law.neg,Law.neg] at g
     rw [ite_eq_left (h.trans yn),ite_eq_right yn.not_gt,ite_eq_left yn,ite_eq_left g]
     decide
   rcases yn.eq_or_lt with e | p
   · subst y
     rw [ite_eq_left h]
     simp only [lt_self_iff_false,↓reduceIte]
     split_ifs<;>decide
   rw [ite_eq_left p]
   split_ifs<;>decide
 · simp only [lt_self_iff_false,↓reduceIte]
   split_ifs<;>decide
 · rw [ite_eq_left h]
   rcases lt_or_ge 0 y with yp | yp
   · rw [ite_eq_left (yp.trans h),ite_eq_left yp,ite_eq_left (Law.strict y x yp h)]
     decide
   rw [ite_eq_right yp.not_gt]
   rcases lt_or_ge x 0 with xn | xn
   · have g:=Law.strict (-x) (-y) (neg_pos.mpr xn) (neg_lt_neg h)
     rw [Law.neg,Law.neg] at g
     rw [ite_eq_right xn.not_gt,ite_eq_left xn,ite_eq_left (h.trans xn),ite_eq_right g.not_gt,ite_eq_left g]
     decide
   rcases xn.eq_or_lt with e | p
   · subst x
     rw [ite_eq_left h]
     simp only [lt_self_iff_false,↓reduceIte]
     split_ifs<;>decide
   rw [ite_eq_left p]
   split_ifs<;>decide
lemma conflict (x l y m d e:K)
  (hx:Link x l) (hy:Link y m) (hd:Diff x y d) (he:Diff l m e)
  (i j a b:Nat) (p:D x i) (q:D y j) (u:D d a) (v:D e b)
  (g:(xRow.casesFor i &&& yRow.casesFor j &&& dRow.casesFor a &&& eRow.casesFor b) == 0) :
  False:=by
 rw [diffEq hd] at u
 rw [diffEq he] at v
 unfold Link at *
 subst l
 subst m
 exact Row.done (sat x y)
  (Row.step (Row.step (Row.step (xRow.obsBelow _ _ p) (yRow.obsBelow _ _ q))
   (dRow.obsBelow _ _ u)) (eRow.obsBelow _ _ v)) g
end OrderBox
noncomputable def oneK:K:=leaf ⟨1,0,0⟩ eps
lemma tangent (x l d e:K) (h:Link x l)
  (hd:Diff x oneK d) (he:Diff d l e)
  (p:D x 1) (q:D d 3) (r:D e 6):False:=by
 have xp:0 < x:=unpackD x .gt p
 have hd:d=x-1:=by rw [diffEq hd,oneK,← normOne]
 have ne:x ≠ 1:=by
  intro eq
  have g:Holds .eq d:=show d=0 by rw [hd,eq,sub_self]
  exact botD _ (intersect _ _ _ (packD _ _ g) q)
 have t:Holds .gt e:=by
  rw [diffEq he,hd,← show log x=l from h]
  exact sub_pos.mpr (Law.tangent x xp ne)
 exact botD _ (intersect _ _ _ (packD _ _ t) r)
lemma tangentWeak (x l d e:K) (h:Link x l)
  (hd:Diff x oneK d) (he:Diff d l e)
  (p:D x 1) (r:D e 2):False:=by
 have xp:0 < x:=unpackD x .gt p
 have t:Holds .ge e:=by
  rw [diffEq he,diffEq hd,oneK,← normOne,← show log x=l from h]
  apply sub_nonneg.mpr
  rcases eq_or_ne x 1 with eq|ne
  · rw [eq,Law.one,sub_self]
  exact (Law.tangent x xp ne).le
 exact botD _ (intersect _ _ _ (packD _ _ t) r)
end OAI.NumberTheory.RankCircuits.Cash.L
end
-- OAI.NumberTheory.RankCircuits.XTrop.Dependency
namespace OAI.NumberTheory.RankCircuits.Tropic.X
section
namespace D
open Growth Cash.Proof
local instance __u02_setup (j:Kit):Setup j.K:=NF.setup j
variable (k:Kit) (signed:Bool) (t:k.K)
def Cone (minus:Bool) (x:k.K) :=
 Good k signed minus x ∨ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (x) (t)
lemma zc:Cone k signed t false 0 :=
 .inl (by cases signed<;>simp [Good])
private lemma mixedTerm {x y:k.K} (hx:Good k signed false x) (hy:Growth.Much 2 y t) :
  Cone k signed t false (x+y):=by
 cases signed with
 | false =>
  change x=0 at hx
  rw [hx,zero_add]
  exact Or.inr hy
 | true =>
  change 0≤x at hx
  rcases le_total 0 (x+y) with h | h
  · exact Or.inl h
  · have:|x+y|≤|y|:=by
     rw [abs_of_nonpos h]
     exact (neg_le_neg (le_add_of_nonneg_left hx)).trans (neg_le_abs _)
    exact Or.inr ((Grow.of_abs_le this).trans_much hy)
lemma plus (a b c:k.K)
  (ha:Cone k signed t false a)
  (hb:Cone k signed t false b) (h:AddOK a b c):Cone k signed t false c:=by
 unfold AddOK at h
 subst c
 rcases ha with ha|ha<;>rcases hb with hb|hb
 · left
   cases signed with
   | false =>
    change a=0 at ha
    change b=0 at hb
    show a+b=0
    rw [ha,hb,add_zero]
   | true=>exact add_nonneg ha hb
 · exact mixedTerm k signed t ha hb
 · rw [add_comm];exact mixedTerm k signed t hb ha
 · exact .inr (Much.add ha hb)
lemma good (m:Bool) (x a:k.K) (e:x=a) (h:Good k signed m x) :
  Cone k signed t m a:=.inl (e ▸ h)
lemma small (m:Bool) (x a:k.K) (e:x=a) (h:¬ OAI_S2Pin.NumberTheory.RankCircuits.Tropic.Cmp k 2 t x) :
  Cone k signed t m a:=.inr (e ▸ h)
lemma lack (m:Bool) (x a:k.K) (e:x=a) (h:¬ OAI_S2Pin.NumberTheory.RankCircuits.Tropic.Promo k m t x) :
  Cone k true t m a:=by
 subst a
 by_cases g:Good k true m x
 · exact .inl g
 · exact .inr (fun l=>h ⟨l,g⟩)
lemma negate (x y:k.K) (hx:Cone k signed t true x) (h:AddOK x y z) :
  Cone k signed t false y:=by
 unfold AddOK z at h
 have e:y=-x:=eq_neg_of_add_eq_zero_left (by rwa [add_comm])
 rw [e]
 rcases hx with hx|hx
 · left;cases signed<;>simpa [Good] using hx
 · exact .inr ((Grow.of_abs_le (by simp:|-x|≤|x|)).trans_much hx)
private lemma nCast (n:Nat):Growth.Grow (2) ((n:k.K)) (1):=by
 induction n with
 | zero=>rw [Nat.cast_zero];exact Grow.zero _
 | succ n ih=>rw [Nat.cast_succ];exact ih.add (Grow.refl _)
private lemma coef (i j:Nat) :
  0≤(i:k.K)/((j:k.K)+1)∧Growth.Grow (2) ((i:k.K)/((j:k.K)+1)) (1):=by
 refine ⟨by positivity,Grow.trans ?_ (nCast k i)⟩
 refine Grow.of_abs_le ?_
 rw [abs_div,abs_of_pos (show 0 < (j:k.K)+1 by positivity)]
 exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
lemma scale (m:Bool) (i j:Nat) (x y:k.K)
  (hx:Cone k signed t m x)
  (h:MulOK (leaf (cond m ⟨0,i,j⟩ ⟨i,0,j⟩) eps) x y) :
  Cone k signed t false y:=by
 have hc:=coef k i j
 let q:k.K:=i / ((j:k.K)+1)
 have eq:y=q * cond m (-x) x:=by
  cases m<;>simp [MulOK,leaf,val,eps,neg_div,q] at h ⊢<;>exact h.symm
 rw [eq]
 rcases hx with hx|hx
 · left
   cases signed with
   | false =>
    change x=0 at hx
    show _=0
    cases m<;>simp [hx]
   | true =>
    apply mul_nonneg hc.1
    cases m<;>simpa [Good] using hx
 · right
   have hg:Grow 2 (cond m (-x) x) x:=Grow.of_abs_le (by cases m<;>simp)
   exact Grow.trans_much (by simpa only [one_mul] using hc.2.mul hg) hx
lemma donePos (x:k.K)
  (hx:Cone k signed t false x)
  (eq:t=x) :
  Good k signed false t:=by
 subst x
 exact hx.elim id (fun h=>False.elim (h Grow.rfl))
lemma doneNeg (x a:k.K)
  (hx:Cone k signed t false x)
  (eq:t=a) (h:AddOK x a z) :
  Good k signed true t:=by
 subst a
 unfold AddOK z at h
 have e:x=-t:=eq_neg_of_add_eq_zero_left h
 rw [e] at hx
 rcases hx with hx|hx
 · cases signed<;>simpa [Good] using hx
 · exact False.elim (hx (Grow.of_abs_le (by simp)))
end D
end
end OAI.NumberTheory.RankCircuits.Tropic.X
-- OAI.NumberTheory.RankCircuits.XTrop.Label
-- OAI.NumberTheory.RankCircuits.XTrop.Scan
-- OAI.NumberTheory.RankCircuits.XTrop.Scalar
-- OAI.NumberTheory.RankCircuits.XTrop.Props
-- OAI.NumberTheory.RankCircuits.XTrop.Pairs
-- OAI.NumberTheory.RankCircuits.XTrop.Alias
-- OAI.NumberTheory.RankCircuits.XTrop.Cuts
-- OAI.NumberTheory.RankCircuits.XTrop.LP
-- OAI.NumberTheory.RankCircuits.XTrop.Ranks
-- OAI.NumberTheory.RankCircuits.XTrop.Logs
-- OAI.NumberTheory.RankCircuits.XTrop.Lex
-- OAI.NumberTheory.RankCircuits.XTrop.Reconstruct
-- OAI.NumberTheory.RankCircuits.XTrop.Solve
-- OAI.NumberTheory.RankCircuits.XTrop.Tactic
-- OAI.NumberTheory.RankCircuits.XTrop.Residue
namespace OAI.NumberTheory.RankCircuits.NSA
namespace XRTrop
open Tropic Tropic.X
section
noncomputable section
abbrev k:Kit:=⟨(Hy ℝ)⟩
def discrete:Grid k :=
 Grid.lattice k (hintCastHom ℝ).range (by
  rintro _ ⟨n,rfl⟩
  change (0 < (n:(Hy ℝ))→1≤(n:(Hy ℝ)))∧((n:(Hy ℝ)) < 0→(n:(Hy ℝ))≤-1)
  have h:=hintCast_strictMono (α:=ℝ)
  constructor
  · intro hp
    have h0:(0:Hy ℤ) < n:=h.lt_iff_lt.mp (by simpa using hp)
    have h1:(1:Hy ℤ)≤n:=by simpa using hint_lt.mp h0
    simpa using h.monotone h1
  · intro hn
    have h0:n < (0:Hy ℤ):=h.lt_iff_lt.mp (by simpa using hn)
    have h1:n≤-(1:Hy ℤ):=by
     rw [← zero_sub]
     exact le_sub_iff_add_le.mpr (hint_lt.mp h0)
    simpa using h.monotone h1)
def arch:Grid k :=
 Grid.field k (stdRingHom ℝ).fieldRange 2 (by
  rintro _ ⟨x,rfl⟩
  exact grow_std x)
def residue (s:Scale):Grid k :=
 Grid.field k s.coefficient s.v (fun _ h=>Scale.mod_mem h)
lemma hInt (n:(Hy ℤ)):G.Mem k discrete (n:(Hy ℝ)):=⟨n,rfl⟩
lemma hnat (n:(Hy ℕ)):G.Mem k discrete (n:(Hy ℝ)) :=
 ⟨(n:(Hy ℤ)),hintCast_hnatCast n⟩
lemma standard (x:ℝ):G.Mem k arch (std x):=⟨x,rfl⟩
lemma val (s:Scale) (x:s.R):G.Mem k (residue s) x.val:=x.property
lemma up (s:Scale):∀ x,G.Mem k arch x→G.Mem k (residue s) x:=by
 rintro _ ⟨x,rfl⟩
 exact s.std_mem x
abbrev int:(Hy ℤ)→(Hy ℝ):=hintCast
abbrev nat:(Hy ℕ)→(Hy ℝ):=hnatCast
abbrev embed:ℝ→(Hy ℝ):=std
end
end
end XRTrop
end OAI.NumberTheory.RankCircuits.NSA
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → l35
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → e35

open OAI.NumberTheory.RankCircuits.NSA renaming fixed → f35
namespace OAI.NumberTheory.RankCircuits
-- OAI.NumberTheory.RankCircuits.Cash.L.Nums
open Filter.Eventually renaming of_forall → fF5
open NSA.Transfer.Prog renaming plot_read → rP5, plot_push → pP5, plot_readType → tP5
open Growth renaming Grow → gR5
open NSA renaming legal_all → la5, legal_fun → lf5, plot_fun → pf5
section
namespace Cash.L
open Proof
local instance __num35_field {A:Type*} [Setup A]:Field A:=Setup.f
local instance __num35_order {A:Type*} [Setup A]:LinearOrder A:=Setup.o
universe u
variable {K:Type u} [Setup K]
local instance __num35_strict:IsStrictOrderedRing K:=Setup.h
variable [Law K]
open Law (log)
lemma assemble (x y t l m n:K)
  (a:Link x l) (b:Link y m)
  (px:Holds .gt x) (py:Holds .gt y)
  (h:MulOK x y t) (g:AddOK l m n):
  Link t n:=by
 unfold MulOK at h
 unfold Link at *
 subst t
 rw [Law.prod x y (ne_of_gt px) (ne_of_gt py),a,b,g]
lemma ratio (x y t l m n:K)
  (a:Link x l) (b:Link y m)
  (pt:Holds .gt t) (py:Holds .gt y)
  (h:MulOK t y x) (g:Diff l m n):
  Link t n:=by
 unfold MulOK at h
 unfold Link at *
 subst x
 rw [diffEq g, ← a,Law.prod t y (ne_of_gt pt) (ne_of_gt py),b,add_sub_cancel_right]
noncomputable def cn (n:Nat):K:=leaf ⟨n,0,0⟩ eps
noncomputable def boundQ (p d:Nat):K:=leaf ⟨p,0,d⟩ eps
lemma log2Upper (m d:K) (h:Link (cn 2) m)
  (g:Diff (boundQ 69314719 99999999) m d):
  Holds .gt d:=by
 unfold Link at h
 rw [diffEq g, ← h,cn, ← normNat]
 apply sub_pos.mpr
 simp [boundQ,leaf,val,eps]
 rename_i hx1 hx2; exact (let _s0:=z;
let _s1:=eps;
let _s2:=normNat 69314719;
let _s3:=epsL _s1;
let _s4:=leaf { p:=100000000,n:=0,d:=0 } _s1;
let _s5:=leaf { p:=0,n:=69314719,d:=99999999 } _s1;
let _s6:=leaf { p:=1,n:=0,d:=99999999 } _s1;
let _s7:=leaf { p:=69314719,n:=0,d:=99999999 } _s1;
let _s8:=leaf { p:=69314719,n:=0,d:=0 } _s1;
let _s9:=69314719;
let _s10:=log 2;
let _s11:=log 2;
let _s12:=normAtom _s11;
let _s13:=100000000⁻¹;
let _s14:=pre _s11 1 _s1;
let _s15:=99999999+1;
let _s16:=69314719/100000000;
let _s17:=leaf { p:=1,n:=0,d:=0 } _s14;
let _s18:=leaf { p:=0,n:=1,d:=0 } _s14;
let _s19:=cLeaf _s14 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true);
let _s20:=mLeaf _s1 _s1 _s1 { p:=69314719,n:=0,d:=0 } { p:=1,n:=0,d:=99999999 } { p:=69314719,n:=0,d:=99999999 } _s3 (Eq.refl true);
let _s21:=mLeaf _s1 _s1 _s1 { p:=100000000,n:=0,d:=0 } { p:=1,n:=0,d:=99999999 } { p:=1,n:=0,d:=0 } _s3 (Eq.refl true);
let _s22:=_s15⁻¹;
let _s23:=_s9/_s15;
let _s24:=node _s5 _s17;
let _s25:=node _s7 _s18;
Classical.byContradiction fun h=>hfalse (hadd Kind.ge Kind.gt _s24 _s25 _s0 (certify Kind.ge _s23 _s11 _s24 (normSub _s11 _s23 _s17 _s5 _s24 _s12 (normNeg _s23 _s7 _s5 (Eq.trans (OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.div_rule _s9 _s15) (normMul 69314719 _s22 _s8 _s6 _s7 _s2 (invConst _s15 _s4 _s6 (normAdd 99999999 1 (leaf { p:=99999999,n:=0,d:=0 } _s1) (leaf { p:=1,n:=0,d:=0 } _s1) _s4 (normNat 99999999) normOne (aLeaf _s1 { p:=99999999,n:=0,d:=0 } { p:=1,n:=0,d:=0 } { p:=100000000,n:=0,d:=0 } (Eq.refl true))) _s21) _s20)) (cLeaf _s1 { p:=69314719,n:=0,d:=99999999 } { p:=0,n:=69314719,d:=99999999 } (Eq.refl true))) (ajs _s17 _s5)) (negLT K _s10 _s23 h)) (certify Kind.gt _s11 _s16 _s25 (normSub _s16 _s11 _s7 _s18 _s25 (Eq.trans (OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.div_rule 69314719 100000000) (normMul 69314719 _s13 _s8 _s6 _s7 _s2 (invConst 100000000 _s4 _s6 (normNat 100000000) _s21) _s20)) (normNeg _s11 _s17 _s18 _s12 _s19) (aj _s7 _s18)) Law.two.2) (both _s5 _s17 _s7 _s18 _s0 _s0 _s0 (cLeaf _s1 { p:=0,n:=69314719,d:=99999999 } { p:=69314719,n:=0,d:=99999999 } (Eq.refl true)) _s19 (azl _s0))))
lemma log2Lower (m d:K) (h:Link (cn 2) m)
  (g:Diff m (boundQ 34657359 49999999) d):
  Holds .gt d:=by
 unfold Link at h
 rw [diffEq g, ← h,cn, ← normNat]
 apply sub_pos.mpr
 simp [boundQ,leaf,val,eps]
 rename_i hx1 hx2; exact (let _s0:=eps;
let _s1:=z;
let _s2:=epsL _s0;
let _s3:=leaf { p:=1,n:=0,d:=49999999 } _s0;
let _s4:=leaf { p:=0,n:=34657359,d:=49999999 } _s0;
let _s5:=leaf { p:=34657359,n:=0,d:=49999999 } _s0;
let _s6:=leaf { p:=50000000,n:=0,d:=0 } _s0;
let _s7:=leaf { p:=1,n:=0,d:=99999999 } _s0;
let _s8:=34657359;
let _s9:=cLeaf _s0 { p:=34657359,n:=0,d:=49999999 } { p:=0,n:=34657359,d:=49999999 } (Eq.refl true);
let _s10:=log 2;
let _s11:=log 2;
let _s12:=normAtom _s11;
let _s13:=100000000⁻¹;
let _s14:=pre _s11 1 _s0;
let _s15:=49999999+1;
let _s16:=69314718/100000000;
let _s17:=leaf { p:=0,n:=1,d:=0 } _s14;
let _s18:=leaf { p:=1,n:=0,d:=0 } _s14;
let _s19:=_s15⁻¹;
let _s20:=_s8/_s15;
let _s21:=node _s4 _s18;
let _s22:=node _s5 _s17;
Classical.byContradiction fun h=>hfalse (hadd Kind.ge Kind.gt _s22 _s21 _s1 (certify Kind.ge _s11 _s20 _s22 (normSub _s20 _s11 _s5 _s17 _s22 (Eq.trans (OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.div_rule _s8 _s15) (normMul 34657359 _s19 (leaf { p:=34657359,n:=0,d:=0 } _s0) _s3 _s5 (normNat 34657359) (invConst _s15 _s6 _s3 (normAdd 49999999 1 (leaf { p:=49999999,n:=0,d:=0 } _s0) (leaf { p:=1,n:=0,d:=0 } _s0) _s6 (normNat 49999999) normOne (aLeaf _s0 { p:=49999999,n:=0,d:=0 } { p:=1,n:=0,d:=0 } { p:=50000000,n:=0,d:=0 } (Eq.refl true))) (mLeaf _s0 _s0 _s0 { p:=50000000,n:=0,d:=0 } { p:=1,n:=0,d:=49999999 } { p:=1,n:=0,d:=0 } _s2 (Eq.refl true))) (mLeaf _s0 _s0 _s0 { p:=34657359,n:=0,d:=0 } { p:=1,n:=0,d:=49999999 } { p:=34657359,n:=0,d:=49999999 } _s2 (Eq.refl true)))) (normNeg _s11 _s18 _s17 _s12 (cLeaf _s14 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true))) (aj _s5 _s17)) (negLT K _s20 _s10 h)) (certify Kind.gt _s16 _s11 _s21 (normSub _s11 _s16 _s18 _s4 _s21 _s12 (normNeg _s16 _s5 _s4 (Eq.trans (OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.div_rule 69314718 100000000) (normMul 69314718 _s13 (leaf { p:=69314718,n:=0,d:=0 } _s0) _s7 _s5 (normNat 69314718) (invConst 100000000 (leaf { p:=100000000,n:=0,d:=0 } _s0) _s7 (normNat 100000000) (mLeaf _s0 _s0 _s0 { p:=100000000,n:=0,d:=0 } { p:=1,n:=0,d:=99999999 } { p:=1,n:=0,d:=0 } _s2 (Eq.refl true))) (mLeaf _s0 _s0 _s0 { p:=69314718,n:=0,d:=0 } { p:=1,n:=0,d:=99999999 } { p:=34657359,n:=0,d:=49999999 } _s2 (Eq.refl true)))) _s9) (ajs _s18 _s4)) Law.two.1) (both _s5 _s17 _s4 _s18 _s1 _s1 _s1 _s9 (cLeaf _s14 { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } (Eq.refl true)) (azl _s1))))
def pow3 (x n:Nat):Nat:=
 ((x^(n/4096))^64*x^(n/64 % 64))^64*x^(n % 64)
lemma pow3_eq (x n:Nat):pow3 x n=x^n:=by
 unfold pow3
 rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
 congr 1
 omega
lemma log_pow (x:K) (hx:0<x) (n:Nat):
  log (x^n)=n*log x:=by
 induction n with
 | zero=>rw [pow_zero,Law.one,Nat.cast_zero,zero_mul]
 | succ n ih =>
  rw [pow_succ,Law.prod _ _ (pow_pos hx n).ne' hx.ne',ih,Nat.cast_succ,add_mul,one_mul]
lemma numCmp (x y a b:Nat) (l m s t d:K)
  (hx:Link (cn x) l) (hy:Link (cn y) m)
  (px:Holds .gt (cn x:K)) (py:Holds .gt (cn y:K))
  (hs:MulOK (cn a) l s) (ht:MulOK (cn b) m t)
  (e:Diff t s d)
  (k:Nat.ble (pow3 x a+1) (pow3 y b)):
  Holds .gt d:=by
 have f (n:Nat):(cn n:K)=n:=(normNat n).symm
 simp only [Link,f,MulOK,Holds] at *
 rw [diffEq e, ← hs, ← ht, ← hx, ← hy, ← log_pow _ px, ← log_pow _ py]
 apply sub_pos.mpr
 apply Law.strict _ _ (pow_pos px _)
 rw [pow3_eq,pow3_eq] at k
 have z:((x^a:Nat):K)<((y^b:Nat):K):=Nat.cast_lt.mpr (Nat.le_of_ble_eq_true k)
 simpa using z
end Cash.L
end
-- OAI.NumberTheory.RankCircuits.Cash.L.Points
-- OAI.NumberTheory.RankCircuits.Cash.L.Plan
-- OAI.NumberTheory.RankCircuits.Cash.L.Front
-- OAI.NumberTheory.RankCircuits.Cash.L
section
noncomputable section
namespace Cash.L.Rules
instance realLaw:Law ℝ where
 log:=Real.log
 zero:=Real.log_zero
 one:=Real.log_one
 neg:=Real.log_neg_eq_log
 strict _ _:=Real.log_lt_log
 prod _ _:=Real.log_mul
 tangent _:=Real.log_lt_sub_one_of_pos
 two:=⟨by linarith [Real.log_two_gt_d9],by linarith [Real.log_two_lt_d9]⟩
lemma exp (x:ℝ):
  0<Real.exp x∧Real.log (Real.exp x)=x:=
 ⟨Real.exp_pos _,Real.log_exp _⟩
lemma logb (x y:ℝ):
  Real.logb x y=Real.log y/Real.log x:=rfl
lemma inv (x:ℝ):
  (x⁻¹=0∨x ≠ 0)∧(x=0∨x⁻¹ ≠ 0)∧Real.log x⁻¹ = -Real.log x:=
 ⟨(eq_or_ne x 0).imp_left inv_eq_zero.mpr,
  (eq_or_ne x 0).imp_right inv_ne_zero,Real.log_inv x⟩
lemma abs (x:ℝ):
  (|x| = 0∨x ≠ 0)∧(x=0∨0< |x|)∧Real.log |x| = Real.log x:=
 ⟨(eq_or_ne x 0).imp_left abs_eq_zero.mpr,(eq_or_ne x 0).imp_right abs_pos.mpr,Real.log_abs x⟩
lemma sqrt (x:ℝ):
  √x = √x∧(Real.log √x=Real.log x/2∨x<0):=
 ⟨rfl,(le_or_gt 0 x).imp_left Real.log_sqrt⟩
lemma rpow (x y:ℝ):
  (x^y=1∨y ≠ 0) ∧
  (x^y=0∨x ≠ 0∨y=0) ∧
  (x<0∨0≤x^y) ∧
  (x≤0∨0<x^y) ∧
  (x<0∨Real.log (x^y)=y*Real.log x):=by
 refine ⟨(eq_or_ne y 0).imp_left ?_, ?_,
  (lt_or_ge x 0).imp_right (fun h=>Real.rpow_nonneg h y),
  (le_or_gt x 0).imp_right (fun h=>Real.rpow_pos_of_pos h y),
  (lt_or_ge x 0).imp_right ?_⟩
 · rintro rfl; exact Real.rpow_zero x
 · rcases eq_or_ne x 0 with rfl|h
   · rcases eq_or_ne y 0 with k|k
     · exact .inr (.inr k)
     · exact .inl (Real.zero_rpow k)
   · exact .inr (.inl h)
 · intro h
   rcases h.eq_or_lt with rfl|p
   · rcases eq_or_ne y 0 with rfl|k
     · simp
     rw [Real.zero_rpow k,Real.log_zero,mul_zero]
   · exact Real.log_rpow p y
lemma rpowTerm (x y:ℝ):Real.rpow x y=x^y:=rfl
lemma npow (x:ℝ) (n:ℕ):
  (x^n=1∨(n:ℝ) ≠ 0) ∧
  (x^n=0∨x ≠ 0∨(n:ℝ)=0) ∧
  (x=0∨x^n ≠ 0) ∧
  Real.log (x^n)=n*Real.log x:=by
 have r:=rpow x n
 rw [Real.rpow_natCast] at r
 exact ⟨r.1,r.2.1,(eq_or_ne x 0).imp_right (pow_ne_zero n),Real.log_pow x n⟩
lemma zpow (x:ℝ) (n:ℤ):
  (x^n=1∨(n:ℝ) ≠ 0) ∧
  (x^n=0∨x ≠ 0∨(n:ℝ)=0) ∧
  (x<0∨0≤x^n) ∧
  (x=0∨x^n ≠ 0) ∧
  Real.log (x^n)=n*Real.log x:=by
 have r:=rpow x n
 rw [Real.rpow_intCast] at r
 exact ⟨r.1,r.2.1,r.2.2.1,(eq_or_ne x 0).imp_right (zpow_ne_zero n),Real.log_zpow x n⟩
lemma natGap (n:ℕ):
  (n:ℝ)=0∨1≤(n:ℝ):=
 (Nat.eq_zero_or_pos n).imp Nat.cast_eq_zero.mpr (fun h=>by exact_mod_cast h)
lemma intGap (n:ℤ):
  (n:ℝ)=0∨1≤(n:ℝ)∨(n:ℝ)≤ -1:=by
 exact_mod_cast (show n=0∨1≤n∨n≤ -1 by omega)
lemma natLogFacts {K:Type*} [NatCast K] (b x:ℕ):
  ((Nat.log b x:ℕ):K)=Nat.log b x ∧
  (Nat.log b x=0∨1<b) ∧
  (Nat.log b x=0∨1<x) ∧
  (b^Nat.log b x≤x∨x=0) ∧
  (x<b^(Nat.log b x+1)∨b≤1):=
 ⟨rfl,(le_or_gt b 1).imp_left (fun h=>Nat.log_of_left_le_one h x),
  (le_or_gt x 1).imp_left (fun h=>by rcases (show x=0∨x=1 by omega) with rfl|rfl <;> simp),
  or_iff_not_imp_right.mpr (Nat.pow_log_le_self b),
  (lt_or_ge 1 b).imp_left (fun h=>Nat.lt_pow_succ_log_self h x)⟩
lemma natClogFacts {K:Type*} [NatCast K] (b x:ℕ):
  ((Nat.clog b x:ℕ):K)=Nat.clog b x ∧
  (Nat.clog b x=0∨1<b) ∧
  (x≤b^Nat.clog b x∨b≤1) ∧
  (Nat.clog b x=0∨b^Nat.clog b x<x*b):=by
 refine ⟨rfl,(le_or_gt b 1).imp_left (fun h=>Nat.clog_of_left_le_one h x),
  (lt_or_ge 1 b).imp_left (fun h=>Nat.le_pow_clog h x), ?_⟩
 rcases le_or_gt b 1 with g|g
 · exact .inl (Nat.clog_of_left_le_one g x)
 rcases le_or_gt x 1 with h|h
 · left; rcases (show x=0∨x=1 by omega) with rfl|rfl <;> simp
 have t:=Nat.pow_pred_clog_lt_self b h
 generalize Nat.clog b x=z at t ⊢
 cases z with
 | zero=>exact .inl rfl
 | succ z =>
  right
  rw [pow_succ]
  exact Nat.mul_lt_mul_of_pos_right t (by omega)
lemma natLog2 {K:Type*} [NatCast K] (x:ℕ):
  (x.log2:K)=Nat.log 2 x:=by rw [Nat.log2_eq_log_two]
end Cash.L.Rules
end
end
-- OAI.NumberTheory.RankCircuits.Cash.L.NSA
section
noncomputable section
namespace Cash.L.HRules
open OAI.NumberTheory.RankCircuits.NSA
open Transfer ShelfModel
private lemma truth35 {j:ShelfModel.Stage} {x:Hy Prop}
  {s:ShelfModel.Sample→Prop} (h:Rep j x s):Tr j (Truth x) s:=by
 have e:Truth x↔x=std True:=
  ⟨fun u=>truth_ext (iff_of_true u ((truth_std True).mpr trivial)),
   fun t=>t.symm ▸ (truth_std True).mpr trivial⟩
 exact e.trans ((h.eq_iff (rep_std j True)).trans (by simp))
section
variable {j:Stage} {x y:Hy Real} {s t:Sample→Real}
private lemma lt35 (h:Rep j x s) (k:Rep j y t):
  Tr j (x<y) (fun i=>s i<t i):=truth35 (Lift.rep_map₂ (· < ·) h k)
private lemma le35 (h:Rep j x s) (k:Rep j y t):
  Tr j (x≤y) (fun i=>s i≤t i):=truth35 (Lift.rep_map₂ (· ≤ ·) h k)
private lemma eq35 (h:Rep j x s) (k:Rep j y t):
  Tr j (x=y) (fun i=>s i=t i):=h.eq_iff k
private lemma ne35 (h:Rep j x s) (k:Rep j y t):
  Tr j (x ≠ y) (fun i=>s i ≠ t i):=tr_not _ _ (h.eq_iff k)
private lemma conj35 {a b:Prop} {p q:Sample→Prop} (h:Tr j a p) (k:Tr j b q):
  Tr j (a∧b) (fun i=>p i∧q i):=tr_and _ _ _ _ h k
private lemma dis35 {a b:Prop} {p q:Sample→Prop} (h:Tr j a p) (k:Tr j b q):
  Tr j (a∨b) (fun i=>p i∨q i):=tr_or _ _ _ _ h k
private lemma rp35 (h:Rep j x s) (k:Rep j y t):
  Rep j (x^y) (fun i=>s i^t i):=Lift.rep_map₂ (· ^ ·) h k
private lemma np35 {n:Hy Nat} {u:Sample→Nat} (h:Rep j x s) (k:Rep j n u):
  Rep j (x^n) (fun i=>s i^u i):=Lift.rep_map₂ (· ^ ·) h k
private lemma zp35 {n:Hy Int} {u:Sample→Int} (h:Rep j x s) (k:Rep j n u):
  Rep j (x^n) (fun i=>s i^u i):=Lift.rep_map₂ (· ^ ·) h k
private lemma n35 {n:Nat} (h:Rep j x s):
  Rep j (x^n) (fun i=>s i^n):=Lift.rep_map (fun u=>u^n) h
private lemma z35 {n:Int} (h:Rep j x s):
  Rep j (x^n) (fun i=>s i^n):=Lift.rep_map (fun u=>u^n) h
private lemma log35 (h:Rep j x s):Rep j (hlog x) (fun i=>Real.log (s i)):=
 Lift.rep_map Real.log h
private lemma exp35 (h:Rep j x s):Rep j (hexp x) (fun i=>Real.exp (s i)):=
 Lift.rep_map Real.exp h
private lemma sqrt35 (h:Rep j x s):Rep j (hsqrt x) (fun i=>Real.sqrt (s i)):=
 by
  have u:=Prog.models_push _ (fun _:Unit=>Real) (fixed Real) Prog.empty x _ _ Prog.models_empty h
  exact Prog.rep_read _ (fun _=>Real) (fun y:Sigma (fun _:Unit=>Real)=>Real.sqrt y.2) _ _ _ _ u
private lemma inv35 (h:Rep j x s):Rep j x⁻¹ (fun i=>(s i)⁻¹):=
 Lift.rep_map (·⁻¹) h
private lemma neg35 (h:Rep j x s):Rep j (-x) (fun i=> -s i):=
 Lift.rep_map Neg.neg h
private lemma mul35 (h:Rep j x s) (k:Rep j y t):
  Rep j (x*y) (fun i=>s i*t i):=Lift.rep_map₂ (· * ·) h k
private lemma add35 (h:Rep j x s) (k:Rep j y t):
  Rep j (x+y) (fun i=>s i+t i):=Lift.rep_map₂ (· + ·) h k
private lemma sub35 (h:Rep j x s) (k:Rep j y t):
  Rep j (x-y) (fun i=>s i-t i):=Lift.rep_map₂ (· - ·) h k
private lemma div35 (h:Rep j x s) (k:Rep j y t):
  Rep j (x/y) (fun i=>s i/t i):=Lift.rep_map₂ (· / ·) h k
end
private lemma stdL35 (x:Real):std (Real.log x)=hlog (std x):=
 Rep.unique (rep_std Stage.first _) (log35 (rep_std _ _))
instance hyperLaw:Law (f35 ℝ) where
 log:=hlog
 zero:=by simpa only [Real.log_zero,std_zero] using (stdL35 0).symm
 one:=by simpa only [Real.log_one,std_one,std_zero] using (stdL35 1).symm
 neg x:=by
  obtain ⟨j,s,h⟩:=exists_rep_hy x
  exact (eq35 (log35 (neg35 h)) (log35 h)).mpr (fF5 fun _=>Real.log_neg_eq_log _)
 strict x y:=by
  obtain ⟨j,s,t,h,k⟩:=pair_rep_hy x y
  have e:=tr_arrow _ _ _ _ (lt35 (rep_std j 0) h) (tr_arrow _ _ _ _
   (lt35 h k) (lt35 (log35 h) (log35 k)))
  exact e.mpr (fF5 fun _=>Real.log_lt_log)
 prod x y:=by
  obtain ⟨j,s,t,h,k⟩:=pair_rep_hy x y
  have e:=tr_arrow _ _ _ _ (ne35 h (rep_std j 0)) (tr_arrow _ _ _ _
   (ne35 k (rep_std j 0)) (eq35 (log35 (mul35 h k)) (add35 (log35 h) (log35 k))))
  exact e.mpr (fF5 fun _=>Real.log_mul)
 tangent x:=by
  obtain ⟨j,s,h⟩:=exists_rep_hy x
  have e:=tr_arrow _ _ _ _ (lt35 (rep_std j 0) h) (tr_arrow _ _ _ _
   (ne35 h (rep_std j 1)) (lt35 (log35 h) (sub35 h (rep_std j 1))))
  exact e.mpr (fF5 fun _=>Real.log_lt_sub_one_of_pos)
 two:=by
  have e:=Law.two (K:=Real)
  change 69314718/100000000<Real.log 2∧Real.log 2<69314719/100000000 at e
  simpa only [std_div,stdL35,std_ofNat] using And.intro (std_lt.mpr e.1) (std_lt.mpr e.2)
lemma stdLog (x:ℝ):std (Real.log x)=hlog (std x):=
 stdL35 x
lemma stdExp (x:ℝ):std (Real.exp x)=hexp (std x):=
 Rep.unique (rep_std Stage.first _) (exp35 (rep_std _ _))
lemma stdLogb (x y:ℝ):
  std (Real.logb x y)=hlog (std y)/hlog (std x):=
 by rw [Rules.logb,std_div,stdL35,stdL35]
lemma stdRpow (x y:ℝ):
  std (x^y)=std x^std y:=
 Rep.unique (rep_std Stage.first _) (rp35 (rep_std _ _) (rep_std _ _))
lemma stdRpowFn (x y:ℝ):
  std (Real.rpow x y)=std x^std y:=
 stdRpow x y
lemma exp (x:f35 ℝ):
  0<hexp x∧hlog (hexp x)=x:=
 by
  obtain ⟨j,s,h⟩:=exists_rep_hy x
  have a:=exp35 h
  exact (conj35 (lt35 (rep_std j 0) a) (eq35 (log35 a) h)).mpr
   (fF5 fun _=>Rules.exp _)
lemma inv (x:f35 ℝ):
  (x⁻¹=0∨x ≠ 0)∧(x=0∨x⁻¹ ≠ 0)∧hlog x⁻¹ = -hlog x:=
 by
  refine ⟨(eq_or_ne x 0).imp_left inv_eq_zero.mpr,(eq_or_ne x 0).imp_right inv_ne_zero,?_⟩
  obtain ⟨j,s,h⟩:=exists_rep_hy x
  exact (eq35 (log35 (inv35 h)) (neg35 (log35 h))).mpr
   (fF5 fun _=>Real.log_inv _)
lemma abs (x:f35 ℝ):
  (|x| = 0∨x ≠ 0)∧(x=0∨0< |x|)∧hlog |x| = hlog x:=
 by
  refine ⟨(eq_or_ne x 0).imp_left abs_eq_zero.mpr,(eq_or_ne x 0).imp_right abs_pos.mpr,?_⟩
  rcases le_total 0 x with m|m
  · rw [abs_of_nonneg m]
  · rw [abs_of_nonpos m]
    exact Law.neg _
lemma sqrt (x:f35 ℝ):
  (hsqrt x)=(hsqrt x)∧(hlog (hsqrt x)=hlog x/2∨x<0):=
 by
  obtain ⟨j,s,h⟩:=exists_rep_hy x
  exact ⟨rfl,(dis35 (eq35 (log35 (sqrt35 h)) (div35 (log35 h) (rep_std j 2)))
   (lt35 h (rep_std j 0))).mpr (fF5 fun _=>(Rules.sqrt _).2)⟩
lemma rpow (x y:f35 ℝ):
  (x^y=1∨y ≠ 0) ∧
  (x^y=0∨x ≠ 0∨y=0) ∧
  (x<0∨0≤x^y) ∧
  (x≤0∨0<x^y) ∧
  (x<0∨hlog (x^y)=y*hlog x):=
 by
  obtain ⟨j,s,t,h,c⟩:=pair_rep_hy x y
  have w:=rp35 h c
  exact (conj35 (dis35 (eq35 w (rep_std j (1:Real))) (ne35 c (rep_std j (0:Real))))
  (conj35 (dis35 (eq35 w (rep_std j (0:Real))) (dis35 (ne35 h (rep_std j (0:Real))) (eq35 c (rep_std j (0:Real)))))
  (conj35 (dis35 (lt35 h (rep_std j (0:Real))) (le35 (rep_std j (0:Real)) w))
  (conj35 (dis35 (le35 h (rep_std j (0:Real))) (lt35 (rep_std j (0:Real)) w))
  (dis35 (lt35 h (rep_std j (0:Real))) (eq35 (log35 w) (mul35 c (log35 h)))))))).mpr (fF5 fun _=>Rules.rpow _ _)
lemma npow (x:f35 ℝ) (n:ℕ):
  (x^n=1∨(n:f35 ℝ) ≠ 0) ∧
  (x^n=0∨x ≠ 0∨(n:f35 ℝ)=0) ∧
  (x=0∨x^n ≠ 0) ∧
  hlog (x^n)=n*hlog x:=
 by
  obtain ⟨j,s,h⟩:=exists_rep_hy x
  have w:=n35 (n:=n) h
  have c:=rep_std j (n:Real)
  exact (conj35 (dis35 (eq35 w (rep_std j (1:Real))) (ne35 c (rep_std j (0:Real))))
  (conj35 (dis35 (eq35 w (rep_std j (0:Real))) (dis35 (ne35 h (rep_std j (0:Real))) (eq35 c (rep_std j (0:Real)))))
  (conj35 (dis35 (eq35 h (rep_std j (0:Real))) (ne35 w (rep_std j (0:Real))))
  (eq35 (log35 w) (mul35 c (log35 h)))))).mpr (fF5 fun _=>Rules.npow _ _)
lemma hnpow (x:f35 ℝ) (n:(f35 ℕ)):
  (x^n=1∨(n:f35 ℝ) ≠ 0) ∧
  (x^n=0∨x ≠ 0∨(n:f35 ℝ)=0) ∧
  (x=0∨x^n ≠ 0) ∧
  hlog (x^n)=n*hlog x:=
 by
  obtain ⟨j,s,t,h,k⟩:=pair_rep_hy x n
  have w:=np35 h k
  have c:=Lift.rep_map (fun a:Nat=>(a:Real)) k
  exact (conj35 (dis35 (eq35 w (rep_std j (1:Real))) (ne35 c (rep_std j (0:Real))))
  (conj35 (dis35 (eq35 w (rep_std j (0:Real))) (dis35 (ne35 h (rep_std j (0:Real))) (eq35 c (rep_std j (0:Real)))))
  (conj35 (dis35 (eq35 h (rep_std j (0:Real))) (ne35 w (rep_std j (0:Real))))
  (eq35 (log35 w) (mul35 c (log35 h)))))).mpr (fF5 fun _=>Rules.npow _ _)
lemma zpow (x:f35 ℝ) (n:ℤ):
  (x^n=1∨(n:f35 ℝ) ≠ 0) ∧
  (x^n=0∨x ≠ 0∨(n:f35 ℝ)=0) ∧
  (x<0∨0≤x^n) ∧
  (x=0∨x^n ≠ 0) ∧
  hlog (x^n)=n*hlog x:=
 by
  obtain ⟨j,s,h⟩:=exists_rep_hy x
  have w:=z35 (n:=n) h
  have c:=rep_std j (n:Real)
  exact (conj35 (dis35 (eq35 w (rep_std j (1:Real))) (ne35 c (rep_std j (0:Real))))
  (conj35 (dis35 (eq35 w (rep_std j (0:Real))) (dis35 (ne35 h (rep_std j (0:Real))) (eq35 c (rep_std j (0:Real)))))
  (conj35 (dis35 (lt35 h (rep_std j (0:Real))) (le35 (rep_std j (0:Real)) w))
  (conj35 (dis35 (eq35 h (rep_std j (0:Real))) (ne35 w (rep_std j (0:Real))))
  (eq35 (log35 w) (mul35 c (log35 h))))))).mpr (fF5 fun _=>Rules.zpow _ _)
lemma hzpow (x:f35 ℝ) (n:(f35 ℤ)):
  (x^n=1∨(n:f35 ℝ) ≠ 0) ∧
  (x^n=0∨x ≠ 0∨(n:f35 ℝ)=0) ∧
  (x<0∨0≤x^n) ∧
  (x=0∨x^n ≠ 0) ∧
  hlog (x^n)=n*hlog x:=
 by
  obtain ⟨j,s,t,h,k⟩:=pair_rep_hy x n
  have w:=zp35 h k
  have c:=Lift.rep_map (fun a:Int=>(a:Real)) k
  exact (conj35 (dis35 (eq35 w (rep_std j (1:Real))) (ne35 c (rep_std j (0:Real))))
  (conj35 (dis35 (eq35 w (rep_std j (0:Real))) (dis35 (ne35 h (rep_std j (0:Real))) (eq35 c (rep_std j (0:Real)))))
  (conj35 (dis35 (lt35 h (rep_std j (0:Real))) (le35 (rep_std j (0:Real)) w))
  (conj35 (dis35 (eq35 h (rep_std j (0:Real))) (ne35 w (rep_std j (0:Real))))
  (eq35 (log35 w) (mul35 c (log35 h))))))).mpr (fF5 fun _=>Rules.zpow _ _)
lemma natGap (n:ℕ):
  (n:f35 ℝ)=0∨1≤(n:f35 ℝ):=
 by
  have q:=Rules.natGap n
  simpa only [std_zero,std_one,std_neg,std_natCast,std_intCast,std_le,std_inj] using
   q.imp (congrArg std) (fun m=>std_le.mpr m)
lemma hnatGap (n:(f35 ℕ)):
  (n:f35 ℝ)=0∨1≤(n:f35 ℝ):=
 by
  obtain ⟨j,s,k⟩:=exists_rep_hy n
  have c:=Lift.rep_map (fun a:Nat=>(a:Real)) k
  exact (dis35 (eq35 c (rep_std j (0:Real))) (le35 (rep_std j (1:Real)) c)).mpr (fF5 fun _=>Rules.natGap _)
lemma intGap (n:ℤ):
  (n:f35 ℝ)=0∨1≤(n:f35 ℝ)∨(n:f35 ℝ)≤ -1:=
 by
  have q:=Rules.intGap n
  simpa only [std_zero,std_one,std_neg,std_natCast,std_intCast,std_le,std_inj] using
   q.imp (congrArg std) (fun m=>m.imp (fun u=>std_le.mpr u) (fun u=>std_le.mpr u))
lemma hintGap (n:(f35 ℤ)):
  (n:f35 ℝ)=0∨1≤(n:f35 ℝ)∨(n:f35 ℝ)≤ -1:=
 by
  obtain ⟨j,s,k⟩:=exists_rep_hy n
  have c:=Lift.rep_map (fun a:Int=>(a:Real)) k
  exact (dis35 (eq35 c (rep_std j (0:Real))) (dis35 (le35 (rep_std j (1:Real)) c) (le35 c (neg35 (rep_std j (1:Real)))))).mpr (fF5 fun _=>Rules.intGap _)
end Cash.L.HRules
end
end
-- OAI.NumberTheory.RankCircuits.Tally.X
namespace NSA
namespace PV
variable {I:Probe} {x y:I→Hy ℝ}
lemma mul (a:Plot x) (b:Plot y):Plot (fun i=>x i*y i):=
 Lift.plot_map₂ (·*·) a b
lemma div (a:Plot x) (b:Plot y):Plot (fun i=>x i/y i):=
 Lift.plot_map₂ (·/·) a b
lemma sub (a:Plot x) (b:Plot y):Plot (fun i=>x i-y i):=
 Lift.plot_map₂ (·-·) a b
lemma add (a:Plot x) (b:Plot y):Plot (fun i=>x i+y i):=
 Lift.plot_map₂ (·+·) a b
lemma hi (a:Plot x) (b:Plot y):Plot (fun i=>max (x i) (y i)):=
 Lift.plot_map₂ max a b
lemma lo (a:Plot x) (b:Plot y):Plot (fun i=>min (x i) (y i)):=
 Lift.plot_map₂ min a b
lemma inv (a:Plot x):Plot (fun i=>(x i)⁻¹):=Lift.plot_map (·⁻¹) a
lemma log (a:Plot x):Plot (fun i=>hlog (x i)):=Lift.plot_map Real.log a
lemma castN {f:I→Hy ℕ} (a:Plot f):Plot (fun i=>(f i:Hy ℝ)):=Lift.plot_map (fun n:ℕ=>(n:ℝ)) a
lemma succ {f:I→Hy ℕ} (a:Plot f):Plot (fun i=>f i+1):=
 Lift.plot_map₂ (·+·) a (la5 (1:Hy ℕ)).plot
end PV
lemma p36 {I:Probe} {α:I→Sort*} {S:Space} [∀i,Law (α i) S]
  (x: ∀i,α i) (h:Plot x:=by
   with_reducible repeat' first
    | assumption | exact (la5 _).plot
    | apply PV.mul | apply PV.div | apply PV.add | apply PV.sub | apply PV.hi | apply PV.lo
    | apply PV.inv | apply PV.castN | apply PV.log | apply PV.succ | apply rP5
    | apply Transfer.Prog.plot_readProp | apply pP5
    | apply Transfer.Prog.plot_assumeProof | apply plot_ite
    | apply Lift.plot_map₂ | apply Lift.plot_map):
  Plot x:=h
namespace M36
open HMeasure
variable {G:Scale} {I:Obj} {P:HDist I} [SlimSupport (HDist.measure P)]
variable {f g:I→G.R} {c d:G.R}
def Mean (P:HDist I) (c:G.R) (f:I→G.R):Prop:=
 Legal f∧c=rexpect P f
lemma av (P:HDist I) (h:Legal f):Mean P (rexpect P f) f:=⟨h,rfl⟩
lemma num (P:HDist I) [SlimSupport (HDist.measure P)] (x:G.R):Mean P x (fun _=>x):=
 ⟨lf5 fun _ _ _=>(la5 _).plot,(rexpect_const P x).symm⟩
lemma add (a:Mean P c f) (b:Mean P d g):Mean P (c+d) (fun i=>f i+g i):=
 ⟨lf5 fun _ _ h=>(Scale.legal_add.map (a.1.map h)).app (b.1.map h),
  (congrArg₂ (·+·) a.2 b.2).trans (reval_add _ a.1 b.1).symm⟩
lemma sub (a:Mean P c f) (b:Mean P d g):Mean P (c-d) (fun i=>f i-g i):=
 ⟨lf5 fun _ _ h=>(Scale.legal_sub.map (a.1.map h)).app (b.1.map h),
  (congrArg₂ (·-·) a.2 b.2).trans (reval_sub _ a.1 b.1).symm⟩
lemma left (x:G.R) (a:Mean P c f):Mean P (x*c) (fun i=>x*f i):=
 ⟨lf5 fun _ _ h=>((Scale.legal_mul.app (la5 x)).map (a.1.map h)),
  (congrArg (x*·) a.2).trans (reval_mul _ x a.1).symm⟩
lemma right (a:Mean P c f) (x:G.R):Mean P (c*x) (fun i=>f i*x):=by
 simpa only [mul_comm x] using left x a
lemma le (a:Mean P c f) (b:Mean P d g) (h: ∀i,f i≤g i):c≤d:=
 a.2.le.trans ((reval_mono _ a.1 b.1 h).trans b.2.ge)
lemma eq (a:Mean P c f) (b:Mean P d g) (h: ∀i,f i=g i):c=d:=
 a.2.trans ((congrArg (rexpect P) (funext h)).trans b.2.symm)
end M36
end NSA
noncomputable section
namespace NSA.Pin35
open ShelfModel Transfer Transfer.Prog
universe u v w z
structure Context (Γ:Type u) where
 e:Env Γ
 valid:Stage→(Sample→Γ)→Prop
 ok: ∃ j s,valid j s
 sound: ∀{j s},valid j s→Models j e s
 ext: ∀{j s},valid j s→ ∀r:Reidx j,valid r.stage (fun i=>s (r i))
def start:Context Unit where
 e:=empty
 valid _ s:=s=fun _=>()
 ok:=⟨.first,_,rfl⟩
 sound:=by rintro j s rfl; exact models_empty
 ext:=by rintro j s rfl r; rfl
variable {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {a:Γ→Type v}
structure Val (C:Context Γ) {I:Obj.{v}} (x:I) {a:Γ→Type v} (f: ∀t,a t):Prop where
 get: ∀{j s},C.valid j s→Rep j x (fun i=>f (s i))
structure Rel (C:Context Γ) (p:Prop) (q:Γ→Prop):Prop where
 get: ∀{j s},C.valid j s→Tr j p (fun i=>q (s i))
structure Model (C:Context Γ) {Δ:Type v} (e:Env Δ) (f:Γ→Δ):Prop where
 get: ∀{j s},C.valid j s→Models j e (fun i=>f (s i))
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
  {b:Γ→Type w} {f: ∀t,b t} (r:Val C y f):
  Val (extend C x h) y (a:=fun z=>b z.1) (fun z=>f z.1):=
 ⟨fun g=>r.get g.1⟩
lemma constV {α:Type v} {x:α}:
  Val C (std x) (a:=fun _=>α) (fun _=>x):=⟨fun _=>rep_std ..⟩
lemma emptyV:Model C empty (fun _=>()):=⟨fun _=>models_empty⟩
lemma pushV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {x:I}
  {s:Γ→Δ} {y: ∀t,A (s t)} (he:Model C e s)
  (hx:Val C x (a:=fun t=>A (s t)) y):
  Model C (push Δ A I e x) (fun t=>⟨s t,y t⟩):=
 ⟨fun g=>models_push _ _ _ _ _ _ _ (he.get g) (hx.get g)⟩
lemma typeV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
  (he:Model C e s):Val C (readType Δ A e) (a:=fun _=>Type v) (fun t=>A (s t)):=
 ⟨fun g=>rep_readType _ _ _ _ (he.get g)⟩
lemma dataV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
  {f: ∀t,A t} {h:Fits Δ A f e I} (he:Model C e s):
  Val C (read Δ A f e I h) (a:=fun t=>A (s t)) (fun t=>f (s t)):=
 ⟨fun g=>rep_read _ _ _ _ _ _ _ (he.get g)⟩
lemma propV {Δ:Type w} {p:Δ→Prop} {e:Env Δ} {s:Γ→Δ}
  (he:Model C e s):Rel C (readProp Δ p e) (fun t=>p (s t)):=
 ⟨fun g=>tr_readProp _ _ _ _ (he.get g)⟩
lemma eqV {x y:I} {f g: ∀t,a t} (h:Val C x f) (k:Val C y g):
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
  Rel C (p→q) (fun t=>f t→g t):=
 ⟨fun w=>tr_arrow _ _ _ _ (h.get w) (k.get w)⟩
lemma negV {p:Prop} {f:Γ→Prop} (h:Rel C p f):
  Rel C (¬ p) (fun t=> ¬ f t):=
 ⟨fun w=>tr_not _ _ (h.get w)⟩
lemma factV {p:Prop} {f:Γ→Prop} (h:Rel C p f):
  Rel C (Fact p) f:=⟨fun w=>tr_fact _ _ (h.get w)⟩
lemma inhabitedV (h:Val C I a):
  Rel C (Nonempty I) (fun t=>Nonempty (a t)):=
 ⟨fun w=>tr_nonempty _ _ (h.get w)⟩
lemma everyV {p:I→Prop} {q:Sigma a→Prop} (h:Val C I a)
  (k: ∀x,Rel (extend C x h) (p x) q):
  Rel C (∀x,p x) (fun t=> ∀x,q ⟨t,x⟩):=by
 constructor
 intro j s w
 exact tr_all _ _ _ (fun i x=>q ⟨s i,x⟩) (h.get w)
  (fun x r y g=>(k x).get (s:=fun i=>⟨s (r i),y i⟩) ⟨C.ext w r,g⟩)
lemma someV {p:I→Prop} {q:Sigma a→Prop} (h:Val C I a)
  (k: ∀x,Rel (extend C x h) (p x) q):
  Rel C (∃ x,p x) (fun t=> ∃ x,q ⟨t,x⟩):=by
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
lemma Claim.use {p:Prop} (d:Claim C p) (proof: ∀s,d.test s):p:=by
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
  {b:Γ→Type w} {f: ∀t,b t} {d:Sigma a→Type w} {z: ∀t,d t}
  (r:Val C y f) (e:(fun t:Sigma a=>b t.1)=d)
  (u:HEq (fun t:Sigma a=>f t.1) z):Val (extend C x h) y z:=by
 subst d
 obtain rfl:=eq_of_heq u
 exact prev r
lemma mapV {A B:Type*} {x:Hy A} {sx:Γ→A} {f:A→B}
  (h:Val C x (a:=fun _=>A) sx):
  Val C (Lift.map f x) (a:=fun _=>B) (fun t=>f (sx t)):=
 ⟨fun g=>Lift.rep_map f (h.get g)⟩
lemma map2V {A B D:Type*} {x:Hy A} {y:Hy B} {sx:Γ→A} {sy:Γ→B} {f:A→B→D}
  (h:Val C x (a:=fun _=>A) sx) (k:Val C y (a:=fun _=>B) sy):
  Val C (Lift.map₂ f x y) (a:=fun _=>D) (fun t=>f (sx t) (sy t)):=
 ⟨fun g=>Lift.rep_map₂ f (h.get g) (k.get g)⟩
lemma adaptV {x:I} {b:Γ→Type v} {f: ∀t,a t} {d: ∀t,b t}
  (h:Val C x f) (e:a=b) (u:HEq f d):Val C x d:=by
 subst b
 obtain rfl:=eq_of_heq u
 exact h
lemma readV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
  {f: ∀t,A t} {h:Fits Δ A f e I} {b:Γ→Type v} {z: ∀t,b t}
  (he:Model C e s) (hb:(fun t=>A (s t))=b) (hz:HEq (fun t=>f (s t)) z):
  Val C (read Δ A f e I h) z:=adaptV (dataV he) hb hz
abbrev im (C:Context Γ) (I:Obj.{v})
  (d:Image C I:=by
   constructor
   repeat' first
    | apply here | apply here1 | apply here2
    | (solve | refine adaptV here ?_ ?_ <;> rfl)
    | (solve | refine adaptV here1 ?_ ?_ <;> rfl)
    | (solve | refine adaptV here2 ?_ ?_ <;> rfl)
    | (solve | repeat' first | apply here | apply backV | rfl)
    | (solve | repeat' first | exact here | refine prev ?_)
    | apply constV | apply emptyV | apply pushV
    | apply dataV | apply readV
    | apply typeV | apply propV | apply eqV | apply andV | apply orV
    | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
    | refine' everyV ?_ ?_ | refine' someV ?_ ?_
    | with_unfolding_all apply mapV | with_unfolding_all apply map2V
    | apply backV | (intro; apply laterV)
    | (dsimp only; rfl) | rfl
   all_goals try rfl
   all_goals try (simp only [Sigma.casesOn]; rfl)
   all_goals try rfl):=d
abbrev ask (C:Context Γ) (p:Prop)
  (d:Claim C p:=by
   constructor
   repeat' first
    | apply here | apply here1 | apply here2
    | (solve | refine adaptV here ?_ ?_ <;> rfl)
    | (solve | refine adaptV here1 ?_ ?_ <;> rfl)
    | (solve | refine adaptV here2 ?_ ?_ <;> rfl)
    | (solve | repeat' first | apply here | apply backV | rfl)
    | (solve | repeat' first | exact here | refine prev ?_)
    | apply constV | apply emptyV | apply pushV
    | apply readV | apply dataV
    | apply typeV | apply propV | apply eqV | apply andV | apply orV
    | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
    | refine' everyV ?_ ?_ | refine' someV ?_ ?_
    | with_unfolding_all apply mapV | with_unfolding_all apply map2V
    | apply backV | (intro; apply laterV)
    | (dsimp +instances only [im,Sigma.casesOn]; rfl) | rfl
   all_goals try rfl
   all_goals try (simp only [Sigma.casesOn]; rfl)
   all_goals try rfl):=d
abbrev ad (C:Context Γ) {I:Obj.{v}} (x:I)
  (d:Image C I:=by exact im _ _):=extend C x d.val
def obj (C:Context Γ) (F:Γ→Type v):Obj.{v}:=readType _ F C.e
def pred (C:Context Γ) (F:Γ→Prop):Prop:=readProp _ F C.e
def Image.pick {I:Obj.{v}} (d:Image C I)
  (f: ∀t,d.ty t):I:=
 read Γ d.ty f C.e I (by
  obtain ⟨j,s,g⟩:=C.ok
  exact fits _ _ _ _ _ _ (C.sound g) (d.val.get g))
end NSA.Pin35
end
section
open NSA
namespace B35
open OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {g s:Scale} {a b c d x y:Hy Real}
lemma down (h:g.Mod b) (l:0≤a) (u:a≤b):g.Mod a:=
 Grow.trans (Grow.of_abs_le ((abs_of_nonneg l).le.trans (u.trans (le_abs_self _)))) h
lemma bound (h:g.Tiny c) (u:a-b≤c):AlmostLE g.v a b:=by
 refine Grow.trans_much (Grow.of_abs_le ?_) h
 rw [abs_of_nonneg (le_max_right ..)]
 exact max_le (u.trans (le_abs_self _)) (abs_nonneg _)
lemma le (h:a≤b):AlmostLE g.v a b:=
 bound g.tiny_zero (sub_nonpos.mpr h)
lemma weaken (u:s≤g) (h:AlmostLE g.v a b):AlmostLE s.v a b:=
 Scale.Tiny.mono h u
lemma left (u:s≤g) (h:AlmostEq g.v a b):AlmostLE s.v a b:=
 bound (Scale.Tiny.mono h u) le_rfl
lemma right (u:s≤g) (h:AlmostEq g.v a b):AlmostLE s.v b a:=
 bound (Scale.Tiny.mono h u).neg (neg_sub a b).ge
lemma combine (h:AlmostLE g.v a b) (k:AlmostLE g.v c d)
  (u:x-y≤a-b+(c-d)):AlmostLE g.v x y:=
 bound (g:=g) (c:=max (a-b) 0+max (c-d) 0) (Scale.Tiny.add h k)
  (u.trans (add_le_add (le_max_left ..) (le_max_left ..)))
lemma move (h:AlmostLE g.v a b) (u:x-y≤a-b):AlmostLE g.v x y:=
 bound (c:=max (a-b) 0) h (u.trans (le_max_left ..))
lemma seq (h:AlmostLE g.v a b) (k:AlmostLE g.v b c):AlmostLE g.v a c:=
 combine h k (sub_add_sub_cancel a b c).ge
lemma plus (h:AlmostLE g.v a b) (k:AlmostLE g.v c d):
  AlmostLE g.v (a+c) (b+d):=combine h k (by apply le_of_eq; abel)
lemma push (u:s≤g) (h:AlmostLE g.v x (a+b)) (k:AlmostLE s.v b c):
  AlmostLE s.v x (a+c):=seq (weaken u h) (plus (le le_rfl) k)
lemma invPrice (u:s≤g) (p:AlmostEq g.v (a-x) (b-y)) (h:AlmostLE s.v a c):
  AlmostLE s.v b (c+(y-x)):=combine (right u p) h (by apply le_of_eq; abel)
lemma afford {r:Scale} (u:r≤g) (p:AlmostLE g.v 0 a) (q:AlmostLE s.v a b)
  (v:s≤r) (hb:r.Mod b):r.Mod a:=by
 have l:r.Mod (max (0-a) 0):=(Scale.Tiny.mono p u).mod
 have k:r.Mod (max (a-b) 0):=(Scale.Tiny.mod (G:=s) q).mono v
 have m:=down ((l.add k).add hb.abs) (abs_nonneg a) (by
  apply abs_le.mpr
  constructor <;> linarith only [le_max_left (0-a) 0,le_max_left (a-b) 0,
   le_max_right (0-a) 0,le_max_right (a-b) 0,abs_nonneg b,le_abs_self b])
 simpa only [Scale.Mod,gR5,abs_abs] using m
lemma width (h:AlmostLE g.v x y) (m:g.Mod a):
  AlmostLE g.v (max 0 (x-y)*a) 0:=by
 rw [max_comm]
 exact bound (Scale.Tiny.mul_mod h m) (sub_zero _).le
lemma approx (h:AlmostEq g.v a b) (m:g.Mod b):g.Mod a:=by
 simpa only [sub_add_cancel] using (Scale.Tiny.mod (G:=g) (x:=a-b) h).add m
lemma subeq (h:AlmostEq g.v a b) (m:g.Mod a):g.Mod b:=by
 simpa only [sub_sub_cancel] using m.sub (Scale.Tiny.mod (G:=g) (x:=a-b) h)
lemma far (h:g.Mod a) (u:Much g.v 1 b) (v:0<b):a<b:=
 (le_abs_self a).trans_lt (by simpa only [abs_of_pos v] using (Grow.trans_much h u).abs_lt)
lemma gap (h:Much s.v 1 a) (v:g.Mod a):s≤g:=
 le_of_not_gt fun e=>h (v.mono e.le)
lemma cancel (h:AlmostEq g.v a b) (k:AlmostEq g.v c d)
  (q:AlmostLE g.v (b-d) x):AlmostLE g.v (a-c) x:=by
 apply seq _ q
 apply bound (Scale.Tiny.sub (G:=g) (x:=a-b) (y:=c-d) h k)
 exact le_of_eq (by abel)
lemma sumChange (p:AlmostLE g.v a b) (q:AlmostEq g.v c d)
  (t:x-y≤a-b+(c-d)):AlmostLE g.v x y:=
 combine p (left le_rfl q) t
lemma ht (ha:g.Mod a) (hb:g.Mod b) (p:0≤c) (e:AlmostLE g.v (a+c) b):
  g.Mod c:=by
 have m:g.Mod (max (a+c-b) 0):=Scale.Tiny.mod e
 exact down ((m.add hb).sub ha) p (by linarith only [le_max_left (a+c-b) 0])
lemma bounded (ha:g.Mod a) (hb:g.Mod b) (p:AlmostLE g.v a c) (q:AlmostLE g.v c b):
  g.Mod c:=by
 have l:g.Mod (max (a-c) 0):=Scale.Tiny.mod p
 have k:g.Mod (max (c-b) 0):=Scale.Tiny.mod q
 have m:=down ((l.add k).add (ha.abs.add hb.abs)) (abs_nonneg c) (by
  apply abs_le.mpr
  constructor <;> linarith only [le_max_left (a-c) 0,le_max_left (c-b) 0,
   le_max_right (a-c) 0,le_max_right (c-b) 0,abs_nonneg a,abs_nonneg b,neg_le_abs a,le_abs_self b])
 simpa only [Scale.Mod,gR5,abs_abs] using m
lemma bigInv (h:Much g.v 1 b):g.Tiny b⁻¹:=by
 intro e
 have k:=Grow.mul e (Grow.refl b)
 rw [one_mul,inv_mul_cancel₀ h.nonzero] at k
 exact h k
lemma twoMod (g:Scale):g.Mod 2:=by simpa only [one_add_one_eq_two] using g.mod_one.add g.mod_one
lemma selfMod (g:Scale):g.Mod g.v:=Scale.le_def.mp le_rfl
lemma shift (h:AlmostEq g.v (x+a) y):AlmostEq g.v (y + -a) x:=by
 have t:g.Tiny (x+a-y):=h
 change g.Tiny _
 convert t.neg using 1
 abel
open Transfer ShelfModel
lemma powOne (x:Hy Real):x^(1:Hy Nat)=x:=by
 obtain ⟨j,s,h⟩:=exists_rep_hy x
 have w:Rep j (x^(1:Hy Nat)) (fun i=>s i^(1:Nat)):=
  Lift.rep_map₂ (· ^ ·) h (rep_std j (1:Nat))
 simp only [pow_one] at w
 exact Rep.unique w h
lemma natOfInt {e:Hy Int} (h:0≤e): ∃ i:Hy Nat,e=i:=by
 obtain ⟨j,s,k⟩:=exists_rep_hy e
 let i:=Lift.map Int.toNat e
 have hi:Rep j i (fun j=>(s j).toNat):=Lift.rep_map Int.toNat k
 refine ⟨i,(k.eq_iff (Lift.rep_map (fun a:Nat=>(a:Int)) hi)).mpr ?_⟩
 have b:=Lift.rep_map₂ (· ≤ ·) (rep_std j (0:Int)) k
 have p:=(b.eq_iff (rep_std j True)).mp
  (truth_ext (iff_of_true h ((truth_std True).mpr trivial)))
 filter_upwards [p] with j u
 exact (Int.toNat_of_nonneg (of_eq_true u)).symm
lemma natOne:(0:Hy Nat)<1:=by
 apply (hnatCast_lt (α:=Real)).mp
 rw [hnatCast_zero,hnatCast_one]; exact zero_lt_one
lemma ten:gR5 (2:Hy Real) 10 1:=by
 refine ⟨4, ?_⟩
 norm_num
lemma twice:gR5 (2:Hy Real) 2 1:=by
 refine ⟨1, ?_⟩
 norm_num
lemma mul1 (h:gR5 2 a 1) (k:gR5 2 b 1):gR5 2 (a*b) 1:=by
 simpa only [one_mul] using Grow.mul h k
lemma unif (h:gR5 2 a 1) (s:Scale):s.Mod a:=Grow.weaken h
lemma fareUndo (l:1/2≤a) (h:g.Mod (b*a)):g.Mod b:=by
 have L:0<a:=by linarith
 have t:=(h.abs.add h.abs)
 have u: |b| ≤ |b*a| + |b*a| :=by
  rw [abs_mul,abs_of_pos L]
  linarith only [mul_le_mul_of_nonneg_left l (abs_nonneg b)]
 exact Grow.trans (Grow.of_abs_le (u.trans (le_abs_self _))) t
lemma failMin (h: ¬ g.Mod (min a 0)) (k:g.Mod b):AlmostLE g.v a b:=by
 have neg:a<0:=lt_of_not_ge (fun e=>h (by rw [min_eq_right e]; exact g.mod_zero))
 have low:a≤b:=by
  by_contra! w
  apply h
  rw [min_eq_left neg.le]
  exact Grow.trans (Grow.of_abs_le (by rw [abs_of_neg neg,abs_of_neg (w.trans neg)]; exact neg_le_neg w.le)) k
 change g.Tiny (max (a-b) 0)
 rw [max_eq_right (sub_nonpos.mpr low)]
 exact g.tiny_zero
lemma nLarge (u:Much g.v 1 a) (v:Much g.v (a^4) b) (l:0≤a):g.Tiny b⁻¹:=by
 have p:=Much.abs_lt u
 rw [abs_one,abs_of_nonneg l] at p
 have t:=Grow.of_abs_le (g:=g.v) ((abs_of_nonneg l).le.trans ((le_self_pow₀ p.le (show 4 ≠ 0 by decide)).trans (le_abs_self _)))
 exact bigInv (Much.trans (Much.trans_grow u t) v)
lemma resMod (u:s≤g) (m:s.Mod a):s.Mod (g.res a):=
 subeq (g:=s) (Scale.Tiny.mono (Scale.res_approx (m.mono u)) u) m
lemma resLe (u:s≤g) (m:g.Mod a) {n:g.R} (h:n≤g.res a):
  AlmostLE s.v n.val a:=
 seq (le (Scale.R.val_le.mpr h)) (right u (Scale.res_approx m))
lemma resTiny (m:g.Tiny x):g.res x=0:=by
 apply Scale.res_eq
 change g.Tiny (x-(0:g.R).val)
 rw [Scale.R.val_zero,sub_zero]
 exact m
lemma swapPrice {j:g.R} (u:s≤g)
  (p:AlmostEq s.v a (b+x+c+j.val))
  (q:AlmostEq s.v y (b+(x+d)+c+(j-g.res d).val))
  (m:g.Mod d):AlmostEq s.v a y:=by
 have t:=Scale.Tiny.sub (G:=s) (x:=_-_) (y:=_-_) p q
 have h:=Scale.Tiny.mono (G:=g) (x:=_-_) (Scale.res_approx m) u
 change s.Tiny (a-y)
 convert t.sub h using 1
 rw [Scale.R.val_sub]
 abel
lemma eqSwap {q:Hy Real} (p:AlmostEq g.v a (b-x)) (v:AlmostEq g.v c (d-x))
  (r:AlmostEq g.v b (d-q)):AlmostEq g.v a (c-q):=by
 have w:=Scale.Tiny.sub (G:=g) (x:=_-_) (y:=_-_) p v
 have e:=Scale.Tiny.add (G:=g) w (y:=_-_) r
 change g.Tiny (a-(c-q))
 convert e using 1
 abel
lemma addBudget (h:AlmostEq g.v a b) (k:AlmostEq g.v b c):
  AlmostEq g.v a c:=by
 have t:=Scale.Tiny.add (G:=g) (x:=_-_) (y:=_-_) h k
 rw [sub_add_sub_cancel] at t
 exact t
lemma mulBound (h:gR5 2 a 1) (x:Hy Real):gR5 2 (a*x) x:=by
 simpa only [one_mul] using Grow.mul h (Grow.refl (g:=(2:Hy Real)) x)
lemma plusTwo (h:gR5 2 a 1):gR5 2 (a+2) 1:=
 Grow.add h twice
lemma plotMul {I:Probe} {x y:I→Hy Real} (hx:Plot x) (hy:Plot y):
  Plot (fun i=>x i*y i):=Lift.plot_map₂ (· * ·) hx hy
lemma uniform {α:Sort*} {β:Type*} {S T:Space}
  [Law α S] [Law β T] {x:β} (h:Legal x):Legal (fun _:α=>x):=
 lf5 fun _ _ _=>h.plot
lemma res (h:g.Mod x) (k:g.Mod y) (r:x≤y):g.res x≤g.res y:=
 (Scale.res_le_iff h k).mpr (le r)
lemma unit (g:Scale) (p:0≤x) (h:x≤1):g.Mod x:=down g.mod_one p h
lemma nonneg (m:g.Mod x) (p:0≤x):0≤g.res x:=by
 simpa only [Scale.res_zero] using res g.mod_zero m p
lemma capped (m:g.Mod x) (p:0≤x) (y:Hy Real):g.Mod (min x (max 0 y)):=
 down m (le_min p (le_max_left ..)) (min_le_left ..)
end B35
end
namespace Square
open NSA
namespace Slot
variable {g q:Scale} {s:Slot}
lemma later35 (h:s.Mod g) (u:g≤q):s.Mod q:=
 ⟨h.1.mono u,h.2.1.mono u,h.2.2.mono u⟩
lemma mu35 (h:s.Mod g):g.Mod s.mu:=
 B35.down h.2.2 s.mu_pos.le (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le)
lemma nu35 (h:s.Mod g):g.Mod s.nu:=
 B35.down ((mu35 h).mul h.2.1) s.nu_pos.le (by rw [← div_eq_mul_inv]; exact s.nu_bounds.2)
lemma self35 (h:s.Mod g):g.Mod s.self:=by
 refine B35.down (h.2.2.mul ((h.2.2.mul (B35.twoMod g)).mul h.2.1)) s.self_pos.le ?_
 rw [← div_eq_mul_inv]
 exact s.self_bounds.2
end Slot
namespace Station
variable (z:Station)
lemma ur35:z.u≤z.r:=B35.gap z.on_u.2 z.on_r.2
lemma dr35:z.d≤z.r:=B35.gap z.gaps_d.2 z.on_r.2
lemma ug35:z.u≤z.G:=(ur35 z).trans (z.on_h.2.le.trans z.on_G.2.1.le)
lemma dg35:z.d≤z.G:=(dr35 z).trans (z.on_h.2.le.trans z.on_G.2.1.le)
lemma fare35 {e:Hy Int} {p:HPrime} (hp:z.Has p) (he:z.u.Mod (z.load e)):
  z.u.Mod (z.fare p e):=by
 rw [z.fare_eq]
 exact he.mul (z.log_mod p hp)
lemma fee35 {p:HPrime} {e:Hy Int} (h:z.d.Mod (z.fare p e)):
  z.Cheap (z.powMat p e):=
 B35.down h.abs (z.price_nonneg _) (z.price_powMat p e)
lemma fareMod35 {e:Hy Int} {p:HPrime} {x y:Hy Real}
  (hx:z.u.Mod x) (hy:z.u.Mod y)
  (h:e35 z.u.v (x+z.fare p e) y):
  z.u.Mod (z.fare p e):=by
 simpa only [add_sub_cancel_left] using (B35.approx h hy).sub hx
private lemma load35 {e:Hy Int} {p:HPrime} (m:z.u.Mod (z.fare p e)):
  z.u.Mod (z.load e):=by
 rw [z.fare_eq] at m
 exact B35.fareUndo p.log_bounds.1 m
end Station
end Square
-- OAI.NumberTheory.RankCircuits.SQ.Portal
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open NSA.Pin35
open scoped Classical
variable {z:Station} (k:Setup z)
abbrev Rix:=k.corr.Idx
def prime (i:k.Rix):=k.corr.prime i
lemma distant (i:k.Rix):k.Remote (k.prime i):=k.remote_prime i
lemma has (i:k.Rix):z.Has (k.prime i):=(k.distant i).has
lemma bounds_log (i:k.Rix):
  k.g.Mod (k.prime i).log:=by
 exact B35.down ((B35.twoMod k.g).mul k.logR) (k.prime i).log_pos.le (k.distant i).log
lemma bounds_prime (i:k.Rix):
  k.R.v≤(k.prime i).num^2∧(k.prime i).num≤k.R.v^2:=k.distant i
lemma mod_B_nu:k.R.Mod k.B.nu:=Slot.nu35 k.good_B.1
def footprint (i:k.Rix):=k.B.I.scale (k.prime i).num⁻¹
lemma fp_a (i:k.Rix):(k.footprint i).a=(k.prime i).num⁻¹*k.B.a:=by
 have h:=inv_pos.mpr (k.prime i).num_pos
 revert h
 refine (ask (ad (ad start k.B.I) (k.prime i)) _).use ?_
 rintro ⟨⟨_,I⟩,p⟩ h
 exact Band.a_scale _ h
lemma fp_b (i:k.Rix):(k.footprint i).b=(k.prime i).num⁻¹*k.B.b:=by
 have h:=inv_pos.mpr (k.prime i).num_pos
 revert h
 refine (ask (ad (ad start k.B.I) (k.prime i)) _).use ?_
 rintro ⟨⟨_,I⟩,p⟩ h
 exact Band.b_scale _ h
def Hit (s:Slot) (i:k.Rix):Prop:=k.footprint i ⊆ s.I
def thick (s:Slot) (i:k.Rix):f35 ℝ:=
 if k.Hit s i then min s.t k.T.v else (z.n:f35 ℝ)⁻¹
lemma thick_bounds (s:Slot) (i:k.Rix):0<k.thick s i∧k.thick s i≤k.T.v:=by
 unfold thick
 have hT:1≤k.T.v:=one_le_two.trans k.T.two_le
 split
 · exact ⟨lt_min s.t_pos (zero_lt_one.trans_le hT),min_le_right ..⟩
 · have hn:=z.on_n.1
   have low:1≤(z.n:Hy Real):=(Cash.L.HRules.hnatGap z.n).resolve_left hn.ne'
   exact ⟨inv_pos.mpr hn,(inv_le_one_of_one_le₀ low).trans hT⟩
def low (s:Slot) (i:k.Rix):Slot:=
 Slot.mk (k.footprint i) (k.thick s i) (k.thick_bounds s i).1 (by
  rw [fp_b,fp_a,mul_left_comm 2]
  gcongr
  · exact (inv_pos.mpr (k.prime i).num_pos).le
  · exact Slot.b_le _)
lemma low_I (s:Slot) (i:k.Rix):(k.low s i).I=k.footprint i:=Slot.I_mk ..
lemma low_t (s:Slot) (i:k.Rix):(k.low s i).t=k.thick s i:=Slot.t_mk ..
lemma low_bound (s:Slot) (i:k.Rix):(k.low s i).t≤k.T.v:=by
 rw [low_t]; exact (k.thick_bounds s i).2
lemma pairing (s:Slot) (i:k.Rix):z.Pairing (k.low s i) k.B (k.prime i) 1:=by
 have fa:(k.low s i).a=_:=(congrArg HB.a (k.low_I s i)).trans (k.fp_a i)
 have e (x:f35 ℝ):x=(k.prime i).num^(1:(f35 ℕ))*((k.prime i).num⁻¹*x):=by
  have h:=(k.prime i).num_pos
  rw [B35.powOne,mul_inv_cancel_left₀ h.ne']
 refine ⟨?_,k.live_B,k.has i,B35.natOne,?_,?_⟩
 · apply z.live
   have b:=Slot.later35 k.good_B.1 k.gaps_R.2.2.2.le
   have np:1≤(k.prime i).num:=one_le_two.trans (k.prime i).num_two_le
   have m:=(B35.selfMod k.R).mono k.gaps_R.2.2.2.le
   have p:=(k.prime i).num_pos
   have n:=B35.down (m.pow 2) p.le (k.bounds_prime i).2
   have l:=B35.down z.u.mod_one (inv_pos.mpr p).le (inv_le_one_of_one_le₀ np)
   refine ⟨?_,?_,B35.down (B35.selfMod k.T) (k.low s i).t_pos.le (k.low_bound s i) |>.mono k.gaps_T.2.2.le⟩
   · rw [fa]; exact l.mul b.1
   · rw [fa,mul_inv_rev,inv_inv]; exact b.2.1.mul n
 · rw [fa]; exact e _
 · unfold Slot.b; rw [low_I,fp_b]; exact e _
lemma Hit.low_le {k:Setup z} {s i} (h:k.Hit s i):k.low s i≤s:=by
 rw [Slot.le_def,low_I,low_t,thick,ite_eq_left h]
 exact ⟨h,min_le_left ..⟩
section
def node (s:Slot) (i:k.Rix):=z.Lens (k.low s i) k.B (k.prime i)
private lemma legal_prime35:Legal k.prime:=by
 refine lf5 fun _ _ hi=> ?_
 unfold prime Correction.prime ival
 apply rP5
 apply pP5 _ _ _ hi
 exact (la5 _).plot
private lemma legal_low35:Legal k.low:=by
 refine lf5 fun _ _ hs=>pf5 fun _ r _ hi=> ?_
 have h:=hs.reindex r
 have hp:=k.legal_prime35.map hi
 unfold low Slot.mk Slot.mkCore thick Hit footprint HB.scale Slot.t Slot.I HPrime.num HPrime.nat
 dsimp only [hnatCast,HasSubset.Subset]
 apply rP5
 apply Transfer.Prog.plot_assumeProof
 refine pP5 _ _ ?_ (plot_ite (legal_truth.map ?_) ?_ ?_) <;> exact p36 _
lemma legal_node:Legal k.node:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hi =>
  ((z.legal_Lens.map ((k.legal_low35.map (hs.reindex r)).app hi)).app (la5 k.B).plot).app (k.legal_prime35.map hi)
def lo (s:Slot) (i:k.Rix):HX.Hom (z.Y s (k.prime i) .canon) (k.node s i):=
 z.loOn (k.low s i) k.B s (k.prime i)
def hi (s:Slot) (i:k.Rix):HX.Hom (z.Y k.B (k.prime i) .canon) (k.node s i):=
 z.hi (k.low s i) k.B (k.prime i)
lemma legal_lo:Legal k.lo:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hi =>
  (((z.legal_loOn.map ((k.legal_low35.map (hs.reindex r)).app hi)).app (la5 k.B).plot).app (hs.reindex r)).app (k.legal_prime35.map hi)
lemma legal_hi:Legal k.hi:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hi =>
  ((z.legal_hi.map ((k.legal_low35.map (hs.reindex r)).app hi)).app (la5 k.B).plot).app (k.legal_prime35.map hi)
lemma node_dim (s:Slot) (i:k.Rix):
  (k.node s i).dim=z.G.res ((k.low s i).t*k.B.nu*(k.prime i).log):=
 z.dim_Lens (k.pairing s i)
lemma mod_node_dim (s:Slot) (i:k.Rix):z.u.Mod (k.node s i).dim:=by
 rw [node_dim]
 let ν:=k.B.nu
 change z.u.Mod (z.G.res ((k.low s i).t*ν*(k.prime i).log))
 have m:=(B35.down (B35.selfMod k.T) (k.low s i).t_pos.le (k.low_bound s i)).mono k.gaps_T.2.2.le
 have h:=(m.mul (k.mod_B_nu.mono k.gaps_R.2.2.2.le)).mul (z.log_mod _ (k.has i))
 exact B35.resMod z.ug35 h
def port (s:Slot):k.corr.Port z.H where
 atPrime:=k.node s
 legal₀:=k.legal_node.app (la5 s)
 mod_at i:=by
  change z.r.Mod _
  exact (k.mod_node_dim s i).mono z.ur35
lemma legal_port:Legal k.port:=
 lf5 fun _ _ hs=>k.legal_node.map hs
variable {s:Slot}
lemma miss_dim {i:k.Rix} (h: ¬ k.Hit s i):(k.node s i).dim=0:=by
 rw [node_dim,low_t,thick,ite_eq_right h]
 let ν:=k.B.nu
 change z.G.res ((z.n:f35 ℝ)⁻¹*ν*(k.prime i).log)=0
 have n:=B35.nLarge z.bounds.1 z.bounds.2 (trop_hnatCast _)
 have t:=(n.mono z.sharp_ge).mul_mod (k.mod_B_nu.mono (k.gaps_R.2.2.2.le.trans z.ug35))
 exact B35.resTiny (t.mul_mod ((z.log_mod _ (k.has i)).mono z.ug35))
lemma miss_eq {i:k.Rix} (h: ¬ k.Hit s i)
  {o:Obs z.G} (x y:(k.node s i).El o):x=y:=by
 have e:(⊤ :(k.node s i).Sub) = ⊥ :=by
  rw [← Sub.dim_eq_zero,Sub.dim_top,k.miss_dim h]
 rw [← sub_eq_zero]
 exact Sub.mem_bot.mp (by rw [← e]; exact Sub.mem_top)
lemma lo_surj (hs:z.Live s) (i:k.Rix):(k.lo s i).Surjective:=by
 by_cases h:k.Hit s i
 · exact z.loOn_surj (k.pairing s i) hs h.low_le
 · exact fun _ _=>⟨0,k.miss_eq h _ _⟩
lemma hi_surj (s:Slot) (i:k.Rix):(k.hi s i).Surjective:=
 z.hi_surj (k.pairing s i)
lemma lo_ey (hs:z.Live s) {x} (hw:z.Width x) (i:k.Rix):
  (k.lo s i).comp (z.ey s (k.prime i) x) =
   (k.hi s i).comp (z.ey k.B (k.prime i) x):=by
 by_cases h:k.Hit s i
 · exact (z.loOn_ey (k.pairing s i) hs h.low_le hw).trans (z.lo_ey (k.pairing s i) hw)
 · exact Hom.ext fun _=>k.miss_eq h _ _
end
end SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Slot
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
abbrev roof:=k.corr.roof
lemma pays_iff (p:HPrime):p ∈ k.roof.pays↔z.Has p∧ ¬ k.Remote p:=by
 change p ∈ z.primes \ k.remote↔_
 rw [HFinset.mem_sdiff,mem_remote]
def act (s:Slot) (i:k.Rix) (A:z.mat):HX.Hom (k.node s i) (k.node s i):=
 z.beam (k.low s i) k.B (k.prime i)
  (z.vertical (k.prime i) A) (z.vertical (k.prime i) A)
def tuned (s:Slot) (i:k.Rix) (m:Mode):HX.Hom (z.Y s (k.prime i) m) (k.node s i):=
 (k.act s i (z.powMat k.p₀ k.offset)).comp <|
  (k.lo s i).comp (z.changeY s (k.prime i) m .canon)
def turn (s:Slot) (d:k.corr.samples) (i:k.Rix):=
 k.act s i (z.scalar (k.dial d i))
def tunedAt (s:Slot) (d:k.corr.samples) (i:k.Rix) (m:Mode):=
 (k.turn s d i).comp (k.tuned s i m)
private lemma ic38 {I:Probe} {A:I→NSA.Obj.{0}} {B:NSA.Obj.{0}} {y:I→B}
    (a:Plot A) (b:Plot y):Plot (fun j=>iconst (A j) (y j)):=by
  unfold iconst
  apply rP5
  repeat' first | assumption | exact (la5 _).plot | apply pP5
private lemma fin38 {I:Probe} {p:I→HPrime} (a:Plot p):Plot (fun j=>z.k.fin (p j)):=by
  unfold NF.fin
  apply tP5
  repeat' first | assumption | exact (la5 _).plot | apply pP5
set_option maxHeartbeats 900000 in
lemma legal_act:Legal k.act:=
  lf5 fun _ _ hs=>pf5 fun _ r _ hi=>pf5 fun _ u _ hv=>by
    have hp:=k.legal_prime35.map (hi.reindex u)
    have hl:=(k.legal_low35.map ((hs.reindex r).reindex u)).app (hi.reindex u)
    refine ((((z.legal_beam.map hl).app (la5 k.B).plot).app hp).app ?_).app ?_ <;>
      (unfold Params.vertical Params.atPrime Params.vert
       exact ic38 (fin38 (z:=z) hp) (ic38 (la5 z.k.Gal).plot hv))
lemma legal_tuned:Legal k.tuned:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hi=>pf5 fun J u _ hm=>by
  have s:=(hs.reindex r).reindex u
  have i:=hi.reindex u
  have p:=k.legal_prime35.map i
  have n:=(k.legal_node.map s).app i
  have a:=(z.legal_Y.map s).app p
  have c:=(la5 Mode.canon).plot (I:=J)
  have d:=(((z.legal_changeY.map s).app p).app hm).app c
  have f:=((k.legal_act.map s).app i).app (la5 (z.powMat k.p₀ k.offset)).plot
  exact ((((Hom.legal_comp.map (a.app hm)).app n).app n).app f).app
   (((((Hom.legal_comp.map (a.app hm)).app (a.app c)).app n).app ((k.legal_lo.map s).app i)).app d)
lemma legal_turn:Legal k.turn:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hd=>pf5 fun _ u _ hi=>by
  have d:=k.legal_dial.map (hd.reindex u)
  refine ((k.legal_act.map ((hs.reindex r).reindex u)).app hi).app ?_
  have a:=(((legal_ieval.map (la5 k.Rix).plot).app (la5 z.k.K).plot).app d).app hi
  unfold Params.scalar
  dsimp only [HSMul.hSMul,SMul.smul]
  unfold NF.matrixSMul; exact p36 _
lemma legal_tunedAt:Legal k.tunedAt:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hd=>pf5 fun _ u _ hi=>pf5 fun _ v _ hm=>by
  have s:=((hs.reindex r).reindex u).reindex v
  have i:=hi.reindex v
  have n:=(k.legal_node.map s).app i
  have y:=((z.legal_Y.map s).app (k.legal_prime35.map i)).app hm
  exact ((((Hom.legal_comp.map y).app n).app n).app
   (((k.legal_turn.map s).app ((hd.reindex u).reindex v)).app i)).app (((k.legal_tuned.map s).app i).app hm)
abbrev curve:Curve z.C z.H k.roof:=k.corr.curve z.curve
abbrev SlotHot (z:Station) (s:Slot) (M:Swatch):=
 fun p=>z.Y s p (M p)
def label (s:Slot) (x:f35 ℝ) (M:Swatch):k.corr.Label z.curve (z.X s) (SlotHot z s M) where
 raw:=z.slot s x M
 port:=k.port s
 sensor d i:=k.tunedAt s d i (M (k.prime i))
 sensorsLegal:=lf5 fun _ _ hd=>pf5 fun _ r _ hi =>
  ((((k.legal_tunedAt.app (la5 s)).map (hd.reindex r)).app hi).app
   (M.legal.map (k.legal_prime35.map hi)))
def slot (s:Slot) (x:f35 ℝ) (M:Swatch):
  k.curve.Bundle (z.X s) (fun p=>z.Y s p (M p)):=
 (k.label s x M).out
abbrev body (s:Slot) (x:f35 ℝ):=k.slot s x k.coat
lemma legal_SlotHot (z:Station):Legal (SlotHot z):=
 lf5 fun _ _ hs=>pf5 fun _ r _ hm=>pf5 fun _ u _ hp =>
  ((z.legal_Y.map ((hs.reindex r).reindex u)).app hp).app ((Swatch.legal_atP.map (hm.reindex u)).app hp)
lemma legal_label:Legal k.label:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hx=>pf5 fun _ u _ hm=>by
  have s:=(hs.reindex r).reindex u
  refine ⟨((z.legal_slot.map s).app (hx.reindex u)).app hm,k.legal_port.map s,?_⟩
  refine pf5 fun _ v _ hd=>pf5 fun _ w _ hi=> ?_
  exact (((k.legal_tunedAt.map ((s.reindex v).reindex w)).app (hd.reindex w)).app hi).app
   ((Swatch.legal_atP.map ((hm.reindex v).reindex w)).app (k.legal_prime35.map hi))
lemma legal_slot:Legal k.slot:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hx=>pf5 fun _ u _ hm =>
  ((k.legal_label.map ((hs.reindex r).reindex u)).app (hx.reindex u)).app hm
lemma legal_body:Legal k.body:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hx =>
  ((k.legal_slot.map (hs.reindex r)).app hx).app (la5 k.coat).plot
lemma slot_red_raw (s x M):(k.slot s x M).red=(z.slot s x M).red:=rfl
lemma slot_spec_iff (s t x y M N p f f'):
  (k.slot s x M).Spec (k.slot t y N) p f f' ↔
   (z.slot s x M).Spec (z.slot t y N) p f f':=
 (k.label s x M).spec_iff (k.label t y N) p f f'
lemma slot_red {s p M} (hs:z.Live s) (hp:z.Has p) (x)
  (hm:z.Valid ((M:Swatch) p)):
  (k.slot s x M).red p=z.paint s p (M p):=
 z.slot_red hs hp x hm
end SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Act
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
section
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {X Y Z:H.Obj}
lemma cancelₕ {f:HX.Hom X Y} (hf:f.Surjective)
  {g g':HX.Hom Y Z} (h:g.comp f=g'.comp f):g=g':=by
 apply Hom.ext
 intro y
 obtain ⟨x,rfl⟩:=hf y
 simpa using Hom.congr h x
lemma add_compₕ (g g':HX.Hom Y Z) (f:HX.Hom X Y):
  (g+g').comp f=g.comp f+g'.comp f:=Hom.ext fun _=>by simp
lemma comp_addₕ (g:HX.Hom Y Z) (f f':HX.Hom X Y):
  g.comp (f+f')=g.comp f+g.comp f':=Hom.ext fun _=>by simp
end
variable {s:Slot} {A D:z.mat} {i:k.Rix}
lemma act_lo (hs:z.Live s) (h:z.k.IntegralAt (k.prime i) A):
  (k.act s i A).comp (k.lo s i) =
   (k.lo s i).comp (z.verY s (k.prime i) .canon .canon A):=by
 by_cases hit:k.Hit s i
 · have ok:=z.okLocal_vertical.mpr h
   have c:=z.coherent_vertical (k.prime i) A
   exact (z.beam_commOn (k.pairing s i) hs hit.low_le k.live_B le_rfl ok ok c c
    (by intros; simp only [Params.vertical,Params.atPrime_apply,Params.vert_apply])).1
 · exact Hom.ext fun _=>k.miss_eq hit _ _
lemma act_hi (s) (h:z.k.IntegralAt (k.prime i) A):
  (k.act s i A).comp (k.hi s i) =
   (k.hi s i).comp (z.verY k.B (k.prime i) .canon .canon A):=by
 have ok:=z.okLocal_vertical.mpr h
 have c:=z.coherent_vertical (k.prime i) A
 exact (z.beam_comm (k.pairing s i) ok ok c c (by intros; simp only [Params.vertical,Params.atPrime_apply,Params.vert_apply])).2
lemma act_one (s i):k.act s i 1=Hom.id _:=by
 apply cancelₕ (k.hi_surj s i)
 rw [k.act_hi s (z.ok_one.integralAt _),
  z.verY_one k.live_B (k.has i) z.valid_canon,Hom.comp_id,Hom.id_comp]
lemma act_add (s) (h:z.k.IntegralAt (k.prime i) A) (d:z.k.IntegralAt (k.prime i) D):
  k.act s i (A+D)=k.act s i A+k.act s i D:=by
 have f:=z.fliesV h k.B .canon
 have g:=z.fliesV d k.B .canon
 have v:=z.valid_canon
 apply cancelₕ (k.hi_surj s i)
 rw [k.act_hi s (z.fliesV_iff.mp (z.fliesV_add f g)),
  z.verY_add k.live_B (k.has i) v v f g,
  comp_addₕ,add_compₕ,k.act_hi s d,k.act_hi s h]
lemma act_mul (s) (h:z.k.IntegralAt (k.prime i) A) (d:z.k.IntegralAt (k.prime i) D):
  k.act s i (A*D)=(k.act s i A).comp (k.act s i D):=by
 have f:=z.fliesV h k.B .canon
 have g:=z.fliesV d k.B .canon
 have v:=z.valid_canon
 apply cancelₕ (k.hi_surj s i)
 rw [k.act_hi s (z.fliesV_iff.mp (z.fliesV_mul f g)),
  z.verY_mul k.live_B (k.has i) v v v f g,
  Hom.comp_assoc,k.act_hi s d, ← Hom.comp_assoc, ← Hom.comp_assoc,k.act_hi s h]
lemma act_comm (s) {x} (h:z.k.IntegralAt (k.prime i) A)
  (d:z.k.IntegralAt (k.prime i) (z.scalar x)):
  (k.act s i A).comp (k.act s i (z.scalar x)) =
   (k.act s i (z.scalar x)).comp (k.act s i A):=by
 rw [← k.act_mul s h d, ← k.act_mul s d h,z.scalar_comm]
lemma tuned_canon (hs:z.Live s) (i):
  k.tuned s i .canon=(k.act s i (z.powMat k.p₀ k.offset)).comp (k.lo s i):=by
 rw [tuned,z.changeY_self hs (k.has i) z.valid_canon,Hom.comp_id]
lemma act_tuned (hs:z.Live s) (h:z.k.IntegralAt (k.prime i) A):
  (k.act s i A).comp (k.tuned s i .canon) =
   (k.tuned s i .canon).comp (z.verY s (k.prime i) .canon .canon A):=by
 have e :
   (k.act s i A).comp (k.act s i (z.powMat k.p₀ k.offset)) =
   (k.act s i (z.powMat k.p₀ k.offset)).comp (k.act s i A):=
  k.act_comm s h ((z.ok_powMat k.p₀ k.offset).integralAt _)
 rw [k.tuned_canon hs i, ← Hom.comp_assoc,e,Hom.comp_assoc,k.act_lo hs h,Hom.comp_assoc]
lemma act_turn (s) (h:z.k.IntegralAt (k.prime i) A) (d):
  (k.act s i A).comp (k.turn s d i)=(k.turn s d i).comp (k.act s i A):=
 k.act_comm s h ((z.ok_scalar (k.dial_whole d i)).integralAt _)
lemma act_tunedAt (hs:z.Live s) (h:z.k.IntegralAt (k.prime i) A) (d):
  (k.act s i A).comp (k.tunedAt s d i .canon) =
   (k.tunedAt s d i .canon).comp (z.verY s (k.prime i) .canon .canon A):=by
 rw [tunedAt, ← Hom.comp_assoc,k.act_turn s h,Hom.comp_assoc,k.act_tuned hs h,Hom.comp_assoc]
end SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Branch
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open NSA.Pin35
open scoped Classical
variable {z:Station} (k:Setup z)
variable {A:z.branch}
open NSA.Transfer
def partner (p:HPrime) (A:z.branch):z.localMat p:=
 by
  refine (im (ad (ad (ad (ad start z.k) z.L) A) p) _).pick ?_
  exact fun t v σ=>t.1.2 ((frobeniusAt v)⁻¹*σ)
lemma partner_ok {p} (h:z.OkLocal (z.atPrime p A)):z.OkLocal (partner p A):=by
 rw [z.okLocal_atPrime] at h
 revert h
 refine (ask (ad (ad (ad (ad start z.k) z.L) A) p) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,I⟩,A⟩,p⟩ h
 intro v σ i j
 exact h _ (v.comp σ.toRingEquiv.toRingHom) i j
lemma partner_link (p) (A:z.branch):
  ∀v σ,z.atPrime p A v σ=partner p A v (z.k.asHigh v 1 σ):=by
 refine (ask (ad (ad (ad (ad start z.k) z.L) A) p) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,I⟩,A⟩,p⟩
 intro v σ
 simp only [pow_one,inv_mul_cancel_left]
def actBr (s:Slot) (i:k.Rix) (A:z.branch):HX.Hom (k.node s i) (k.node s i):=
 z.beam (k.low s i) k.B (k.prime i)
  (z.atPrime (k.prime i) A) (partner (k.prime i) A)
set_option maxHeartbeats 1200000 in
private lemma pp35 {I:Probe} {p:I→HPrime} {a:I→z.branch} (h:Plot p) (u:Plot a):
 Plot (fun i=>partner (p i) (a i)):=by
 let C (i:I):=ad (ad (ad (ad start z.k) z.L) (a i)) (p i)
 let B (t:(_ : (_ : Unit) × StationField) × Type):=Gal(t.1.2.K/ℚ)→Matrix t.2 t.2 t.1.2.K
 let F (t:(_ : Sigma B) × Nat.Primes):=FinEmb t.1.1.1.2.K t.2→B t.1.1
 let f:∀t,F t:=fun t v σ=>t.1.2 ((frobeniusAt v)⁻¹*σ)
 have w (i:I):Prog.Fits _ F f (C i).e (z.localMat (p i)):=by
  obtain ⟨j,s,g⟩:=(C i).ok
  exact Prog.fits _ _ _ _ _ _ ((C i).sound g) ((im (C i) (z.localMat (p i))).val.get g)
 have y:Plot (fun i=>(C i).e):=by
  dsimp only [C,ad,extend,start]
  exact pP5 _ _ (pP5 _ _ (la5 _).plot u) h
 exact rP5 _ _ _ (h:=w) y
set_option maxHeartbeats 1200000 in
lemma legal_actBr:Legal k.actBr:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hi=>pf5 fun _ u _ hv=>by
  have hp:=k.legal_prime35.map (hi.reindex u)
  have hl:=(k.legal_low35.map ((hs.reindex r).reindex u)).app (hi.reindex u)
  refine ((((z.legal_beam.map hl).app (la5 k.B).plot).app hp).app ?_).app ?_
  · unfold Params.atPrime;exact ic38 (fin38 (z:=z) hp) hv
  exact pp35 hp hv
variable {i:k.Rix} {s:Slot}
variable [PlaceAPI]
lemma actBr_lo (hs:z.Live s) (h:z.FliesB s (k.prime i) .canon .canon A):
  (k.actBr s i A).comp (k.lo s i) =
   (k.lo s i).comp (z.brY s (k.prime i) .canon .canon A):=by
 by_cases hit:k.Hit s i
 · have ok:=z.flies_ok h
   rw [sub_self,z.powMat_zero,z.vertical_one,z.one_mulL] at ok
   have c:=z.coherent_unram (k.distant i).unram
   exact (z.beam_commOn (k.pairing s i) hs hit.low_le k.live_B le_rfl
    ok (partner_ok ok) (c _) (c _) (partner_link (k.prime i) A)).1
 · exact Hom.ext fun _=>k.miss_eq hit _ _
lemma actBr_comm (hs:z.Live s) (h:z.FliesB s (k.prime i) .canon .canon A)
  {x} (hx:z.k.IntegralAt (k.prime i) (z.scalar x)):
  (k.actBr s i A).comp (k.act s i (z.scalar x)) =
   (k.act s i (z.scalar x)).comp (k.actBr s i A):=by
 have f:=z.fliesV hx s .canon
 have v:=z.valid_canon
 apply cancelₕ (k.lo_surj hs i)
 rw [Hom.comp_assoc,k.act_lo hs hx,← Hom.comp_assoc,k.actBr_lo hs h]
 conv_rhs=>rw [Hom.comp_assoc,k.actBr_lo hs h,← Hom.comp_assoc,k.act_lo hs hx]
 unfold Plates.brY Plates.verY
 rw [Hom.comp_assoc, ← z.fly_mul hs (k.has i) v v v h f,
  Hom.comp_assoc, ← z.fly_mul hs (k.has i) v v v f h,z.scalar_commL]
lemma actBr_tuned (hs:z.Live s) (h:z.FliesB s (k.prime i) .canon .canon A):
  (k.actBr s i A).comp (k.tuned s i .canon) =
   (k.tuned s i .canon).comp (z.brY s (k.prime i) .canon .canon A):=by
 have e :
   (k.actBr s i A).comp (k.act s i (z.powMat k.p₀ k.offset)) =
   (k.act s i (z.powMat k.p₀ k.offset)).comp (k.actBr s i A):=
  k.actBr_comm hs h ((z.ok_powMat k.p₀ k.offset).integralAt _)
 rw [k.tuned_canon hs i, ← Hom.comp_assoc,e,Hom.comp_assoc,k.actBr_lo hs h,Hom.comp_assoc]
lemma actBr_tunedAt (hs:z.Live s) (h:z.FliesB s (k.prime i) .canon .canon A) (d):
  (k.actBr s i A).comp (k.tunedAt s d i .canon) =
   (k.tunedAt s d i .canon).comp (z.brY s (k.prime i) .canon .canon A):=by
 have e:(k.actBr s i A).comp (k.turn s d i)=(k.turn s d i).comp (k.actBr s i A):=
  k.actBr_comm hs h ((z.ok_scalar (k.dial_whole d i)).integralAt _)
 rw [tunedAt, ← Hom.comp_assoc,e,Hom.comp_assoc,k.actBr_tuned hs h,Hom.comp_assoc]
end SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Read
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
abbrev screen (s):=(k.port s).total
def pixel (s) (U:(z.X s).Sub) (i:k.Rix):(k.node s i).Sub:=
 (k.tuned s i .canon).image (z.paint s (k.prime i) .canon U)
def read (s) (U:(z.X s).Sub):(k.screen s).Sub:=
 Sub.pi (k.pixel s U)
def spin (s:Slot) (d:k.corr.samples):HX.Hom (k.screen s) (k.screen s):=
 Hom.block (k.turn s d)
def cost (s) (U:(z.X s).Sub):z.G.R:=
 penalty k.corr.c (fun d=>(k.spin s d).image (k.read s U))
lemma legal_screen:Legal k.screen:=
 lf5 fun _ _ hs=>((HX.Obj.legal_pi.map (la5 k.Rix).plot).app
  (la5 (inferInstance:z.G.Small k.Rix)).plot).app (k.legal_node.map hs)
lemma legal_pixel:Legal k.pixel:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hU=>pf5 fun J u _ hi=>by
  have s:=(hs.reindex r).reindex u
  have p:=k.legal_prime35.map hi
  have m:=(la5 Mode.canon).plot (I:=J)
  have y:=((z.legal_Y.map s).app p).app m
  exact (((Hom.legal_image.map y).app ((k.legal_node.map s).app hi)).app
   (((k.legal_tuned.map s).app hi).app m)).app ((((z.legal_paint.map s).app p).app m).app (hU.reindex u))
lemma legal_read:Legal k.read:=
 lf5 fun _ _ hs=>pf5 fun _ r _ h=>by
  have n:=k.legal_node.map (hs.reindex r)
  have p:=((Sub.legal_pi (C:=z.H)).app (la5 k.Rix)).app (la5 (inferInstance:z.G.Small k.Rix))
  exact ((p.map n)).app ((k.legal_pixel.map (hs.reindex r)).app h)
lemma legal_spin:Legal k.spin:=
 lf5 fun _ _ hs=>pf5 fun _ r _ h=>by
  have n:=k.legal_node.map (hs.reindex r)
  have p:=((Hom.legal_block (C:=z.H)).app (la5 k.Rix)).app (la5 (inferInstance:z.G.Small k.Rix))
  exact ((p.map n).app n).app ((k.legal_turn.map (hs.reindex r)).app h)
lemma legal_cost:Legal k.cost:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hU=>by
  have x:=k.legal_screen.map (hs.reindex r)
  let q:=k.corr
  refine ((((((legal_penalty (H:=z.H) (I:=q.samples)).map x).app (la5 q.finite).plot).app (la5 q.nonempty).plot).app (la5 q.hist).plot).app (la5 q.c).plot).app ?_
  refine pf5 fun _ u _ hd=> ?_
  have s:=(hs.reindex r).reindex u
  exact (((Hom.legal_image.map (x.reindex u)).app (x.reindex u)).app
   ((k.legal_spin.map s).app hd)).app ((k.legal_read.map s).app (hU.reindex u))
def eye (s:Slot) (M:Swatch):
  (k.port s).Sensor (fun p=>z.Y s p (M p)):=
 fun i=>k.tuned s i (M (k.prime i))
lemma legal_eye:Legal k.eye:=
 lf5 fun _ _ hs=>pf5 fun _ r _ hm=>pf5 fun _ u _ hi =>
  ((k.legal_tuned.map ((hs.reindex r).reindex u)).app hi).app
   ((Swatch.legal_atP.map (hm.reindex u)).app (k.legal_prime35.map hi))
variable {s:Slot} {M:Swatch}
lemma peek_slot (hs:z.Live s) (x) (hm:k.Ready M) (U):
  (k.port s).peek (z.slot s x M) (k.eye s M) U=k.pixel s U:=by
 funext i
 change (k.tuned s i (M (k.prime i))).image
  ((z.slot s x M).red (k.prime i) U)=_
 rw [z.slot_red hs (k.has i) x (hm.worn _ (k.has i)),hm.canon (k.distant i)]
 rfl
lemma read_slot (hs:z.Live s) (x) (hm:k.Ready M) (U):
  (k.port s).read (z.slot s x M) (k.eye s M) U=k.read s U:=
 congrArg Sub.pi (k.peek_slot hs x hm U)
lemma reading_slot (hs:z.Live s) (x) (hm:k.Ready M) (U):
  (k.label s x M).reading U=fun d=>(k.spin s d).image (k.read s U):=by
 funext d
 unfold spin read Correction.Label.reading Correction.Port.read
 have a:=(k.port s).legal₀
 rw [Hom.image_block_pi a a ((k.legal_turn.app (la5 s)).app (la5 d))
  ((k.legal_pixel.app (la5 s)).app (la5 U)),← k.peek_slot hs x hm U]
 apply congrArg Sub.pi
 funext i
 exact Hom.image_comp ..
lemma cost_slot (hs:z.Live s) (x) (hm:k.Ready M) (U):
  (k.label s x M).cost U=k.cost s U:=
 congrArg (penalty k.corr.c) (k.reading_slot hs x hm U)
lemma slot_mod_iff (s x M U):
  z.r.Mod ((k.slot s x M).d U)↔z.r.Mod ((z.slot s x M).d U):=
 (k.label s x M).affordable U
lemma slot_degree (hs:z.Live s) {x} (hm:k.Ready M) {U}
  (h:z.r.Mod ((z.slot s x M).d U)):
  e35 (z.r.v) ((k.slot s x M).d U) ((z.slot s x M).d U-k.cost s U):=by
 rw [← k.cost_slot hs x hm]
 exact (k.label s x M).degree h
lemma slot_volume (hs:z.Live s) (x) (hm:k.Ready M):
  e35 (z.r.v) ((k.slot s x M).vol) ((z.slot s x M).vol-k.cost s ⊤):=by
 rw [← k.cost_slot hs x hm]
 exact (k.label s x M).volume
end SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Pole
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
variable {s:Slot} {M N:Swatch}
section Vertical
lemma carries_ver (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N)
  {A} (ha:z.Cheap A) (hf: ∀p,k.Remote p→z.FliesV s p (M p) (N p) A):
  Correction.Carries (z.slot s x M) (k.eye s M) (z.slot s y N) (k.eye s N)
   (z.ver s A) (fun i=>k.act s i A) where
 legal:=lf5 fun _ _ h=>((k.legal_act.app (la5 s)).map h).app (la5 A).plot
 legal_left:=(k.legal_eye.app (la5 s)).app (la5 M)
 legal_right:=(k.legal_eye.app (la5 s)).app (la5 N)
 compat i:=by
  have p:=k.has i
  have h:=hf _ (k.distant i)
  refine ⟨_,z.slot_spec_ver hs p x y (hm.worn _ p) (hn.worn _ p) ha h, ?_⟩
  change (k.act s i A).comp (k.tuned s i (M (k.prime i))) =
   (k.tuned s i (N (k.prime i))).comp
    (z.verY s (k.prime i) (M (k.prime i)) (N (k.prime i)) A)
  rw [hm.canon (k.distant i),hn.canon (k.distant i)] at h ⊢
  exact k.act_tuned hs (z.fliesV_iff.mp h)
lemma compatible_ver (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N)
  {A} (ha:z.Cheap A) (hf: ∀p,k.Remote p→z.FliesV s p (M p) (N p) A):
  (k.label s x M).Compatible (k.label s y N) (z.ver s A):=by
 refine ⟨fun i=>k.act s i A,fun d=>⟨?_,lf5 fun _ _ h=>((k.legal_act.app (la5 s)).map h).app (la5 A).plot,
  (k.label s x M).legal_sensor_at d,(k.label s y N).legal_sensor_at d⟩⟩
 intro i
 have p:=k.has i
 have h:=hf _ (k.distant i)
 refine ⟨_,z.slot_spec_ver hs p x y (hm.worn _ p) (hn.worn _ p) ha h, ?_⟩
 change (k.act s i A).comp (k.tunedAt s d i (M (k.prime i))) =
  (k.tunedAt s d i (N (k.prime i))).comp
   (z.verY s (k.prime i) (M (k.prime i)) (N (k.prime i)) A)
 rw [hm.canon (k.distant i),hn.canon (k.distant i)] at h ⊢
 exact k.act_tunedAt hs (z.fliesV_iff.mp h) d
lemma slot_pole_ver (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N)
  {A} (ha:z.Cheap A) (hf: ∀p,k.Remote p→z.FliesV s p (M p) (N p) A)
  (hp:z.r.Mod ((z.slot s x M).pole (z.slot s y N) (z.ver s A))):
  e35 (z.r.v) ((k.slot s x M).pole (k.slot s y N) (z.ver s A)) ((z.slot s x M).pole (z.slot s y N) (z.ver s A)):=
 (k.compatible_ver hs x y hm hn ha hf).pole hp
end Vertical
section Branch
variable [PlaceAPI]
lemma compatible_br (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N)
  {A} (ha:z.CheapB A) (hf: ∀p,k.Remote p→z.FliesB s p (M p) (N p) A):
  (k.label s x M).Compatible (k.label s y N) (z.br s A):=by
 refine ⟨fun i=>k.actBr s i A,fun d=>⟨?_,lf5 fun _ _ h=>((k.legal_actBr.app (la5 s)).map h).app (la5 A).plot,
  (k.label s x M).legal_sensor_at d,(k.label s y N).legal_sensor_at d⟩⟩
 intro i
 have p:=k.has i
 have h:=hf _ (k.distant i)
 refine ⟨_,z.slot_spec_br hs p x y (hm.worn _ p) (hn.worn _ p) ha h, ?_⟩
 change (k.actBr s i A).comp (k.tunedAt s d i (M (k.prime i))) =
  (k.tunedAt s d i (N (k.prime i))).comp
   (z.brY s (k.prime i) (M (k.prime i)) (N (k.prime i)) A)
 rw [hm.canon (k.distant i),hn.canon (k.distant i)] at h ⊢
 exact k.actBr_tunedAt hs h d
lemma slot_pole_br (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N)
  {A} (ha:z.CheapB A) (hf: ∀p,k.Remote p→z.FliesB s p (M p) (N p) A)
  (hp:z.r.Mod ((z.slot s x M).pole (z.slot s y N) (z.br s A))):
  e35 (z.r.v) ((k.slot s x M).pole (k.slot s y N) (z.br s A)) ((z.slot s x M).pole (z.slot s y N) (z.br s A)):=
 (k.compatible_br hs x y hm hn ha hf).pole hp
end Branch
lemma compatible_id (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N):
  (k.label s x M).Compatible (k.label s y N) (Hom.id _):=by
 rw [← z.ver_one hs]
 apply k.compatible_ver hs x y hm hn (by unfold Params.Cheap; rw [z.price_one]; exact z.d.mod_zero)
 intro p hp
 rw [hm.canon hp,hn.canon hp]
 exact z.ok_one.flies ..
lemma slot_pole_id (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N)
  (hp:z.r.Mod ((z.slot s x M).pole (z.slot s y N) (Hom.id _))):
  e35 (z.r.v) ((k.slot s x M).pole (k.slot s y N) (Hom.id _)) ((z.slot s x M).pole (z.slot s y N) (Hom.id _)):=
 (k.compatible_id hs x y hm hn).pole hp
lemma slot_fee (hs:z.Live s) (x) (hm:k.Ready M) (hn:k.Ready N) (U):
  (k.slot s x N).fee (fun p=>z.changeY s p (M p) (N p)) U =
   (z.slot s x N).fee (fun p=>z.changeY s p (M p) (N p)) U:=by
 let i p:=z.changeY s p (M p) (N p)
 change Scale.sumOn k.roof.pays ((z.slot s x N).wear i U) =
  Scale.sumOn z.roof.pays ((z.slot s x N).wear i U)
 apply Scale.sumOn_subset
 · exact (z.slot s x N).legal_wear_p (z.slot s x M).legal_hot
    (((z.legal_change.app (la5 s)).app (la5 M)).app (la5 N)) U
 · intro p h; exact ((k.pays_iff p).mp h).1
 intro p hp hmisp
 have h:k.Remote p:=by
  by_contra he
  exact hmisp ((k.pays_iff p).mpr ⟨hp,he⟩)
 have e:(i p).range = ⊤ :=by
  unfold i; rw [hm.canon h,hn.canon h,z.changeY_self hs hp z.valid_canon]
  rw [Hom.range_eq_top_iff]
  intro _ y
  exact ⟨y,by simp⟩
 rw [Bundle.wear,e]
 exact Sub.leak_top _
lemma slot_shrink (hs:z.Live s) (x) (hm:k.Ready M) (hn:k.Ready N)
  (h:z.Under s M N):
  (k.slot s x N).Shrink (k.slot s x M)
   (fun p=>z.changeY s p (M p) (N p)):=by
 have g:=z.slot_shrink hs x hm.worn hn.worn h
 refine ⟨le_rfl,g.legal_i,?_,?_,?_⟩
 · intro p hp
   exact (k.slot_spec_iff ..).mpr (g.spec ((k.pays_iff p).mp hp).1)
 · exact B35.addBudget (k.slot_pole_id hs x x hm hn (B35.approx g.pole_zero z.r.mod_zero)) g.pole_zero
 · rw [k.slot_fee hs x hm hn]
   exact B35.eqSwap (k.slot_volume hs x hm) (k.slot_volume hs x hn) g.volume
end SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.Square.WC.Budget
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj Curve Curve.Bundle
namespace Curve.Bundle
variable {G σ:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj}
def Budget (a:W.Bundle X X') (σ:Scale) (b:W.Bundle Y Y') (f:HX.Hom X Y) (c:f35 ℝ):=
 σ≤t.r∧l35 (σ.v) (a.pole b f) (c)
variable {a:W.Bundle X X'} {b:W.Bundle Y Y'} {d:W.Bundle Z Z'}
 {f:HX.Hom X Y} {c e:f35 ℝ}
lemma Budget.pole (h:a.Budget σ b f c):l35 (σ.v) (a.pole b f) (c):=h.2
lemma Budget.relax (h:a.Budget σ b f c) (k:l35 (σ.v) (c) (e)):a.Budget σ b f e:=by
 exact ⟨h.1,B35.seq h.2 k⟩
lemma Budget.coarsen {τ:Scale} (h:a.Budget σ b f c) (k:τ≤σ):
  a.Budget τ b f c:=⟨k.trans h.1,B35.weaken k h.2⟩
variable [C.Compact] [W.Graded]
lemma Arrow.budget {f'} (h:a.Arrow b f f') (hs:σ≤t.r):a.Budget σ b f 0:=by
 exact ⟨hs,B35.left (hs.trans t.gaps.2.1.le) h.pole⟩
lemma Budget.comp {g:HX.Hom Y Z} (k:b.Budget σ d g e) (h:a.Budget σ b f c):
  a.Budget σ d (g.comp f) (c+e):=by
 exact ⟨h.1,B35.seq (B35.weaken (h.1.trans t.gaps.2.1.le) (a.pole_comp b d f g)) (B35.plus h.2 k.2)⟩
lemma Budget.inverse (h:a.Budget σ b f c)
  (g:HX.Hom Y X) (hfg:f.comp g=Hom.id _) (hgf:g.comp f=Hom.id _):
  b.Budget σ a g (c+(b.vol-(a.vol:f35 ℝ))):=by
 exact ⟨h.1,B35.invPrice (h.1.trans t.gaps.2.1.le) (a.pole_inverse b f g hfg hgf) h.2⟩
lemma Budget.reverse {Y':HPrime→H.Obj} {b:W.Bundle X Y'}
  (h:a.Budget σ b (Hom.id _) c):
  b.Budget σ a (Hom.id _) (c+(b.vol-(a.vol:f35 ℝ))):=
 h.inverse _ (Hom.comp_id _) (Hom.id_comp _)
lemma Budget.grade (h:a.Budget σ b f c) (U:X.Sub) (V:Y.Sub):
  l35 (σ.v) (a.d U+(b.d V:f35 ℝ)) (a.d (f.stop U V)+(b.d (f.pass U V):f35 ℝ)+c):=by
 exact B35.push (h.1.trans t.gaps.2.1.le) (a.grade b f U V) h.2
lemma Budget.push_inj (h:a.Budget σ b f c) (hi:f.Injective) (U:X.Sub):
  l35 (σ.v) (a.d U) (b.d (f.image U)+c):=by
 exact B35.push (h.1.trans t.gaps.2.1.le) (a.push_inj b f hi U) h.2
lemma Budget.change {b:W.Bundle X Y'}
  (h:a.Budget σ b (Hom.id _) c) (U:X.Sub):
  l35 (σ.v) (a.d U) (b.d U+c):=by
 have e:(Hom.id _).image U=U:=by apply HX.Obj.Sub.ext; intro z; simp [Hom.mem_image]
 simpa only [e] using h.push_inj (by intro _ _ _; simp) U
lemma Budget.pair {g:HX.Hom X Z} (h:a.Budget σ b f c) (k:a.Budget σ d g e):
  a.Budget σ (Curve.Bundle.prod b d) (f.pair g) (c+e):=by
 exact ⟨h.1,B35.seq (B35.weaken (h.1.trans t.gaps.2.1.le) (a.pole_pair b d f g)) (B35.plus h.2 k.2)⟩
lemma Budget.copair {g:HX.Hom Z Y} (h:a.Budget σ b f c) (k:d.Budget σ b g e):
  (Curve.Bundle.prod a d).Budget σ b (f.copair g) (c+e):=by
 exact ⟨h.1,B35.seq (B35.weaken (h.1.trans t.gaps.2.1.le) (a.pole_copair d b f g)) (B35.plus h.2 k.2)⟩
lemma Budget.add {g:HX.Hom X Y} (h:a.Budget σ b f c) (k:a.Budget σ b g e):
  a.Budget σ b (f+g) (c+e):=by
 exact ⟨h.1,B35.seq (B35.weaken (h.1.trans t.gaps.2.1.le) (a.pole_add b f g)) (B35.plus h.2 k.2)⟩
lemma Budget.neg (h:a.Budget σ b f c):a.Budget σ b (-f) c:=by
 exact ⟨h.1,B35.seq (B35.left (h.1.trans t.gaps.2.1.le) (a.pole_neg b f)) h.2⟩
lemma Budget.prod {R:C.Obj} {R':HPrime→H.Obj} {r:W.Bundle R R'}
  {g:HX.Hom Z R} (h:a.Budget σ b f c) (k:d.Budget σ r g e):
  (Curve.Bundle.prod a d).Budget σ (Curve.Bundle.prod b r) (f.prod g) (c+e):=by
 exact ⟨h.1,B35.seq (B35.left (h.1.trans t.gaps.2.1.le) (a.pole_prod b d r f g)) (B35.plus h.2 k.2)⟩
end Curve.Bundle
namespace Curve.Bundle
variable {G σ:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 [C.Compact] [W.Graded]
 {X Y:C.Obj} {X' Y' X₀ Y₀:HPrime→H.Obj}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'}
 {a₀:W.Bundle X X₀} {b₀:W.Bundle Y Y₀}
 {f:HX.Hom X Y} {c:f35 ℝ}
lemma Budget.afford (h:a.Budget σ b f c) (hc:t.r.Mod c):
  t.r.Mod (a.pole b f):=by
 exact B35.afford t.gaps.2.1.le (a.pole_nonneg b f) h.2 h.1 hc
omit [C.Compact] [W.Graded] in
lemma Shrink.budget {i} (h:a.Shrink a₀ i) (hs:σ≤t.r):
  a₀.Budget σ a (Hom.id _) 0:=by
 exact ⟨hs,B35.left hs h.pole_zero⟩
lemma Budget.refine {i j} (h:a₀.Budget σ b f c) (hc:t.r.Mod c)
  (r:a.Shrink a₀ i) (s:b.Shrink b₀ j)
  (k: ∀p,p ∈ t.pays→ ∃ g,a.Spec b₀ p f g):
  a.Budget σ b₀ f c:=by
 have w (p) (hp:p ∈ t.pays): ∃ g,a.Spec b p f g:=by
  obtain ⟨_,spec⟩:=k p hp
  have t:=(s.spec hp).comp spec
  rw [Hom.id_comp] at t
  exact ⟨_,t⟩
 have v (p) (hp:p ∈ t.pays): ∃ g,a₀.Spec b p f g:=by
  obtain ⟨_,spec⟩:=w p hp
  have t:=spec.comp (r.spec hp)
  rw [Hom.comp_id] at t
  exact ⟨_,t⟩
 have pf:=(r.mod_pole (.refl b) f).mp (h.afford hc)
 have eq₁:=r.pole_eq (.refl b) f pf (fun p hp=> .inl ⟨w p hp,v p hp⟩)
 have eq₂:=(Shrink.refl a).pole_eq s f pf (fun p hp=> .inl ⟨w p hp,k p hp⟩)
 exact ⟨h.1,B35.seq (B35.left h.1 eq₂) (B35.seq (B35.right h.1 eq₁) h.2)⟩
end Curve.Bundle
end Square
end
end
-- OAI.NumberTheory.RankCircuits.Square.STA.Width
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
open scoped CastFees
namespace Curve.Bundle
variable {z:Station}
 {X Y:z.C.Obj} {X' Y':HPrime→z.H.Obj}
 {a:z.curve.Bundle X X'}
lemma Arrow.bill {b:z.curve.Bundle Y Y'} {f g} (h:a.Arrow b f g):
  a.Budget z.u b f 0:=
 h.budget z.ur35
lemma Shrink.bill {b:z.curve.Bundle X Y'} {i} (h:a.Shrink b i):
  b.Budget z.u a (Hom.id _) 0:=
 h.budget z.ur35
end Curve.Bundle
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot} {x y:f35 ℝ} {p:HPrime} {M N:Swatch}
open Terrace
lemma slot_arrow_id (hs:z.Live s) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:z.Worn M) (h:l35 (z.sharp.v) (x) (y)):
  (z.slot s x M).Arrow (z.slot s y M) (Hom.id _) (fun _=>Hom.id _):=by
 rw [z.slot_eq hs,z.slot_eq hs]
 refine Ticket.ascend _ _ le_rfl ?_ hm
 rw [widen_at z s hx,widen_at z s hy]
 exact B35.move h (by apply le_of_eq; abel)
lemma slot_price_width (hs:z.Live s) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:z.Worn M):
  (z.slot s x M).Budget z.u (z.slot s y M) (Hom.id _) (max 0 (x-y)*s.nu):=by
 rcases le_total x y with h|h
 · exact (z.slot_arrow_id hs hx hy hm (B35.le h)).bill.relax (B35.le (mul_nonneg (le_max_left ..) s.nu_pos.le))
 refine (z.slot_arrow_id hs hy hx hm (B35.le h)).bill.reverse.relax ?_
 rw [max_eq_right (sub_nonneg.mpr h),sub_mul]
 rw [zero_add]
 apply B35.cancel (z.slot_vol hs hx hm) (z.slot_vol hs hy hm)
 exact B35.le (le_of_eq (by abel))
lemma slot_width (hs:s.Mod z.u) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:z.Worn M) (h:l35 (z.u.v) (x) (y)):
  (z.slot s x M).Budget z.u (z.slot s y M) (Hom.id _) 0:=
 (z.slot_price_width (s:=s) (z.live hs) hx hy hm).relax (B35.width h (Slot.nu35 hs))
lemma slot_ev (hs:s.Mod z.u) (hx:z.Width x) (hy:z.u.Mod y)
  (h:l35 (z.u.v) (x) (y)):
  (z.sec x).Budget z.u (z.slot s y .canon) (z.ev s x) 0:=by
 have u:=B35.bounded z.u.mod_zero hy (B35.le hx.1) h
 have f:=z.slot_arrow_ev (s:=s) (z.live hs) hx (y:=x) u (B35.le le_rfl)
 simpa only [Hom.id_comp,zero_add] using
  (z.slot_width hs u hy z.worn_canon h).comp f.bill
lemma slot_ver (hs:s.Mod z.u) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:z.Worn M) (hn:z.Worn N) {A} (ha:z.OK A)
  (h:l35 (z.u.v) (x+z.ht A) (y))
  (k: ∀p,z.Has p→z.FliesV s p (M p) (N p) A):
  (z.slot s x M).Budget z.u (z.slot s y N) (z.ver s A) 0:=by
 have hy':z.u.Mod (x+z.ht A):=hx.add (B35.ht hx hy (z.ht_nonneg A) h)
 have f:=z.slot_arrow_ver (z.live hs) hx hy' hm hn ha (B35.le le_rfl) k
 simpa only [Hom.id_comp,zero_add] using (z.slot_width hs hy' hy hn h).comp f.bill
section
def tax (z:Station) (s:Slot):=(z.K0+2)*s.self
lemma legal_tax:Legal z.tax:=
 lf5 fun _ _ hs=>by
  unfold tax Slot.self Slot.nu Slot.t Slot.ell Slot.a Slot.b HB.a HB.b HB.ell Slot.I
  exact p36 _
lemma tax_covers (s:Slot):z.K0*s.self+s.mu*s.nu≤z.tax s:=by
 rw [tax,add_mul]
 have mu:s.mu≤s.t:=mul_le_of_le_one_right s.t_pos.le s.ell_lt.le
 have:=mul_le_mul_of_nonneg_right mu s.nu_pos.le
 linarith only [this,s.self_bounds.1]
lemma tax_std (s:Slot):gR5 (2) (z.tax s) (s.self):=
 B35.mulBound (B35.plusTwo z.bound_K0.2) s.self
end
lemma slot_critical (hs:s.Mod z.u):
  (z.slot s s.mu .canon).Budget z.u (z.sec s.mu) (Hom.id _) (z.tax s):=by
 have hs':z.Live s:=z.live hs
 have h:=z.slot_ev hs hs'.mu (Slot.mu35 hs) (B35.le le_rfl)
 rw [z.ev_self hs'] at h
 refine h.reverse.relax ?_
 rw [z.sec_vol]
 rw [zero_add,Scale.R.val_zero,sub_zero]
 have hK:=(B35.unif z.bound_K0.2 z.G).mul ((Slot.self35 hs).mono z.ug35)
 refine B35.seq (B35.left le_rfl (z.slot_vol_canon hs' (Slot.mu35 hs))) ?_
 refine B35.move (B35.right z.ug35 (Scale.res_approx hK)) ?_
 linarith only [Scale.R.val_le.mpr (z.intercept_upper hs'),z.tax_covers s]
lemma slot_upper_canon (hs:s.Mod z.u) (hx:z.u.Mod x) (U:(z.X s).Sub):
  l35 (z.u.v) ((z.slot s x .canon).d U) (z.tax s+max x 0*s.nu):=by
 have a:=z.slot_price_width (s:=s) (z.live hs) hx (y:=s.mu) (Slot.mu35 hs) z.worn_canon
 have b:=(z.slot_critical hs).comp a
 rw [Hom.id_comp] at b
 have c:max 0 (x-s.mu)*s.nu≤max x 0*s.nu:=
  mul_le_mul_of_nonneg_right (max_le (le_max_right ..) ((sub_le_self _ s.mu_pos.le).trans (le_max_left ..))) s.nu_pos.le
 refine B35.move (b.change U) ?_
 have e:=Scale.R.val_le.mpr (z.sec_upper U)
 rw [Scale.R.val_zero] at e
 linarith only [e,c]
end Station
end Square
end
end
-- OAI.NumberTheory.RankCircuits.Square.STA.Restrict
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot} {x y:f35 ℝ} {p:HPrime} {M N:Swatch}
lemma Ticket.rent_diameter {z:Station} {i j:(f35 ℕ)}
  (a:z.Ticket s x i) (b:z.Ticket s y j):
  l35 (z.r.v) ((a.rent:f35 ℝ)-b.rent) (z.tax s):=by
 have m:=(B35.unif z.bound_K0.2 z.G).mul ((Slot.self35 a.live.mod).mono z.dg35)
 have q:=B35.resLe (z.on_h.2.le.trans z.on_G.2.1.le) m a.rent_upper
 refine B35.combine q b.rent_lower ?_
 linarith only [z.tax_covers s]
lemma Ticket.res_between {z:Station} {i j:(f35 ℕ)}
  (a:z.Ticket s (z.fare z.q i+x) i)
  (b:z.Ticket t (z.fare z.q j+x) j) (ht:t≤s) (hm:z.Worn M):
  (a.deck M).Budget z.u (b.deck M) (z.res s t) (z.tax t):=by
 have c:z.Ticket t (z.fare z.q i+x) i:=⟨b.live,a.wide,a.seat⟩
 have h:(c.deck M).Budget z.u (b.deck M) (Hom.id _) (z.tax t):=by
  rcases le_total i j with h|h
  · refine (c.ascend b h (B35.le (by apply le_of_eq; abel)) hm).bill.relax (B35.le ?_)
    exact le_trans (add_nonneg (mul_nonneg (zero_le_one.trans z.bound_K0.1) t.self_pos.le)
     (mul_nonneg t.mu_pos.le t.nu_pos.le)) (z.tax_covers t)
  refine (b.ascend c h (B35.le (by apply le_of_eq; abel)) hm).bill.reverse.relax ?_
  have u:=c.vol hm
  have v:=b.vol hm
  rw [add_sub_cancel_left] at u v
  rw [zero_add]
  apply B35.weaken z.ur35
  apply B35.cancel u v
  exact B35.move (c.rent_diameter b) (by apply le_of_eq; abel)
 simpa only [Hom.id_comp,zero_add] using h.comp (a.arrow_res c ht hm).bill
open Terrace
lemma slot_res (hs:z.Live s) (ht:t≤s) (hx:z.u.Mod x) (hm:z.Worn M):
  (z.slot s x M).Budget z.u (z.slot t x M) (z.res s t) (z.tax t):=by
 rw [z.slot_eq hs,z.slot_eq (hs.mono ht)]
 generalize_proofs a b
 revert a b
 rw [widen_at z s hx,widen_at z t hx]
 intro a b; exact a.res_between b ht hm
end Station
end Square
end
end
-- OAI.NumberTheory.RankCircuits.Square.STA.Twist
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot} {x y:f35 ℝ} {p:HPrime} {M N:Swatch}
variable {e:(f35 ℤ)}
private lemma twist_nonneg (hs:s.Mod z.u) (hp:z.Has p)
  (hx:z.u.Mod x) (hm:z.Worn M) (he:z.u.Mod (z.load e)) (h0:0≤e):
  (z.slot s x M).Budget z.u (z.slot s (x+z.fare p e) (M.twist p e))
   (z.ver s (z.powMat p e)) 0:=by
 obtain ⟨i,rfl⟩ : ∃ i:(f35 ℕ),e=i:=B35.natOfInt h0
 have h:=z.ok_powMat p i
 have hd:=he.mono z.gaps_d.1.le
 refine z.slot_ver hs hx (hx.add (z.fare35 hp he)) hm (hm.twist p hd) h
  (B35.le (add_le_add_right (z.ht_powMat p i) _)) ?_
 intro q _
 rw [Swatch.twist_at]
 split
 · subst q
   exact z.flies_twist ..
 · exact h.flies ..
lemma turn_inverse (hs:z.Live s) (he:z.d.Mod (z.fare p e)):
  let f:=z.ver s (z.powMat p e)
  let g:=z.ver s (z.powMat p (-e))
  f.comp g=Hom.id _∧g.comp f=Hom.id _:=by
 dsimp only
 have a:z.Cheap (z.powMat p e):=z.fee35 he
 have b:z.Cheap (z.powMat p (-e)):=z.fee35 (by rw [z.fare_neg_exp]; exact he.neg)
 rw [← z.ver_mul hs a b,← z.ver_mul hs b a,← z.powMat_add,← z.powMat_add,
   (add_neg_cancel),neg_add_cancel,z.powMat_zero,z.ver_one hs]
 exact ⟨rfl,rfl⟩
lemma twist_vol (hs:s.Mod z.u) (hp:z.Has p)
  (hx:z.u.Mod x) (hm:z.Worn M) (he:z.u.Mod (z.load e)):
  e35 (z.u.v) ((z.slot s x M).vol) ((z.slot s (x+z.fare p e) (M.twist p e)).vol):=by
 have ls:z.Live s:=z.live hs
 have de:z.d.Mod (z.load e):=he.mono z.gaps_d.1.le
 have h:=z.slot_vol ls (hx.add (z.fare35 hp he)) (hm.twist p de)
 rw [add_mul,z.index_twist ls hm hp de] at h
 have mf:z.G.Mod (z.fare p e*s.nu):=((z.fare35 hp he).mul (Slot.nu35 hs)).mono z.ug35
 refine B35.swapPrice (b:=(z.intercept s).val) (x:=x*s.nu) (c:=0) (j:=z.index s M) z.ug35 ?_ ?_ mf <;> rw [add_zero]
 · exact z.slot_vol ls hx hm
 exact h
private lemma twist_exact (hs:s.Mod z.u) (hp:z.Has p)
  (hx:z.u.Mod x) (hm:z.Worn M) (he:z.u.Mod (z.load e)):
  (z.slot s x M).Budget z.u (z.slot s (x+z.fare p e) (M.twist p e))
   (z.ver s (z.powMat p e)) 0:=by
 rcases le_total 0 e with h|h
 · exact z.twist_nonneg hs hp hx hm he h
 have hy:z.u.Mod (x+z.fare p e):=hx.add (z.fare35 hp he)
 have k:=z.twist_nonneg (e:= -e) hs hp hy
  (hm.twist p (e:=e) (he.mono z.gaps_d.1.le)) (by
   unfold Params.load; rw [hintCast_neg,neg_div]; exact he.neg) (neg_nonneg.mpr h)
 rw [z.fare_neg_exp,add_neg_cancel_right,← Swatch.twist_add,add_neg_cancel,Swatch.twist_zero] at k
 have inv:=z.turn_inverse (s:=s) (e:=e) (p:=p) (z.live hs) ((z.fare35 hp he).mono z.gaps_d.1.le)
 refine (k.inverse _ inv.2 inv.1).relax ?_
 exact B35.move (B35.left le_rfl (z.twist_vol hs hp hx hm he)) (by simp)
lemma slot_twist (hs:s.Mod z.u) (hp:z.Has p)
  (hx:z.u.Mod x) (hy:z.u.Mod y) (hm:z.Worn M)
  (h:e35 (z.u.v) (x+z.fare p e) (y)):
  (z.slot s x M).Budget z.u (z.slot s y (M.twist p e))
   (z.ver s (z.powMat p e)) 0:=by
 simpa only [Hom.id_comp,zero_add] using
  (z.slot_width hs (x:=x+z.fare p e) (B35.approx h hy) hy
   (hm.twist p (e:=e) ((z.load35 (z.fareMod35 hx hy h)).mono z.gaps_d.1.le)) (B35.left le_rfl h)).comp
   (z.twist_exact hs hp hx hm (z.load35 (z.fareMod35 hx hy h)))
lemma slot_twist_back (hs:s.Mod z.u) (hp:z.Has p)
  (hx:z.u.Mod x) (hy:z.u.Mod y) (hm:z.Worn M)
  (h:e35 (z.u.v) (x+z.fare p e) (y)):
  (z.slot s y (M.twist p e)).Budget z.u (z.slot s x M)
   (z.ver s (z.powMat p (-e))) 0:=by
 have k:=z.slot_twist (e:= -e) hs hp hy hx
  (hm.twist p (e:=e) ((z.load35 (z.fareMod35 hx hy h)).mono z.gaps_d.1.le)) (by rw [z.fare_neg_exp]; exact B35.shift h)
 rwa [← Swatch.twist_add,add_neg_cancel,Swatch.twist_zero] at k
end Station
end Square
end
end
-- OAI.NumberTheory.RankCircuits.Square.STA.Transfer
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot} {x y:f35 ℝ} {p:HPrime} {M N:Swatch}
lemma slot_transfer (hs:z.Live s) (ht:z.Live t)
  {M' N':Swatch} {f} {c:f35 ℝ}
  (h:(z.slot s x M).Budget z.u (z.slot t y N) f c)
  (hc:z.r.Mod c)
  (hm:z.Worn M) (hn:z.Worn N)
  (hm':z.Worn M') (hn':z.Worn N')
  (k: ∀p,z.Has p→ ∃ g,(z.slot s x M').Spec (z.slot t y N') p f g):
  (z.slot s x M').Budget z.u (z.slot t y N') f c:=by
 obtain ⟨P,hp,p,p'⟩:=common_lower s hm hm'
 obtain ⟨Q,hq,q,q'⟩:=common_upper t hn hn'
 have a:=(z.slot_shrink hs x hp hm p).bill
 have b:=(z.slot_shrink ht y hn hq q).bill
 have g:=b.comp (h.comp a)
 rw [Hom.comp_id,Hom.id_comp,zero_add,add_zero] at g
 exact g.refine hc (z.slot_shrink hs x hp hm' p') (z.slot_shrink ht y hn' hq q') k
end Station
end Square
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Bill
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
open scoped Square.CastFees
variable {s:Slot} {x y:f35 ℝ} {M N:Swatch}
lemma copy_bill {t:Slot} {f:HX.Hom (z.X s) (z.X t)}
  {σ:Scale} {c:f35 ℝ} (hf:(k.label s x M).Compatible (k.label t y N) f)
  (b:(z.slot s x M).Budget σ (z.slot t y N) f c) (hc:z.r.Mod c):
  (k.slot s x M).Budget σ (k.slot t y N) f c:=by
 have e:e35 (z.r.v) ((k.slot s x M).pole (k.slot t y N) f) ((z.slot s x M).pole (z.slot t y N) f):=
  hf.pole (b.afford hc)
 exact ⟨b.1,B35.seq (B35.left b.1 e) b.2⟩
lemma slot_price_width (hs:s.Mod z.u) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:k.Ready M):
  (k.slot s x M).Budget z.u (k.slot s y M) (Hom.id _) (max 0 (x-y)*s.nu):=
 k.copy_bill (k.compatible_id (z.live hs) x y hm hm)
  (z.slot_price_width (z.live hs) hx hy hm.worn) (((z.u.mod_zero.max (hx.sub hy)).mul (Slot.nu35 hs)).mono z.ur35)
lemma slot_width (hs:s.Mod z.u) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:k.Ready M) (h:l35 (z.u.v) (x) (y)):
  (k.slot s x M).Budget z.u (k.slot s y M) (Hom.id _) 0:=
 k.copy_bill (k.compatible_id (z.live hs) x y hm hm)
  (z.slot_width hs hx hy hm.worn h) z.r.mod_zero
lemma slot_ver (hs:s.Mod z.u) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:k.Ready M) (hn:k.Ready N) {A} (ha:z.OK A)
  (h:l35 (z.u.v) (x+z.ht A) (y))
  (hf: ∀p,z.Has p→z.FliesV s p (M p) (N p) A):
  (k.slot s x M).Budget z.u (k.slot s y N) (z.ver s A) 0:=by
 have b:=z.slot_ver hs hx hy hm.worn hn.worn ha h hf
 exact k.copy_bill (k.compatible_ver (z.live hs) x y hm hn
  (B35.down ((B35.ht hx hy (z.ht_nonneg A) h).mono z.gaps_d.1.le) (z.price_nonneg A)
   (z.price_le ha)) (fun p hp=>hf p hp.has)) b z.r.mod_zero
variable {p:HPrime} {e:(f35 ℤ)}
lemma compatible_power (hs:z.Live s) (x y) (hm:k.Ready M) (hn:k.Ready N)
  (hp: ¬ k.Remote p) (he:z.d.Mod (z.fare p e)):
  (k.label s x M).Compatible (k.label s y N) (z.ver s (z.powMat p e)):=by
 refine k.compatible_ver hs x y hm hn (z.fee35 he) ?_
 intro q hq
 rw [hm.canon hq,hn.canon hq]
 exact z.fliesV (z.integralAt_powMat_other (by rintro rfl; exact hp hq) _) _ _
lemma slot_twist (hs:s.Mod z.u) (hp:z.Has p) (hne: ¬ k.Remote p)
  (hx:z.u.Mod x) (hy:z.u.Mod y) (hm:k.Ready M) (h:e35 (z.u.v) (x+z.fare p e) (y)):
  (k.slot s x M).Budget z.u (k.slot s y (M.twist p e))
   (z.ver s (z.powMat p e)) 0:=by
 have hn:=hm.twist hne (e:=e) ((z.load35 (z.fareMod35 hx hy h)).mono z.gaps_d.1.le)
 exact k.copy_bill (k.compatible_power (z.live hs) x y hm hn hne ((z.fareMod35 hx hy h).mono z.gaps_d.1.le))
  (z.slot_twist hs hp hx hy hm.worn h) z.r.mod_zero
lemma slot_twist_back (hs:s.Mod z.u) (hp:z.Has p) (hne: ¬ k.Remote p)
  (hx:z.u.Mod x) (hy:z.u.Mod y) (hm:k.Ready M) (h:e35 (z.u.v) (x+z.fare p e) (y)):
  (k.slot s y (M.twist p e)).Budget z.u (k.slot s x M)
   (z.ver s (z.powMat p (-e))) 0:=by
 have hn:=hm.twist hne (e:=e) ((z.load35 (z.fareMod35 hx hy h)).mono z.gaps_d.1.le)
 exact k.copy_bill (k.compatible_power (z.live hs) y x hn hm hne
   (by rw [z.fare_neg_exp]; exact ((z.fareMod35 hx hy h).mono z.gaps_d.1.le).neg))
  (z.slot_twist_back hs hp hx hy hm.worn h) z.r.mod_zero
end SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Rate
section
noncomputable section
namespace SQ.Fixture
open Growth NSA Tally HX HX.Obj Square Square.Curve
open NSA.Pin35
open scoped Classical
open scoped Square.CastFees
variable {z:Station} (a:Fixture z)
open NSA.Transfer
def pool:HFinset hPrimes:=
 HFinset.filter (by
  refine (im (ad (ad (ad (ad (ad start z.q) a.p₀) a.p₁) a.p₂) z.k) _).pick ?_
  rintro ⟨⟨⟨⟨⟨_,q⟩,x⟩,y⟩,w⟩,k⟩
  exact fun p:Nat.Primes=>p ≠ q∧(p=x∨p=y∨p=w ∨
   ((p.val:ℤ) ∣ NumberField.discr k.K))) z.primes
lemma mem_pool {p}:p ∈ a.pool ↔
  z.Has p∧p ≠ z.q∧(p=a.p₀∨p=a.p₁∨p=a.p₂∨z.k.Ram p):=by
 unfold pool
 refine (ask (ad (ad (ad (ad (ad (ad (ad start z.q) a.p₀) a.p₁) a.p₂) z.k) z.primes) p) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,q⟩,x⟩,y⟩,w⟩,k⟩,s⟩,p⟩
 simp only [Finset.mem_filter]
lemma off_pool {p} (hp:z.Has p) (h:p ∉ a.pool):a.base p = .canon:=by
 by_cases e:p=z.q
 · subst p; exact a.base_q
 rw [mem_pool] at h
 push Not at h
 obtain ⟨x,y,w,r⟩:=h hp e
 simp [a.base_at,x,y,w,r]
lemma exists_cap: ∃ b:f35 ℝ,1≤b∧gR5 (2) (b) (1) ∧
  ∀p ∈ a.pool,HPrime.num p+z.k.diff p≤b:=by
 have ne:a.p₀ ∈ a.pool:=a.mem_pool.mpr ⟨a.has₀,a.ne₀,.inl rfl⟩
 obtain ⟨q,hq,h⟩ : ∃ q ∈ a.pool, ∀p ∈ a.pool,
   HPrime.num p+z.k.diff p≤HPrime.num q+z.k.diff q:=by
  revert ne
  refine (ask (ad (ad (ad start z.k) a.pool) a.p₀) _).use ?_
  rintro ⟨⟨⟨_,k⟩,S⟩,x⟩ ne
  exact Finset.exists_max_image S (fun p:Nat.Primes=>(p.val:ℝ)+diffLog k.K p) ⟨_,ne⟩
 obtain ⟨_,n,s⟩:=a.mem_pool.mp hq
 have d:=a.diff q n
 have m:gR5 (2) (HPrime.num q) (1):=by
  rcases s with rfl|rfl|rfl|r
  · exact a.num₀
  · exact a.num₁
  · exact a.num₂
  · exact a.ram q r
 exact ⟨HPrime.num q+z.k.diff q,
  (one_le_two.trans (HPrime.num_two_le q)).trans (le_add_of_nonneg_right (z.k.diff_nonneg q)),
  Growth.Grow.add m d,h⟩
def cap:=a.exists_cap.choose
lemma cap_bounds:1≤a.cap∧gR5 (2) (a.cap) (1):=
 ⟨a.exists_cap.choose_spec.1,a.exists_cap.choose_spec.2.1⟩
lemma cap_at {p} (hp:p ∈ a.pool):HPrime.num p+z.k.diff p≤a.cap:=
 a.exists_cap.choose_spec.2.2 p hp
lemma pool_card :
  0≤(HFinset.card a.pool:f35 ℝ)∧(HFinset.card a.pool:f35 ℝ)≤a.cap+1:=by
 refine ⟨trop_hnatCast _,Setup.prime_count_bound _ (zero_le_one.trans a.cap_bounds.1) ?_⟩
 intro p hp
 exact (le_add_of_nonneg_right (z.k.diff_nonneg p)).trans (a.cap_at hp)
private lemma card35:gR5 (2:Hy Real) (HFinset.card a.pool) 1:=by
 apply Growth.Grow.trans _ (Growth.Grow.add a.cap_bounds.2
  (Growth.Grow.refl _))
 apply Growth.Grow.of_abs_le
 exact (abs_of_nonneg a.pool_card.1).le.trans (a.pool_card.2.trans (le_abs_self _))
instance:z.G.Light a.pool:=⟨B35.unif a.card35 z.G⟩
private lemma res_pair_bound {G:Scale} {x y z:f35 ℝ}
  (h:x+y≤z) (m:G.Mod x∧G.Mod y∧G.Mod z):
  G.res x+G.res y≤G.res z:=by
 rw [← Scale.res_add m.1 m.2.1]
 apply (Scale.res_le_iff (m.1.add m.2.1) m.2.2).mpr
 change G.Tiny (max (x+y-z) 0)
 rw [max_eq_right (sub_nonpos.mpr h)]
 exact G.tiny_zero
def perSite:=10*a.cap
def extra:f35 ℝ:=(HFinset.card a.pool:f35 ℝ)*a.perSite
lemma site_bounds :
  1≤a.perSite∧gR5 (2) (a.perSite) (1):=
 ⟨one_le_mul_of_one_le_of_one_le (by norm_num:(1:Hy Real)≤10) a.cap_bounds.1,B35.mul1 B35.ten a.cap_bounds.2⟩
lemma extra_bounds :
  0≤a.extra∧gR5 (2) (a.extra) (1):=
 ⟨mul_nonneg a.pool_card.1 (zero_le_one.trans a.site_bounds.1),B35.mul1 a.card35 a.site_bounds.2⟩
def K:f35 ℝ:=(z.K0+2)+a.extra
lemma K_bounds:1≤a.K∧gR5 (2) (a.K) (1):=by
 exact ⟨(z.bound_K0.1.trans (le_add_of_nonneg_right zero_le_two)).trans
  (le_add_of_nonneg_right a.extra_bounds.1),
  Growth.Grow.add (B35.plusTwo z.bound_K0.2) a.extra_bounds.2⟩
def tax (s:Slot):f35 ℝ:=a.K*s.self
lemma tax_eq (s:Slot):a.tax s=a.K*s.self:=rfl
lemma tax_add (s:Slot):a.tax s=z.tax s+a.extra*s.self:=
 (add_mul) _ _ _
variable {s:Slot}
lemma under_ratio (s:Slot):z.Under s a.base .ratio:=by
 intro p hp
 rw [a.base_at]
 split
 · exact z.under_refl s .ratio p hp
 split
 · exact z.under_ratio s p hp
 · exact ((z.under_sep s).trans (z.under_ratio s)) p hp
lemma cost_bound (hs:z.Live s) {p:HPrime} (h:p ∈ a.pool):
  z.cost s p (a.base p)≤z.G.res (10*a.cap*s.self):=by
 have hp:=(a.mem_pool.mp h).1
 refine (z.cost_mono hs hp (a.worn_base _ hp) z.valid_ratio (a.under_ratio s p hp)).trans ?_
 refine (z.cost_ratio_le hs hp).trans ?_
 refine (add_le_add (z.cost_sep_le hs hp) le_rfl).trans ?_
 have r:s.t*s.nu*z.coal p+s.t*p.log*s.nu≤10*a.cap*s.self:=by
  have nn:0≤a.cap:=zero_le_one.trans a.cap_bounds.1
  have l:z.coal p+p.log≤5*a.cap:=by
   linarith only [(z.coal_bounds p).2,a.cap_at h,nn,p.log_bounds.2,z.k.diff_nonneg p]
  linarith only [mul_le_mul_of_nonneg_left l (mul_pos s.t_pos s.nu_pos).le,
   mul_le_mul_of_nonneg_left s.self_bounds.1 nn]
 have v:=Slot.later35 hs.mod z.dg35
 have n:=Slot.nu35 v
 exact res_pair_bound r ⟨(v.2.2.mul n).mul ((z.coal_lt p).mono z.ug35),
  (v.2.2.mul ((z.log_mod p hp).mono z.ug35)).mul n,
  (B35.unif a.site_bounds.2 z.G).mul (Slot.self35 v)⟩
private lemma legalFee35 (s:Slot):Legal (fun p=>z.cost s p (a.base p)):=
 lf5 fun _ _ hp=>((z.legal_cost.app (la5 s)).map hp).app (a.base.legal.map hp)
lemma index_nonneg (hs:z.Live s):0≤z.index s a.base:=by
 unfold Station.index
 apply Scale.sumOn_nonneg
 · exact a.legalFee35 s
 intro p hp
 rw [← z.cost_canon hs hp]
 exact z.cost_mono hs hp z.valid_canon (a.worn_base p hp) (a.under_base s p hp)
lemma index_le (hs:z.Live s):
  z.index s a.base≤z.G.res (a.extra*s.self):=by
 have sub:a.pool ⊆ z.primes:=fun _ h=>(a.mem_pool.mp h).1
 calc
  _=Scale.sumOn a.pool (fun p=>z.cost s p (a.base p)):=by
   symm
   apply Scale.sumOn_subset _ sub
   · intro p hp h
     rw [a.off_pool hp h]
     exact z.cost_canon hs hp
   · exact a.legalFee35 s
  _≤Scale.sumOn a.pool (fun _=>z.G.res (a.perSite*s.self)):=by
   apply Scale.sumOn_mono
   · exact a.legalFee35 s
   · exact B35.uniform (la5 _)
   intro p hp
   exact a.cost_bound hs hp
  _=_:=by
   rw [Scale.sumOn_const a.pool,extra,mul_assoc]
   symm
   exact Scale.res_mul (B35.unif a.card35 z.G)
    ((B35.unif a.site_bounds.2 z.G).mul ((Slot.self35 hs.mod).mono z.dg35))
lemma index_bound (hs:z.Live s):
  l35 (z.u.v) (z.index s a.base) (a.extra*s.self):=by
 exact B35.resLe z.ug35 ((B35.unif a.extra_bounds.2 z.G).mul ((Slot.self35 hs.mod).mono z.dg35)) (a.index_le hs)
variable {x:f35 ℝ}
lemma bill_canon (hs:z.Live s) (hx:z.u.Mod x):
  (z.slot s x a.base).Budget z.u (z.slot s x .canon) (Hom.id _) (a.extra*s.self):=by
 have f:=(z.slot_shrink hs x z.worn_canon a.worn_base (a.under_base s)).bill
 apply f.reverse.relax
 rw [zero_add]
 apply B35.cancel (z.slot_vol hs hx a.worn_base) (z.slot_vol_canon hs hx)
 exact B35.move (a.index_bound hs) (by apply le_of_eq; abel)
lemma base_upper (hs:s.Mod z.u) (hx:z.u.Mod x) (U):
  l35 (z.u.v) ((z.slot s x a.base).d U) (a.tax s+max x 0*s.nu):=by
 rw [a.tax_add]
 have hl:z.Live s:=z.live hs
 exact B35.combine ((a.bill_canon hl hx).change U) (z.slot_upper_canon hs hx U) (by apply le_of_eq; abel)
lemma base_vol_lower (hs:z.Live s) (hx:z.u.Mod x):
  l35 (z.u.v) (-(s.mu*s.nu)+x*s.nu) ((z.slot s x a.base).vol):=by
 have n:=Scale.R.val_le.mpr (a.index_nonneg hs)
 rw [Scale.R.val_zero] at n
 refine B35.combine (B35.weaken z.ur35 (z.intercept_lower hs))
  (B35.right le_rfl (z.slot_vol hs hx a.worn_base)) ?_
 linarith only [n]
lemma base_vol_upper (hs:s.Mod z.u) (hx:z.u.Mod x):
  l35 (z.u.v) ((z.slot s x a.base).vol) (a.tax s+x*s.nu):=by
 have hl:z.Live s:=z.live hs
 have h0:z.u.Mod 0:=z.u.mod_zero
 have b:=a.base_upper hs h0 ⊤
 rw [Bundle.d_top] at b
 rw [max_self,zero_mul,add_zero] at b
 have t:=z.slot_vol hl h0 a.worn_base
 rw [zero_mul,add_zero] at t
 refine B35.combine (B35.left le_rfl (z.slot_vol hl hx a.worn_base)) (B35.seq (B35.right le_rfl t) b) ?_
 apply le_of_eq; abel
end SQ.Fixture
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Passage
section
noncomputable section
namespace SQ
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees
class Passage:Prop where
 forward {z:Station} (k:Setup z) {s:Slot} (hs:s.Good k.f)
   {x} (hx:k.f.Mod x) {U}
   (ha:k.f.Mod (min ((k.body s x).d U:f35 ℝ) 0)):
  (l35 (k.f.v) ((k.body s x).d U) ((z.slot s x k.base).d U)) ∧
   z.Stable s k.f U
 strong {z:Station} (k:Setup z) {s:Slot} (hs:s.Good k.f)
   {x} (hx:k.f.Mod x) {U} (hu:z.Stable s k.Ω U)
   (ha:k.f.Mod ((z.slot s x k.base).d U)):
  e35 (k.f.v) ((k.body s x).d U) ((z.slot s x k.base).d U)
namespace Setup
variable {z:Station} (k:Setup z){s:Slot} {x:f35 ℝ}
private lemma scaleFU35:k.f≤z.u:=(k.gaps_f.2.2.1.trans k.gaps_f.2.2.2).le
lemma modTax35 {g:Scale} (m:s.Mod g):g.Mod (k.tax s):=
 (B35.unif k.K_bounds.2 g).mul (Slot.self35 m)
lemma modTop35 (m:s.Mod k.f) (v:k.f.Mod x):k.f.Mod (k.tax s+max x 0*s.nu):=
 (k.modTax35 m).add ((v.max k.f.mod_zero).mul (Slot.nu35 m))
variable (hs:s.Good k.f)(hx:k.f.Mod x)
include hs hx
lemma mod_base_vol:k.f.Mod (z.slot s x k.base).vol:=by
 have m:=Slot.later35 hs.1 k.scaleFU35
 have y:=hx.mono k.scaleFU35
 have n:=Slot.nu35 hs.1
 exact B35.bounded (((Slot.mu35 hs.1).mul n).neg.add (hx.mul n)) ((k.modTax35 hs.1).add (hx.mul n))
  (B35.weaken k.scaleFU35 (k.base_vol_lower (z.live m) y))
  (B35.weaken k.scaleFU35 (k.base_vol_upper m y))
variable [Passage]
lemma body_strong {U} (hu:z.Stable s k.Ω U)
  (ha:k.f.Mod ((z.slot s x k.base).d U)):
  e35 (k.f.v) ((k.body s x).d U) ((z.slot s x k.base).d U):=
 Passage.strong k hs hx hu ha
lemma body_le {U} (ha:k.f.Mod ((k.body s x).d U)):
  l35 (k.f.v) ((k.body s x).d U) ((z.slot s x k.base).d U):=
 (Passage.forward k hs hx (ha.min k.f.mod_zero)).1
lemma body_stable {U} (ha:k.f.Mod ((k.body s x).d U)):
  z.Stable s k.f U:=
 (Passage.forward k hs hx (ha.min k.f.mod_zero)).2
lemma body_vol :
  e35 (k.f.v) ((k.body s x).vol) ((z.slot s x k.base).vol):=by
 rw [← Bundle.d_top, ← Bundle.d_top]
 exact k.body_strong hs hx StableFor.top (by rw [Bundle.d_top]; exact k.mod_base_vol hs hx)
lemma body_vol_lower :
  l35 (k.f.v) (-(s.mu*s.nu)+x*s.nu) ((k.body s x).vol):=by
 exact B35.seq (B35.weaken k.scaleFU35 (k.base_vol_lower
  (z.live (Slot.later35 hs.1 k.scaleFU35)) (hx.mono k.scaleFU35))) (B35.right le_rfl (k.body_vol hs hx))
lemma body_vol_upper :
  l35 (k.f.v) ((k.body s x).vol) (k.tax s+x*s.nu):=by
 exact B35.seq (B35.left le_rfl (k.body_vol hs hx)) (B35.weaken k.scaleFU35
  (k.base_vol_upper (Slot.later35 hs.1 k.scaleFU35) (hx.mono k.scaleFU35)))
lemma body_upper (U):
  l35 (k.f.v) ((k.body s x).d U) (k.tax s+max x 0*s.nu):=by
 by_cases h:k.f.Mod (min ((k.body s x).d U:f35 ℝ) 0)
 · exact B35.seq (Passage.forward k hs hx h).1 (B35.weaken k.scaleFU35
    (k.base_upper (Slot.later35 hs.1 k.scaleFU35) (hx.mono k.scaleFU35) U))
 · exact B35.failMin h (k.modTop35 hs.1 hx)
lemma mod_of_body {U} (ha:k.f.Mod ((k.body s x).d U)):
  k.f.Mod ((z.slot s x k.base).d U):=by
 exact B35.bounded ha (k.modTop35 hs.1 hx) (k.body_le hs hx ha) (B35.weaken k.scaleFU35
  (k.base_upper (Slot.later35 hs.1 k.scaleFU35) (hx.mono k.scaleFU35) U))
end Setup
end SQ
end
end
-- OAI.NumberTheory.RankCircuits.VF.Output
section
noncomputable section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
structure Output (z:Archive) where
 Y (s:Slot):(z.main.X s).Flag
 K (x:f35 ℝ):(z.main.V x).Flag
 legalY:Legal Y:=by first | assumption | exact lf5 fun _ _ h=>Flag.legal_zero.map (z.main.legal_X.map h)
 legalK:Legal K:=by first | assumption | exact lf5 fun _ _ h=>Flag.legal_zero.map (z.main.legal_V.map h)
namespace Output
abbrev fiber (α:Type*) {S:Space} [Law α S]:=S
variable {z:Archive}
abbrev space (z:Archive):=
 fiber ((∀s,(z.main.X s).Flag)×(∀x,(z.main.V x).Flag))
instance:Law (Output z) (space z):=
 Law.pull fun a=>(a.Y,a.K)
instance:AllLegal (Output z):=
 ⟨fun a I=>⟨a.legalY I,a.legalK I⟩⟩
lemma legal_mk:Legal (@mk z):=
 lf5 fun _ _ hy =>
 pf5 fun _ r1 _ hk =>
 pf5 fun _ r2 _ hp =>
 pf5 fun _ r3 _ hq =>
  ⟨(((hy.reindex r1).reindex r2).reindex r3),((hk.reindex r2).reindex r3)⟩
lemma legal_Y:Legal (@Y z):=
 lf5 fun _ _ ho =>
  ho.1
lemma legal_K:Legal (@K z):=
 lf5 fun _ _ ho =>
  ho.2
instance:Zero (Output z):=⟨{ Y:=fun _=>0,K:=fun _=>0 }⟩
@[simp] lemma Y_zero (s):(0:Output z).Y s=0:=rfl
@[simp] lemma K_zero (x):(0:Output z).K x=0:=rfl
instance:Inhabited (Output z):=⟨0⟩
end Output
end VF
end
end
section
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
namespace B36
variable {g:Scale} {x y z a b:Hy Real}
lemma scale (h:AlmostLE g.v x y) (p:0≤z) (m:g.Mod z):
  AlmostLE g.v (z*x) (z*y):=by
 have t:g.Tiny (max (x-y) 0*z):=Scale.Tiny.mul_mod h m
 exact B35.bound t (by nlinarith only [mul_le_mul_of_nonneg_right (le_max_left (x-y) 0) p])
lemma anti (h:AlmostLE g.v x y) (k:AlmostLE g.v y x):AlmostEq g.v x y:=by
 have e:g.Tiny (max (x-y) 0-max (y-x) 0):=Scale.Tiny.sub h k
 rcases le_total x y with u|u
 · rwa [max_eq_right (sub_nonpos.mpr u),max_eq_left (sub_nonneg.mpr u),zero_sub,neg_sub] at e
 rwa [max_eq_left (sub_nonneg.mpr u),max_eq_right (sub_nonpos.mpr u),sub_zero] at e
lemma inv (h: ¬ g.Tiny x) (p:0<x):g.Mod x⁻¹:=by
 have t:gR5 g.v 1 x:=not_not.mp h
 change gR5 g.v x⁻¹ 1
 simpa only [one_mul,mul_inv_cancel₀ p.ne'] using Grow.mul t (Grow.refl x⁻¹)
lemma err (h:AlmostLE g.v x y) (m:g.Mod z⁻¹) (p:0<z) (k:z≤x-y):False:=by
 apply h
 have t:=Grow.mul m (Grow.of_abs_le (g:=g.v) (show |z| ≤ |max (x-y) 0| from
  (abs_of_pos p).le.trans (k.trans ((le_max_left ..).trans (le_abs_self _)))))
 simpa only [inv_mul_cancel₀ p.ne',one_mul] using t
lemma invmin (_p:0<x) (h:g.Mod x⁻¹):g.Mod (min x 1)⁻¹:=by
 rcases le_total x 1 with t|t
 · rwa [min_eq_left t]
 rw [min_eq_right t,inv_one]; exact g.mod_one
lemma mp {G:Scale} (u:g≤G) (m:g.Mod x) (n:g.Mod y) {a b:G.R}
  (h:a-G.res x≤b-G.res y):AlmostLE g.v (a.val-x) (b.val-y):=by
 have e:=Scale.Tiny.mono (Scale.res_approx (m.mono u)) u
 have f:=Scale.Tiny.mono (Scale.res_approx (n.mono u)) u
 have l:=Scale.R.val_le.mpr h
 rw [Scale.R.val_sub,Scale.R.val_sub] at l
 exact B35.bound (f.sub e) (by linarith only [l])
end B36
end
section
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
namespace K36
variable {g x y z p q b s d t:Hy ℝ}
lemma same (g:Hy ℝ):gR5 g g 1:=
 ⟨1,by rw [abs_one,pow_one,mul_one];exact le_max_right ..⟩
lemma pow (h:gR5 g x 1) (m:ℕ):gR5 g (x^m) 1:=by
 simpa only [one_pow] using Grow.pow h m
lemma rise (l:0≤x) (h:x≤y):gR5 g x y:=
 Grow.of_abs_le ((abs_of_nonneg l).le.trans (h.trans (le_abs_self _)))
lemma cap (m:gR5 g x 1) (h:Much g 1 y) (p:0<y):x<y:=
 (le_abs_self x).trans_lt (by simpa only [abs_of_pos p] using (Grow.trans_much m h).abs_lt)
lemma inc (p:0<y) (h:x≤y) (m:0≤x) (a:gR5 x z b):gR5 y z b:=
 Grow.mono_scale a (Grow.trans (Grow.of_abs_le (by
  change |max 2 (abs x)| ≤ |max 2 (abs y)|
  rw [abs_of_pos (show 0<max 2 |x| from lt_of_lt_of_le zero_lt_two (le_max_left ..)),abs_of_pos (show 0<max 2 |y| from lt_of_lt_of_le zero_lt_two (le_max_left ..)),abs_of_pos p,abs_of_nonneg m]
  exact max_le_max le_rfl h)) (Grow.scale_self _))
lemma floor (u:0<p) (v:0<b) (k:2*(p*b)<s)
  (h:s/(p*b)-1≤d∧d≤s/(p*b)):
  0<d∧d*p*b≤s∧s≤d*(2*(p*b)):=by
 have e:=mul_pos u v
 have c:=(lt_div_iff₀ e).mpr k
 have f:=(le_div_iff₀ e).mp h.2
 have r:=(div_le_iff₀ e).mp (sub_le_iff_le_add.mp h.1)
 exact ⟨by linarith [h.1],by rwa [mul_assoc],by nlinarith [mul_pos u v]⟩
lemma tick (u:0<p) (v:1≤b) (w:0<s)
  (h:0<d∧d*p*b≤s∧s≤d*(2*(p*b))):
  d*p≤s∧d/s≤p⁻¹∧(d/s)⁻¹≤2*(p*b):=by
 have a:=(le_mul_of_one_le_right (mul_pos h.1 u).le v).trans h.2.1
 refine ⟨a,?_,?_⟩
 · rw [le_inv_comm₀ (div_pos h.1 w) u,inv_div,le_div_iff₀ h.1,mul_comm]
   exact a
 rw [inv_div,div_le_iff₀ h.1,mul_comm]
 exact h.2.2
lemma inv (v:Much g 1 x):Much g x⁻¹ 1:=by
 intro e
 have k:=Grow.mul e (Grow.refl x)
 rw [one_mul,inv_mul_cancel₀ v.nonzero] at k
 exact v k
lemma smaller (u:0<p) (w:0<b) (v:Much g 1 b) (m:ℕ):
  Much g (p*b^m) (p*b^(m+1)):=by
 intro h
 have n:=mul_pos u (pow_pos w m)
 rw [pow_succ,← mul_assoc] at h
 have k:=Grow.mul (Grow.refl ((p*b^m)⁻¹)) h
 rw [inv_mul_cancel_left₀ n.ne',inv_mul_cancel₀ n.ne'] at k
 exact v k
lemma floors (p:gR5 g x y) (n:1≤y) (t:x-1≤z∧z≤x):
  gR5 g z y:=by
 have h:gR5 g |x| y:=Grow.trans (Grow.of_abs_le (le_of_eq (abs_abs _))) p
 have a:=Grow.add h (rise zero_le_one n)
 refine Grow.trans (Grow.of_abs_le ((abs_le.mpr ⟨?_,?_⟩).trans (le_abs_self (|x|+1)))) a
 · linarith [t.1,neg_le_abs x]
 · linarith [t.2,le_abs_self x]
end K36
end
namespace VF
open NSA ScaleSeq Square HX HX.Obj Igneous
namespace N36
open OAI_S2Pin.NumberTheory.RankCircuits.Growth
lemma mq {i j:ℕ} (h:i≤j):(QS j).Mod (Q i):=
 Scale.Mod.mono (QS_cmp i).2 (QS_strictMono.monotone h)
lemma one (i:ℕ):1≤Q i:=one_le_two.trans <| by
 simpa only [abs_of_pos (Q_pos i),abs_of_pos (zero_lt_two : (0:Hy ℝ)<2)] using
  (Grow.trans_much B35.twice (Q_large i).2).abs_lt.le
lemma camp:(QS 200000000)≤Camp.main.G:=
 le_of_not_gt fun h=>by
  have u:Camp.main.G.Mod (Slack 600000000):=(SlackS_cmp _).2
  have v:=(u.mono h.le).mono (QS_strictMono.monotone (by decide:200000000≤509999999))
  apply Q_Slack_gap 600000000
  apply Grow.mono_scale v
  change gR5 _ (max 2 |(QS 509999999).v|) 1
  rw [abs_of_nonneg (zero_le_two.trans (QS _).two_le),max_eq_right (QS _).two_le]
  exact (QS_cmp _).1
lemma logM (i:ℕ):(QS 0).Mod (hlog (Q i)):=
 B35.down (mq le_rfl) (logQ_large i).1.le
  (K36.cap (K36.same _)
   (logQ_large i).2.2 (Q_pos _)).le
lemma inv {g:Scale} {x y:Hy ℝ} (l:1≤x) (v:g.Mod y):g.Mod (y/x):=by
 rw [div_eq_mul_inv]
 exact v.mul (B35.unit _ (inv_pos.mpr (zero_lt_one.trans_le l)).le (inv_le_one_of_one_le₀ l))
end N36
end VF
namespace Pas.K
open NSA ScaleSeq Igneous OAI_S2Pin.NumberTheory.RankCircuits.Growth
noncomputable abbrev F:=Q 25000000
noncomputable abbrev B:=Q 10000000
noncomputable abbrev P:=pencilWidth
noncomputable abbrev S:=shearBase
lemma p:0<P:=Q_pos _
lemma s:0<S:=(expU_large _).1
lemma b:1≤B:=VF.N36.one _
lemma bp (n:ℕ):1≤B^n:=one_le_pow₀ b
lemma r:gR5 F B 1:=Grow.trans (K36.rise (Q_pos _).le
 (Q_strictMono.monotone (by decide:10000000≤25000000))) (K36.same F)
lemma sh:gR5 F P S:=
 K36.rise p.le (K36.cap (K36.same P) (Q_expU_gap _ _).2 s).le
lemma limit:2*(P*B^22)<S:=by
 have u:=K36.inc p (Q_strictMono.monotone (by decide:25000000≤1000000000)) (Q_pos _).le r
 apply K36.cap _ (Q_expU_gap 1000000000 5119).2 s
 simpa only [one_mul] using Grow.mul (Grow.weaken B35.twice) (Grow.mul (K36.same P) (K36.pow u 22))
lemma width:gR5 F 1 P:=
 K36.rise zero_le_one (VF.N36.one _)
lemma big {x:Hy ℝ} (m:gR5 F x S): |x| ≤expU 6000:=by
 have u:=K36.inc s (K36.cap (K36.same F) (Q_expU_gap _ _).2 s).le (Q_pos _).le m
 have e:=(Grow.trans_much (Grow.trans u (K36.same _)) (expU_gap 5119 6000 (by decide))).abs_lt
 rw [abs_of_pos (expU_large 6000).1] at e
 exact e.le
end Pas.K
namespace B36
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {g G:Scale} {x y z:Hy ℝ}
lemma pos (h:g.Mod x) (p:0≤x):0≤(g.res x).val:=by
 simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (B35.nonneg h p)
lemma pull (p:0<y) (m:g.Mod y) (i:g.Mod y⁻¹) (u:g≤G)
  (h:AlmostLE g.v ((G.res y⁻¹).val*x) 0):AlmostLE g.v x 0:=by
 have k:=scale h (pos (m.mono u) p.le) (B35.resMod u m)
 rw [← mul_assoc,← Scale.R.val_mul,← Scale.res_mul (m.mono u) (i.mono u),
  mul_inv_cancel₀ p.ne',Scale.res_one,Scale.R.val_one,one_mul,mul_zero] at k
 exact k
lemma add (u:g≤G) (m:g.Mod x) (n:g.Mod y) (h:x+y=z):
  AlmostEq g.v ((G.res x).val+(G.res y).val) (G.res z).val:=by
 rw [← Scale.R.val_add,← Scale.res_add (m.mono u) (n.mono u),h]
 exact anti (B35.le le_rfl) (B35.le le_rfl)
lemma cmp {a b c d:Hy ℝ} (p:0≤x) (q:0≤y) (m:g.Mod x) (n:g.Mod y)
  (h:AlmostLE g.v a (y*b)) (j:AlmostLE g.v (x*c) d) (e:AlmostLE g.v b c):
  AlmostLE g.v (x*a) (y*d):=by
 have r:=scale e (mul_nonneg p q) (m.mul n)
 rw [mul_assoc,mul_comm x y,mul_assoc] at r
 exact B35.seq (scale h p m) (B35.seq r (scale j q n))
end B36
namespace Square.Slot
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {g G:Scale} {s:Slot} {x y:Hy ℝ}
lemma mb36 (h:s.Mod g):g.Mod s.b:=
 B35.down ((B35.twoMod g).mul h.1) s.b_pos.le s.b_le
lemma mi36 (h:s.Mod g) (a:s.a≤x):g.Mod x⁻¹:=
 B35.down h.2.1 (inv_pos.mpr (s.a_pos.trans_le a)).le (inv_anti₀ s.a_pos a)
lemma mm36 (h:s.Mod g) (x y:Hy ℝ):g.Mod (s.muOn x y):=
 Grow.trans (Grow.of_abs_le ((s.abs_muOn x y).trans (le_abs_self _))) (mu35 h)
lemma mn36 (h:s.Mod g) (x y:Hy ℝ):g.Mod (s.nuOn x y):=
 Grow.trans (Grow.of_abs_le ((s.abs_nuOn x y).trans (le_abs_self _))) (nu35 h)
lemma px36 (h:s.Mod g) (c:s.Cell x y):0≤x∧0≤y∧g.Mod x∧g.Mod y:=
 have a:=(s.a_pos.trans_le c.1).le
 have b:=a.trans c.2.1
 ⟨a,b,B35.down (mb36 h) a (c.2.1.trans c.2.2),B35.down (mb36 h) b c.2.2⟩
lemma ratio36 (h:s.Mod g) (u:g≤G) (c:s.Cell x y):
  AlmostLE g.v (x*(G.res (s.nuOn x y)).val) (G.res (s.muOn x y)).val ∧
  AlmostLE g.v (G.res (s.muOn x y)).val (y*(G.res (s.nuOn x y)).val):=by
 obtain ⟨a,b,m,n⟩:=px36 h c
 have v:=Scale.res_approx ((mn36 h x y).mono u)
 have w:=Scale.res_approx ((mm36 h x y).mono u)
 exact ⟨B35.seq (B36.scale (B35.right u v) a m) (B35.seq (B35.le c.ratio.1) (B35.left u w)),
  B35.seq (B35.right u w) (B35.seq (B35.le c.ratio.2) (B36.scale (B35.left u v) b n))⟩
end Square.Slot
section
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
namespace Z37
variable {g x y z a b n r:Hy ℝ}
lemma small (u:Much 2 1 n) (p:gR5 2 a (r*(1+|x|)^2))
  (l:gR5 2 (x^10) n) (w:gR5 2 (r^2) n):
  Much 2 a (n/hsqrt (hsqrt |n|)):=by
 have k:gR5 2 ((1+|x|)^10) n:=by
  rcases le_total |x| 1 with h|h
  · have t:=Grow.add (Grow.refl (g:=(2:Hy ℝ)) 1) (Grow.of_abs_le
     (show |(|x|)| ≤ |(1:Hy ℝ)| by rwa [abs_abs,abs_one]))
    simpa only [one_pow] using Grow.trans (Grow.pow t 10) (by simpa using u.grow:gR5 2 (1^10) n)
  have t:=Grow.add (g:=(2:Hy ℝ)) (Grow.of_abs_le (show |(1:Hy ℝ)| ≤ |x| by rwa [abs_one])) (Grow.of_abs_le (abs_abs x).le)
  exact Grow.trans (Grow.pow t 10) l
 have e:=Grow.mul (Grow.pow w 10) (Grow.pow k 4)
 rw [← pow_mul,← pow_mul,← pow_add] at e
 have f:=Grow.pow p 20
 rw [mul_pow,← pow_mul] at f
 have d:=Grow.trans f e
 let q:=hsqrt (hsqrt |n|)
 have i:q^4 = |n| :=by
  rw [show q^4=(q^2)^2 by ring,show q^2=_ from (trop_hsqrt _).2,
   max_eq_left (trop_hsqrt _).1,(trop_hsqrt _).2,max_eq_left (abs_nonneg _)]
 have m:q^20 = |n|^5:=by rw [show q^20=(q^4)^5 by ring,i]
 have v:q ≠ 0:=fun h=>u.nonzero (abs_eq_zero.mp (by simpa [h] using i.symm))
 intro j
 have t:=Grow.mul (Grow.trans (Grow.pow j 20) d) (Grow.refl (q^20))
 change gR5 2 ((n/q)^20*q^20) (n^14*q^20) at t
 rw [← mul_pow,div_mul_cancel₀ _ v,m] at t
 have c:gR5 2 (n^20) (n^19):=Grow.trans t (Grow.of_abs_le (by
  rw [abs_mul,abs_pow,abs_pow,abs_abs,← pow_add,abs_pow]))
 have b:=Grow.mul c (Grow.refl ((n^19)⁻¹))
 rw [show n^20=n*n^19 by ring,mul_inv_cancel_right₀ (pow_ne_zero 19 u.nonzero),
  mul_inv_cancel₀ (pow_ne_zero 19 u.nonzero)] at b
 exact u b
lemma diff (p:Much g x n) (q:Much g y n) (r:0≤n):x-y≤n:=by
 have m:=Much.add p (Grow.trans_much (Grow.of_abs_le (abs_neg y).le) q)
 rw [← sub_eq_add_neg] at m
 exact (le_abs_self _).trans (m.abs_lt.le.trans (abs_of_nonneg r).le)
lemma ss (p:0≤x):hsqrt x^2=x:=(trop_hsqrt _).2.trans (max_eq_left p)
lemma units (h:gR5 2 a 1) (p:gR5 2 x y):gR5 2 (a*x) y:=by
 simpa only [one_mul] using Grow.mul h p
lemma absmod {s:Scale} (h:s.Mod x) (k: |y| ≤x):s.Mod y:=
 Grow.trans (Grow.of_abs_le (k.trans (le_abs_self _))) h
end Z37
end
namespace D37
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {g G:Scale} {x y z:G.R}
lemma lo (h:0≤x):0≤x.val:=by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr h
lemma md (m:g.Mod y.val) (h:0≤x) (l:x≤y):g.Mod x.val:=
 B35.down m (lo h) (Scale.R.val_le.mpr l)
lemma ma (m:g.Mod y.val) (h:|x|≤y):g.Mod x.val:=
 Z37.absmod m (by simpa only [Scale.R.val_abs] using Scale.R.val_le.mpr h)
lemma td (m:g.Tiny y.val) (h:0≤x) (l:x≤y):g.Tiny x.val:=
 Grow.trans_much (K36.rise (lo h) (Scale.R.val_le.mpr l)) m
lemma sq {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {a b:F}
  (h:Much b (a^2) 1):Much b a 1:=by
 intro e
 exact h (by simpa only [one_pow] using Grow.pow e 2)
lemma grow (u:g≤G) (h:g.Mod x.val):gR5 (G.res g.v) x 1:=by
 obtain ⟨n,d⟩:=g.mod_iff.mp h
 have m:G.Mod g.v:=Scale.le_def.mp u
 have t:=B35.res x.mod.abs (m.pow n) d
 rw [Scale.res_abs x.mod,Scale.res_val,Scale.res_pow m] at t
 refine ⟨n,?_⟩
 rw [abs_one,mul_one]
 exact t.trans (pow_le_pow_left₀ (B35.nonneg m (zero_le_two.trans g.two_le))
  ((le_abs_self _).trans (le_max_right ..)) _)
lemma mul {a b c d:G.R} (u:g≤G) (m:g.Mod z.val) (p:0≤z)
  (h:AlmostLE (G.res g.v) a b) (k:c≤d+z*(a-b)):AlmostLE (G.res g.v) c d:=by
 have t:=Grow.mul (grow u m) (Grow.refl (max (a-b) 0) (g:=G.res g.v))
 rw [one_mul] at t
 apply Grow.trans_much _ (Grow.trans_much t h)
 apply Grow.of_abs_le
 rw [abs_of_nonneg (le_max_right ..)]
 exact max_le (((sub_le_iff_le_add'.mpr k).trans
  (mul_le_mul_of_nonneg_left (le_max_left ..) p)).trans (le_abs_self _)) (abs_nonneg _)
lemma add {a b c d s:G.R} (h:AlmostLE s a b) (k:AlmostLE s c d):AlmostLE s (a+c) (b+d):=by
 have m:Much s (max (a-b) 0+max (c-d) 0) 1:=Much.add h k
 apply Grow.trans_much _ m
 apply Grow.of_abs_le
 rw [abs_of_nonneg (le_max_right ..)]
 apply max_le _ (abs_nonneg _)
 exact le_trans (by linarith only [le_max_left (a-b) 0,le_max_left (c-d) 0]) (le_abs_self _)
lemma mid (h:g.Mod x.val) (k:g.Mod z.val) (a:x≤y) (b:y≤z):g.Mod y.val:=
 Z37.absmod (h.abs.add k.abs) (abs_le.mpr (by
  constructor <;> linarith only [Scale.R.val_le.mpr a,Scale.R.val_le.mpr b,
   le_abs_self x.val,neg_le_abs x.val,le_abs_self z.val,neg_le_abs z.val]))
end D37
end OAI.NumberTheory.RankCircuits
