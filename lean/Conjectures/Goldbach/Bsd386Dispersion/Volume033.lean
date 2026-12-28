import Conjectures.Goldbach.Bsd386Dispersion.Volume031
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Tauto
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.P7
open NumberField
open Arch
structure Radix where
 E:Type
 [field:Field E]
 [nf:NumberField E]
 [places:Places E]
 π:𝓞 E
 ne:π≠0
 pp:IsPrimePow (Ideal.absNorm (Ideal.span {π}))
namespace Radix
noncomputable instance projection53L26p1:BsdAux.TypeOf (@field) := @field
noncomputable instance projection53L26p2:BsdAux.TypeOf (@nf) := @nf
noncomputable instance projection53L26p3:BsdAux.TypeOf (@places) := @places
variable (p:Radix)
def q:ℕ:=Ideal.absNorm (Ideal.span {p.π})
lemma q_primePow:IsPrimePow p.q:=p.pp
lemma one_lt_q:1<p.q:=p.q_primePow.one_lt
instance:NeZero p.q:=⟨(lt_trans Nat.zero_lt_one p.one_lt_q).ne'⟩
structure Model (s:ℕ) where
 W:Type
 [ring:CommRing W]
 [fintype:Fintype W]
 card:Nat.card W=p.q^s
 res:𝓞 p.E →+* W
 onto:Function.Surjective res
 ker (x):res x=0 ↔ p.π^s∣x
instance (s:ℕ):Nonempty (p.Model s):=by
 let I:=Ideal.span {p.π^s}
 have c:Nat.card (𝓞 p.E ⧸ I)=p.q^s:=by
  calc
   _=Ideal.absNorm I:=(Ideal.absNorm_apply _).symm
   _=_:=by rw [show I=_ from (Ideal.span_singleton_pow p.π s).symm,map_pow,q]
 have:=Nat.finite_of_card_ne_zero (c ▸ pow_ne_zero _ (NeZero.ne p.q))
 exact ⟨{
  W:=𝓞 p.E ⧸ I
  fintype:=Fintype.ofFinite _
  card:=c
  res:=Ideal.Quotient.mk I
  onto:=Ideal.Quotient.mk_surjective
  ker:=fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 }⟩
def model (s:ℕ):p.Model s:=Classical.ofNonempty
abbrev W (s:ℕ):=(p.model s).W
noncomputable instance projection53L70p1:BsdAux.TypeOf (@Model.ring) := @Model.ring
noncomputable instance projection53L70p2:BsdAux.TypeOf (@Model.fintype) := @Model.fintype
lemma card (s:ℕ):Nat.card (p.W s)=p.q^s:=(p.model s).card
instance:Subsingleton (p.W 0):=by
 rw [← Finite.card_le_one_iff_subsingleton,card,pow_zero]
def wd (s:ℕ):𝓞 p.E →+* p.W s:=(p.model s).res
lemma wd_surj (s:ℕ):Function.Surjective (p.wd s):=(p.model s).onto
lemma wd_eq_zero {s:ℕ} {x:𝓞 p.E}:
  p.wd s x=0 ↔ p.π^s∣x:=(p.model s).ker _
def t (s:ℕ):=p.wd s p.π
lemma t_pow (s:ℕ):p.t s^s=0:=by
 rw [t, ← map_pow,wd_eq_zero]
variable {s L:ℕ}
def red (h:s≤L):p.W L →+* p.W s:=
 (p.wd L).liftOfRightInverse _ (p.wd_surj L).hasRightInverse.choose_spec ⟨p.wd s,by
  intro a ha
  exact RingHom.mem_ker.mpr (p.wd_eq_zero.mpr
   ((pow_dvd_pow _ h).trans (p.wd_eq_zero.mp (RingHom.mem_ker.mp ha))))⟩
@[simp] lemma red_wd (h:s≤L) (x:𝓞 p.E):
  p.red h (p.wd L x)=p.wd s x:=by
 rw [red,RingHom.liftOfRightInverse_comp_apply]
@[simp] lemma red_t (h:s≤L):p.red h (p.t L)=p.t s:=by
 rw [t,red_wd,t]
lemma red_surj (h:s≤L):Function.Surjective (p.red h):=by
 rintro x
 obtain ⟨a,rfl⟩:=p.wd_surj s x
 exact ⟨_,p.red_wd h a⟩
lemma red_red {m : ℕ} (h : s ≤ L) (h' : m ≤ s) (x : p.W L) :
  p.red h' (p.red h x)=p.red (h'.trans h) x:=by
 obtain ⟨a,rfl⟩:=p.wd_surj L x
 simp
lemma red_eq_zero (h:s≤L) {x:p.W L}:
  p.red h x=0 ↔ (p.t L)^s∣x:=by
 constructor
 · obtain ⟨a,rfl⟩:=p.wd_surj L x
   rw [red_wd,wd_eq_zero,t, ← map_pow]
   exact map_dvd _
 · rintro ⟨a,rfl⟩
   rw [map_mul,map_pow,red_t,t_pow,zero_mul]
lemma red_eq (h:s≤L) {x y:p.W L}:
  p.red h x=p.red h y ↔ (p.t L)^s∣x-y:=by
 rw [← sub_eq_zero, ← map_sub,red_eq_zero]
structure Gen (s:ℕ) where
 val:𝓞 p.E
 assoc:Associated val (p.π^s)
def standard (s:ℕ):p.Gen s:=⟨p.π^s,Associated.refl _⟩
namespace Gen
variable {p} (g:p.Gen s) {b:ℕ}
lemma ne:g.val≠0:=by
 exact g.assoc.ne_zero_iff.mpr (pow_ne_zero _ p.ne)
def arch:=embed g.val
lemma arch_ne (j:InfinitePlace p.E):g.arch j≠0:=embed_ne g.ne j
lemma wd_val:p.wd s g.val=0:=by
 exact p.wd_eq_zero.mpr g.assoc.symm.dvd
def mul (h:p.Gen b):p.Gen (s+b):=
 ⟨g.val*h.val,by rw [pow_add]; exact g.assoc.mul_mul h.assoc⟩
lemma cut_add_mul (x y:𝓞 p.E):
  cut (embed (x+g.val*y)/g.arch)=cut (embed x/g.arch)+y:=by
 rw [← cut_add,map_add,map_mul]
 congr 1
 funext j
 simp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply,add_div]
 rw [mul_comm (embed g.val j), ← arch,mul_div_cancel_right₀ _ (g.arch_ne j)]
def rep (x:p.W s):𝓞 p.E:=
 let a:=(p.wd_surj s x).choose
 a-g.val*cut (embed a/g.arch)
@[simp] lemma wd_rep (x:p.W s):p.wd s (g.rep x)=x:=by
 rw [rep,map_sub,(p.wd_surj s x).choose_spec,map_mul,wd_val,zero_mul,sub_zero]
lemma cut_rep (x:p.W s):
  cut (embed (g.rep x)/g.arch)=0:=by
 simp only [rep,sub_eq_add_neg, ← mul_neg,cut_add_mul,add_neg_cancel]
lemma norm_rep (x:p.W s):
  ‖embed (g.rep x)/g.arch‖ ≤ apron p.E:=by
 simpa only [cut_rep,map_zero,zero_sub,norm_neg] using cut_le p.E (embed (g.rep x)/g.arch)
def high (b:ℕ) (x:p.W L):p.W b:=
 p.wd b (cut (embed (p.wd_surj L x).choose/g.arch))
lemma high_wd (h:s+b≤L) (a:𝓞 p.E):
  g.high b (p.wd L a)=p.wd b (cut (embed a/g.arch)):=by
 rw [high]
 have hc:=(p.wd_surj L (p.wd L a)).choose_spec
 generalize (p.wd_surj L (p.wd L a)).choose=x at *
 rw [← sub_eq_zero, ← map_sub,wd_eq_zero] at hc
 obtain ⟨u,hu⟩:g.val*p.π^b∣x-a:=
  (mul_dvd_mul_right g.assoc.dvd _).trans (by rw [← pow_add]; exact (pow_dvd_pow _ h).trans hc)
 rw [sub_eq_iff_eq_add'.mp hu,mul_assoc,cut_add_mul,map_add,
  p.wd_eq_zero.mpr (dvd_mul_right _ _),add_zero]
lemma high_add_mul (h:s+b≤L) (x y:p.W L):
  g.high b (x+p.wd L g.val*y) =
   g.high b x+p.red (by omega) y:=by
 obtain ⟨x,rfl⟩:=p.wd_surj L x
 obtain ⟨y,rfl⟩:=p.wd_surj L y
 rw [← map_mul, ← map_add,high_wd _ h,cut_add_mul,map_add,high_wd _ h,red_wd]
lemma high_add_small (h:s+b≤L) (x:p.W L) (a:𝓞 p.E):
  ∃ c:𝓞 p.E,
   g.high b (x+p.wd L a)=g.high b x+p.wd b c ∧
   ‖embed c-embed a/g.arch‖ ≤ 2*apron p.E:=by
 obtain ⟨x,rfl⟩:=p.wd_surj L x
 rw [← map_add,high_wd _ h,high_wd _ h,map_add]
 have e (u v:Arch p.E):(u+v)/g.arch=u/g.arch+v/g.arch:=by
  simp only [div_eq_mul_inv,add_mul]
 rw [e]
 generalize embed x/g.arch=u,embed a/g.arch=v
 refine ⟨cut (u+v)-cut u,by rw [map_sub,add_sub_cancel], ?_⟩
 rw [map_sub]
 have h' (a b:Arch p.E):a-b-v=(a-(u+v))-(b-u):=by abel
 rw [h',two_mul]
 exact (norm_sub_le _ _).trans (add_le_add (cut_le p.E (u+v)) (cut_le p.E u))
private lemma both_join (h:s+b≤L) (x:p.W s) (y:p.W L):
  let z:=p.wd L (g.rep x)+p.wd L g.val*y
  (p.red (by omega) z,g.high b z)=(x,p.red (by omega) y):=by
 dsimp only
 rw [map_add,map_mul,red_wd,wd_rep,red_wd,wd_val,zero_mul,add_zero,
  high_add_mul _ h,high_wd _ h,cut_rep,map_zero,zero_add]
def split (h:s+b=L):p.W L ≃ p.W s×p.W b:=
 Equiv.ofBijective (fun x => (p.red (by omega) x,g.high b x)) (by
  rw [Nat.bijective_iff_surjective_and_card,Nat.card_prod,card,card,card, ← pow_add,h]
  refine ⟨?_,rfl⟩
  rintro ⟨x,y⟩
  obtain ⟨y,rfl⟩:=p.red_surj (by omega:b≤L) y
  exact ⟨_,g.both_join h.le x y⟩)
lemma split_apply (h:s+b=L) (x:p.W L):
  g.split h x=(p.red (by omega) x,g.high b x):=rfl
lemma split_join (h:s+b=L) (x:p.W s) (y:p.W L):
  g.split h (p.wd L (g.rep x)+p.wd L g.val*y) =
   (x,p.red (by omega) y):=by
 exact g.both_join h.le x y
lemma split_high (h:s+b≤L) {x y:p.W L}
  (hr:(p.t L)^s∣x-y):
  g.high b x=g.high b y ↔ (p.t L)^(s+b)∣x-y:=by
 have aux (z:p.W L):
   g.high b (p.red h z)=g.high b z:=by
  obtain ⟨z,rfl⟩:=p.wd_surj L z
  rw [red_wd,high_wd _ le_rfl,high_wd _ h]
 rw [← red_eq _ h, ← (g.split (L:=s+b) (b:=b) rfl).injective.eq_iff,
  split_apply,split_apply,Prod.mk.injEq,red_red,red_red,red_eq,aux,aux,
  and_iff_right hr]
lemma split_unread (h:s+b=L) (x:p.W L):
  g.split h (x-p.wd L (g.rep (p.red (by omega) x)))=(0,g.high b x):=by
 obtain ⟨y,hy⟩:=p.red_surj (by omega:b≤L) (g.high b x)
 have hx:x-p.wd L (g.rep (p.red (by omega) x))=p.wd L g.val*y:=by
  rw [sub_eq_iff_eq_add', ← (g.split h).injective.eq_iff,
   split_join,hy,split_apply]
 rw [hx,split_apply,map_mul,red_wd,wd_val,zero_mul,
  ← zero_add (p.wd L g.val*y), ← map_zero (p.wd L),
  high_add_mul _ h.le,high_wd _ h.le,hy]
 simp [div_eq_mul_inv]
end Gen
def label:p.W 1 ≃ Fin p.q:=Classical.choice (Finite.card_eq.mp (by rw [card,pow_one,Nat.card_fin]))
def digit (x:p.W L) (j:ℕ):Fin p.q:=
 p.label ((p.standard j).high 1 x)
private lemma eq_if_steps {x y:p.W L} (i:ℕ) (hi:i≤L)
  (start:(p.t L)^i∣x-y)
  (step : ∀ j,i≤j → j<L → (p.t L)^j∣x-y → (p.t L)^(j+1)∣x-y):
  x=y:=by
 have loop (j) (l:i≤j) (r:j≤L):(p.t L)^j∣x-y:=by
  induction j,l using Nat.le_induction with
  | base => exact start
  | succ j l ih => exact step j l r (ih (by omega))
 simpa only [t_pow,zero_dvd_iff,sub_eq_zero] using loop L hi le_rfl
lemma digit_iff {x y:p.W L} {j:ℕ} (hj:j<L)
  (h:(p.t L)^j∣x-y):
  p.digit x j=p.digit y j ↔ (p.t L)^(j+1)∣x-y:=by
 rw [digit,digit,p.label.injective.eq_iff]
 exact (p.standard j).split_high hj h
lemma eq_of_digit {x y:p.W L} (h : ∀ j<L,p.digit x j=p.digit y j):x=y:=by
 exact p.eq_if_steps 0 (Nat.zero_le _) (by simp)
  (fun j _ l r => (p.digit_iff l r).mp (h j l))
namespace Gen
variable {p} (g:p.Gen s)
def digit (x:p.W L) (j:ℕ):Fin p.q:=
 if h:s≤L∧s≤j then p.digit (x-p.wd L (g.rep (p.red h.1 x))) j
 else p.digit x j
lemma digit_iff {x y:p.W L} {j:ℕ} (hj:j<L)
  (h:(p.t L)^j∣x-y):
  g.digit x j=g.digit y j ↔ (p.t L)^(j+1)∣x-y:=by
 rw [digit,digit]
 split
 · rename_i a
   rw [(p.red_eq a.1).mpr ((pow_dvd_pow _ a.2).trans h),p.digit_iff hj,
    sub_sub_sub_cancel_right]
   rwa [sub_sub_sub_cancel_right]
 · exact p.digit_iff hj h
lemma high_eq_iff {x y:p.W L}:
  g.high (L-s) x=g.high (L-s) y ↔
   ∀ j,s≤j → j<L → g.digit x j=g.digit y j:=by
 by_cases h:s≤L
 · let U (x:p.W L):=x-p.wd L (g.rep (p.red h x))
   have e:s+(L-s)=L:=by omega
   have ux:U x=U y ↔ g.high (L-s) x=g.high (L-s) y:=by
    rw [← (g.split e).injective.eq_iff,split_unread,split_unread]
    simp
   have ud (z:p.W L) (j) (hj:s≤j):
     g.digit z j=p.digit (U z) j:=dite_eq_left ⟨h,hj⟩
   rw [← ux]
   constructor
   · intro e j hj _
     rw [ud x j hj,ud y j hj,e]
   intro hd
   refine p.eq_if_steps s h ?_ (fun j hj r b => (p.digit_iff r b).mp ?_)
   · rw [← p.red_eq h]
     simp [U]
   · rw [← ud x j hj, ← ud y j hj]
     exact hd j hj r
 · rw [show L-s=0 by omega]
   exact iff_of_true (Subsingleton.elim _ _) (fun _ _ _ => by omega)
lemma eq_of_digit {x y:p.W L} (h : ∀ j<L,g.digit x j=g.digit y j):x=y:=by
 exact p.eq_if_steps 0 (Nat.zero_le _) (by simp)
  (fun j _ l r => (g.digit_iff l r).mp (h j l))
end Gen
end Radix
end CurveBSD.BSD.P7
end
section
open Filter
namespace CurveBSD.BSD.Common
open Filter Topology
class FormalBase (p:Nat.Primes) (R:Type) [CommRing R]:Prop where
 isLocal:IsLocalRing R
 complete:IsAdicComplete (Ideal.span {(p.val:R)}) R
 regular:IsRegular (p.val:R)
variable {F:Type} [NontriviallyNormedField F] [IsUltrametricDist F]
lemma principal_localInt_eq_closedBall (a:LocalInt F):
  (Ideal.span {a}:Set (LocalInt F))=Metric.closedBall 0 ‖a.val‖ := by
 ext x
 rw [SetLike.mem_coe,Ideal.mem_span_singleton,Metric.mem_closedBall,
  Subtype.dist_eq,ZeroMemClass.coe_zero,dist_zero_right]
 constructor
 · rintro ⟨y,rfl⟩
   change ‖a.val*y.val‖ ≤ _
   rw [norm_mul]
   exact mul_le_of_le_one_right (norm_nonneg _) y.prop
 · intro hx
   by_cases h:a.val=0
   · have:x=0:=Subtype.ext (by simpa [h] using hx)
     rw [this]
     exact dvd_zero _
   refine ⟨⟨x.val/a.val, ?_⟩,Subtype.ext (mul_div_cancel₀ _ h).symm⟩
   change ‖_‖ ≤ 1
   rw [norm_div]
   exact div_le_one_of_le₀ hx (norm_nonneg _)
lemma isAdic_principal_localInt (a:LocalInt F) (h0:a.val≠0) (h1 : ‖a.val‖ < 1):
  IsAdic (Ideal.span {a}):=by
 have hp:=norm_pos_iff.mpr h0
 rw [isAdic_iff]
 simp_rw [Ideal.span_singleton_pow,principal_localInt_eq_closedBall]
 change (∀ n:ℕ,IsOpen (Metric.closedBall (0:LocalInt F) ‖a.val^n‖)) ∧
  ∀ s∈𝓝 (0:LocalInt F), ∃ n:ℕ,Metric.closedBall 0 ‖a.val^n‖ ⊆ s
 simp_rw [norm_pow]
 refine ⟨fun n => IsUltrametricDist.isOpen_closedBall _ (pow_pos hp n).ne', ?_⟩
 intro s hs
 simpa using (Metric.nhds_basis_closedBall_pow hp h1).mem_iff.mp hs
variable [CompleteSpace F]
lemma isAdicComplete_principal_localInt (a:LocalInt F) (h0:a.val≠0) (h1 : ‖a.val‖ < 1):
  IsAdicComplete (Ideal.span {a}) (LocalInt F):=by
 rw [(isAdic_principal_localInt a h0 h1).isAdicComplete_iff]
 have:IsClosed (localSubring F:Set F):=isClosed_le continuous_norm continuous_const
 exact ⟨IsClosed.completeSpace_coe,inferInstance⟩
lemma FormalBase.localInt [CharZero F] (p:Nat.Primes) (hp : ‖(p.val:F)‖ < 1):
  FormalBase p (LocalInt F) where
 isLocal:=inferInstance
 complete:=isAdicComplete_principal_localInt _
  (by simp [p.property.ne_zero]) (by simpa)
 regular:=isRegular_iff_ne_zero.mpr (by exact_mod_cast p.property.ne_zero)
instance (p:Nat.Primes) [CharZero F] [NormedAlgebra ℚ_[p] F]:
  FormalBase p (LocalInt F):=by
 apply FormalBase.localInt
 rw [← map_natCast (algebraMap ℚ_[p] F),norm_algebraMap']
 exact Padic.norm_p_lt_one
end CurveBSD.BSD.Common
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.SharedCat.Regular
variable {C D E:Type*} [Category* C] [Category* D] [Category* E]
open scoped CategoryTheory.Prod
lemma epi_prod {X Y:C×D} (f:X ⟶ Y):
  Epi f ↔ Epi f.1∧Epi f.2:=by
 constructor
 · intro hf
   constructor
   · refine ⟨fun u v h ↦ ?_⟩
     have:u ×ₘ 𝟙 Y.2=v ×ₘ 𝟙 Y.2:=
      (cancel_epi f).mp (Prod.hom_ext h rfl)
     exact congrArg Prod.fst this
   · refine ⟨fun u v h ↦ ?_⟩
     have:𝟙 Y.1 ×ₘ u=𝟙 Y.1 ×ₘ v:=
      (cancel_epi f).mp (Prod.hom_ext rfl h)
     exact congrArg Prod.snd this
 · rintro ⟨h₁,h₂⟩
   exact ⟨fun u v h ↦ Prod.hom_ext
    ((cancel_epi f.1).mp (congrArg Prod.fst h))
    ((cancel_epi f.2).mp (congrArg Prod.snd h))⟩
structure WPair {X Y P:C} (f:X ⟶ Y) (a b:P ⟶ X):Prop where
 w:a ≫ f=b ≫ f
 lift : ∀ ⦃T⦄ (u v:T ⟶ X),u ≫ f=v ≫ f →
  ∃ (S:C) (p:S ⟶ T),Epi p ∧ ∃ l:S ⟶ P,p ≫ u=l ≫ a∧p ≫ v=l ≫ b
lemma wPair_prod {X Y P:C×D} {f:X ⟶ Y} {a b:P ⟶ X}:
  WPair f a b ↔ WPair f.1 a.1 b.1∧WPair f.2 a.2 b.2:=by
 constructor
 · intro h
   refine ⟨⟨congrArg Prod.fst h.w, ?_⟩,⟨congrArg Prod.snd h.w, ?_⟩⟩
   · intro _ u v e
     obtain ⟨_,p,hp,l,h₁,h₂⟩:=
      h.lift (u ×ₘ 𝟙 _) (v ×ₘ 𝟙 _) (Prod.hom_ext e rfl)
     exact ⟨_,p.1,((epi_prod p).mp hp).1,l.1,congrArg Prod.fst h₁,congrArg Prod.fst h₂⟩
   · intro _ u v e
     obtain ⟨_,p,hp,l,h₁,h₂⟩:=
      h.lift (𝟙 _ ×ₘ u) (𝟙 _ ×ₘ v) (Prod.hom_ext rfl e)
     exact ⟨_,p.2,((epi_prod p).mp hp).2,l.2,congrArg Prod.snd h₁,congrArg Prod.snd h₂⟩
 · rintro ⟨h,k⟩
   refine ⟨Prod.hom_ext h.w k.w, ?_⟩
   intro _ u v e
   obtain ⟨_,p,hp,l,h₁,h₂⟩:=h.lift _ _ (congrArg Prod.fst e)
   obtain ⟨_,q,hq,m,k₁,k₂⟩:=k.lift _ _ (congrArg Prod.snd e)
   exact ⟨_,p ×ₘ q,(epi_prod _).mpr ⟨hp,hq⟩,l ×ₘ m,
    Prod.hom_ext h₁ k₁,Prod.hom_ext h₂ k₂⟩
class LocalEpi (C:Type*) [Category* C]:Prop where
 refine : ∀ {X Y:C} (f:X ⟶ Y) [Epi f] {T} (u:T ⟶ Y),
  ∃ (S:C) (p:S ⟶ T),Epi p ∧ ∃ v,p ≫ u=v ≫ f
 pair : ∀ {X Y:C} (f:X ⟶ Y), ∃ (P:C) (a b:P ⟶ X),WPair f a b
instance [Abelian C]:LocalEpi C where
 refine f _ _ u:=by
  obtain ⟨S,p,h,k⟩:=surjective_up_to_refinements_of_epi f u
  exact ⟨S,p,h,k⟩
 pair f:=by
  exact ⟨_,pullback.fst f f,pullback.snd f f,pullback.condition,
   fun _ u v e => ⟨_,𝟙 _,inferInstance,pullback.lift u v e,
    by simp⟩⟩
instance [LocalEpi C] [LocalEpi D]:LocalEpi (C×D) where
 refine f hf _ u:=by
  obtain ⟨h,k⟩:=(epi_prod _).mp hf
  obtain ⟨_,p,hp,l,h₁⟩:=LocalEpi.refine f.1 u.1
  obtain ⟨_,q,hq,m,h₂⟩:=LocalEpi.refine f.2 u.2
  exact ⟨_,p ×ₘ q,(epi_prod _).mpr ⟨hp,hq⟩,l ×ₘ m,Prod.hom_ext h₁ h₂⟩
 pair f:=by
  obtain ⟨_,a,b,h⟩:=LocalEpi.pair f.1
  obtain ⟨_,c,d,k⟩:=LocalEpi.pair f.2
  exact ⟨_,a ×ₘ c,b ×ₘ d,wPair_prod.mpr ⟨h,k⟩⟩
lemma WPair.pre [LocalEpi C] {X Y P T:C} {f:X ⟶ Y} {a b:P ⟶ X}
  (h:WPair f a b) (g:T ⟶ P) [Epi g]:WPair f (g ≫ a) (g ≫ b) where
 w:=by rw [Category.assoc,Category.assoc,h.w]
 lift _ u v e:=by
  obtain ⟨_,p,hp,l,h₁,h₂⟩:=h.lift u v e
  obtain ⟨_,q,hq,m,k⟩:=LocalEpi.refine g l
  exact ⟨_,q ≫ p,inferInstance,m,
   by rw [Category.assoc,h₁, ← Category.assoc,k,Category.assoc],
   by rw [Category.assoc,h₂, ← Category.assoc,k,Category.assoc]⟩
structure Good (F:C ⥤ D):Prop where
 epi : ∀ {X Y} (f:X ⟶ Y),Epi f → Epi (F.map f)
 pair : ∀ {X Y P} {f:X ⟶ Y} {a b:P ⟶ X},Epi f →
  WPair f a b → WPair (F.map f) (F.map a) (F.map b)
namespace Good
variable {F:C ⥤ D}
lemma id:Good (𝟭 C):=⟨fun _ h => h,fun _ h => h⟩
lemma comp {G:D ⥤ E} (h:Good F) (k:Good G):Good (F ⋙ G):=
 ⟨fun _ h' => k.epi _ (h.epi _ h'),
  fun h' w => k.pair (h.epi _ h') (h.pair h' w)⟩
lemma prod' {G:C ⥤ E} (h:Good F) (k:Good G):Good (F.prod' G):=
 ⟨fun _ e => (epi_prod _).mpr ⟨h.epi _ e,k.epi _ e⟩,
  fun e w => wPair_prod.mpr ⟨h.pair e w,k.pair e w⟩⟩
lemma fst:Good (CategoryTheory.Prod.fst C D):=
 ⟨fun _ e => ((epi_prod _).mp e).1,fun _ w => (wPair_prod.mp w).1⟩
lemma snd:Good (CategoryTheory.Prod.snd C D):=
 ⟨fun _ e => ((epi_prod _).mp e).2,fun _ w => (wPair_prod.mp w).2⟩
lemma const (X:D):Good ((Functor.const C).obj X):=by
 refine ⟨fun _ _ => inferInstanceAs (Epi (𝟙 X)),fun _ _ => ?_⟩
 change WPair (𝟙 X) (𝟙 X) (𝟙 X)
 exact ⟨rfl,fun T u v h => ⟨T,𝟙 T,inferInstance,u,by simpa using h.symm⟩⟩
end Good
structure At (F:C ⥤ D) {X Y:C} (f:X ⟶ Y):Prop where
 epi:Epi (F.map f)
 desc : ∀ {T} (k:F.obj X ⟶ T),
  (∀ ⦃Z⦄ (a b:Z ⟶ X),a ≫ f=b ≫ f → F.map a ≫ k=F.map b ≫ k) →
  ∃ l,F.map f ≫ l=k
variable {F:C ⥤ D}
lemma Good.toAt [LocalEpi C] [Abelian D] (hF:Good F) {X Y} (f:X ⟶ Y)
  (hf:Epi f):At F f:=by
 have:=hF.epi _ hf
 refine ⟨this,fun k hk => ?_⟩
 obtain ⟨_,a,b,h⟩:=LocalEpi.pair f
 obtain ⟨_,p,hp,l,ha,hb⟩:=(hF.pair hf h).lift (kernel.ι (F.map f)) 0 (by simp)
 have wk:kernel.ι (F.map f) ≫ k=0:=by
  rw [← cancel_epi p, ← Category.assoc,ha,Category.assoc,hk _ _ h.w,
   ← Category.assoc, ← hb,comp_zero,zero_comp,comp_zero]
 obtain ⟨g,eg⟩:=CokernelCofork.IsColimit.desc'
  (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (F.map f))) k wk
 exact ⟨g,eg⟩
open Preadditive in
lemma Good.ofAt [Abelian D] (hF : ∀ ⦃X Y⦄ (f:X ⟶ Y),Epi f → At F f):Good F:=by
 refine ⟨fun f hf => (hF f hf).epi, ?_⟩
 intro X Y P f a b hf h
 refine ⟨by rw [← F.map_comp, ← F.map_comp,h.w], ?_⟩
 intro T u v huv
 let g:=F.map a-F.map b
 have ge:F.map a ≫ cokernel.π g=F.map b ≫ cokernel.π g:=
  sub_eq_zero.mp (by rw [← sub_comp]; exact cokernel.condition g)
 have zero:(u-v) ≫ cokernel.π g=0:=by
  obtain ⟨l,el⟩:=(hF _ hf).desc (cokernel.π g) (by
   intro _ i j w
   obtain ⟨_,p,hp,t,ei,ej⟩:=h.lift i j w
   have:=(hF _ hp).epi
   rw [← cancel_epi (F.map p), ← F.map_comp_assoc,ei,F.map_comp_assoc,ge,
    ← F.map_comp_assoc, ← ej,F.map_comp_assoc])
  rw [← el, ← Category.assoc,sub_comp,huv,sub_self,zero_comp]
 obtain ⟨_,p,hp,l,el⟩:=
  (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
   (cokernelIsCokernel g) _).mp zero
 obtain ⟨_,q,hq,d,da,db⟩:=h.lift (𝟙 _) (𝟙 _) rfl
 simp only [Category.comp_id] at da db
 have:=(hF _ hq).epi
 obtain ⟨_,r,hr,m,e⟩:=LocalEpi.refine (F.map q) (p ≫ u-l ≫ F.map a)
 have uv':p ≫ u-l ≫ F.map a=p ≫ v-l ≫ F.map b:=
  sub_eq_sub_iff_sub_eq_sub.mp (by rw [← comp_sub,el, ← comp_sub])
 refine ⟨_,r ≫ p,inferInstance,m ≫ F.map d+r ≫ l, ?_, ?_⟩
 · rw [add_comp,Category.assoc,Category.assoc, ← F.map_comp, ← da, ← e,
    Category.assoc,comp_sub,sub_add_cancel]
 · rw [add_comp,Category.assoc,Category.assoc, ← F.map_comp, ← db, ← e,uv',
    Category.assoc,comp_sub,sub_add_cancel]
lemma At.of_cokernel [HasZeroMorphisms C] [HasZeroMorphisms D]
  [F.PreservesZeroMorphisms] {X Y Z:C} {r:Z ⟶ X} {f:X ⟶ Y} (w:r ≫ f=0)
  (w':F.map r ≫ F.map f=0)
  (h:IsColimit (CokernelCofork.ofπ (F.map f) w')):At F f where
 epi:=Cofork.IsColimit.epi h
 desc k hk:=by
  obtain ⟨l,e⟩:=CokernelCofork.IsColimit.desc' h k (by
   rw [hk _ 0 (by rw [w,zero_comp]),F.map_zero,zero_comp])
  exact ⟨l,e⟩
section
variable [Abelian C] [Abelian D] [F.Additive]
lemma Good.of_finite [PreservesFiniteColimits F]:Good F:=
 Good.ofAt fun _ _ f _ => At.of_cokernel (kernel.condition f) _
  (isColimitCoforkMapOfIsColimit' F (kernel.condition f)
   (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _)))
open Preadditive in
lemma Good.finite (hF:Good F):PreservesFiniteColimits F:=by
 have : ∀ {X Y} (f:X ⟶ Y),PreservesColimit (parallelPair f 0) F:=by
  intro X Y f
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  refine (isColimitMapCoconeCoforkEquiv' F (cokernel.condition f)).symm ?_
  have h:=hF.toAt (cokernel.π f) inferInstance
  have:=h.epi
  refine CokernelCofork.IsColimit.ofπ' _ _ (fun k hk => ?_)
  suffices ∃ l,F.map (cokernel.π f) ≫ l=k from ⟨this.choose,this.choose_spec⟩
  refine h.desc k (fun _ a b w => ?_)
  have e:(a-b) ≫ cokernel.π f=0:=by rw [sub_comp,w,sub_self]
  obtain ⟨_,p,hp,v,hv⟩:=
   (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (cokernelIsCokernel f) _).mp e
  have:=hF.epi _ hp
  rw [← sub_eq_zero, ← sub_comp, ← F.map_sub, ← cancel_epi (F.map p),
   ← F.map_comp_assoc,hv,F.map_comp_assoc,hk,comp_zero,comp_zero]
 exact F.preservesFiniteColimits_of_preservesCokernels
end
variable {E':Type*} [Category* E']
class Basis (J:E ⥤ C):Prop where
 inj : ∀ ⦃A B⦄ ⦃f g:A ⟶ B⦄,J.map f=J.map g → f=g
 cover : ∀ X:C, ∃ (A:E) (p:J.obj A ⟶ X),Epi p
 span : ∀ ⦃X A B⦄ (f:X ⟶ J.obj A) (g:X ⟶ J.obj B),
  ∃ (S:E) (p:J.obj S ⟶ X),Epi p ∧
   ∃ (a:S ⟶ A) (b:S ⟶ B),p ≫ f=J.map a∧p ≫ g=J.map b
variable {J:E ⥤ C} {K:E' ⥤ D}
lemma Spans.basis [Abelian C] [HasFiniteLimits E]
  [J.Faithful] [PreservesFiniteLimits J] (h:Spans J):Basis J where
 inj _ _ _ _ e:=J.map_injective e
 cover X:=by
  obtain ⟨S,p,_,hp,_⟩:=h (0:X ⟶ J.obj (⊤_ E))
  exact ⟨S,p,hp⟩
 span X A B f g:=by
  obtain ⟨S,p,c,hp,hc⟩:=h (prod.lift f g ≫ inv (prodComparison J A B))
  exact ⟨S,p,hp,c ≫ prod.fst,c ≫ prod.snd,
   by rw [J.map_comp, ← hc, ← prodComparison_fst,Category.assoc,
    Category.assoc,IsIso.inv_hom_id_assoc,prod.lift_fst],
   by rw [J.map_comp, ← hc, ← prodComparison_snd,Category.assoc,
    Category.assoc,IsIso.inv_hom_id_assoc,prod.lift_snd]⟩
lemma present (J:E ⥤ C) [Basis J] (X:C) : ∃ (A:E) (p:J.obj A ⟶ X),Epi p:=
 Basis.cover X
instance [Basis J] [Basis K]:Basis (J.prod K) where
 inj _ _ _ _ h:=Prod.hom_ext
  (Basis.inj (J:=J) (congrArg Prod.fst h))
  (Basis.inj (J:=K) (congrArg Prod.snd h))
 cover X:=by
  obtain ⟨A,p,hp⟩:=present J X.1
  obtain ⟨B,q,hq⟩:=present K X.2
  exact ⟨(A,B),p ×ₘ q,(epi_prod _).mpr ⟨hp,hq⟩⟩
 span _ _ _ f g:=by
  obtain ⟨S,p,hp,a,b,e₁,e₂⟩:=Basis.span (J:=J) f.1 g.1
  obtain ⟨T,q,hq,c,d,e₃,e₄⟩:=Basis.span (J:=K) f.2 g.2
  exact ⟨(S,T),p ×ₘ q,(epi_prod _).mpr ⟨hp,hq⟩,a ×ₘ c,b ×ₘ d,
   Prod.hom_ext e₁ e₃,Prod.hom_ext e₂ e₄⟩
lemma square [LocalEpi C] [Basis J] {X A B} (p:J.obj A ⟶ X) [Epi p]
  (q:J.obj B ⟶ X):
  ∃ (S:E) (a:S ⟶ A) (b:S ⟶ B),
   Epi (J.map b)∧J.map a ≫ p=J.map b ≫ q:=by
 obtain ⟨_,r,hr,v,e⟩:=LocalEpi.refine p q
 obtain ⟨S,t,ht,a,b,ea,eb⟩:=Basis.span v r
 exact ⟨S,a,b,by rw [← eb]; infer_instance,
  by rw [← ea, ← eb,Category.assoc, ← e,Category.assoc]⟩
structure Sq (J:E ⥤ C) {A B X Y} (p:J.obj A ⟶ X) (q:J.obj B ⟶ Y)
  (a:A ⟶ B) (f:X ⟶ Y):Prop where
 w:J.map a ≫ q=p ≫ f
lemma Sq.id {A X} (p:J.obj A ⟶ X):Sq J p p (𝟙 _) (𝟙 _):=
 ⟨by rw [J.map_id,Category.id_comp,Category.comp_id]⟩
lemma Sq.comp {A B T X Y Z} {p:J.obj A ⟶ X} {q:J.obj B ⟶ Y} {r:J.obj T ⟶ Z}
  {a b f g} (h:Sq J p q a f) (k:Sq J q r b g):
  Sq J p r (a ≫ b) (f ≫ g):=
 ⟨by rw [J.map_comp_assoc,k.w, ← Category.assoc,h.w,Category.assoc]⟩
lemma Sq.eq {A B X Y} {p:J.obj A ⟶ X} {q:J.obj B ⟶ Y} {a b f g}
  (h:Sq J p q a f) (k:Sq J p q b g) (e:a=b) (hp:Epi p):
  f=g:=(cancel_epi p).mp (by rw [← h.w, ← k.w,e])
structure Op (J:E ⥤ C) (K:E' ⥤ D) (e:E ⥤ E') (f:C ⥤ D) where
 good:Good f
 p : ∀ ⦃A X⦄,(J.obj A ⟶ X) → (K.obj (e.obj A) ⟶ f.obj X)
 unit : ∀ A,IsIso (p (𝟙 (J.obj A)))
 sq : ∀ ⦃A B X Y⦄ ⦃u:J.obj A ⟶ X⦄ ⦃v:J.obj B ⟶ Y⦄ ⦃a g⦄,
  Sq J u v a g → Sq K (p u) (p v) (e.map a) (f.map g)
namespace Op
variable {f:E ⥤ E'} (O:Op J K f F)
noncomputable instance projection1672L328p1:BsdAux.TypeOf (@unit) := @unit
lemma pre {A B X} (a:A ⟶ B) (p:J.obj B ⟶ X):
  O.p (J.map a ≫ p)=K.map (f.map a) ≫ O.p p:=by
 have h:Sq J (J.map a ≫ p) p a (𝟙 _):=⟨(Category.comp_id _).symm⟩
 rw [(O.sq h).w,F.map_id,Category.comp_id]
lemma post {A X Y} (p:J.obj A ⟶ X) (g:X ⟶ Y):
  O.p (p ≫ g)=O.p p ≫ F.map g:=by
 have h:Sq J p (p ≫ g) (𝟙 _) g:=⟨by rw [J.map_id,Category.id_comp]⟩
 rw [← (O.sq h).w,f.map_id,K.map_id,Category.id_comp]
lemma factor {A X} (p:J.obj A ⟶ X):
  O.p p=O.p (𝟙 _) ≫ F.map p:=by
 rw [← O.post,Category.id_comp]
lemma epi {A X} (p:J.obj A ⟶ X) (hp:Epi p):Epi (O.p p):=by
 have:=O.good.epi _ hp
 rw [O.factor]; infer_instance
lemma iso {A X} (p:J.obj A ⟶ X) (hp:IsIso p):IsIso (O.p p):=by
 rw [O.factor]; infer_instance
variable {D' T:Type*} [Category* D'] [Category* T] {L:T ⥤ D'}
def comp {g:E' ⥤ T} {G:D ⥤ D'} (P:Op K L g G):
  Op J L (f ⋙ g) (F ⋙ G) where
 good:=O.good.comp P.good
 p _ _ p:=P.p (O.p p)
 unit A:=P.iso _ (O.unit A)
 sq _ _ _ _ _ _ _ _ h:=P.sq (O.sq h)
def prod' {g:E ⥤ T} {G:C ⥤ D'} (P:Op J L g G):
  Op J (K.prod L) (f.prod' g) (F.prod' G) where
 good:=O.good.prod' P.good
 p _ _ p:=O.p p ×ₘ P.p p
 unit A:=(isIso_prod_iff _ _).mpr ⟨O.unit A,P.unit A⟩
 sq _ _ _ _ _ _ _ _ h:=⟨Prod.hom_ext (O.sq h).w (P.sq h).w⟩
variable (J K)
def id:Op J J (𝟭 _) (𝟭 _) where
 good:=Good.id
 p _ _ p:=p
 unit _:=by change IsIso (𝟙 _); infer_instance
 sq _ _ _ _ _ _ _ _ h:=h
def fst:Op (J.prod K) J (CategoryTheory.Prod.fst _ _) (CategoryTheory.Prod.fst _ _) where
 good:=Good.fst
 p _ _ p:=p.1
 unit _:=by change IsIso (𝟙 _); infer_instance
 sq _ _ _ _ _ _ _ _ h:=⟨congrArg Prod.fst h.w⟩
def snd:Op (J.prod K) K (CategoryTheory.Prod.snd _ _) (CategoryTheory.Prod.snd _ _) where
 good:=Good.snd
 p _ _ p:=p.2
 unit _:=by change IsIso (𝟙 _); infer_instance
 sq _ _ _ _ _ _ _ _ h:=⟨congrArg Prod.snd h.w⟩
def const (A:E'):Op J K ((Functor.const E).obj A) ((Functor.const C).obj (K.obj A)) where
 good:=Good.const _
 p _ _ _:=𝟙 _
 unit _:=inferInstanceAs (IsIso (𝟙 (K.obj A)))
 sq _ _ _ _ _ _ _ _ _:=Sq.id _
variable {J K}
variable [Basis J] [LocalEpi C] [Abelian D] {g:E ⥤ E'} {G:C ⥤ D} (P:Op J K g G)
lemma desc {X A T} (p:J.obj A ⟶ X) [Epi p] (k:K.obj (f.obj A) ⟶ T)
  (hk : ∀ ⦃B⦄ (a b:B ⟶ A),J.map a ≫ p=J.map b ≫ p →
   K.map (f.map a) ≫ k=K.map (f.map b) ≫ k):
  ∃ l,O.p p ≫ l=k:=by
 let i:=O.p (𝟙 (J.obj A))
 let t:=inv i ≫ k
 have it:O.p (𝟙 _) ≫ t=k:=IsIso.hom_inv_id_assoc _ _
 obtain ⟨l,w⟩:=(O.good.toAt p inferInstance).desc t (by
  intro _ u v e
  obtain ⟨_,q,hq,a,b,ea,eb⟩:=Basis.span u v
  have:=O.epi _ hq
  have w':J.map a ≫ p=J.map b ≫ p:=by
   rw [← ea, ← eb,Category.assoc,e,Category.assoc]
  have e' {B} (c:B ⟶ A):O.p (J.map c) ≫ t=K.map (f.map c) ≫ k:=by
   symm; rw [← it, ← Category.assoc, ← O.pre,Category.comp_id]
  rw [← cancel_epi (O.p q), ← Category.assoc, ← O.post,ea,e',
   hk _ _ w', ← e', ← eb,O.post,Category.assoc])
 exact ⟨l,by rw [O.factor,Category.assoc,w,it]⟩
lemma lift_app (η:f ⟶ g) (X:C):
  ∃ h:F.obj X ⟶ G.obj X, ∀ ⦃A⦄ (p:J.obj A ⟶ X),
   Sq K (O.p p) (P.p p) (η.app A) h:=by
 let k {A} (p:J.obj A ⟶ X):=K.map (η.app A) ≫ P.p p
 have pre {A B} (a:A ⟶ B) (p:J.obj B ⟶ X):
   K.map (f.map a) ≫ k p=k (J.map a ≫ p):=by
  unfold k; rw [P.pre, ← K.map_comp_assoc,η.naturality,K.map_comp_assoc]
 obtain ⟨A,p,hp⟩:=present J X
 obtain ⟨h,w⟩:=O.desc p (k p) (fun _ _ _ e => by rw [pre,e,pre])
 refine ⟨h,fun B q => ⟨?_⟩⟩
 change k q=_
 obtain ⟨_,a,b,hb,e⟩:=square p q
 have:Epi (K.map (f.map b)):=by
  have:=O.epi _ hb
  have eb:K.map (f.map b)=O.p (J.map b) ≫ inv (O.p (𝟙 _)):=by
   rw [← cancel_mono (O.p (𝟙 (J.obj B))), ← O.pre,Category.comp_id,
    Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rw [eb]; infer_instance
 rw [← cancel_epi (K.map (f.map b)), ← Category.assoc _ (O.p q), ← O.pre,pre, ← e,
  ← pre, ← w,O.pre,Category.assoc]
def lift (η:f ⟶ g):F ⟶ G where
 app X:=(O.lift_app P η X).choose
 naturality X Y a:=by
  obtain ⟨A,p,hp⟩:=present J X
  have:=O.epi _ hp
  rw [← cancel_epi (O.p p), ← Category.assoc, ← O.post,
   ← ((O.lift_app P η Y).choose_spec (p ≫ a)).w,P.post, ← Category.assoc,
   ((O.lift_app P η X).choose_spec p).w,Category.assoc]
lemma lift_sq (η:f ⟶ g) {A X} (p:J.obj A ⟶ X):
  Sq K (O.p p) (P.p p) (η.app A) ((O.lift P η).app X):=
 (O.lift_app P η X).choose_spec p
lemma lift_inv (η:f ≅ g):O.lift P η.hom ≫ P.lift O η.inv=𝟙 _:=by
 ext X
 obtain ⟨_,p,hp⟩:=present J X
 exact ((O.lift_sq _ _ p).comp (P.lift_sq _ _ p)).eq (Sq.id _)
  (Iso.hom_inv_id_app η _) (O.epi _ hp)
def liftIso (η:f ≅ g):F ≅ G where
 hom:=O.lift P η.hom
 inv:=P.lift O η.inv
 hom_inv_id:=O.lift_inv P η
 inv_hom_id:=P.lift_inv O η.symm
end Op
end BSD.SharedCat.Regular
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
namespace Depth
variable {X Y Z:A.C}
variable (d e:Depth A)
lemma naturality (f:X ⟶ Y):d.tr X ≫ f=(f ▷ d.obj) ≫ d.tr Y:=
 (d.transition.naturality f).symm
lemma naturality_assoc (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.tr X ≫ f ≫ BXw=(f ▷ d.obj) ≫ d.tr Y ≫ BXw:=by
 apply BX.Follow.two
 apply naturality <;> assumption
def lift (X:A.C):X ⊗ d.obj ⟶ d.down X:=
 factorThruImageSubobject _
@[simp]
lemma lift_arrow (X:A.C):d.lift X ≫ (d.down X).arrow=d.tr X:=
 imageSubobject_arrow_comp _
@[simp] lemma lift_arrow_assoc (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.lift X ≫ (d.down X).arrow ≫ BXw=d.tr X ≫ BXw:=by
 apply BX.Follow.one
 apply lift_arrow <;> assumption
instance:Epi (d.lift X):=
 inferInstanceAs (Epi (factorThruImageSubobject _))
instance [Bundle X]:Mono (d.tr X):=by unfold tr; infer_instance
instance [Bundle X]:IsIso (d.lift X):=by
 have:Mono (d.lift X):=by
  have:Mono (d.lift X ≫ (d.down X).arrow):=by rw [lift_arrow]; infer_instance
  exact mono_of_mono _ (d.down X).arrow
 exact isIso_of_mono_of_epi _
@[simp]
lemma tr_π (X:A.C):d.tr X ≫ d.π X=0:=by
 rw [← lift_arrow,Category.assoc,cokernel.condition,comp_zero]
@[simp] lemma tr_π_assoc (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.tr X ≫ d.π X ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply tr_π <;> assumption
def desc (f:X ⟶ Y) (h:d.tr X ≫ f=0):d.red X ⟶ Y:=
 cokernel.desc _ f (by rw [← cancel_epi (d.lift X),lift_arrow_assoc,h,comp_zero])
@[simp]
lemma π_desc (f:X ⟶ Y) (h:d.tr X ≫ f=0):
  d.π X ≫ d.desc f h=f:=cokernel.π_desc _ f _
@[simp] lemma π_desc_assoc (f:X ⟶ Y) (h:d.tr X ≫ f=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.π X ≫ d.desc f h ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply π_desc <;> assumption
def redMap (f:X ⟶ Y):d.red X ⟶ d.red Y:=
 d.desc (f ≫ d.π Y) (by rw [naturality_assoc,tr_π,comp_zero])
@[simp]
lemma π_redMap (f:X ⟶ Y):d.π X ≫ d.redMap f=f ≫ d.π Y:=d.π_desc _ _
@[simp] lemma π_redMap_assoc (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.π X ≫ d.redMap f ≫ BXw=f ≫ d.π Y ≫ BXw:=by
 apply BX.Follow.two
 apply π_redMap <;> assumption
@[simp] lemma redMap_id (X:A.C):d.redMap (𝟙 X)=𝟙 _:=by
 rw [← cancel_epi (d.π X)]
 simp
@[simp]
lemma redMap_comp (f:X ⟶ Y) (g:Y ⟶ Z):
  d.redMap (f ≫ g)=d.redMap f ≫ d.redMap g:=by
 rw [← cancel_epi (d.π X)]
 simp
@[simp] lemma redMap_comp_assoc (f:X ⟶ Y) (g:Y ⟶ Z)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redMap (f ≫ g) ≫ BXw=d.redMap f ≫ d.redMap g ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply redMap_comp <;> assumption
@[simp] lemma redMap_add (f g:X ⟶ Y):
  d.redMap (f+g)=d.redMap f+d.redMap g:=by
 rw [← cancel_epi (d.π X)]
 simp
instance (f:X ⟶ Y) [Epi f]:Epi (d.redMap f):=by
 have:Epi (d.π X ≫ d.redMap f):=by rw [π_redMap]; infer_instance
 exact epi_of_epi (d.π X) _
def R:A.C ⥤ A.C where
 obj:=d.red
 map:=d.redMap
instance:d.R.Additive where
 map_add:=d.redMap_add _ _
variable {d e} {c:Depth A}
def inc (h:d≤e) (X:A.C):X ⊗ e.obj ⟶ X ⊗ d.obj:=
 X ◁ e.sub.ofLE d.sub h
@[simp]
lemma inc_tr (h:d≤e) (X:A.C):inc h X ≫ d.tr X=e.tr X:=by
 rw [inc,tr, ← whiskerLeft_comp_assoc,tr]
 congr 2
 exact Subobject.ofLE_arrow h
@[simp] lemma inc_tr_assoc (h:d≤e) (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  inc h X ≫ d.tr X ≫ BXw=e.tr X ≫ BXw:=by
 apply BX.Follow.one
 apply inc_tr <;> assumption
def proj (h:d≤e) (X:A.C):e.red X ⟶ d.red X:=
 e.desc (d.π X) (by rw [← inc_tr h X,Category.assoc,tr_π,comp_zero])
@[simp]
lemma π_proj (h:d≤e) (X:A.C):e.π X ≫ proj h X=d.π X:=
 e.π_desc _ _
@[simp] lemma π_proj_assoc (h:d≤e) (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  e.π X ≫ proj h X ≫ BXw=d.π X ≫ BXw:=by
 apply BX.Follow.one
 apply π_proj <;> assumption
instance (h:d≤e):Epi (proj h X):=by
 have:Epi (e.π X ≫ proj h X):=by rw [π_proj]; infer_instance
 exact epi_of_epi (e.π X) _
@[simp] lemma proj_refl (d:Depth A) (X:A.C):proj (d:=d) le_rfl X=𝟙 _:=by
 rw [← cancel_epi (d.π X)]
 simp
@[simp]
lemma proj_comp (h:c≤d) (h':d≤e) (X:A.C):
  proj h' X ≫ proj h X=proj (h.trans h') X:=by
 rw [← cancel_epi (e.π X)]
 simp
@[simp] lemma proj_comp_assoc (h:c≤d) (h':d≤e) (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  proj h' X ≫ proj h X ≫ BXw=proj (h.trans h') X ≫ BXw:=by
 apply BX.Follow.one
 apply proj_comp <;> assumption
lemma proj_naturality (h:d≤e) (f:X ⟶ Y):
  e.redMap f ≫ proj h Y=proj h X ≫ d.redMap f:=by
 rw [← cancel_epi (e.π X)]
 simp
lemma proj_naturality_assoc (h:d≤e) (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  e.redMap f ≫ proj h Y ≫ BXw=proj h X ≫ d.redMap f ≫ BXw:=by
 apply BX.Follow.two
 apply proj_naturality <;> assumption
variable (d e)
def compIso (X:A.C):
  (X ⊗ d.obj) ⊗ e.obj ≅ X ⊗ (d+e).obj:=
 α_ _ _ _ ≪≫ whiskerLeftIso _ (addIso d e).symm
@[simp]
lemma compIso_hom_tr (X:A.C):
  (compIso d e X).hom ≫ (d+e).tr X =
   e.tr (X ⊗ d.obj) ≫ d.tr X:=by
 unfold compIso tr
 simp only [Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,Category.assoc]
 rw [← whiskerLeft_comp_assoc,addIso_inv_ι,tensorHom_def']
 monoidal
@[simp] lemma compIso_hom_tr_assoc (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  (compIso d e X).hom ≫ (d+e).tr X ≫ BXw=e.tr (X ⊗ d.obj) ≫ d.tr X ≫ BXw:=by
 apply BX.Follow.two
 apply compIso_hom_tr <;> assumption
def band (X:A.C):e.red (X ⊗ d.obj) ⟶ (d+e).red X:=
 e.desc (d.tr X ≫ (d+e).π X)
  (by rw [← compIso_hom_tr_assoc,tr_π,comp_zero])
@[simp]
lemma π_band (X:A.C):
  e.π _ ≫ band d e X=d.tr X ≫ (d+e).π X:=
 e.π_desc _ _
@[simp] lemma π_band_assoc (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  e.π _ ≫ band d e X ≫ BXw=d.tr X ≫ (d+e).π X ≫ BXw:=by
 apply BX.Follow.two
 apply π_band <;> assumption
lemma band_naturality (f:X ⟶ Y):
  e.redMap (f ▷ d.obj) ≫ band d e Y=band d e X ≫ (d+e).redMap f:=by
 rw [← cancel_epi (e.π _)]
 simp [naturality_assoc]
lemma band_naturality_assoc (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  e.redMap (f ▷ d.obj) ≫ band d e Y ≫ BXw=band d e X ≫ (d+e).redMap f ≫ BXw:=by
 apply BX.Follow.two
 apply band_naturality <;> assumption
def spec (S:Cut X):Subobject (d.red X):=
 (sat S).push (d.π X)
end Depth
end BSD.P2.H
end CurveBSD
end
namespace CurveBSD.BSD.H.Row
open Flat
open scoped Classical
variable {J P Q:Type} {A B C D:Shape J}
structure Deck (P:Type) (A:Shape J) where
 env:Shape J
 fmt : ∀ j,Format P (env j)
 code : ∀ j,A j → env j
 inj (j):Function.Injective (code j)
namespace Deck
variable (F:Deck P A)
def agrees (j:J) (p:P) (a a':A j):Prop:=
 (F.fmt j).agrees p (F.code j a) (F.code j a')
lemma refl (j p a):F.agrees j p a a:=(F.fmt j).refl ..
def Inlay (G:Deck P B) (f : ∀ j,A j → B j):Prop:=
 ∀ j p a a',G.agrees j p (f j a) (f j a') ↔ F.agrees j p a a'
lemma inlay_id:F.Inlay F (fun _ a => a):=fun _ _ _ _ => Iff.rfl
section
variable {F} {G:Deck P B} {H:Deck P C}
lemma Inlay.injective {f} (h:F.Inlay G f) (j):Function.Injective (f j):=
 fun _ _ e => F.inj _ <| (F.fmt j).sep <| fun p => (h j p ..).mp (e ▸ G.refl ..)
lemma Inlay.symm {e:Reindex A B} (h:F.Inlay G (fun j => e j)):
  G.Inlay F (fun j => e.symm j):=by
 intro j p b b'
 simpa using (h j p (e.symm j b) (e.symm j b')).symm
end
abbrev full (f : ∀ j,Format P (A j)):Deck P A:=
 ⟨A,f,fun _ a => a,fun _ => Function.injective_id⟩
@[simp] theorem agrees_full (f : ∀ j,Format P (A j)) (j p a a'):
  (full f).agrees j p a a' ↔ (f j).agrees p a a':=Iff.rfl
abbrev leg (p:P) (A:Shape J):Deck P A:=
 full fun j => .leg p (A j)
@[simp] theorem agrees_leg (p:P) (j q a a'):
  (leg p A).agrees j q a a' ↔ (p=q → a=a'):=Iff.rfl
abbrev map (f:P → Q):Deck Q A:=
 ⟨F.env,fun j => (F.fmt j).map f,F.code,F.inj⟩
@[simp] theorem agrees_map (f:P → Q) (j q a a'):
  (F.map f).agrees j q a a' ↔ ∀ p,f p=q → F.agrees j p a a':=Iff.rfl
lemma Inlay.map {F} {G:Deck P B} {f : ∀ j,A j → B j}
  (h:Inlay F G f) (u:P → Q):
  (F.map u).Inlay (G.map u) f:=by intro j p a a'; unfold Inlay at h; simp [h]
private lemma cong {E:Shape J} (M N : ∀ j,Format P (E j)) (c : ∀ j,A j → E j)
  (h) (e : ∀ j,M j=N j):
  (⟨E,M,c,h⟩:Deck P A)=⟨E,N,c,h⟩:=by cases funext e; rfl
@[simp] theorem map_id:F.map id=F:=
 cong _ _ _ _ fun _ => Format.map_id _
@[simp] theorem map_map {R:Type} (f:P → Q) (g:Q → R):
  (F.map f).map g=F.map (fun p => g (f p)):=
 cong _ _ _ _ fun _ => Format.map_map ..
@[simp] theorem map_leg (p:P) (f:P → Q):
  (leg p A).map f=leg (f p) A:=
 cong _ _ _ _ fun _ => Format.map_leg ..
variable (G:Deck P B)
abbrev prod:Deck P (A*B) where
 env:=F.env*G.env
 fmt j:=(F.fmt j).prod (G.fmt j)
 code j x:=(F.code j x.1,G.code j x.2)
 inj j _ _ e:=Prod.ext (F.inj j (congrArg Prod.fst e)) (G.inj j (congrArg Prod.snd e))
@[simp] theorem agrees_prod (j p x y):
  (F.prod G).agrees j p x y ↔ F.agrees j p x.1 y.1∧G.agrees j p x.2 y.2:=Iff.rfl
@[simp] theorem map_prod (f:P → Q):(F.prod G).map f=(F.map f).prod (G.map f):=
 cong _ _ _ _ fun _ => Format.map_prod ..
lemma Inlay.prod {F G} {H:Deck P C} {I:Deck P D}
  {f : ∀ j,A j → C j} {g : ∀ j,B j → D j} (hf:Inlay F H f) (hg:Inlay G I g):
  (F.prod G).Inlay (H.prod I) (fun j x => (f j x.1,g j x.2)):=
 fun _ _ _ _ => and_congr (hf ..) (hg ..)
lemma inlay_assoc (H:Deck P C):
  ((F.prod G).prod H).Inlay (F.prod (G.prod H)) (fun j => Reindex.assoc A B C j):=
 fun _ _ _ _ => and_assoc.symm
lemma inlay_swap:
  (F.prod G).Inlay (G.prod F) (fun j => Reindex.swap A B j):=
 fun _ _ _ _ => and_comm
lemma inlay_unitL (E:Deck P (1:Shape J)):
  (E.prod F).Inlay F (fun j => Reindex.unitL A j):=by
 intro j p a a'
 exact (and_iff_right (show E.agrees j p a.1 a'.1 from E.refl ..)).symm
lemma inlay_unitR (E:Deck P (1:Shape J)):
  (F.prod E).Inlay F (fun j => Reindex.unitR A j):=by
 intro j p a a'
 exact (and_iff_left (show E.agrees j p a.2 a'.2 from E.refl ..)).symm
abbrev subset (f : ∀ j,B j → A j) (hf : ∀ j,Function.Injective (f j)):
  Deck P B:=
 ⟨F.env,F.fmt,fun j b => F.code j (f j b),fun j => (F.inj j).comp (hf j)⟩
lemma inlay_subset (f : ∀ j,B j → A j) (hf):
  (F.subset f hf).Inlay F f:=fun _ _ _ _ => Iff.rfl
def On (j:J) (s:Set P):Prop:=(F.fmt j).On s
lemma On.mono {F:Deck P A} {j s t} (h:F.On j s) (i:s⊆t):
  F.On j t:=Format.On.mono h i
lemma On.map {F:Deck P A} {j s t} (h:F.On j s) {f:P → Q}
  (i:Set.MapsTo f s t):(F.map f).On j t:=
 Format.On.map h i
lemma On.prod {F:Deck P A} {G:Deck P B} {j s} (h:F.On j s) (g:G.On j s):
  (F.prod G).On j s:=Format.On.prod h g
lemma on_leg {p:P} {s} (hp:p∈s) (A:Shape J) (j):
  (leg p A).On j s:=Format.leg_on hp _
end Deck
open Mat
variable {K:Type} [Field K]
namespace Mat
variable {f : ∀ j,A j → C j} {g : ∀ j,B j → D j}
lemma graph_mul_apply (j) (h:Function.Injective (f j))
  {U:Type} (x:Matrix (A j) U K) (a b):
  (graph K f j*x) (f j a) b=x a b:=by simp [graph,Matrix.mul_apply,h.eq_iff]
lemma mul_tr_graph_apply (j) (h:Function.Injective (g j))
  {U:Type} (x:Matrix U (B j) K) (a b):
  (x*(graph K g).tr j) a (g j b)=x a b:=by simp [graph,Matrix.mul_apply,h.eq_iff]
lemma tr_graph_graph (h : ∀ j,Function.Injective (f j)):
  (Mat.mm ((graph K f).tr) (graph K f))=1:=by
 apply Mat.ext; intro j a b
 simp only [mm_apply,tr_graph_mm_apply,one_apply]
 simp [graph,Matrix.one_apply,(h j).eq_iff,@eq_comm _ b a]
lemma in_range_of_ne (j) (x:Mat A B K) {c d}
  (h:((Mat.mm (graph K f) ((Mat.mm x ((graph K g).tr))))) j c d≠0):
  c∈Set.range (f j)∧d∈Set.range (g j):=by
 obtain ⟨a,-,ha⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 obtain ⟨b,-,hb⟩:=Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
 exact ⟨⟨a,by simpa [graph] using left_ne_zero_of_mul ha⟩,
  ⟨b,by simpa [graph] using right_ne_zero_of_mul hb⟩⟩
end Mat
namespace Deck
variable (F:Deck P A) (G:Deck P B)
def pad (x:Mat A B K):Mat F.env G.env K:=
 (Mat.mm (graph K F.code) ((Mat.mm x ((graph K G.code).tr))))
@[simp] theorem pad_apply (x:Mat A B K) (j a b):
  F.pad G x j (F.code j a) (G.code j b)=x j a b:=by
 rw [pad,mm_apply,graph_mul_apply _ (F.inj j),mm_apply,mul_tr_graph_apply _ (G.inj j)]
lemma pad_support {x:Mat A B K} {j a b} (h:F.pad G x j a b≠0):
  a∈Set.range (F.code j)∧b∈Set.range (G.code j):=Mat.in_range_of_ne _ _ h
@[simp] theorem pad_zero:F.pad G (0:Mat A B K)=0:=by simp [pad]
@[simp] theorem pad_add (x y:Mat A B K):
  F.pad G (x+y)=F.pad G x+F.pad G y:=by simp [pad]
@[simp] theorem pad_tr (x:Mat A B K):
  G.pad F x.tr=(F.pad G x).tr:=by simp [pad]
@[simp] theorem pad_smul (r) (x:Mat A B K):
  F.pad G ((r:J → K)•x)=r•F.pad G x:=by simp [pad]
lemma pad_mm (H:Deck P C) (x:Mat A B K) (y:Mat B C K):
  F.pad H ((Mat.mm x y))=(Mat.mm (F.pad G x) (G.pad H y)):=by
 simp only [pad,mm_assoc]
 rw [← mm_assoc (graph K G.code).tr,tr_graph_graph G.inj,one_mm]
lemma pad_kron (H:Deck P C) (I:Deck P D) (x:Mat A B K) (y:Mat C D K):
  (F.prod H).pad (G.prod I) ((Mat.kron x y))=(Mat.kron (F.pad G x) (H.pad I y)):=by
 unfold pad
 rw [← kron_mm, ← kron_mm, ← tr_kron,kron_graph,kron_graph]
lemma pad_full (f : ∀ j,Format P (A j)) (g : ∀ j,Format P (B j)) (x:Mat A B K):
  (full f).pad (full g) x=x:=by apply Mat.ext; intro j a b; exact pad_apply ..
abbrev tensor (x:Mat A B K) (j:J):Ten P K:=
 .of ((F.fmt j).prod (G.fmt j)) fun a => F.pad G x j a.1 a.2
def cost (p:J → TF P K) (x:Mat A B K) (j:J):WithBot ℝ:=
 p j (F.tensor G x j)
section
variable (p:J → TF P K)
@[simp] theorem cost_eq_bot (x:Mat A B K) (j):
  F.cost G p x j=⊥ ↔ x j=0:=by
 rw [cost,(p j).eq_bot_iff,Ten.NZ,not_not]
 constructor
 · intro e
   ext a b
   rw [← F.pad_apply G x j a b]
   exact congrFun e (F.code j a,G.code j b)
 · intro e
   funext i
   change F.pad G x j i.1 i.2=0
   simp [pad,e]
@[simp] theorem cost_zero (j):
  F.cost G p 0 j=⊥:=by simp
lemma cost_tr (x:Mat A B K):
  G.cost F p x.tr=F.cost G p x:=by
 funext j
 apply (p j).iso
 refine { toEquiv:=Equiv.prodComm .., agrees_iff:=and_comm,val_eq := ?_ }
 intro i
 change F.pad G x j i.2 i.1=G.pad F x.tr j i.1 i.2
 rw [pad_tr]; rfl
lemma cost_kron (H:Deck P C) (I:Deck P D) (x:Mat A B K) (y:Mat C D K):
    (F.prod H).cost (G.prod I) p ((Mat.kron x y))=F.cost G p x+H.cost I p y:=by
  funext j
  rw [Pi.add_apply,cost,cost,cost, ← TF.mul]
  apply (p j).iso
  refine { toFun:=fun i => ((i.1.1,i.2.1),(i.1.2,i.2.2))
           invFun:=fun i => ((i.1.1,i.2.1),(i.1.2,i.2.2))
           agrees_iff:=and_and_and_comm
           val_eq := ?_ }
  intro i
  unfold tensor; rw [pad_kron]; rfl
lemma cost_smul (r:J → K) (x:Mat A B K) (j):
  F.cost G p (r•x) j=(p j).logVal (r j)+F.cost G p x j:=by
 rw [cost,cost,← TF.apply_smul]
 unfold tensor
 rw [pad_smul]
 rfl
lemma tensor_map (u:P → Q) (x:Mat A B K) (j):
  (F.map u).tensor (G.map u) x j=(F.tensor G x j).push u:=
 Ten.of_fmt_eq (Format.map_prod ..).symm _
private lemma same_charge (p':TF P K) (t u:Ten P K) (r:t.I → u.I → Prop)
  (h:Match (t.fmt.layout 0) (fun _:Unit => t.val)
   (u.fmt.layout 0) (fun _ => u.val) r):
  p' t=p' u:=by
 have e:=congrArg (fun a => Factor.price a p') (Factor.of_eq.mpr ⟨_,h⟩)
 simp [Factor.price_of,TF.price_eq_eval,finsum_eq_sum_of_fintype] at e
 exact e
variable {F G}
lemma cost_inlay {f} {H:Deck P C} (hf:F.Inlay H f)
  {g} {I:Deck P D} (hg:G.Inlay I g) (x:Mat A B K):
  H.cost I p ((Mat.mm (graph K f) ((Mat.mm x ((graph K g).tr)))))=F.cost G p x:=by
 funext j
 symm
 apply same_charge _ _ _ (fun i i' => ∃ a b,i=(F.code j a,G.code j b) ∧
  i'=(H.code j (f j a),I.code j (g j b)))
 constructor
 · rintro _ ⟨i,k⟩ h
   obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩:=F.pad_support G (a:=i) (b:=k) h
   exact ⟨_,a,b,rfl,rfl⟩
 · rintro _ ⟨i,k⟩ h
   obtain ⟨⟨c,rfl⟩,⟨d,rfl⟩⟩:=H.pad_support I (a:=i) (b:=k) h
   change H.pad I _ _ _ _≠0 at h
   rw [pad_apply] at h
   obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩:=in_range_of_ne j x h
   exact ⟨_,a,b,rfl,rfl⟩
 · rintro _ _ _ _ ⟨_,_,rfl,rfl⟩ ⟨_,_,rfl,rfl⟩ _
   exact and_congr (hf ..).symm (hg ..).symm
 · intros; rfl
 · rintro _ _ ⟨a,b,rfl,rfl⟩ _
   change F.pad G x _ _ _=H.pad I _ _ _ _
   rw [pad_apply,pad_apply,mm_apply,graph_mul_apply _ (hf.injective j),
    mm_apply,mul_tr_graph_apply _ (hg.injective j)]
lemma cost_inlay_left {f} {H:Deck P C} (hf:F.Inlay H f)
  (G:Deck P B) (x:Mat A B K):
  H.cost G p ((Mat.mm (graph K f) x))=F.cost G p x:=by
 simpa using cost_inlay p hf G.inlay_id x
end
private lemma stitch {I L M:Type} [Fintype I] [Fintype L] [Fintype M]
  (f:Format P I) (g:Format P L) (h:Format P M)
  (p:TF P K) (x:Matrix I L K) (y:Matrix L M K):
  p.on (f.prod h) (fun z => (x*y) z.1 z.2) ≤
   p.on (f.prod g) (fun z => x z.1 z.2)+p.on (g.prod h) (fun z => y z.1 z.2):=by
 let src:=(f.prod g).prod (g.prod h)
 let tgt:=f.prod h
 let k:Ker (Box.of src) (Box.of tgt) K:=
  { val:=fun z w =>
     if (z.1.1,z.1.2,z.2.2)=(w.1,z.2.1,w.2) then 1 else 0
    sep:=Format.Sep.delta (F:=src.prod tgt) (G:=f.prod (g.prod h))
     (fun a => (a.1.1.1,a.1.1.2,a.1.2.2)) (fun a => (a.2.1,a.1.2.1,a.2.2))
     (fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩)
     (fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩) }
 let u (z:(I×L)×(L×M)):=x z.1.1 z.1.2*y z.2.1 z.2.2
 have e:(fun z:I×M => (x*y) z.1 z.2)=k.act u:=by
  funext z
  change (x*y) _ _ = ∑ᶠ w:(I×L)×(L×M),_
  simp [k,u,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,ite_and,
   Matrix.mul_apply]
 rw [e]
 unfold TF.on
 rw [← TF.mul]
 apply p.act_le k
 intro i j
 simp only [k]
 split <;> simp
lemma cost_mm (H:Deck P C) (p:J → TF P K) (x:Mat A B K) (y:Mat B C K):
  F.cost H p ((Mat.mm x y))≤F.cost G p x+G.cost H p y:=by
 intro j
 rw [Pi.add_apply,cost,cost,cost]
 unfold tensor
 rw [F.pad_mm G,mm_apply]
 exact stitch ..
private lemma on_nonpos {I:Type} [Finite I] (f:Format P I) (p:TF P K)
  (x:I → K) (hx:f.Sep x) (h : ∀ i,p.logVal (x i)≤0):
  p.on f x≤0:=by
 let k:Ker (Box.unit P) (Box.of f) K:=⟨fun _ => x,hx.snd⟩
 have e:x=k.act (fun _ => 1):=by
  funext i
  change _ = ∑ᶠ _:Unit,1*x _
  simp [finsum_eq_sum_of_fintype]
 rw [e, ← p.apply_one]
 exact p.act_le _ (fun _ i => h i) _
lemma cost_full_one (f : ∀ j,Format P (A j)) (p:J → TF P K):
  (full f).cost (full f) p 1≤0:=by
 intro j
 rw [cost]
 unfold tensor
 rw [pad_full,Mat.one_apply]
 apply on_nonpos
 · exact Format.Sep.delta (F:=(f j).prod (f j)) _ _
    Format.morph_fst Format.morph_snd
 · intro i
   rw [Matrix.one_apply]
   split <;> simp
end Deck
end CurveBSD.BSD.H.Row
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J P K:Type} [Field K] {A B C D:Shape J}
 {F:Deck P A} {G:Deck P B} {H:Deck P C} {I:Deck P D}
structure Market (J P K:Type) [Field K] where
 u:Ultrafilter J
 p:J → TF P K
namespace Market
variable (m:Market J P K)
def scalar (r:J → K) (j:J):=(m.p j).logVal (r j)
def Small (r:J → K):Prop:=Cheap m.u (m.scalar r)
def Pays (r:J → K) (n:J → ℝ):Prop:=
 ∀ j,m.scalar r j = ↑(n j)
def Free (F:Deck P A) (G:Deck P B) (x:Mat A B K):Prop:=
 Cheap m.u (F.cost G m.p x)
def Plain (F:Deck P A):Prop:=m.Free F F 1
def w (d:ℝ) (s:J → ℝ) (F:Deck P A) (G:Deck P B) (x:Mat A B K):=
 weight m.u d s (F.cost G m.p x)
@[simp] theorem scalar_one:m.scalar 1=0:=funext fun _ => LogVal.map_one _
@[simp] theorem scalar_mul (r r'):
  m.scalar (r*r')=m.scalar r+m.scalar r':=funext fun _ => LogVal.map_mul ..
private lemma val_neg_one (v:LogVal K):v (-1)=0:=by
 have e:v (-1)+v (-1)=0:=by rw [← v.map_mul]; simp
 generalize v (-1)=z at *
 induction z with
 | bot => simp at e
 | coe a =>
   rw [← WithBot.coe_add, ← WithBot.coe_zero,WithBot.coe_eq_coe] at e
   rw [show a=0 by linarith,WithBot.coe_zero]
@[simp] theorem scalar_neg (r):m.scalar (-r)=m.scalar r:=by
 rw [← neg_one_mul,scalar_mul,show m.scalar (-1)=0 from
  funext fun _ => val_neg_one _,zero_add]
lemma pays_one:m.Pays 1 0:=fun j => by simp
lemma small_one:m.Small 1:=by rw [Small,scalar_one]; exact .zero
variable {m} {r r':J → K} {s t:J → ℝ} {d:ℝ}
lemma Pays.mul (h:m.Pays r s) (g:m.Pays r' t):
  m.Pays (r*r') (s+t):=fun j => by
 rw [scalar_mul,Pi.add_apply,h,g,Pi.add_apply,WithBot.coe_add]
lemma Pays.ne_zero (h:m.Pays r s) (j):r j≠0:=by
 intro he
 have:=h j
 simp [scalar,he] at this
lemma Pays.inv (h:m.Pays r s):m.Pays r⁻¹ (-s):=by
 intro j
 refine WithBot.add_left_cancel (x:=↑(s j)) WithBot.coe_ne_bot ?_
 rw [← WithBot.coe_add,Pi.neg_apply,add_neg_cancel,← h j]
 simp [scalar,← LogVal.map_mul,h.ne_zero]
lemma Pays.inv_mul (h:m.Pays r s):r⁻¹*r=1:=
 funext fun j => inv_mul_cancel₀ (h.ne_zero j)
lemma Pays.mul_inv (h:m.Pays r s):r*r⁻¹=1:=
 (mul_comm ..).trans h.inv_mul
lemma Pays.neg (h:m.Pays r s):m.Pays (-r) s:=
 fun _ => by rw [scalar_neg,h]
lemma Pays.small (h:m.Pays r s) (g:s≤0):m.Small r:=
 Cheap.zero.mono fun j => by rw [h,Pi.zero_apply,← WithBot.coe_zero,WithBot.coe_le_coe]; exact g j
lemma Small.neg (h:m.Small r):m.Small (-r):=by rw [Small,scalar_neg]; exact h
variable (m F G)
@[simp] theorem w_zero:m.w d s F G 0=0:=by
 rw [w,show _=_ from funext (F.cost_zero G m.p),weight_bot]
lemma free_zero:m.Free F G 0:=
 show m.w 1 0 F G 0≤1 by simp
lemma w_tr (x:Mat A B K):m.w d s G F x.tr=m.w d s F G x:=by
 rw [w,w,Deck.cost_tr]
lemma w_rpow (hd:0<d) {e} (he:0<e) (x):
  m.w d s F G x^(d/e)=m.w e s F G x:=weight_rpow hd he
variable {m F G} {x:Mat A B K}
lemma Free.tr (hx:m.Free F G x):m.Free G F x.tr:=by
 rw [Free,Deck.cost_tr]; exact hx
lemma Free.mm (hx:m.Free F G x) {y} (hy:m.Free G H y):
  m.Free F H ((Mat.mm x y)):=
 (Cheap.add hx hy).mono (F.cost_mm G _ _ _ _)
lemma Free.left (hx:m.Free F G x) (hd:0<d) (H:Deck P C) (y):
  m.w d s F H ((Mat.mm x y)) ≤ m.w d s G H y :=
 (weight_mono hd.le (F.cost_mm G _ _ _ _)).trans (Cheap.add_left hx hd)
lemma Free.right (hx:m.Free F G x) (hd:0<d) (H:Deck P C) (y):
  m.w d s H G ((Mat.mm y x)) ≤ m.w d s H F y :=
 (weight_mono hd.le (H.cost_mm F _ _ _ _)).trans (Cheap.add_right hx hd)
lemma w_mm (hd:0<d) (hx:m.w d s F G x ≠ ∞)
  {y} (hy:m.w d t G H y ≠ ∞):
  m.w d (s+t) F H (Mat.mm x y)≤m.w d s F G x*m.w d t G H y:=
 (weight_mono hd.le (F.cost_mm G _ _ _ _)).trans (weight_add_finite hx hy).le
lemma Free.kron (hx:m.Free F G x) {y} (hy:m.Free H I y):
  m.Free (F.prod H) (G.prod I) ((Mat.kron x y)):=by
 rw [Free,Deck.cost_kron]; exact Cheap.add hx hy
lemma w_kron (hx:m.w d s F G x ≠ ∞) {y} (hy:m.w d t H I y ≠ ∞):
  m.w d (s+t) (F.prod H) (G.prod I) (Mat.kron x y) =
   m.w d s F G x*m.w d t H I y:=by
 rw [w,Deck.cost_kron]; exact weight_add_finite hx hy
lemma Plain.prod (hf:m.Plain F) (hg:m.Plain G):m.Plain (F.prod G):=by
 rw [Plain,← kron_one]; exact Free.kron hf hg
lemma plain_full (m:Market J P K) (f : ∀ j,Format P (A j)):m.Plain (.full f):=
 Cheap.zero.mono (Deck.cost_full_one f m.p)
lemma Plain.id (hf:m.Plain F):m.Free F F 1:=hf
lemma plain_leg (m:Market J P K) (p) (A:Shape J):
  m.Plain (.leg p A):=m.plain_full _
lemma Plain.inlay (hf:m.Plain F) {g} (hg:F.Inlay G g):
  m.Free G F (graph K g):=by
 rw [Free, ← mm_one (graph K g),Deck.cost_inlay_left m.p hg]; exact hf
lemma Plain.of_reindex (hf:m.Plain F) (e:Reindex A B) (he:F.Inlay G (fun j => e j)):
  m.Plain G:=by
 have h:m.Free G F (e.mat K):=hf.inlay he
 simpa [Plain] using h.mm h.tr
lemma cost_smul (m:Market J P K) (F:Deck P A) (G:Deck P B) (r:J → K) (x):
  F.cost G m.p (r•x)=m.scalar r+F.cost G m.p x:=
 funext fun j => F.cost_smul G m.p r x j
lemma Free.smul (hx:m.Free F G x) (hr:m.Small r):m.Free F G (r•x):=by
 rw [Free,m.cost_smul]; exact Cheap.add hr hx
lemma Free.neg (hx:m.Free F G x):m.Free F G (-x):=by
 simpa using hx.smul m.small_one.neg
variable (F G x) in
lemma Pays.w_smul (h:m.Pays r t):
  m.w d (t+s) F G (r•x)=m.w d s F G x:=by
 rw [w,m.cost_smul,funext h]; exact weight_add_real _
variable (F G x) in
lemma Pays.w_smul_const {c} (h:m.Pays r (fun _ => c)):
  m.w d s F G (r•x)=fire d (↑c)*m.w d s F G x:=by
 rw [w,m.cost_smul,funext h]; exact weight_add_const _
@[simp] theorem w_neg:
  m.w d s F G (-x)=m.w d s F G x:=by
 simpa using m.pays_one.neg.w_smul (d:=d) (s:=s) F G x
lemma cost_local {q:P} {j} (hf:F.On j {q}) (hg:G.On j {q}) {z}
  (h : ∀ a b,(m.p j).logVal (x j a b)≤z):
  F.cost G m.p x j≤z:=by
 have h' (i):(m.p j).logVal ((F.tensor G x j).val i)≤z:=by
  rcases i with ⟨i,k⟩
  change (m.p j).logVal (F.pad G x j i k)≤z
  by_cases e:F.pad G x j i k=0
  · simp [e]
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩:=F.pad_support G e
  rw [Deck.pad_apply]; exact h ..
 have ht:(F.tensor G x j).On {q}:=by
  unfold Box.On
  rw [Finset.coe_singleton]
  exact hf.prod hg
 simpa [Deck.cost] using (m.p j).entry_bound _ ht h'
lemma free_local {q:P} (hf : ∀ j,F.On j {q}) (hg : ∀ j,G.On j {q})
  (h : ∀ᶠ j in m.u, ∀ a b,(m.p j).logVal (x j a b)≤0):
  m.Free F G x:=
 Cheap.zero.mono' (h.mono fun _ hj => cost_local (hf _) (hg _) hj)
lemma free_leg (q:P) (h : ∀ᶠ j in m.u, ∀ a b,(m.p j).logVal (x j a b)≤0):
  m.Free (.leg q A) (.leg q B) x:=
 free_local (Deck.on_leg (Set.mem_singleton _) _) (Deck.on_leg (Set.mem_singleton _) _) h
section
variable {y:Mat A B K}
def Band (m:Market J P K) (F:Deck P A) (G:Deck P B) (d:ℝ):Prop:=
 ∃ T:J → Finset P,(∀ᶠ j in m.u,F.On j (T j)∧G.On j (T j)) ∧
  Tendsto (fun j => (m.p j).width (T j)) m.u (𝓝 d)
private lemma sumControl (j) (T:Finset P) (hf:F.On j T) (hg:G.On j T):
  F.cost G m.p (x+y) j≤lse ((m.p j).width T)
   (cond · (F.cost G m.p x j) (F.cost G m.p y j)):=by
 rw [Deck.cost]
 unfold Deck.tensor
 rw [Deck.pad_add]
 exact (m.p j).add_le_lse (b:=(F.tensor G x j).toBox) (hf.prod hg)
  (F.tensor G x j).val (F.tensor G y j).val
lemma Band.add_le (h:m.Band F G d) (hd:0<d) (x y):
  m.w d s F G (x+y) ≤ m.w d s F G x + m.w d s F G y := by
 obtain ⟨T,on,lim⟩:=h
 unfold w
 rw [← weight_lse_bool hd lim]
 exact weight_mono' hd.le <| on.mono fun j hj => sumControl j (T j) hj.1 hj.2
lemma Band.free_add (h:m.Band F G 0) (hx:m.Free F G x) (hy:m.Free F G y):
  m.Free F G (x+y):=by
 obtain ⟨T,on,lim⟩:=h
 have he:Tendsto (fun j => (m.p j).width (T j)*Real.log (Nat.card Bool))
   m.u (𝓝 0):=by simpa using lim.mul_const (Real.log (Nat.card Bool))
 refine ((Cheap.sup hx hy).add (Cheap.of_zero he)).mono' <| on.mono fun j hj => ?_
 exact (sumControl j (T j) hj.1 hj.2).trans <|
  lse_le ((m.p j).width_nonneg _) fun
  | true => le_max_left ..
  | false => le_max_right ..
end
end Market
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.P2.Score
open Set Filter Topology SharedCat
section Compl
variable {L:Type*} [CompleteLattice L] [HasGap L]
variable {ι:Type*}
lemma isCompl_iSup_iInf {x y:ι → L}
  (hx:Directed (· ≤ ·) x) (hy:Directed (· ≥ ·) y)
  (hc : ∀ i,IsCompl (x i) (y i)):IsCompl (⨆ i,x i) (⨅ i,y i):=by
 obtain ⟨_,_,_⟩:=gap L
 constructor
 · rw [disjoint_iff,inf_comm,LengthLattice.inf_iSup _ hx]
   exact bot_unique (iSup_le fun i => (hc i).disjoint inf_le_right
    (inf_le_left.trans (iInf_le y i)))
 · rw [codisjoint_iff,LengthLattice.sup_iInf _ hy]
   exact top_unique (le_iInf fun i => (hc i).codisjoint
    ((le_iSup x i).trans le_sup_left) le_sup_right)
lemma isCompl_extend {x y u v:L} (hu:IsCompl x u) (hv:IsCompl y v)
  (h:x≤y):IsCompl x (y⊓u⊔v):=by
 obtain ⟨_,_,_⟩:=gap L
 constructor
 · have hb:y⊓(y⊓u⊔v)≤u:=by
    rw [sup_comm, ← inf_sup_assoc_of_le v inf_le_left,hv.inf_eq_bot,bot_sup_eq]
    exact inf_le_right
   exact fun _ hx hz => hu.disjoint hx ((le_inf (hx.trans h) hz).trans hb)
 · rw [codisjoint_iff, ← sup_assoc,sup_comm x,inf_sup_assoc_of_le _ h,
     hu.symm.sup_eq_top,inf_top_eq,hv.sup_eq_top]
lemma exists_compl_between {x y z u v:L} (hu:IsCompl x u) (hv:IsCompl y v)
  (h:v≤u) (hx:x≤z) (hy:z≤y) (hz:IsComplemented z):
  ∃ w,IsCompl z w∧v≤w∧w≤u:=by
 obtain ⟨w,hw⟩:=hz
 exact ⟨(x⊔(y⊓w⊔v))⊓u,
  (isCompl_extend (isCompl_extend hw hv hy).dual hu.dual hx).dual,
  le_inf (le_sup_of_le_right le_sup_right) h,inf_le_right⟩
private lemma isCompl_sup_inf {x y:ι → L}
  (hc : ∀ i,IsCompl (x i) (y i))
  (hr : ∀ i j,(x i≤x j∧y j≤y i)∨(x j≤x i∧y i≤y j)):
  IsCompl (⨆ i,x i) (⨅ i,y i):=
 isCompl_iSup_iInf
  (fun i j => (hr i j).elim (fun h => ⟨j,h.1,le_rfl⟩) (fun h => ⟨i,le_rfl,h.1⟩))
  (fun i j => (hr i j).elim (fun h => ⟨j,h.2,le_rfl⟩) (fun h => ⟨i,le_rfl,h.2⟩))
  hc
private lemma isCompl_inf_sup {x y:ι → L}
  (hc : ∀ i,IsCompl (x i) (y i))
  (hr : ∀ i j,(x i≤x j∧y j≤y i)∨(x j≤x i∧y i≤y j)):
  IsCompl (⨅ i,x i) (⨆ i,y i):=
 (isCompl_sup_inf (fun i => (hc i).dual) (fun i j => (hr i j).symm)).dual
lemma exists_antitone_compl [LinearOrder ι] {x:ι → L} (hx:Monotone x)
  (hc : ∀ i,IsComplemented (x i)):
  ∃ y:ι → L,Antitone y ∧ ∀ i,IsCompl (x i) (y i):=by
 let A:={p:ι×L // IsCompl (x p.1) p.2}
 let r:A → A → Prop:=fun a b => a.val.1≤b.val.1∧b.val.2≤a.val.2
 have:Std.Refl r:=⟨fun _ => ⟨le_rfl,le_rfl⟩⟩
 obtain ⟨s,⟨hs,hm⟩,-⟩:=(IsChain.empty (r:=r)).exists_maxChain
 have anti {a b} (ha:a∈s) (hb:b∈s) (lt:a.val.1<b.val.1):
   b.val.2≤a.val.2:=
  ((hs.total ha hb).resolve_right (fun h => lt.not_ge h.1)).2
 suffices he : ∀ i, ∃ y, ∃ (h:IsCompl (x i) y),(⟨(i,y),h⟩:A)∈s by
  let y i:=(he i).choose
  exact ⟨y,fun i j le => by
   rcases le.eq_or_lt with rfl | lt
   · exact le_rfl
   · exact anti (he i).choose_spec.choose_spec (he j).choose_spec.choose_spec lt,
   fun i => (he i).choose_spec.choose⟩
 intro i
 let I := {a : A // a ∈ s ∧ a.val.1 < i}
 let J:={a:A // a∈s∧i≤a.val.1}
 have hf {a b} (ha:a∈s) (hb:b∈s):
   (x a.val.1≤x b.val.1∧b.val.2≤a.val.2) ∨
   (x b.val.1≤x a.val.1∧a.val.2≤b.val.2):=
  (hs.total ha hb).imp (fun h => ⟨hx h.1,h.2⟩) (fun h => ⟨hx h.1,h.2⟩)
 have hI:=isCompl_sup_inf (fun a:I => a.val.property)
  (fun a b => hf a.property.1 b.property.1)
 have hJ:=isCompl_inf_sup (fun a:J => a.val.property)
  (fun a b => hf a.property.1 b.property.1)
 obtain ⟨w,hw,hj,hi⟩:=exists_compl_between hI hJ
  (iSup_le fun b => le_iInf fun a => anti a.property.1 b.property.1
   (a.property.2.trans_le b.property.2))
  (iSup_le fun a => hx a.property.2.le)
  (le_iInf fun b => hx b.property.2) (hc i)
 let z:A:=⟨(i,w),hw⟩
 have hmz:IsChain r (insert z s):=by
  apply hs.insert
  intro a ha _
  rcases lt_or_ge a.val.1 i with lt | le
  · exact Or.inr ⟨lt.le,(le_iInf_iff.mp hi ⟨a,ha,lt⟩)⟩
  · exact Or.inl ⟨le,(iSup_le_iff.mp hj ⟨a,ha,le⟩)⟩
 exact ⟨w,hw,(hm hmz (subset_insert z s)).ge (mem_insert _ _)⟩
end Compl
variable {L:Type*} [CompleteLattice L] [HasGap L]
lemma add_eq_zero_iff (f g:Score L):
  f+g=0 ↔ ∀ a,IsCompl (f.strict a) (g.level (-a)):=by
 constructor
 · intro h a
   constructor
   · have hi:=inf_strict_left_le (f:=f) (g:=g) (show 0≤a + -a by simp)
     rw [h,strict_zero,ite_eq_right (lt_irrefl _)] at hi
     exact disjoint_iff.mpr (bot_unique hi)
   · obtain ⟨_,_,_⟩:=gap L
     rw [codisjoint_iff,g.left (-a),iInf_subtype']
     rw [LengthLattice.sup_iInf]
     · refine top_unique (le_iInf fun b => ?_)
       have hb:a < -b.val:=by linarith [b.property]
       have hi:=level_add_le_sup (f:=f) (g:=g) (show -b.val+b.val≤0 by simp)
       rw [h,level_zero,ite_eq_left le_rfl] at hi
       exact hi.trans (sup_le_sup (f.level_le_strict hb) le_rfl)
     · exact Antitone.directed_ge fun _ _ le => g.antitone le
 · intro h
   rw [add_eq_iff']
   intro a b
   rw [level_zero]
   split
   · exact ⟨le_top,(h a).codisjoint
      ((f.strict_le_level _).trans le_sup_left)
      ((g.antitone (by linarith)).trans le_sup_right)⟩
   · have hi:=h (-b)
     rw [neg_neg] at hi
     exact ⟨hi.disjoint (inf_le_left.trans (f.level_le_strict (by linarith))) inf_le_right,
      bot_le⟩
def HasOpp (f:Score L):Prop := ∃ g:Score L,f+g=0
lemma HasOpp.strict {f:Score L} (h:f.HasOpp) (a:ℝ):
  IsComplemented (f.strict a):=by
 obtain ⟨g,hg⟩:=h
 exact ⟨_,(add_eq_zero_iff f g).mp hg a⟩
lemma HasOpp.level {f:Score L} (h:f.HasOpp) (a:ℝ):
  IsComplemented (f.level a):=by
 obtain ⟨g,hg⟩:=h
 have hi:=(add_eq_zero_iff g f).mp (by rw [add_comm,hg]) (-a)
 rw [neg_neg] at hi
 exact ⟨_,hi.symm⟩
lemma HasOpp.op {f:Score L} (h:f.HasOpp):f.op.HasOpp:=by
 obtain ⟨g,hg⟩:=h
 exact ⟨g.op,by rw [← op_add,hg,op_zero]⟩
lemma hasOpp_iff_level (f:Score L):
  f.HasOpp ↔ ∀ a,IsComplemented (f.level a):=by
 refine ⟨HasOpp.level,fun h => ?_⟩
 let x (b:ℝ):=f.level (-b)
 have hx:Monotone x:=fun _ _ le => f.antitone (neg_le_neg le)
 obtain ⟨y,hy,hc⟩:=exists_antitone_compl hx (fun _ => h _)
 have he : ⨆ b,y b=⊤:=by
  have h:=(isCompl_iSup_iInf hy.directed_le hx.directed_ge (fun b => (hc b).symm)).sup_eq_top
  rwa [show (⨅ b,x b)=⊥ from (neg_surjective.iInf_comp _).trans f.separates,
   sup_bot_eq] at h
 have hs : ⨅ b,y b=⊥:=by
  have h:=(isCompl_iSup_iInf hx.directed_le hy.directed_ge hc).inf_eq_bot
  rwa [show (⨆ b,x b)=⊤ from (neg_surjective.iSup_comp _).trans f.exhaustive,
   top_inf_eq] at h
 refine ⟨ofAnti y hy he hs,(add_eq_zero_iff _ _).mpr (fun a => ?_)⟩
 have hx':f.strict a = ⨆ b < -a,x b:=by
  refine le_antisymm (iSup₂_le fun c ha => ?_) (iSup₂_le fun b hb =>
   f.level_le_strict (by linarith))
  exact le_iSup₂_of_le (-c) (neg_lt_neg ha) (by simp [x])
 change IsCompl _ (⨅ b < -a,y b)
 rw [hx',iSup_subtype',iInf_subtype']
 exact isCompl_iSup_iInf
  (Monotone.directed_le fun _ _ le => hx le)
  (Antitone.directed_ge fun _ _ le => hy le)
  (fun _ => hc _)
@[simp] lemma hasOpp_op (f:Score L):f.op.HasOpp ↔ f.HasOpp:=by
 refine ⟨fun h => ?_,HasOpp.op⟩
 have k:=h.op
 rw [op_op] at k
 exact k
lemma hasOpp_iff_strict (f:Score L):
  f.HasOpp ↔ ∀ a,IsComplemented (f.strict a):=by
 refine ⟨HasOpp.strict,fun h => (hasOpp_op _).mp ((hasOpp_iff_level _).mpr (fun a => ?_))⟩
 obtain ⟨x,hx⟩:=h (-a)
 exact ⟨_,hx.dual⟩
def bridge (f g:Score L) (a:ℝ):Score L:=g⊓(f⊔const a)
variable {f g:Score L}
lemma le_bridge (h:f≤g) (a):f≤bridge f g a:=
 le_inf h le_sup_left
lemma bridge_le (f g:Score L) (a):bridge f g a≤g:=inf_le_left
lemma bridge_mono (f g:Score L):Monotone (bridge f g):=
 fun _ _ h => inf_le_inf le_rfl (sup_le_sup le_rfl (const_mono h))
lemma bridge_left (h:f≤g) {a} (ha:const a≤f):
  bridge f g a=f:=by
 rw [bridge,sup_eq_left.mpr ha,inf_eq_right.mpr h]
lemma bridge_right (f:Score L) {a} (ha:g≤const a):
  bridge f g a=g:=
 inf_eq_left.mpr (ha.trans le_sup_right)
lemma bridge_level (h:f≤g) (a s):
  (bridge f g a).level s=if s≤a then g.level s else f.level s:=by
 simp only [bridge,level_inf,level_sup,level_const]
 split
 · simp
 · rw [sup_bot_eq,inf_eq_right.mpr (h s)]
lemma exists_add_bridge (hf:f.HasOpp) (h:f≤g)
  {a b:ℝ} (hab:a≤b) (hg:f.strict a≤g.level b):
  ∃ p:Score L,0≤p∧p≤const (b-a)∧bridge f g a+p=bridge f g b:=by
 obtain ⟨_,_,_⟩:=gap L
 obtain ⟨q,hq⟩:=hf
 let p:=const 0⊔((g.shift (-a)⊓q.shift b)⊓const (b-a))
 have hp:const 0≤p:=le_sup_left
 have hp':p≤const (b-a):=
  sup_le (const_mono (sub_nonneg.mpr hab)) inf_le_right
 refine ⟨p,hp,hp',add_eq_iff'.mpr ?_⟩
 intro s t
 rcases le_or_gt t 0 with ht | ht
 · have he:p.level t=⊤:=top_unique <| by simpa [ht] using hp t
   rw [he,sup_top_eq,inf_top_eq]
   exact ⟨((bridge_mono f g hab) s).trans ((bridge f g b).antitone (by linarith)),le_top⟩
 have he:p.level t=if t≤b-a then g.level (t+a)⊓q.level (t-b) else ⊥:=by
  simp only [p,level_sup,level_inf,level_shift,level_const,ite_eq_right ht.not_ge,
   sub_neg_eq_add,bot_sup_eq]
  split <;> simp
 rw [bridge_level h]
 rcases le_or_gt s a with hs | hs
 · rw [ite_eq_left hs]
   refine ⟨?_,((bridge_le f g b _).trans (g.antitone (by linarith))).trans le_sup_left⟩
   rw [he]
   split
   · rw [bridge_level h,ite_eq_left (by linarith:s+t≤b)]
     exact inf_le_right.trans (inf_le_left.trans (g.antitone (by linarith)))
   · exact inf_le_right.trans bot_le
 rw [ite_eq_right hs.not_ge,bridge_level h,he]
 have hc:IsCompl (f.strict (b-t)) (q.level (t-b)):=by
  simpa using (add_eq_zero_iff f q).mp hq (b-t)
 rcases le_or_gt (s+t) b with hst | hst
 swap
 · rw [ite_eq_right hst.not_ge]
   refine ⟨?_,(f.antitone (by linarith)).trans le_sup_left⟩
   split
   · exact le_trans (hc.disjoint
      (inf_le_left.trans (f.level_le_strict (by linarith)))
      (inf_le_right.trans inf_le_right)) bot_le
   · exact inf_le_right.trans bot_le
 rw [ite_eq_left hst,ite_eq_left (by linarith:t≤b-a)]
 have h₁:f.level s≤g.level (s+t):=
  ((f.level_le_strict hs).trans hg).trans (g.antitone hst)
 have h₂:f.strict (b-t)≤f.level s:=
  (f.strict_le_level _).trans (f.antitone (by linarith))
 have h₃:g.level (s+t)≤g.level (t+a):=g.antitone (by linarith)
 refine ⟨inf_le_left.trans h₁,?_⟩
 rw [inf_comm, ← sup_inf_assoc_of_le _ (h₁.trans h₃)]
 exact le_inf ((le_top.trans hc.sup_eq_top.ge).trans (sup_le_sup h₂ le_rfl)) h₃
lemma exists_add_bridge_shift (hf:f.HasOpp) (h:f≤g)
  {a b δ:ℝ} (hab:a≤b) (hδ:b-a≤δ):
  ∃ p:Score L,0≤p∧p≤const (b-a) ∧
   bridge f (g.shift δ) a+p=bridge f (g.shift δ) b:=by
 apply exists_add_bridge hf _ hab
 · rw [level_shift]
   exact ((f.strict_le_level _).trans (h a)).trans (g.antitone (by linarith))
 · exact h.trans (fun t => by rw [level_shift]; exact g.antitone (by linarith))
lemma exists_path (hf:f.HasOpp) (h:f≤g)
  (n:ℕ) {a b δ:ℝ} (ha:const a≤f) (hb:g≤const b)
  (hδ:0≤δ) (hn:b+δ≤a+n*δ):
  ∃ k p:ℕ → Score L,
   k 0=f∧k n=g.shift δ ∧
   (∀ i,f≤k i∧k i≤g.shift δ) ∧
   ∀ i,0≤p i∧p i≤const δ∧k i+p i=k (i+1):=by
 let k (i:ℕ):=bridge f (g.shift δ) (a+i*δ)
 have step (i:ℕ) : ∃ p,0≤p∧p≤const δ∧k i+p=k (i+1):=by
  have he:a+(↑(i+1):ℝ)*δ-(a+i*δ)=δ:=by push_cast; ring
  simpa only [he,k] using exists_add_bridge_shift hf h
   (sub_nonneg.mp (hδ.trans_eq he.symm)) he.le
 have hle:f≤g.shift δ:=h.trans (fun t => by
  rw [level_shift]; exact g.antitone (by linarith))
 refine ⟨k,fun i => (step i).choose, ?_,bridge_right f ?_,
  fun _ => ⟨le_bridge hle _,bridge_le _ _ _⟩,fun i => (step i).choose_spec⟩
 · simpa [k] using bridge_left hle ha
 · refine le_trans ?_ (const_mono hn)
   rwa [← shift_const,shift_le_shift]
end CurveBSD.BSD.P2.Score
end
namespace CurveBSD.BSD.P2.Score
open SharedCat MeasureTheory Set
variable {L:Type*} [CompleteLattice L]
structure IsFlatSet (s:Set L):Prop where
 top_mem:⊤∈s
 bot_mem:⊥∈s
 inf_mem {x y}:x∈s → y∈s → x⊓y∈s
 sup_mem {x y}:x∈s → y∈s → x⊔y∈s
 dist {x y z}:x∈s → y∈s → z∈s → x⊓(y⊔z)=(x⊓y)⊔(x⊓z)
def RunsIn (s:Set L) (f:Score L):Prop := ∀ t:ℝ,f.level t∈s
variable {ι κ:Type*}
def Flat (f:ι → Score L):Prop:=
 ∃ s,IsFlatSet s ∧ ∀ i,RunsIn s (f i)
variable {Ω:Type*}
variable (f:ι → Score L) (X:ι → Ω → ℝ)
inductive Node:L → L → Set Ω → Prop
 | root:Node ⊥ ⊤ univ
 | hit {a b s}:Node a b s → ∀ (i:ι) (t:ℝ),
    Node a (((f i).level t⊓b)⊔a) (s∩{ω | t≤X i ω})
 | miss {a b s}:Node a b s → ∀ (i:ι) (t:ℝ),
    Node (((f i).level t⊓b)⊔a) b (s∩{ω | X i ω<t})
variable {f X}
lemma Node.le {a b:L} {s:Set Ω} (h:Node f X a b s):a≤b:=by
 induction h with
 | root => exact bot_le
 | hit => exact le_sup_right
 | miss _ _ _ ih => exact sup_le inf_le_right ih
variable [MeasurableSpace Ω]
lemma Node.nullMeasurableSet {μ:Measure Ω} {a b:L} {s:Set Ω}
  (h:Node f X a b s) (hm : ∀ i,AEMeasurable (X i) μ):
  NullMeasurableSet s μ:=by
 induction h with
 | root => exact .univ
 | hit _ i t ih => exact ih.inter ((hm i).nullMeasurable measurableSet_Ici)
 | miss _ i t ih => exact ih.inter ((hm i).nullMeasurable measurableSet_Iio)
variable [MetricSpace L] [LengthLattice L]
variable (f X) (μ:Measure Ω)
def Coherent:Prop:=
 ∀ ⦃a b s⦄,Node f X a b s → size b-size a=μ.real s
variable {f X μ}
lemma Coherent.total (h:Coherent f X μ):
  size (⊤:L)=μ.real univ:=by simpa using h Node.root
lemma Coherent.level (h:Coherent f X μ) (i:ι) (t:ℝ):
  size ((f i).level t)=μ.real {ω | t≤X i ω}:=by simpa using h (Node.root.hit i t)
lemma Coherent.level_inf (h:Coherent f X μ) (i j:ι) (s t:ℝ):
  size ((f i).level s⊓(f j).level t) =
   μ.real ({ω | s≤X i ω}∩{ω | t≤X j ω}):=by
 rw [inf_comm]
 simpa using h ((Node.root.hit i s).hit j t)
lemma Coherent.join [IsFiniteMeasure μ] (h:Coherent f X μ)
  (hm : ∀ i,AEMeasurable (X i) μ) (s:Finset ι) (t:ι → ℝ):
  size (s.sup (fun i => (f i).level (t i)))=μ.real {ω | ∃ i∈s,t i≤X i ω}:=by
 classical
 have hn:Node f X (s.sup (fun i => (f i).level (t i))) ⊤
   ({ω | ∃ i∈s,t i≤X i ω}ᶜ):=by
  induction s using Finset.induction_on with
  | empty => simpa using (Node.root (f:=f) (X:=X))
  | @insert i s _ ih =>
    have e:{ω | ∃ j∈insert i s,t j≤X j ω}ᶜ =
      {ω | ∃ j∈s,t j≤X j ω}ᶜ∩{ω | X i ω<t i}:=by
     ext
     simp only [mem_compl_iff,Set.mem_ofPred_eq,Finset.mem_insert,or_and_right,exists_or,
      exists_eq_left,not_or,not_le,mem_inter_iff]
     exact and_comm
    rw [e]
    simpa using ih.miss i (t i)
 have hl:=h hn
 have hk:=hn.nullMeasurableSet hm
 rw [h.total] at hl
 have hz:=measureReal_compl₀ hk
 rw [compl_compl] at hz
 linarith
end CurveBSD.BSD.P2.Score
section
open Filter
namespace CurveBSD.BSD.P2.Primary.ChartProof
open SharedCat
structure Fork (X:Type*) [CompleteLattice X] where
 l:X
 r:X
 dis:Disjoint l r
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {u v u' v' x y z:X}
lemma dis_size (hd:Disjoint x y):size (x⊔y)=size x+size y:=by
 simpa only [hd.eq_bot,size_bot,zero_add] using size_inf_add_size_sup x y
namespace Fork
variable (s:Fork X)
def swap:Fork X:=⟨s.r,s.l,s.dis.symm⟩
abbrev span:=s.l⊔s.r
def mix (x y):=(x⊓s.l)⊔(y⊓s.r)
def Splits (x:X):Prop:=s.mix x x=x
lemma proj_left (hu : u ≤ s.l) (hv : v ≤ s.r) : (u ⊔ v) ⊓ s.l = u := by
 rw [sup_inf_assoc_of_le _ hu,(s.dis.symm.mono_left hv).eq_bot,sup_bot_eq]
lemma proj_right (hu : u ≤ s.l) (hv : v ≤ s.r) : (u ⊔ v) ⊓ s.r = v := by
 rw [sup_comm]
 exact s.swap.proj_left hv hu
lemma splits_pair (hu : u ≤ s.l) (hv : v ≤ s.r) : s.Splits (u ⊔ v) := by
 rw [Splits,mix,s.proj_left hu hv,s.proj_right hu hv]
lemma splits_left (hu : u ≤ s.l) : s.Splits u := by
 simpa using s.splits_pair hu bot_le
lemma splits_right (hv : v ≤ s.r) : s.Splits v := by
 simpa using s.splits_pair bot_le hv
lemma splits_le_l (hu : s.l ≤ u) (hb : u ≤ s.span) : s.Splits u := by
 rw [Splits,mix,inf_eq_right.mpr hu,inf_comm,← sup_inf_assoc_of_le _ hu,inf_eq_right.mpr hb]
lemma splits_le_r (hu : s.r ≤ u) (hb : u ≤ s.span) : s.Splits u := by
 rw [Splits,mix,sup_comm,inf_eq_right.mpr hu,inf_comm,← sup_inf_assoc_of_le _ hu,sup_comm,
  inf_eq_right.mpr hb]
lemma plus_size (hu : u ≤ s.l) (hv : v ≤ s.r) : size (u ⊔ v) = size u + size v :=
 dis_size (s.dis.mono hu hv)
lemma pair_inf (hu : u ≤ s.l) (hv : v ≤ s.r) (hu' : u' ≤ s.l) (hv' : v' ≤ s.r) :
  (u⊔v)⊓(u'⊔v')=(u⊓u')⊔(v⊓v'):=by
 symm
 refine eq_of_le_of_size_eq
  (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)) ?_
 have h:=size_inf_add_size_sup (u⊔v) (u'⊔v')
 rw [sup_sup_sup_comm,s.plus_size (sup_le hu hu') (sup_le hv hv'),
  s.plus_size hu hv,s.plus_size hu' hv'] at h
 rw [s.plus_size (inf_le_of_left_le hu) (inf_le_of_left_le hv)]
 linarith [size_inf_add_size_sup u u',size_inf_add_size_sup v v']
variable {s}
lemma Splits.sup (hx:s.Splits x) (hy:s.Splits y):s.Splits (x⊔y):=by
 rw [← hx, ← hy,mix,mix,sup_sup_sup_comm]
 exact s.splits_pair (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)
lemma Splits.inf (hx:s.Splits x) (hy:s.Splits y):s.Splits (x⊓y):=by
 rw [← hx, ← hy,mix,mix,
  s.pair_inf inf_le_right inf_le_right inf_le_right inf_le_right]
 exact s.splits_pair (inf_le_of_left_le inf_le_right) (inf_le_of_left_le inf_le_right)
lemma Splits.size_eq (hx:s.Splits x):
  size x=size (x⊓s.l)+size (x⊓s.r):=
 (congrArg size hx.symm).trans (s.plus_size inf_le_right inf_le_right)
lemma Splits.left_sup (hx:s.Splits x) (hy:s.Splits y):
  (x⊔y)⊓s.l=(x⊓s.l)⊔(y⊓s.l):=by
 calc
  _=(s.mix x x⊔s.mix y y)⊓s.l:=by rw [hx,hy]
  _=_:=by
   rw [mix,mix,sup_sup_sup_comm]
   exact s.proj_left (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)
lemma Splits.right_sup (hx:s.Splits x) (hy:s.Splits y):
  (x⊔y)⊓s.r=(x⊓s.r)⊔(y⊓s.r):=by
 calc
  _=(s.mix x x⊔s.mix y y)⊓s.r:=by rw [hx,hy]
  _=_:=by
   rw [mix,mix,sup_sup_sup_comm]
   exact s.proj_right (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)
lemma mix_sup (hx:s.Splits x) (hy:s.Splits y) (hz:s.Splits z):
  s.mix x y⊔z=s.mix (x⊔z) (y⊔z):=by
 rw [mix,mix,hx.left_sup hz,hy.right_sup hz,sup_sup_sup_comm (x⊓_) (z⊓_)]
 exact congrArg _ hz.symm
lemma mix_inf (hz:s.Splits z):
  s.mix x y⊓z=s.mix (x⊓z) (y⊓z):=by
 calc
  _=s.mix x y⊓s.mix z z:=by rw [hz]
  _=_:=by
   rw [mix,mix,mix,s.pair_inf inf_le_right inf_le_right inf_le_right inf_le_right,
    inf_inf_inf_comm x,inf_inf_inf_comm y,inf_idem,inf_idem]
end Fork
lemma comp_of_dis (hd:Disjoint x y) (h:IsComplemented (x⊔y)):IsComplemented x:=
 let ⟨_,he⟩:=h
 ⟨_,hd.isCompl_sup_right_of_isCompl_sup_left he⟩
lemma portion (hc:IsComplemented x) (hx:x≤y):
  ∃ z,Disjoint x z∧x⊔z=y:=
 let ⟨c,hc⟩:=hc
 ⟨c⊓y,hc.disjoint.mono_right inf_le_left,by
  rw [← sup_inf_assoc_of_le _ hx,hc.sup_eq_top,top_inf_eq]⟩
lemma Fork.mix_comp {s:Fork X} (hs:IsComplemented s.span)
  (hx:s.Splits x) (hy:s.Splits y)
  (cx:IsComplemented x) (cy:IsComplemented y):
  IsComplemented (s.mix x y):=by
 have cl:IsComplemented (x⊓s.l):=comp_of_dis
  (s.dis.mono inf_le_right (show x⊓s.r≤_ from inf_le_right)) ((congrArg IsComplemented hx).mpr cx)
 have cr:IsComplemented (y⊓s.r):=comp_of_dis
  (s.dis.symm.mono inf_le_right (show y⊓s.l≤_ from inf_le_right)) (by
   rw [sup_comm]; exact (congrArg IsComplemented hy).mpr cy)
 obtain ⟨a,da,ea⟩:=portion cl inf_le_right
 obtain ⟨b,db,eb⟩:=portion cr inf_le_right
 refine comp_of_dis (y:=a⊔b) (disjoint_iff.mpr ?_) ?_
 · rw [mix,s.pair_inf inf_le_right inf_le_right
    (le_sup_right.trans ea.le) (le_sup_right.trans eb.le),
    da.eq_bot,db.eq_bot,sup_idem]
 · rw [mix,sup_sup_sup_comm,ea,eb]
   exact hs
lemma downComp (h:IsCompl x u) (hle:y≤x) (hc:IsComplemented y):
  ∃ v,IsCompl y v∧u≤v:=by
 obtain ⟨z,d,e⟩:=portion hc hle
 exact ⟨z⊔u,d.isCompl_sup_right_of_isCompl_sup_left (by rw [e]; exact h),le_sup_right⟩
lemma upComp (h:IsCompl x u) (hle:x≤y) (hc:IsComplemented y):
  ∃ v,IsCompl y v∧v≤u:=by
 obtain ⟨c,hc⟩:=hc
 obtain ⟨v,hv,l⟩:=downComp (X:=Xᵒᵈ) h.dual hle ⟨_,hc.dual⟩
 exact ⟨_,hv.dual,l⟩
lemma compl_size (h:IsCompl x u):size x+size u=size (⊤:X):=by
 rw [← dis_size h.disjoint,h.sup_eq_top]
lemma passComp (h:IsCompl x u) (hc:IsComplemented y) (hm:IsComplemented (x⊓y)):
  ∃ v,IsCompl y v∧dist u v≤dist x y:=by
 obtain ⟨z,d,le⟩:=downComp h inf_le_left hm
 obtain ⟨v,e,l⟩:=upComp d inf_le_right hc
 refine ⟨v,e,(dist_triangle _ z _).trans ?_⟩
 rw [dist_comm u z,dist_eq_size_sub le,dist_eq_size_sub l,
   dist_eq_dirDist_add]
 unfold dirDist
 rw [inf_comm y]
 linarith [compl_size h,compl_size d,compl_size e]
open Filter Topology
lemma closure_comp [CompleteSpace X] {s:Set X}
  (hi : ∀ a∈s, ∀ b∈s,a⊓b∈s)
  (hc : ∀ a∈s,IsComplemented a)
  (hx:x∈closure s):IsComplemented x:=by
 choose a ha hd using fun n:ℕ =>
  Metric.mem_closure_iff.mp hx ((1/2)^n) (pow_pos (by norm_num) _)
 have hta:Tendsto a atTop (𝓝 x):=by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
   (fun n => (dist_comm ..).le.trans (hd n).le)
   (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
 let C n:={c // IsCompl (a n) c}
 have h (n) (c:C n) : ∃ d:C (n+1),dist c.val d.val≤dist (a n) (a (n+1)):=by
  obtain ⟨v,e,hv⟩:=passComp c.property (hc _ (ha (n+1)))
   (hc _ (hi _ (ha _) _ (ha _)))
  exact ⟨⟨v,e⟩,hv⟩
 choose f hf using h
 obtain ⟨c,hc⟩:=hc _ (ha 0)
 let u:=Nat.rec (motive:=C) ⟨c,hc⟩ f
 have hcu:CauchySeq (fun n => (u n).val):=by
  refine cauchySeq_of_le_geometric (1/2) 2 (by norm_num) fun n => ?_
  refine (hf n (u n)).trans ((dist_triangle _ x _).trans ?_)
  rw [dist_comm (a n)]
  have hn:=hd (n+1)
  rw [pow_succ] at hn
  linarith [hd n,dist_nonneg (x:=x) (y:=a n)]
 obtain ⟨b,hb⟩:=cauchySeq_tendsto_of_complete hcu
 refine ⟨b,disjoint_iff.mpr ?_,codisjoint_iff.mpr ?_⟩
 · exact tendsto_nhds_unique (hta.inf_nhds hb)
    (tendsto_const_nhds.congr (fun n => (u n).property.inf_eq_bot.symm))
 · exact tendsto_nhds_unique (hta.sup_nhds hb)
    (tendsto_const_nhds.congr (fun n => (u n).property.sup_eq_top.symm))
end CurveBSD.BSD.P2.Primary.ChartProof
end
namespace CurveBSD.BSD.P2.Primary.ChartProof
open SharedCat
open Function
open scoped Classical
abbrev J:=unitInterval
abbrev forward {D:Type}:D → Bool:=fun _ => false
abbrev backward {D:Type}:D → Bool:=fun _ => true
abbrev rev:=unitInterval.symm
abbrev strip {D:Type} (i:D) (t:J):D → J:=update 1 i t
structure Mosaic (D:Type) [Fintype D] (X:Type*) [CompleteLattice X]
  [MetricSpace X] [LengthLattice X] where
 root:X
 block:J → (D → J) → (D → Bool) → X
 mono : ∀ {a b y z d e},a≤b → y≤z → (∀ i,z i≠1 → d i=e i) →
  block a y d≤block b z e
 full:block 1 1 forward=root
 rank : ∀ a y d,size (block a y d)=size root*a.val * ∏ i,(y i).val
 comp : ∀ a,IsComplemented (block a 1 forward)
 dis : ∀ i t,Disjoint (block 1 (strip i t) forward)
  (block 1 (strip i (rev t)) backward)
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {D:Type} [Fintype D]
namespace Mosaic
variable (M:Mosaic D X) {a:J} {y:D → J} {i:D}
omit [Fintype D] in
lemma vec_le (y:D → J):y≤1:=fun i => (y i).property.2
lemma block_root (a y d):M.block a y d≤M.root:=by
 rw [← M.full]
 exact M.mono a.property.2 (vec_le y) (by simp)
lemma block_full (a d):M.block a 1 d=M.block a 1 forward:=
 le_antisymm (M.mono le_rfl le_rfl (by simp)) (M.mono le_rfl le_rfl (by simp))
def age (a):=M.block a 1 forward
lemma age_mono:Monotone M.age:=fun _ _ h => M.mono h le_rfl (fun _ _ => rfl)
lemma age_top:M.age 1=M.root:=M.full
lemma age_bot:M.age 0=⊥:=
 size_eq_zero.mp (by rw [age,M.rank]; simp)
lemma root_comp:IsComplemented M.root:=M.full ▸ M.comp 1
def fork (i:D) (t:J):Fork X:=⟨_,_,M.dis i t⟩
lemma l_mono (i:D):Monotone fun t => (M.fork i t).l:=by
 intro a b h
 apply M.mono le_rfl _ (fun _ _ => rfl)
 intro j
 by_cases hj:j=i
 · simpa [hj,strip]
 · simp [strip,hj]
lemma r_anti (i:D):Antitone fun t => (M.fork i t).r:=by
 intro a b h
 apply M.mono le_rfl _ (fun _ _ => rfl)
 intro j
 by_cases hj:j=i
 · simp only [strip,hj,update_self]
   exact sub_le_sub_left (show a.val≤b.val from h) 1
 · simp [strip,hj]
lemma rank_fill (a) (hy:y i=1) (t) (d e):
  size (M.block a (update y i t) d)=size (M.block a y e)*t.val:=by
 have h (v:D → J):(∏ j,(v j).val) =
   (v i).val * ∏ j∈Finset.univ.erase i,(v j).val:=
  (Finset.mul_prod_erase _ (fun j => (v j).val) (Finset.mem_univ i)).symm
 rw [M.rank,M.rank,h,h y,update_self,hy]
 have e:(∏ j∈Finset.univ.erase i,(update y i t j).val) =
   ∏ j∈Finset.univ.erase i,(y j).val:=
  Finset.prod_congr rfl fun _ hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
 rw [e,show (1:J).val=1 from rfl]
 ring
lemma fill_le (a) (hy:y i=1) (t:J) (d c):
  M.block a (update y i t) (update d i c)≤M.block a y d:=by
 apply M.mono le_rfl
 · intro j
   by_cases hj:j=i
   · rw [hj,update_self,hy]; exact t.property.2
   · rw [update_of_ne hj]
 · intro j h
   exact update_of_ne (by rintro rfl; exact h hy) _ _
lemma fill_le_strip (a y i t d e):
  M.block a (update y i t) (update d i (e i))≤M.block 1 (strip i t) e:=by
 apply M.mono a.property.2
 · intro j
   by_cases hj:j=i
   · simp [hj,strip]
   · simp only [strip,update_of_ne hj]
     exact (y j).property.2
 · intro j
   by_cases hj:j=i <;> simp [hj,strip]
lemma divided (a) (hy:y i=1) (t d):
  (M.fork i t).Splits (M.block a y d) ∧
  M.block a y d⊓(M.fork i t).l=M.block a (update y i t) (update d i false) ∧
  M.block a y d⊓(M.fork i t).r=M.block a (update y i (rev t)) (update d i true):=by
 let s:=M.fork i t
 let x:=M.block a (update y i t) (update d i false)
 let z:=M.block a (update y i (rev t)) (update d i true)
 have hx : x ≤ s.l := M.fill_le_strip _ _ _ _ _ forward
 have hz : z ≤ s.r := M.fill_le_strip _ _ _ _ _ backward
 have e:x⊔z=M.block a y d:=by
  apply eq_of_le_of_size_eq (sup_le (M.fill_le _ hy _ _ _) (M.fill_le _ hy _ _ _))
  rw [s.plus_size hx hz]
  unfold x z
  rw [M.rank_fill _ hy _ _ d,M.rank_fill _ hy _ _ d]
  change _+_*(1-t.val)=_
  ring
 rw [← e]
 exact ⟨s.splits_pair hx hz,s.proj_left hx hz,s.proj_right hx hz⟩
lemma age_split (i t a):(M.fork i t).Splits (M.age a):=
 (M.divided a (y:=1) rfl t forward).1
lemma span (i t):(M.fork i t).span=M.root:=by
 apply le_antisymm (sup_le (M.block_root ..) (M.block_root ..))
 rw [← M.age_top, ← M.age_split i t 1]
 exact sup_le_sup inf_le_right inf_le_right
lemma l_split (i t j u):(M.fork i t).Splits (M.fork j u).l:=by
 by_cases hij:i=j
 · subst j
   rcases le_total t u with h|h
   · exact (M.fork i t).splits_le_l (M.l_mono i h) (by rw [M.span]; exact M.block_root ..)
   · exact (M.fork i t).splits_left (M.l_mono i h)
 exact (M.divided 1 (y:=strip j u) (by simp [strip,hij]) t forward).1
lemma r_split (i t j u):(M.fork i t).Splits (M.fork j u).r:=by
 by_cases hij:i=j
 · subst j
   rcases le_total u t with h|h
   · exact (M.fork i t).splits_le_r (M.r_anti i h) (by rw [M.span]; exact M.block_root ..)
   · exact (M.fork i t).splits_right (M.r_anti i h)
 exact (M.divided 1 (y:=strip j (rev u)) (by simp [strip,hij]) t backward).1
lemma mask_inf_full (a) (hy:y i=1) (t):
  M.block a y forward⊓(M.fork i t).l=M.block a (update y i t) forward:=by
 rw [(M.divided a hy t forward).2.1,show false=forward i from rfl,update_eq_self]
lemma mask_inf (a y i t):
  M.block a y forward⊓(M.fork i t).l=M.block a (update y i (min (y i) t)) forward:=by
 have h (u):M.block a (update y i 1) forward⊓(M.fork i u).l =
   M.block a (update y i u) forward:=by rw [M.mask_inf_full a (update_self ..),update_idem]
 have e:=h (y i)
 rw [update_eq_self] at e
 rw [← e, ← h (min (y i) t),inf_assoc]
 rcases le_total (y i) t with h|h
 · rw [inf_eq_left.mpr (M.l_mono i h),min_eq_left h]
 · rw [inf_eq_right.mpr (M.l_mono i h),min_eq_right h]
end Mosaic
end CurveBSD.BSD.P2.Primary.ChartProof
section
open Filter
namespace CurveBSD.BSD.P2.Primary.ChartProof
open SharedCat
open Set Function MeasureTheory Filter
open scoped Classical
structure Laws (D:Type) [Fintype D] {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω)
  [IsProbabilityMeasure μ] where
 age:J → Set Ω
 ageMeas (a):MeasurableSet (age a)
 ageMono:Monotone age
 slab:D → J → Set Ω
 slabMeas (i t):MeasurableSet (slab i t)
 slabMono (i):Monotone (slab i)
 ageTop:age 1 =ᵐ[μ] univ
 ageZero:age 0 =ᵐ[μ] (∅ : Set Ω)
 slabTop (i):slab i 1 =ᵐ[μ] univ
 prob (a) (y:D → J):μ.real (age a ∩ ⋂ i,slab i (y i))=a.val * ∏ i,(y i).val
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {D:Type} [Fintype D]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable (M:Mosaic D X) (L:Laws D μ)
def bandMix (w s t:Set Ω):=(s∩w)∪(t∩wᶜ)
inductive Carve (M:Mosaic D X) (L:Laws D μ):X → Set Ω → Prop
| leaf (a):Carve M L (M.age a) (L.age a)
| branch (i t) {x y u v} (l:Carve M L x u) (r:Carve M L y v):
   Carve M L ((M.fork i t).mix x y) (bandMix (L.slab i t) u v)
namespace Carve
variable {M L} {x y:X} {u v:Set Ω}
lemma meas (h:Carve M L x u):MeasurableSet u:=by
 induction h with
 | leaf => exact L.ageMeas _
 | branch _ _ _ _ l r => exact (l.inter (L.slabMeas ..)).union (r.inter (L.slabMeas ..).compl)
lemma split (h:Carve M L x u) (i t):(M.fork i t).Splits x:=by
 induction h with
 | leaf => exact M.age_split ..
 | branch _ _ _ _ l r => exact (l.inf (M.l_split ..)).sup (r.inf (M.r_split ..))
lemma comp (h:Carve M L x u):IsComplemented x:=by
 induction h with
 | leaf => exact M.comp _
 | branch _ _ l r hl hr =>
   exact Fork.mix_comp (by rw [M.span]; exact M.root_comp) (l.split ..) (r.split ..) hl hr
lemma le (h:Carve M L x u):x≤M.root:=by
 induction h with
 | leaf => exact M.block_root ..
 | branch _ _ _ _ l r => exact sup_le (inf_le_of_left_le l) (inf_le_of_left_le r)
lemma lattice (h:Carve M L x u) (k:Carve M L y v):
  Carve M L (x⊔y) (u∪v)∧Carve M L (x⊓y) (u∩v):=by
 let R (x y:X) (u v:Set Ω):=
  Carve M L (x⊔y) (u∪v)∧Carve M L (x⊓y) (u∩v)
 have flip {x y u v}:R x y u v → R y x v u:=by
  simp [R,sup_comm,inf_comm,union_comm,inter_comm]
 have base {a b} (hab:a≤b):R (M.age a) (M.age b) (L.age a) (L.age b):=by
  unfold R
  rw [sup_eq_right.mpr (M.age_mono hab),inf_eq_left.mpr (M.age_mono hab),
   union_eq_self_of_subset_left (L.ageMono hab),inter_eq_self_of_subset_left (L.ageMono hab)]
  exact ⟨.leaf _,.leaf _⟩
 have step (i t) {x y z u v w} (l:Carve M L x u) (r:Carve M L y v)
   (k:Carve M L z w) (hl:R x z u w) (hr:R y z v w):
   R ((M.fork i t).mix x y) z (bandMix (L.slab i t) u v) w:=by
  unfold R
  let p:=L.slab i t
  have eu:bandMix p u v∪w=bandMix p (u∪w) (v∪w):=by
   ext a; by_cases h:a∈p <;> simp [bandMix,h]
  have ei:bandMix p u v∩w=bandMix p (u∩w) (v∩w):=by
   ext a; by_cases h:a∈p <;> simp [bandMix,h]
  unfold p at eu ei
  rw [Fork.mix_sup (l.split ..) (r.split ..) (k.split ..),Fork.mix_inf (k.split ..),eu,ei]
  exact ⟨.branch i t hl.1 hr.1, .branch i t hl.2 hr.2⟩
 change R x y u v
 induction h with
 | leaf a =>
   apply flip
   induction k with
   | leaf b => exact (le_total b a).elim base (fun h => flip (base h))
   | branch i t l r hl hr => exact step i t l r (.leaf _) hl hr
 | branch i t l r hl hr => exact step i t l r k hl hr
lemma sup (h:Carve M L x u) (k:Carve M L y v):Carve M L (x⊔y) (u∪v):=
 (h.lattice k).1
lemma inf (h:Carve M L x u) (k:Carve M L y v):Carve M L (x⊓y) (u∩v):=
 (h.lattice k).2
end Carve
namespace Laws
def box (p:D → J) := ⋂ i,L.slab i (p i)
lemma boxMeas (p):MeasurableSet (L.box p) := .iInter (fun _ => L.slabMeas ..)
lemma boxTop:L.box 1 =ᵐ[μ] univ:=by
 filter_upwards [ae_all_iff.mpr L.slabTop] with ω h
 change ω∈L.box 1 ↔ True
 suffices ω∈L.box 1 from iff_true_intro this
 exact mem_iInter.mpr fun i => (h i).mpr trivial
lemma boxInter (p) (i t):
  L.box p∩L.slab i t=L.box (update p i (min (p i) t)):=by
 have e:L.slab i (min (p i) t)=L.slab i (p i)∩L.slab i t:=by
  rcases le_total (p i) t with h|h
  · rw [min_eq_left h,inter_eq_self_of_subset_left (L.slabMono i h)]
  · rw [min_eq_right h,inter_eq_self_of_subset_right (L.slabMono i h)]
 ext ω
 simp only [box,mem_inter_iff,mem_iInter]
 constructor
 · rintro ⟨h,k⟩ j
   by_cases hj:j=i
   · rw [hj,update_self,e]
     exact ⟨h _,k⟩
   · rw [update_of_ne hj]
     exact h _
 · intro h
   have hi:=h i
   rw [update_self,e] at hi
   refine ⟨fun j => ?_,hi.2⟩
   by_cases hj:j=i
   · rw [hj]; exact hi.1
   · simpa only [update_of_ne hj] using h j
end Laws
structure Probe (p:D → J) (x:X):Prop where
 split : ∀ i t,(M.fork i t).Splits x
 cut : ∀ a,M.age a⊓x=M.block a p forward
variable {M L}
lemma Probe.root (M:Mosaic D X):Probe M 1 M.root where
 split i t:=M.age_top ▸ M.age_split i t 1
 cut _:=inf_eq_left.mpr (M.block_root ..)
lemma Probe.next {p:D → J} {x:X} (h:Probe M p x) (i t):
  Probe M (update p i (min (p i) t)) (x⊓(M.fork i t).l) where
 split j u:=(h.split j u).inf (M.l_split ..)
 cut a:=by rw [← inf_assoc,h.cut,M.mask_inf]
lemma probMix (u:Set Ω) {w v s:Set Ω}
  (hw:MeasurableSet w) (hv:MeasurableSet v) (hs:MeasurableSet s):
  μ.real (bandMix w u v∩s)=μ.real (u∩(s∩w)) +
   (μ.real (v∩s)-μ.real (v∩(s∩w))):=by
 have e:bandMix w u v∩s=(u∩(s∩w))∪((v∩s) \ w):=by
  ext a; by_cases h:a∈w <;> simp [bandMix,h]
 rw [e,measureReal_union (disjoint_left.mpr (fun x (a:x∈u∩(s∩w)) (b:x∈(v∩s) \ w) => b.2 a.2.2)) ((hv.inter hs).diff hw),
  ← inter_assoc v,eq_sub_of_add_eq' (measureReal_inter_add_sdiff (μ:=μ) (s:=v∩s) hw)]
lemma Fork.sizeMix {s:Fork X} (x) {y z} (hy:s.Splits y) (hz:s.Splits z):
  size (s.mix x y⊓z)=size (x⊓(z⊓s.l)) +
   (size (y⊓z)-size (y⊓(z⊓s.l))):=by
 rw [s.mix_inf hz,mix,s.plus_size inf_le_right inf_le_right,
  (hy.inf hz).size_eq, ← inf_assoc, ← inf_assoc,add_sub_cancel_left]
namespace Carve
variable {x:X} {u:Set Ω}
lemma moment (h:Carve M L x u) {p:D → J} {z} (hz:Probe M p z):
  size (x⊓z)=size M.root*μ.real (u∩L.box p):=by
 induction h generalizing p z with
 | leaf => rw [hz.cut,M.rank,Laws.box,L.prob,mul_assoc]
 | branch i t l r hl hr =>
   rw [Fork.sizeMix _ (r.split ..) (hz.split ..),
    probMix _ (L.slabMeas ..) r.meas (L.boxMeas p),
    hl (hz.next ..),hr hz,hr (hz.next ..),L.boxInter,mul_add,mul_sub]
lemma size_eq (h:Carve M L x u):
  size x=size M.root*μ.real u:=by
 have e:(u∩L.box 1:Set Ω) =ᵐ[μ] u:=by
  filter_upwards [L.boxTop] with ω h
  change (ω∈u∧ω∈L.box 1) ↔ (ω∈u)
  simp [show ω∈L.box 1 from h.mpr trivial]
 simpa only [inf_eq_left.mpr h.le,measureReal_congr e] using h.moment (.root M)
end Carve
end CurveBSD.BSD.P2.Primary.ChartProof
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.ChartProof
open SharedCat
open Set Function MeasureTheory Filter
open scoped Classical
open Topology
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {D:Type} [Fintype D]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
inductive Finish (M:Mosaic D X) (L:Laws D μ):X → Set Ω → Prop
| basic {x u} (h:Carve M L x u):Finish M L x u
| lim {ι:Type} {l:Filter ι} [NeBot l] [l.IsCountablyGenerated]
   {x u} {y:ι → X} {v:ι → Set Ω}
   (h : ∀ i,Finish M L (y i) (v i))
   (hy:Tendsto y l (𝓝 x))
   (hu:NullMeasurableSet u μ)
   (hv : ∀ᵐ ω ∂μ, ∀ᶠ i in l,ω∈v i ↔ ω∈u):
   Finish M L x u
namespace Finish
variable {M:Mosaic D X} {L:Laws D μ} {x y:X} {u v:Set Ω}
lemma meas (h:Finish M L x u):NullMeasurableSet u μ:=by
 cases h with
 | basic h => exact h.meas.nullMeasurableSet
 | lim => assumption
lemma congr (h:Finish M L x u) (e:u =ᵐ[μ] v):Finish M L x v:=
 .lim (l:=atTop) (fun _:ℕ => h) tendsto_const_nhds (h.meas.congr e)
  (e.mono fun _ he => .of_forall fun _ => he)
lemma closure_mem (h:Finish M L x u):x∈closure {z | ∃ w,Carve M L z w}:=by
 induction h with
 | basic h => exact subset_closure ⟨_,h⟩
 | lim _ hy _ _ ih => exact isClosed_closure.mem_of_tendsto hy (.of_forall ih)
lemma comp [CompleteSpace X] (h:Finish M L x u):IsComplemented x:=by
 refine closure_comp ?_ ?_ h.closure_mem
 · rintro _ ⟨_,a⟩ _ ⟨_,b⟩
   exact ⟨_,a.inf b⟩
 · rintro _ ⟨_,a⟩
   exact a.comp
lemma prob_limit {ι:Type} {l:Filter ι} [l.IsCountablyGenerated] {w:ι → Set Ω}
  (h : ∀ᵐ ω ∂μ, ∀ᶠ i in l,ω∈w i ↔ ω∈u)
  (hu:NullMeasurableSet u μ) (hw : ∀ i,NullMeasurableSet (w i) μ):
  Tendsto (fun i => μ.real (w i)) l (𝓝 (μ.real u)):=by
 have e {s:Set Ω} (hs:NullMeasurableSet s μ):
   μ.real s = ∫ ω,s.indicator (fun _ => (1:ℝ)) ω ∂μ:=by
  rw [integral_indicator₀ hs,setIntegral_const,smul_eq_mul,mul_one]
 rw [e hu,funext (fun i => e (hw i))]
 refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  (.of_forall fun i => aestronglyMeasurable_const.indicator₀ (hw i))
  ?_ (integrable_const _) ?_
 · exact .of_forall fun _ => .of_forall fun _ => by rw [indicator]; split <;> simp
 · filter_upwards [h] with ω hω
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [hω] with i hi
   simp [indicator,hi]
lemma size_eq (h:Finish M L x u):
  size x=size M.root*μ.real u:=by
 induction h with
 | basic h => exact h.size_eq
 | lim h hy hu hv ih =>
   exact tendsto_nhds_unique (((continuous_size.tendsto _).comp hy).congr ih)
    ((prob_limit hv hu (fun i => (h i).meas)).const_mul _)
lemma sup (h:Finish M L x u) (k:Finish M L y v):
  Finish M L (x⊔y) (u∪v):=by
 induction h with
 | basic h =>
   induction k with
   | basic k => exact .basic (h.sup k)
   | lim _ hy hu hv ih =>
     exact .lim ih (tendsto_const_nhds.sup_nhds hy)
      (h.meas.nullMeasurableSet.union hu)
      (hv.mono fun _ hi => hi.mono fun _ h => or_congr Iff.rfl h)
 | lim _ hy hu hv ih =>
   exact .lim ih (hy.sup_nhds tendsto_const_nhds)
    (hu.union k.meas) (hv.mono fun _ hi => hi.mono fun _ h => or_congr h Iff.rfl)
lemma inf (h:Finish M L x u) (k:Finish M L y v):
  Finish M L (x⊓y) (u∩v):=by
 induction h with
 | basic h =>
   induction k with
   | basic k => exact .basic (h.inf k)
   | lim _ hy hu hv ih =>
     exact .lim ih (tendsto_const_nhds.inf_nhds hy)
      (h.meas.nullMeasurableSet.inter hu)
      (hv.mono fun _ hi => hi.mono fun _ h => and_congr Iff.rfl h)
 | lim _ hy hu hv ih =>
   exact .lim ih (hy.inf_nhds tendsto_const_nhds)
    (hu.inter k.meas) (hv.mono fun _ hi => hi.mono fun _ h => and_congr h Iff.rfl)
lemma age (a):Finish M L (M.age a) (L.age a) := .basic (.leaf _)
lemma bot:Finish M L ⊥ ∅ := M.age_bot ▸ ((age _).congr L.ageZero)
section complete
variable [CompleteSpace X] {ι:Type} [Countable ι]
 {x:ι → X} {u:ι → Set Ω} (h : ∀ i,Finish M L (x i) (u i))
include h
lemma iSup:Finish M L (⨆ i,x i) (⋃ i,u i):=by
 have f (s:Finset ι):Finish M L (s.sup x) (⋃ i∈s,u i):=by
  induction s using Finset.induction_on with
  | empty => simpa using (bot (M:=M) (L:=L))
  | @insert i s _ ih =>
    rw [Finset.sup_insert,Finset.set_biUnion_insert]
    exact (h i).sup ih
 refine .lim f (tendsto_finset_sup x) (.iUnion fun i => (h i).meas)
  (.of_forall fun ω => ?_)
 simp only [mem_iUnion,exists_prop]
 by_cases h : ∃ i,ω∈u i
 · obtain ⟨i,hi⟩:=h
   filter_upwards [eventually_finset_mem_atTop i] with s hs
   exact iff_of_true ⟨i,hs,hi⟩ ⟨i,hi⟩
 · push Not at h
   exact .of_forall fun _ => by simp [h]
lemma iInf [Nonempty ι]:Finish M L (⨅ i,x i) (⋂ i,u i):=by
 obtain ⟨j⟩ := ‹Nonempty ι›
 have f (s:Finset ι):Finish M L (s.inf x⊓x j) ((⋂ i∈s,u i)∩u j):=by
  induction s using Finset.induction_on with
  | empty => simpa using h j
  | @insert i s _ ih =>
    rw [Finset.inf_insert,Finset.set_biInter_insert,inf_assoc,inter_assoc]
    exact (h i).inf ih
 rw [← inf_eq_left.mpr (iInf_le x j)]
 refine .lim f ((tendsto_finset_inf x).inf_nhds tendsto_const_nhds)
  (.iInter fun i => (h i).meas) (.of_forall fun ω => ?_)
 simp only [mem_iInter,mem_inter_iff]
 by_cases h : ∀ i,ω∈u i
 · exact .of_forall fun _ => by simp [h]
 · obtain ⟨i,hi⟩:=not_forall.mp h
   filter_upwards [eventually_finset_mem_atTop i] with s hs
   exact iff_of_false (fun e => hi (e.1 i hs)) h
end complete
variable (M L)
lemma left (i t):Finish M L (M.fork i t).l (L.slab i t):=by
 have h:=basic (.branch (M:=M) (L:=L) i t (.leaf 1) (.leaf 0))
 have e:(M.fork i t).l≤M.root:=M.block_root ..
 rw [Fork.mix,M.age_top,M.age_bot,inf_eq_right.mpr e,bot_inf_eq,sup_bot_eq] at h
 apply h.congr
 filter_upwards [L.ageTop,L.ageZero] with ω h k
 simp [bandMix,show ω∈L.age 1 from h.mpr trivial,show ω∉L.age 0 from k.mp]
lemma right (i t):Finish M L (M.fork i t).r (L.slab i t)ᶜ:=by
 have h:=basic (.branch (M:=M) (L:=L) i t (.leaf 0) (.leaf 1))
 have e:(M.fork i t).r≤M.root:=M.block_root ..
 rw [Fork.mix,M.age_top,M.age_bot,inf_eq_right.mpr e,bot_inf_eq,bot_sup_eq] at h
 apply h.congr
 filter_upwards [L.ageTop,L.ageZero] with ω h k
 simp [bandMix,show ω∈L.age 1 from h.mpr trivial,show ω∉L.age 0 from k.mp]
def oriented (i:D) (t:J) (b:Bool):Set Ω:=
 bif b then (L.slab i (rev t))ᶜ else L.slab i t
lemma orientedStep (a) {p:D → J} {i} (hp:p i=1) (d:D → Bool)
  (h:Finish M L (M.block a p d) u) (t):
  Finish M L (M.block a (update p i t) d) (oriented L i t (d i)∩u):=by
 rw [inter_comm]
 cases e:d i
 · have hh:=h.inf (left M L i t)
   rw [(M.divided a hp t d).2.1, ← e,update_eq_self] at hh
   exact hh
 · have hh:=h.inf (right M L i (rev t))
   rw [(M.divided a hp (rev t) d).2.2, ← e,update_eq_self,
    show rev (rev t)=t from unitInterval.symm_symm _] at hh
   exact hh
lemma block (a p d):Finish M L (M.block a p d)
  ((⋂ i,oriented L i (p i) (d i))∩L.age a):=by
 let p' (s:Finset D) (i):=if i∈s then p i else 1
 have f (s):Finish M L (M.block a (p' s) d)
   ((⋂ i∈s,oriented L i (p i) (d i))∩L.age a):=by
  induction s using Finset.induction_on with
  | empty =>
    rw [show p' ∅ = 1 from funext fun _ => ite_eq_right (Finset.notMem_empty _),M.block_full]
    simpa [Mosaic.age] using (age (M:=M) (L:=L) a)
  | @insert i s hi ih =>
    have e:p' (insert i s)=update (p' s) i (p i):=by
     funext j
     by_cases hj:j=i <;> simp [p',hj]
    rw [e,Finset.set_biInter_insert,inter_assoc]
    exact orientedStep M L a (ite_eq_right hi) d ih _
 have h:=f Finset.univ
 rw [show p' Finset.univ=p from funext fun _ => ite_eq_left (Finset.mem_univ _)] at h
 simpa using h
end Finish
end CurveBSD.BSD.P2.Primary.ChartProof
end
namespace CurveBSD.BSD.P2.Score
variable {I:Type*} {X:I → Type*} {Y:Type*}
 [∀ i,CompleteLattice (X i)] [CompleteLattice Y]
structure Tracks (φ:BoundedLatticeHom (∀ i,X i) Y)
  (f : ∀ i,Score (X i)) (F:Score Y):Prop where
 le_level : ∀ a,φ (fun i => (f i).level a)≤F.level a
 strict_le : ∀ a,F.strict a≤φ (fun i => (f i).strict a)
namespace Tracks
variable {φ:BoundedLatticeHom (∀ i,X i) Y} {f g : ∀ i,Score (X i)}
 {F G:Score Y} {a b:ℝ}
lemma level_le (h:Tracks φ f F) (hba:b<a):
  F.level a≤φ (fun i => (f i).level b):=
 (F.level_le_strict hba).trans ((h.strict_le b).trans
  (OrderHomClass.mono φ (fun i => (f i).strict_le_level b)))
lemma level (h:Tracks φ f F) (a):
  F.level a = ⨅ b<a,φ (fun i => (f i).level b):=by
 refine le_antisymm (le_iInf₂ fun _ => h.level_le) ?_
 rw [F.left a]
 exact iInf₂_mono fun b _ => h.le_level b
lemma of_level (h : ∀ a,F.level a = ⨅ b<a,φ (fun i => (f i).level b)):
  Tracks φ f F:=by
 constructor
 · intro a; rw [h]
   exact le_iInf₂ fun b hba => OrderHomClass.mono φ fun i => (f i).antitone hba.le
 · intro a
   refine iSup₂_le fun b hab => ?_
   obtain ⟨c,hac,hcb⟩:=exists_between hab
   rw [h]
   exact iInf₂_le_of_le c hcb (OrderHomClass.mono φ fun i => (f i).level_le_strict hac)
lemma unique (h:Tracks φ f F) (h':Tracks φ f G):F=G:=
 ext fun a => (h.level a).trans (h'.level a).symm
lemma relabel (h:Tracks φ f F) (e:ℝ ≃o ℝ):
  Tracks φ (fun i => (f i).relabel e) (F.relabel e):=by
 constructor
 · simp_rw [level_relabel]; exact fun _ => h.le_level _
 · simp_rw [strict_relabel]; exact fun _ => h.strict_le _
lemma shift (h:Tracks φ f F) (c):Tracks φ (fun i => (f i).shift c) (F.shift c):=
 h.relabel _
lemma const (c):Tracks φ (fun _ => Score.const c) (Score.const c):=by
 constructor
 · intro a
   simp_rw [level_const]
   by_cases h:a≤c
   · simp only [ite_eq_left h]; exact le_top
   · simp only [ite_eq_right h]; exact (map_bot φ).le
 · intro a
   simp_rw [strict_const]
   by_cases h:a<c
   · simp only [ite_eq_left h]; exact (map_top φ).ge
   · simp only [ite_eq_right h]; exact bot_le
lemma zero:Tracks φ (fun _ => 0) 0 := .const _
lemma scale (h:Tracks φ f F) (c):
  Tracks φ (fun i => (f i).scale c) (F.scale c):=by
 rcases lt_or_ge 0 c with hc|hc
 · simp_rw [Score.scale,dite_eq_left hc]
   exact h.relabel _
 · simp_rw [scale_of_nonpos _ hc]
   exact .zero
lemma op (h:Tracks φ f F):
  Tracks (X:=fun i => (X i)ᵒᵈ) (BoundedLatticeHom.dual φ) (fun i => (f i).op) F.op:=by
 constructor
 · intro a
   simp_rw [level_op]
   exact h.strict_le _
 · intro a
   simp_rw [strict_op]
   exact h.le_level _
section
variable [∀ i,HasGap (X i)] [HasGap Y]
lemma inf (hf:Tracks φ f F) (hg:Tracks φ g G):
  Tracks φ (fun i => f i⊓g i) (F⊓G):=by
 constructor
 · intro a; simp_rw [level_inf]
   exact (map_inf φ _ _).le.trans (inf_le_inf (hf.le_level _) (hg.le_level _))
 · intro a; simp_rw [strict_inf]
   exact (inf_le_inf (hf.strict_le _) (hg.strict_le _)).trans (map_inf φ _ _).ge
lemma sup (hf:Tracks φ f F) (hg:Tracks φ g G):
  Tracks φ (fun i => f i⊔g i) (F⊔G):=by
 constructor
 · intro a; simp_rw [level_sup]
   exact (map_sup φ _ _).le.trans (sup_le_sup (hf.le_level _) (hg.le_level _))
 · intro a; simp_rw [strict_sup]
   exact (sup_le_sup (hf.strict_le _) (hg.strict_le _)).trans (map_sup φ _ _).ge
lemma le_level_add (hf:Tracks φ f F) (hg:Tracks φ g G) (t):
  φ (fun i => (f i+g i).level t)≤(F+G).level t:=
 le_level_add_iff.mpr fun a b h =>
  calc
   _≤φ (fun i => (f i).level a⊔(g i).level b):=
    OrderHomClass.mono φ fun _ => level_add_le_sup h.le
   _≤_:=(map_sup φ _ _).le.trans (sup_le_sup (hf.le_level a) (hg.le_level b))
lemma add (hf:Tracks φ f F) (hg:Tracks φ g G):
  Tracks φ (fun i => f i+g i) (F+G) where
 le_level:=hf.le_level_add hg
 strict_le t:=by
  have h:=hf.op.le_level_add hg.op (-t)
  simp_rw [← op_add,level_op,neg_neg] at h
  exact h
lemma eval {ι:Type*} {x:ι → ∀ i,Score (X i)} {y:ι → Score Y}
  (h : ∀ j,Tracks φ (x j) (y j)) (e:Term ι):
  Tracks φ (fun i => e.eval (fun j => x j i)) (e.eval y):=by
 induction e with
 | atom j => exact h j
 | const _ => exact .const _
 | shift _ _ h => exact h.shift _
 | scale _ _ h => exact h.scale _
 | inf _ _ h k => exact h.inf k
 | add _ _ h k => exact h.add k
end
section
variable {U:I → Type*} {V:Type*} [∀ i,CompleteLattice (U i)] [CompleteLattice V]
variable {ψ:BoundedLatticeHom (∀ i,U i) V}
lemma map (h:Tracks φ f F) (s : ∀ i,X i → U i) (t:Y → V)
  (hs : ∀ i,IsMap (s i)) (ht:IsMap t)
  (comm : ∀ x,ψ (fun i => s i (x i))=t (φ x)):
  Tracks ψ (fun i => (f i).map _ (hs i)) (F.map _ ht):=by
 constructor
 · intro a; simp_rw [level_map]; rw [comm]; exact ht.mono (h.le_level _)
 · intro a; simp_rw [strict_map]; rw [comm]; exact ht.mono (h.strict_le _)
end
open Set
def restrictHom (φ:BoundedLatticeHom (∀ i,X i) Y) (x : ∀ i,X i):
  BoundedLatticeHom (∀ i,Iic (x i)) (Iic (φ x)) where
 toFun z:=⟨φ (fun i => z i),OrderHomClass.mono φ fun i => (z i).2⟩
 map_sup' _ _:=Subtype.ext (map_sup φ _ _)
 map_inf' _ _:=Subtype.ext (map_inf φ _ _)
 map_top':=rfl
 map_bot':=Subtype.ext (map_bot φ)
lemma restrict [∀ i,HasGap (X i)] [HasGap Y] (h:Tracks φ f F) (x : ∀ i,X i):
  Tracks (restrictHom φ x) (fun i => (f i).restrict (x i)) (F.restrict (φ x)):=
 h.map _ _ _ _ fun _ => Subtype.ext (map_inf φ _ _)
end Tracks
end CurveBSD.BSD.P2.Score
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.P2
open SharedCat
def Score.Split {X:Type*} [CompleteLattice X] (f:Score X):Prop:=
 ∀ a,IsComplemented (f.level a)
namespace Primary
def Uniform (u:Ultrafilter ℕ) {X:ℕ → Type*} [∀ n,CompleteLattice (X n)]
  (f : ∀ n,Score (X n)):Prop:=
 ∃ a b, ∀ᶠ n in u,Score.const a≤f n∧f n≤Score.const b
universe i j
variable (u:Ultrafilter ℕ)
variable (X:ℕ → Type i)
  [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
  [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable (Y:Type j) [CompleteLattice Y] [MetricSpace Y]
  [LengthLattice Y] [CompleteSpace Y]
structure Transport where
 Z:Type i
 [latticeZ:CompleteLattice Z]
 [metricZ:MetricSpace Z]
 [lengthZ:LengthLattice Z]
 [completeZ:CompleteSpace Z]
 cut:(∀ n,X n) → Z
 cut_mono : ∀ {x y},(∀ᶠ n in u,x n≤y n) → cut x≤cut y
 cut_inf : ∀ x y,cut (fun n => x n⊓y n)=cut x⊓cut y
 cut_sup : ∀ x y,cut (fun n => x n⊔y n)=cut x⊔cut y
 cut_bot:cut (fun _ => ⊥)=⊥
 cut_top:cut (fun _ => ⊤)=⊤
 tendsto : ∀ x,Tendsto (fun n => size (x n)) ↑u (𝓝 (size (cut x)))
 bar:(∀ n,Score (X n)) → Score Z
 level_bar : ∀ {f},Uniform u f → ∀ a,
  (bar f).level a = ⨅ b<a,cut fun n => (f n).level b
 mass:size (⊤:Y)=size (⊤:Z)
 send:(∀ n,Score (X n)) → Score Y
 send_congr : ∀ {f g},(∀ᶠ n in u,f n=g n) → send f=send g
 send_bounds : ∀ {a b f},(∀ᶠ n in u,Score.const a≤f n∧f n≤Score.const b) →
  Score.const a ≤ send f ∧ send f ≤ Score.const b
 send_shift : ∀ {f},Uniform u f → ∀ c,
  send (fun n => (f n).shift c)=(send f).shift c
 send_scale : ∀ {f},Uniform u f → ∀ c,
  send (fun n => (f n).scale c)=(send f).scale c
 send_add_le : ∀ {f g},Uniform u f → Uniform u g →
  send (fun n => f n + g n) ≤ send f + send g
 send_mono : ∀ {f g},Uniform u f → Uniform u g →
  (∀ᶠ n in u, (g n).Split) → (∀ᶠ n in u, f n ≤ g n) → send f ≤ send g
 le_trace_send_inf : ∀ {f},Uniform u f → ∀ b,
  (bar f⊓Score.const b).trace≤(send f⊓Score.const b).trace
namespace Transport
noncomputable instance projection1921L77p1:BsdAux.TypeOf (@latticeZ) := @latticeZ
noncomputable instance projection1921L77p2:BsdAux.TypeOf (@metricZ) := @metricZ
noncomputable instance projection1921L77p3:BsdAux.TypeOf (@lengthZ) := @lengthZ
noncomputable instance projection1921L77p4:BsdAux.TypeOf (@completeZ) := @completeZ
variable {u X Y}
structure Rec (tr:Transport u X Y) (f : ∀ n,Score (X n)):Prop where
 uniform:Uniform u f
 law:(tr.send f).law=(tr.bar f).law
 mono : ∀ {g},Uniform u g → (∀ᶠ n in u,g n≤f n) → tr.send g≤tr.send f
end Transport
section Uniform
open Score
variable {u}
variable {L:ℕ → Type*} [∀ n,CompleteLattice (L n)]
  {f g : ∀ n,Score (L n)}
lemma Uniform.congr (h:Uniform u f) (he : ∀ᶠ n in u,f n=g n):Uniform u g:=by
 obtain ⟨a,b,hab⟩:=h
 refine ⟨a,b, ?_⟩
 filter_upwards [he,hab] with n hn
 exact hn ▸ id
lemma Uniform.const (c):Uniform u (X:=L) (fun _ => Score.const c):=
 ⟨c,c, .of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩
lemma Uniform.zero:Uniform u (X:=L) (fun _ => 0) := .const 0
lemma Uniform.shift (h:Uniform u f) (c):Uniform u (fun n => (f n).shift c):=by
 obtain ⟨a,b,hab⟩:=h
 refine ⟨a+c,b+c, ?_⟩
 filter_upwards [hab] with n
 rw [← shift_const, ← shift_const,shift_le_shift,shift_le_shift]
 exact id
lemma Uniform.scale (h:Uniform u f) (c):Uniform u (fun n => (f n).scale c):=by
 rcases lt_or_ge 0 c with hpos|hn
 · obtain ⟨a,b,hab⟩:=h
   refine ⟨c*a,c*b, ?_⟩
   filter_upwards [hab] with n
   rw [← scale_const hpos.le, ← scale_const hpos.le,
    scale_le_scale _ _ hpos,scale_le_scale _ _ hpos]
   exact id
 · simp_rw [scale_of_nonpos _ hn]
   exact .zero
variable [∀ n,HasGap (L n)]
lemma Uniform.inf (hf:Uniform u f) (hg:Uniform u g):
  Uniform u (fun n => f n⊓g n):=by
 obtain ⟨a,b,hf⟩:=hf
 obtain ⟨c,d,hg⟩:=hg
 refine ⟨min a c,b, ?_⟩
 filter_upwards [hf,hg] with n hn h'n
 exact ⟨le_inf ((const_mono (min_le_left ..)).trans hn.1)
  ((const_mono (min_le_right ..)).trans h'n.1),inf_le_of_left_le hn.2⟩
lemma Uniform.add (hf:Uniform u f) (hg:Uniform u g):
  Uniform u (fun n => f n+g n):=by
 obtain ⟨a,b,hf⟩:=hf
 obtain ⟨c,d,hg⟩:=hg
 refine ⟨a+c,b+d, ?_⟩
 filter_upwards [hf,hg] with n hn h'n
 rw [← const_add_const, ← const_add_const]
 exact ⟨add_mono hn.1 h'n.1,add_mono hn.2 h'n.2⟩
end Uniform
namespace Transport
open Score
variable {u X Y} (tr:Transport u X Y) {f g : ∀ n,Score (X n)}
lemma cut_congr {x y : ∀ n,X n} (h : ∀ᶠ n in u,x n=y n):tr.cut x=tr.cut y:=
 le_antisymm (tr.cut_mono <| h.mono fun _ => Eq.le) (tr.cut_mono <| h.mono fun _ => Eq.ge)
lemma cut_le_level_bar (hf:Uniform u f) (a):
  tr.cut (fun n => (f n).level a)≤(tr.bar f).level a:=by
 rw [tr.level_bar hf]
 exact le_iInf₂ fun b hba => tr.cut_mono (.of_forall fun n => (f n).antitone hba.le)
lemma bar_mono (hf:Uniform u f) (hg:Uniform u g) (h : ∀ᶠ n in u,f n≤g n):
  tr.bar f≤tr.bar g:=fun a => by
 rw [tr.level_bar hf,tr.level_bar hg]
 exact iInf₂_mono fun b _ => tr.cut_mono (h.mono fun _ hn => hn b)
lemma bar_congr (hf:Uniform u f) (h : ∀ᶠ n in u,f n=g n):
  tr.bar f=tr.bar g:=
 le_antisymm (tr.bar_mono hf (hf.congr h) <| h.mono fun _ => Eq.le)
  (tr.bar_mono (hf.congr h) hf <| h.mono fun _ => Eq.ge)
lemma Rec.congr {tr:Transport u X Y} (h:tr.Rec f) (he : ∀ᶠ n in u,f n=g n):
  tr.Rec g where
 uniform:=h.uniform.congr he
 law:=by rw [← tr.send_congr he, ← tr.bar_congr h.uniform he]; exact h.law
 mono hx he':=by
  rw [← tr.send_congr he]
  apply h.mono hx
  filter_upwards [he,he'] with n hn hn'
  simpa only [hn] using hn'
lemma send_bounded (hf:Uniform u f):(tr.send f).Bounded:=by
 obtain ⟨a,b,hf⟩:=hf
 exact ⟨a,b,tr.send_bounds hf⟩
@[simp] lemma send_const (c):tr.send (fun _ => const c)=const c:=
 have h:=tr.send_bounds (a:=c) (b:=c) (f:=fun _ => const c)
  (.of_forall fun _ => ⟨le_rfl,le_rfl⟩)
 le_antisymm h.2 h.1
@[simp] lemma send_zero:tr.send (fun _ => 0)=0:=tr.send_const 0
def cutHom:BoundedLatticeHom (∀ n,X n) tr.Z where
 toFun:=tr.cut
 map_sup':=tr.cut_sup
 map_inf':=tr.cut_inf
 map_top':=tr.cut_top
 map_bot':=tr.cut_bot
lemma tracks (hf:Uniform u f):Tracks tr.cutHom f (tr.bar f):=
 .of_level (tr.level_bar hf)
@[simp] lemma bar_const (c):tr.bar (fun _ => const c)=const c:=
 (tr.tracks (.const c)).unique (.const c)
@[simp] lemma bar_zero:tr.bar (fun _ => 0)=0:=tr.bar_const 0
lemma bar_bounded (hf:Uniform u f):(tr.bar f).Bounded:=by
 obtain ⟨a,b,h⟩:=hf
 have hf:Uniform u f:=⟨a,b,h⟩
 exact ⟨a,b,
  (tr.bar_const a).ge.trans (tr.bar_mono (.const _) hf (h.mono fun _ => And.left)),
  (tr.bar_mono hf (.const _) (h.mono fun _ => And.right)).trans (tr.bar_const b).le⟩
lemma bar_shift (hf:Uniform u f) (c):
  tr.bar (fun n => (f n).shift c)=(tr.bar f).shift c:=
 (tr.tracks (hf.shift c)).unique ((tr.tracks hf).shift c)
lemma bar_scale (hf:Uniform u f) (c):
  tr.bar (fun n => (f n).scale c)=(tr.bar f).scale c:=
 (tr.tracks (hf.scale c)).unique ((tr.tracks hf).scale c)
lemma bar_inf (hf:Uniform u f) (hg:Uniform u g):
  tr.bar (fun n => f n⊓g n)=tr.bar f⊓tr.bar g:=
 (tr.tracks (hf.inf hg)).unique ((tr.tracks hf).inf (tr.tracks hg))
lemma bar_add (hf:Uniform u f) (hg:Uniform u g):
  tr.bar (fun n => f n+g n)=tr.bar f+tr.bar g:=
 (tr.tracks (hf.add hg)).unique ((tr.tracks hf).add (tr.tracks hg))
end Transport
end Primary
end BSD.P2
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Set
namespace BSD.P2
open SharedCat
variable {M:Type*}
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
def Law (r:Term M → ℝ → ℝ) (K:X) (d:M → ℝ → X):Prop:=
 ∃ f:M → Score (Iic K),(∀ m a,((f m).level a:X)=d m a) ∧
  ∀ e a,size ((e.eval f).level a)=r e a
variable {r:Term M → ℝ → ℝ} {K:X} {d:M → ℝ → X}
def Law.scores (h:Law r K d):M → Score (Iic K):=h.choose
lemma Law.level (h:Law r K d) (m a):((h.scores m).level a:X)=d m a:=
 h.choose_spec.1 m a
lemma Law.size_eval (h:Law r K d) (e a):size ((e.eval h.scores).level a)=r e a:=
 h.choose_spec.2 e a
lemma Law.le (h:Law r K d) (m a):d m a≤K:=by
 rw [← h.level]
 exact ((h.scores m).level a).2
variable {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
open Filter in
lemma valid_of_rank_match {u:ℝ → X} (hu:Antitone u) (f:Score Y)
  (hr : ∀ a,size (u a)=size (f.level a))
  (ht:size (⊤:X)=size (⊤:Y)):Score.Valid u:=by
 apply Score.valid_of_limits hu
 · intro a
   apply tendsto_iff_dist_tendsto_zero.mpr
   refine (tendsto_iff_dist_tendsto_zero.mp (f.tendsto_level_left a)).congr' ?_
   filter_upwards [self_mem_nhdsWithin] with b hb
   have h:b≤a:=(mem_Iio.mp hb).le
   rw [dist_eq_size_sub (f.antitone h),dist_eq_size_sub (hu h),hr,hr]
 · apply tendsto_iff_dist_tendsto_zero.mpr
   refine (tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atBot).congr (fun a => ?_)
   rw [dist_comm,dist_comm (u _),dist_eq_size_sub le_top,dist_eq_size_sub le_top,ht,hr]
 · apply tendsto_iff_dist_tendsto_zero.mpr
   refine (tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atTop).congr (fun a => ?_)
   simp [hr]
structure RoomMap (φ:X → Y):Prop where
 inf (x y):φ (x⊓y)=φ x⊓φ y
 sup (x y):φ (x⊔y)=φ x⊔φ y
 size_eq (x):size (φ x)=size x
namespace RoomMap
variable {φ:X → Y}
omit [CompleteSpace X] [CompleteSpace Y] in
section
lemma mono (h:RoomMap φ):Monotone φ:=
 fun _ _ hle => inf_eq_left.mp ((h.inf _ _).symm.trans (congrArg φ (inf_eq_left.mpr hle)))
lemma bot (h:RoomMap φ):φ ⊥=⊥:=
 size_eq_zero.mp ((h.size_eq _).trans size_bot)
lemma isometry (h:RoomMap φ):Isometry φ:=by
 apply Isometry.of_dist_eq
 intro x y
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq,← h.sup,← h.inf,h.size_eq,h.size_eq]
lemma injective (h:RoomMap φ):Function.Injective φ:=h.isometry.injective
lemma le_iff (h:RoomMap φ) {x y}:φ x≤φ y ↔ x≤y:=by
 rw [← inf_eq_left, ← h.inf,h.injective.eq_iff,inf_eq_left]
def initial (h:RoomMap φ) (K:X) (x:Iic K):Iic (φ K):=⟨φ x,h.mono x.2⟩
lemma initial_map (h:RoomMap φ) (K:X):RoomMap (h.initial K) where
 inf _ _:=Subtype.ext (h.inf _ _)
 sup _ _:=Subtype.ext (h.sup _ _)
 size_eq x:=h.size_eq x
end
lemma initial_isMap (h:RoomMap φ) (K:X):Score.IsMap (h.initial K):=
 .of_continuous (h.initial_map K).mono (h.initial_map K).isometry.continuous
  (h.initial_map K).bot rfl
lemma law_iff (h:RoomMap φ):
  Law r (φ K) (fun m a => φ (d m a)) ↔ Law r K d:=by
 have mapped (f:M → Score (Iic K)) (e:Term M) (a:ℝ):
   size ((e.eval f).level a) =
    size ((e.eval fun m => (f m).map _ (h.initial_isMap K)).level a):=by
  rw [← e.map_eval _ _ _ (h.initial_map K).inf (h.initial_map K).sup]
  exact ((h.initial_map K).size_eq _).symm
 constructor
 · intro hh
   let u (m:M) (a:ℝ):Iic K:=⟨d m a,h.le_iff.mp (hh.le m a)⟩
   have valid (m:M):Score.Valid (u m):=by
    apply valid_of_rank_match _ (hh.scores m)
    · intro a
      rw [size_Iic,size_Iic,hh.level,h.size_eq]
    · exact (h.size_eq _).symm
    · intro a b hab
      apply (h.le_iff (x:=d m b) (y:=d m a)).mp
      rw [← hh.level, ← hh.level]
      exact (hh.scores m).antitone hab
   let f m:=Score.ofValid _ (valid m)
   refine ⟨f,fun _ _ => rfl,fun e a => ?_⟩
   have he:(fun m => (f m).map _ (h.initial_isMap K))=hh.scores:=by
    exact funext fun m => Score.ext fun a => Subtype.ext (hh.level m a).symm
   rw [mapped,he,hh.size_eval]
 · intro hh
   refine ⟨fun m => (hh.scores m).map _ (h.initial_isMap K),fun m a => ?_,fun e a => ?_⟩
   · exact congrArg φ (hh.level m a)
   · rw [← mapped,hh.size_eval]
end RoomMap
end BSD.P2
end CurveBSD
end
namespace CurveBSD.BSD.P2.Gauss
section
open scoped Classical
structure Format (P:Type) (ι:Type) where
 finite:Finite ι
 agrees:P → ι → ι → Prop
 equivalence (x:P):Equivalence (agrees x)
 sep {i j}:(∀ x,agrees x i j) → i=j
 splice (f:P → ι):Nonempty ι → ∃ i, ∀ x,agrees x i (f x)
 finite_support:Set.Finite {x | ¬ ∀ i j,agrees x i j}
lemma Format.ext {P:Type} {ι:Type} {a₁ a₂:Format P ι}
  (h1:a₁.agrees=a₂.agrees):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Format.mk.injEq]
 exact h1
variable {P Q R I J K:Type}
namespace Format
def support (F:Format P I):Set P:={x | ¬ ∀ i j,F.agrees x i j}
def On (F:Format P I) (S:Set P):Prop:=F.support⊆S
lemma refl (F:Format P I) (x:P) (i:I):F.agrees x i i:=(F.equivalence x).refl _
lemma off {F:Format P I} {x:P} (h:x∉F.support) : ∀ i j,F.agrees x i j:=
 not_not.mp h
def prod (F:Format P I) (G:Format P J):Format P (I×J) where
 finite:=by have:=F.finite; have:=G.finite; infer_instance
 agrees x a b:=F.agrees x a.1 b.1∧G.agrees x a.2 b.2
 equivalence x:=by
  have f:=F.equivalence x
  have g:=G.equivalence x
  exact
   ⟨fun _ => ⟨f.refl _,g.refl _⟩,fun h => ⟨f.symm h.1,g.symm h.2⟩,
    fun h k => ⟨f.trans h.1 k.1,g.trans h.2 k.2⟩⟩
 sep h:=Prod.ext (F.sep <| fun x => (h x).1) (G.sep <| fun x => (h x).2)
 splice f h:=by
  obtain ⟨i,hi⟩:=F.splice (fun x => (f x).1) (h.map Prod.fst)
  obtain ⟨j,hj⟩:=G.splice (fun x => (f x).2) (h.map Prod.snd)
  exact ⟨(i,j),fun x => ⟨hi x,hj x⟩⟩
 finite_support:=by
  refine (F.finite_support.union G.finite_support).subset fun x hx => ?_
  by_contra h
  have e:x∉F.support∧x∉G.support:=not_or.mp h
  exact hx fun _ _ => ⟨off e.1 _ _,off e.2 _ _⟩
@[simp]
lemma prod_agrees {F:Format P I} {G:Format P J} {x:P} {a b:I×J}:
  (F.prod G).agrees x a b ↔ F.agrees x a.1 b.1∧G.agrees x a.2 b.2:=Iff.rfl
def leg (x:P) (I:Type) [Finite I]:Format P I where
 finite := ‹_›
 agrees y i j:=x=y → i=j
 equivalence _:=⟨fun _ _ => rfl,fun h e => (h e).symm,fun h k e => (h e).trans (k e)⟩
 sep h:=h x rfl
 splice f _:=⟨f x,fun _ => congrArg f⟩
 finite_support:=(Set.finite_singleton x).subset <| by
  intro y hy
  by_contra h
  exact hy fun _ _ e => (h e.symm).elim
@[simp]
lemma leg_agrees {x y:P} [Finite I] {i j:I}:
  (leg x I).agrees y i j ↔ (x=y → i=j):=Iff.rfl
section pi
variable {L:Type} [Finite L] {ι:L → Type} [∀ l,Finite (ι l)]
def pi (x:L → P):Format P (∀ l,ι l) where
 finite:=inferInstance
 agrees y i j := ∀ l,x l=y → i l=j l
 equivalence _:=
  ⟨fun _ _ _ => rfl,fun h l e => (h l e).symm,fun h k l e => (h l e).trans (k l e)⟩
 sep h:=funext (fun l => h (x l) l rfl)
 splice f _:=⟨fun l => f (x l) l,by intros y l e; subst y; rfl⟩
 finite_support:=(Set.finite_range x).subset <| by
  intro y hy
  by_contra h
  exact hy fun _ _ l e => (h ⟨l,e⟩).elim
@[simp]
lemma pi_agrees {x:L → P} {y:P} {i j : ∀ l,ι l}:
  (pi x).agrees y i j ↔ ∀ l,x l=y → i l=j l:=Iff.rfl
end pi
def map (F:Format P I) (f:P → Q):Format Q I where
 finite:=F.finite
 agrees y i j := ∀ x,f x=y → F.agrees x i j
 equivalence _:=
  ⟨fun _ x _ => F.refl x _,fun h x e => (F.equivalence x).symm (h x e),
   fun h k x e => (F.equivalence x).trans (h x e) (k x e)⟩
 sep h:=F.sep (fun x => h (f x) x rfl)
 splice g h:=by
  obtain ⟨i,hi⟩:=F.splice (g∘f) h
  exact ⟨i,by rintro _ x rfl; exact hi x⟩
 finite_support:=(F.finite_support.image f).subset <| by
  intro y hy
  by_contra h
  exact hy fun i j x e => off (fun a => h ⟨x,a,e⟩) i j
@[simp]
lemma map_agrees {F:Format P I} {f:P → Q} {y:Q} {i j}:
  (F.map f).agrees y i j ↔ ∀ x,f x=y → F.agrees x i j:=Iff.rfl
@[simp]
lemma prod_map (F:Format P I) (G:Format P J) (f:P → Q):
  (F.prod G).map f=(F.map f).prod (G.map f):=by
 apply Format.ext; funext y i j; apply propext; simp [forall_and]
@[simp]
lemma leg_map (x:P) (I:Type) [Finite I] (f:P → Q):
  (leg x I).map f=leg (f x) I:=by
 apply Format.ext; funext y i j; apply propext
 simp only [map_agrees,leg_agrees]
 exact ⟨fun h e => h x e rfl,fun h _ e a => h (a.symm ▸ e)⟩
def Local (F:Format P I) (x:P) {A:Type*} (u:I → A):Prop:=
 ∀ {i j},F.agrees x i j → u i=u j
def Morph (F:Format P I) (G:Format P J) (u:I → J):Prop:=
 ∀ {x i j},F.agrees x i j → G.agrees x (u i) (u j)
inductive Sep (F:Format P I):(I → ℚ) → Prop
 | one:Sep F 1
 | mono {x:P} {u}:F.Local x u → Sep F u
 | mul {u v}:Sep F u → Sep F v → Sep F (fun i => u i*v i)
namespace Sep
variable {F:Format P I} {G:Format P J}
lemma congr {u v:I → ℚ} (h:F.Sep u) (e : ∀ i,u i=v i):F.Sep v:=
 funext e ▸ h
lemma const [Nonempty P] (a:ℚ):F.Sep (fun _ => a):=
 .mono (x:=Classical.ofNonempty) (fun _ => rfl)
lemma comp {u} (h:G.Sep u) (f:I → J) (hf:F.Morph G f):
  F.Sep (fun i => u (f i)):=by
 induction h with
 | one => exact .one
 | @mono x _ hx => exact .mono (x:=x) (fun e => hx (hf e))
 | mul _ _ a b => exact .mul a b
lemma finset_prod {ι:Type*} {s:Finset ι} {u:ι → I → ℚ} (h : ∀ k∈s,F.Sep (u k)):
  F.Sep (fun i => ∏ k∈s,u k i):=by
 induction s using Finset.induction_on with
 | empty => simp only [Finset.prod_empty]; exact .one
 | @insert k s hk ih =>
   simp only [Finset.prod_insert hk]
   exact .mul (h k (by simp)) (ih (fun l hl => h l (by simp [hl])))
lemma eq_test [DecidableEq J] (f g:I → J) (hf:F.Morph G f) (hg:F.Morph G g):
  F.Sep (fun i => if f i=g i then 1 else 0):=by
 let w (x:P) (i:I):ℚ:=if G.agrees x (f i) (g i) then 1 else 0
 let s:=G.finite_support.toFinset
 have hs (x:P):x∈s ↔ x∈G.support:=Set.Finite.mem_toFinset _
 have hwn (x:P):F.Sep (w x):=by
  apply Sep.mono (x:=x)
  intro i j e
  let E:=G.equivalence x
  have he:G.agrees x (f i) (g i) ↔ G.agrees x (f j) (g j):=
   ⟨fun a => E.trans (E.symm (hf e)) (E.trans a (hg e)),
    fun a => E.trans (hf e) (E.trans a (E.symm (hg e)))⟩
  simp [w,he]
 refine (Sep.finset_prod (s:=s) (fun x _ => hwn x)).congr fun i => ?_
 split
 next h => exact Finset.prod_eq_one (fun x _ => by simp [w,h,refl])
 next h =>
  have nh : ¬ ∀ x,G.agrees x (f i) (g i):=mt G.sep h
  obtain ⟨x,hx⟩:=not_forall.mp nh
  have hxs:x∈s:=(hs x).mpr (fun e => hx (e _ _))
  exact Finset.prod_eq_zero hxs (by simp [w,hx])
end Sep
end Format
end
section
open scoped Classical
def Tripod:Type:=Option (Fin 3×Set.Ioi (0:ℝ))
namespace Tripod
instance:Zero Tripod:=⟨none⟩
def rad (t:Tripod):ℝ:=
 match t with
 | none => 0
 | some (_,r) => r
def ray (i:Fin 3) (x:ℝ):Tripod:=
 if h:0<x then some (i,⟨x,h⟩) else 0
@[simp] theorem ray_zero (i:Fin 3):ray i 0=0:=by simp [ray]
end Tripod
abbrev Point (d:Type):=ℝ×(d → Tripod)
abbrev Plane (d:Type):=ℝ×(d → ℝ)
structure Page (d:Type) where
 pos:d → Fin 3
 neg:d → Fin 3
 ne (i:d):pos i≠neg i
variable {d:Type}
def e:Point d:=(1,0)
def Page.place (p:Page d) (x:Plane d):Point d:=
 (x.1,fun i =>
  if 0≤x.2 i then Tripod.ray (p.pos i) (x.2 i)
  else Tripod.ray (p.neg i) (-x.2 i))
@[simp]
lemma Page.place_axis (p:Page d) (a:ℝ):
  p.place (a,0)=(a,0):=by simp [place]; rfl
def pointNorm [Fintype d] (x:Point d):ℝ:=
 Real.sqrt (x.1^2 + ∑ i,(x.2 i).rad^2)
def width [Fintype d] (s:Finset (Plane d)):ℝ:=
 open MeasureTheory ProbabilityTheory in
 if h:s.Nonempty then
  let μ:=gaussianReal 0 1
  Real.sqrt (2*Real.pi) *
   ∫ g:Plane d,
    (s.sup' h fun x => g.1*x.1 + ∑ i,g.2 i*x.2 i)
     ∂(μ.prod (Measure.pi fun _ => μ))
 else 0
abbrev SVal (d:Type):Type 1:=
 ⦃I:Type⦄ → Format (Point d) I → (I → ℚ) → ℝ
open Format
abbrev ends (n m:Type) [Finite n] [Finite m]:
  Format (Point d) (n×m):=(leg e n).prod (leg 0 m)
structure Scalar (p:SVal d):Prop where
 zero {I} (F:Format (Point d) I):p F 0=0
 one_le {I} (F:Format (Point d) I) (a:I → ℚ):a≠0 → 1≤p F a
 mul {I J} (F:Format (Point d) I) (G:Format (Point d) J) (a b):
  p (F.prod G) (fun ij => a ij.1*b ij.2)=p F a*p G b
 restrict {I J} [Fintype I] (F:Format (Point d) I) (G:Format (Point d) J)
   (a:I → ℚ) (K:J×I → ℚ):
  (G.prod F).Sep K → p G (fun j => ∑ i,K (j,i)*a i)≤p F a
 diag (n:Type) [Fintype n] [DecidableEq n]:
  p (ends n n) (fun ij => if ij.1=ij.2 then 1 else 0)=Fintype.card n
def combine (w:ℝ) {J:Type} [Fintype J] [Nonempty J] (v:J → ℝ):ℝ:=
 if 0<w then (∑ j,(v j)^w⁻¹)^w
 else Finset.univ.sup' Finset.univ_nonempty v
def blockSum {L J:Type} [Fintype J] {ι:J → L → Type}
  (A:(j:J) → (∀ l,ι j l) → ℚ)
  (v : ∀ l,(Σ j,ι j l)):ℚ:=
 ∑ j:J,
  if h : ∀ l,(v l).1=j then A j (fun l => h l ▸ (v l).2) else 0
def tagCost [Fintype d] (s:Finset (Point d)):ℝ:=
 (2:ℝ)^(max 1 (∑ x∈s,pointNorm x))
def mirror (x:Point d):Point d:=(1-x.1,x.2)
@[simp] theorem mirror_zero:mirror (0:Point d)=e:=by simp [mirror,e]
@[simp] theorem mirror_e:mirror (e:Point d)=0:=by simp [mirror,e]
structure Geometric [Fintype d] (p:SVal d):Prop extends Scalar p where
 add (s:Finset (Point d)) {I} (F:Format (Point d) I) (h:F.On s) (u v:I → ℚ):
  p F (u+v)≤tagCost s*max (p F u) (p F v)
 width_nonneg (s:Finset (Plane d)):0≤width s
 width_pair (x y:Plane d):
  width {x,y}=Real.sqrt ((x.1-y.1)^2 + ∑ i,(x.2 i-y.2 i)^2)
 homogeneity (P:Page d) (t:ℝ) (ht:0<t)
   {I} (F:Format (Plane d) I) (u:I → ℚ):
  p (F.map (fun x => P.place (t•x))) u=(p (F.map P.place) u)^t
 page_law (P:Page d) (s:Finset (Plane d)) (hs:s.Nonempty)
   {J:Type} [Fintype J] [Nonempty J] {ι:J → s → Type} [∀ j x,Finite (ι j x)]
   (A:(j:J) → (∀ x,ι j x) → ℚ):
  p (pi (fun x:s => P.place x)) (blockSum A) =
   combine (width s) (fun j => p (pi (fun x:s => P.place x)) (A j))
namespace Scalar
variable {p:SVal d}
variable (hp:Scalar p)
include hp
variable {I J:Type} {F:Format (Point d) I} {G:Format (Point d) J}
lemma nonneg (F:Format (Point d) I) (a:I → ℚ):0≤p F a:=by
 by_cases h:a=0
 · rw [h,hp.zero]
 · exact zero_le_one.trans (hp.one_le _ _ h)
lemma pos (F:Format (Point d) I) {a:I → ℚ} (ha:a≠0):0<p F a:=
 zero_lt_one.trans_le (hp.one_le _ _ ha)
lemma comp_le (a:J → ℚ) (f:I → J) (hf:F.Morph G f):
  p F (fun i => a (f i))≤p G a:=by
 have:=G.finite
 let:=Fintype.ofFinite J
 let K (ij:I×J):ℚ:=if f ij.1=ij.2 then 1 else 0
 have h:(F.prod G).Sep K:=
  Sep.eq_test (G:=G) _ _ (fun h => hf h.1) (fun h => h.2)
 have e:=hp.restrict G F a K h
 simpa [K] using e
lemma reindex (a:J → ℚ) (f:I ≃ J)
  (hf : ∀ {x i i'},F.agrees x i i' ↔ G.agrees x (f i) (f i')):
  p F (fun i => a (f i))=p G a:=by
 apply le_antisymm
 · exact hp.comp_le a f (fun h => hf.mp h)
 · have h:G.Morph F f.symm:=by
    intro x j j' e
    apply hf.mpr
    simpa using e
   simpa using hp.comp_le (fun i => a (f i)) f.symm h
lemma reindex_of_eq {a:I → ℚ} {b:J → ℚ} (f:I ≃ J)
  (hf : ∀ {x i i'},F.agrees x i i' ↔ G.agrees x (f i) (f i'))
  (h : ∀ i,a i=b (f i)):p F a=p G b:=by
 rw [funext h]
 exact hp.reindex b f hf
lemma scale_le (a:I → ℚ) {q:I → ℚ} (h:F.Sep q):
  p F (fun i => q i*a i)≤p F a:=by
 have:=F.finite
 let:=Fintype.ofFinite I
 have K:(F.prod F).Sep
   (fun ii => q ii.1*if ii.1=ii.2 then 1 else 0):=
  (h.comp (F:=F.prod F) Prod.fst (fun e => e.1)).mul (Sep.eq_test (G:=F)
   _ _ (fun e => e.1) (fun e => e.2))
 simpa using hp.restrict F F a _ K
lemma sep_le {q:I → ℚ} (h:F.Sep q):p F q≤1:=by
 have hq:=hp.scale_le (fun _ => 1) h
 simp only [mul_one] at hq
 apply hq.trans
 let G:Format (Point d) _:=ends Unit Unit
 let b (i:Unit×Unit):ℚ:=if i.1=i.2 then 1 else 0
 have hfg:F.Morph G (fun _ => ((),())):=fun _ => G.refl _ _
 calc p F (fun _ => 1)
   = p F (fun _ => b ((),())):=by simp [b]
  _≤p G b:=hp.comp_le _ _ hfg
  _=1:=(hp.diag Unit).trans (by simp)
lemma sep_eq {q:I → ℚ} (h:F.Sep q) (hq:q≠0):p F q=1:=
 le_antisymm (hp.sep_le h) (hp.one_le _ _ hq)
lemma one [Nonempty I] (F:Format (Point d) I):
  p F (fun _ => 1)=1:=hp.sep_eq .one one_ne_zero
end Scalar
def reversed (p:SVal d):SVal d:=
 fun _ F => p (F.map mirror)
lemma reversed_involutive (p:SVal d) : @reversed _ (reversed p)=p:=by
 funext I F u
 unfold reversed
 have h (x:Point d):mirror (mirror x)=x:=by simp [mirror]
 have:(F.map mirror).map mirror=F:=by
  apply Format.ext; funext x i j; apply propext
  constructor
  · intro a
    exact a _ (h x) x rfl
  · rintro a _ rfl _ rfl
    rwa [h] at a
 rw [this]
end
section
open scoped Classical
variable {d:Type} [Fintype d]
def planeDist (x y:Plane d):ℝ:=
 Real.sqrt ((x.1-y.1)^2 + ∑ i,(x.2 i-y.2 i)^2)
structure Climate (p:SVal d):Prop extends Scalar p where
 add (s:Finset (Point d)) : ∃ k:ℝ,0<k ∧
  ∀ {I} (F:Format (Point d) I),F.On s →
  ∀ (u v:I → ℚ),p F (u+v)≤k*max (p F u) (p F v)
 bit (P:Page d) (x y:Plane d):
  p (Format.pi fun t:({x,y}:Finset _) => P.place t)
   (blockSum (ι:=fun _ _ => Unit) (fun _:Bool => fun _ => 1)) =
   (2:ℝ)^planeDist x y
end
end CurveBSD.BSD.P2.Gauss
end
