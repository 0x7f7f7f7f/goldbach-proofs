import Conjectures.Goldbach.Bsd386Dispersion.Volume007
import Conjectures.Goldbach.Bsd386Dispersion.Volume013
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
def Cap {ι:Type} (z:Zoom ι) (f g:ι → EReal) (b:ι → ℝ) (d:ℝ):Prop:=
 ∀ a,d<a → ∀ᶠ i in z.ul,f i≤g i + ↑(b i+a)
namespace Cap
variable {ι:Type} {z:Zoom ι} {f g h:ι → EReal} {b c:ι → ℝ} {d e:ℝ}
lemma mono (w:Cap z f g b d) (l:d≤e):Cap z f g b e:=
 fun a h => w a (lt_of_le_of_lt l h)
lemma of_limit {k:ι → ℝ} (l:Tendsto k z.ul (𝓝 d))
  (w : ∀ᶠ i in z.ul,f i≤g i + ↑(b i+k i)):
  Cap z f g b d:=by
 intro a ha
 filter_upwards [w,l.eventually_le_const ha] with i hi le
 exact hi.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl le)))
lemma of_le_base (w : ∀ᶠ i in z.ul,f i≤g i + ↑(b i)):
  Cap z f g b 0:=
 .of_limit tendsto_const_nhds (by simpa)
lemma of_le (w:f ≤ᶠ[z.ul] g):Cap z f g 0 0:=
 .of_le_base (by simpa [EventuallyLE] using w)
lemma trans (w:Cap z f g b d) (v:Cap z g h c e):
  Cap z f h (b+c) (d+e):=by
 intro a ha
 let x:=(a+d-e)/2
 have xd:d<x:=by dsimp [x]; linarith
 have ye:e<a-x:=by dsimp [x]; linarith
 filter_upwards [w _ xd,v _ ye] with i we ve
 apply (we.trans (add_le_add ve le_rfl)).trans
 rw [add_assoc, ← EReal.coe_add,Pi.add_apply]
 rw [show c i+(a-x)+(b i+x)=b i+c i+a by ring]
lemma trans_zero (w:Cap z f g b d) (v:Cap z g h 0 0):
  Cap z f h b d:=by simpa using w.trans v
lemma zero_trans (w:Cap z f g 0 0) (v:Cap z g h b d):
  Cap z f h b d:=by simpa using w.trans v
lemma congr {f' g'} (w:Cap z f g b d) (a:f =ᶠ[z.ul] f') (r:g =ᶠ[z.ul] g'):
  Cap z f' g' b d:=
 (Cap.of_le a.symm.le).zero_trans (w.trans_zero (.of_le r.le))
lemma of_all_gt (w : ∀ d':ℝ,d<d' → Cap z f g b d'):
  Cap z f g b d:=by
 intro a ha
 obtain ⟨x,hx,hxa⟩:=exists_between ha
 exact w x hx a hxa
end Cap
abbrev Row:=Pair Point×ℕ
def loc (r:Row):Pair Point:=r.1
abbrev Tape (K L:Type) [CommSemiring K]:=Bose Point Row K L
abbrev Vec (K L:Type) [CommSemiring K]:=Signal Row K L
structure Shot (K:Type) [NontriviallyNormedField K] where
 L:Type
 [finite:Finite L]
 p:Flat.TF Point K
 bg:Factor Point K L
noncomputable instance projection1122L92p1:BsdAux.TypeOf (@Shot.finite) := @Shot.finite
structure View {ι:Type} (K:Type) [NontriviallyNormedField K] (z:Zoom ι) where
 s:ι → Shot K
 ok : ∀ᶠ i in z.ul,LocalTF (z.t i) (s i).p
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι}
structure World (v:View K z) where
 t : ∀ i,Tape K (v.s i).L
lemma World.ext {v:View K z} {a₁ a₂:World v}
  (h1:a₁.t=a₂.t):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [World.mk.injEq]
 exact h1
abbrev Run (v:View K z) := ∀ i,Vec K (v.s i).L
abbrev Sym (v:View K z) := ∀ i,(v.s i).L → K
variable {v:View K z}
def sym (v:View K z):Sym v →ₐ[K] Run v where
 toFun a i:=Signal.C (a i)
 map_add' _ _:=by ext i:1; simp
 map_zero':=by ext i:1; simp
 map_mul' _ _:=by ext i:1; simp
 map_one':=by ext i:1; simp
 commutes' _:=by
  ext i l:2
  simp [MvPolynomial.algebraMap_eq]
@[simp] lemma sym_apply (a:Sym v) (i):sym v a i=Signal.C (a i):=rfl
lemma scalar_signal (c:K) (i):
  algebraMap K (Run v) c i=Signal.C (fun _ => c):=by
 rw [← AlgHom.commutes (sym v)]
 rfl
def tap (x:Run v) (a:ι → Pair Point):World v:=⟨fun i => [(x i,a i)]⟩
namespace World
variable {w r s:World v}
instance:Preorder (World v) where
 le a b := ∀ᶠ i in z.ul,a.t i⊆b.t i
 le_refl _ := .of_forall fun _ => List.Subset.refl _
 le_trans _ _ _ h k:=(h.and k).mono fun _ p => List.Subset.trans p.1 p.2
lemma le:w≤r ↔ ∀ᶠ i in z.ul,w.t i⊆r.t i:=Iff.rfl
instance:OrderBot (World v) where
 bot:=⟨fun _ => []⟩
 bot_le _:=le.mpr (.of_forall fun _ => List.nil_subset _)
instance:Append (World v) where
 append a b:=⟨fun i => a.t i ++ b.t i⟩
@[simp] lemma bot_t (i):(⊥:World v).t i=[]:=rfl
@[simp] lemma tap_t (x:Run v) (a) (i):(tap x a).t i=[(x i,a i)]:=rfl
@[simp] lemma append_t (w r:World v) (i):(w ++ r).t i=w.t i ++ r.t i:=rfl
@[simp] lemma append_bot (w:World v):w ++ ⊥=w:=by apply World.ext; funext i; simp
@[simp] lemma bot_append (w:World v):⊥ ++ w=w:=by apply World.ext; funext i; simp
lemma assoc (w r s:World v):w ++ r ++ s=w ++ (r ++ s):=by apply World.ext; funext i; simp
lemma left:w≤w ++ r:=
 le.mpr (.of_forall fun _ _ h => List.mem_append_left _ h)
lemma right:r≤w ++ r:=
 le.mpr (.of_forall fun _ _ h => List.mem_append_right _ h)
lemma lub (h : w ≤ s) (k : r ≤ s) : w ++ r ≤ s := by
 rw [le] at *
 filter_upwards [h,k] with i l r _ h
 exact (List.mem_append.mp h).elim (fun h => l h) (fun h => r h)
lemma tap_le {x:Run v} {a}:tap x a≤w ↔ ∀ᶠ i in z.ul,(x i,a i)∈w.t i:=by
 simp [le]
def vars (w:World v) (i):=Bose.vars (w.t i)
lemma finite (w:World v) (i):(w.vars i).Finite:=Bose.finite_vars _
@[simp] lemma append_vars (w r:World v) (i):
  (w ++ r).vars i=w.vars i∪r.vars i:=
 Bose.vars_append _ _
@[simp] lemma tap_vars (x:Run v) (a) (i):
  (tap x a).vars i=Signal.vars (x i):=by simp [vars]
def factor (w:World v) (i):Factor Point K (v.s i).L:=
 Bose.fac (z.t i) loc (w.t i)
def joint (w:World v) (i):Factor Point K (v.s i).L:=
 (v.s i).bg*w.factor i
@[simp] lemma bot_factor (i):(⊥:World v).factor i=1:=Bose.fac_nil _ _
@[simp] lemma bot_joint (i):(⊥:World v).joint i=(v.s i).bg:=by simp [joint]
lemma joint_append {i} (h:Disjoint (s.vars i) (w.vars i)):
  (s ++ w).joint i=w.joint i*s.factor i:=by
 unfold joint factor
 rw [append_t,Bose.fac_append _ _ h]
 ac_rfl
def price (w:World v) (i:ι):EReal:=
 (w.joint i).price (v.s i).p
lemma price_mono (h:w≤r):w.price ≤ᶠ[z.ul] r.price:=by
 filter_upwards [le.mp h] with i h
 exact Bose.price_mono _ _ _ _ h
lemma cap (h:w≤r):Cap z w.price r.price 0 0:=
 .of_le (price_mono h)
def Sound (w:World v):Prop:=
 ∀ᶠ i in z.ul,(w.joint i).Bdd (v.s i).p
end World
open World
variable {w r s:World v} {b c:ι → ℝ} {d e:ℝ}
def Toll (w s:World v) (b:ι → ℝ) (d:ℝ):Prop:=
 Cap z (s ++ w).price w.price b d
namespace Toll
lemma weaken (h:Toll w s b d) (l:d≤e):Toll w s b e:=
 Cap.mono h l
lemma of_le (h:s≤w):Toll w s 0 0:=
 cap (lub h le_rfl)
lemma of_smaller (h : Toll w s b d) (l : r ≤ s ++ w) : Toll w r b d :=
 (cap (lub l right)).zero_trans h
lemma sound (h:Toll w s b d) (hw:w.Sound):(s ++ w).Sound:=by
 obtain ⟨a,ha⟩:=exists_gt d
 filter_upwards [hw,price_mono (right (w:=s) (r:=w)),h a ha] with i ok lo hi
 have nb:w.price i≠⊥:=ok.ne_bot
 have nt:w.price i≠⊤:=ok.ne_top
 exact ⟨ne_bot_of_le_ne_bot nb lo,
  ne_top_of_le_ne_top (EReal.add_ne_top nt (EReal.coe_ne_top _)) hi⟩
lemma before (h:Toll (s ++ w) r c e) (k:Toll w s b d):
  Toll w (r ++ s) (c+b) (e+d):=by
 rw [Toll,assoc]
 exact Cap.trans h k
lemma both_free (h:Toll (s ++ w) r c 0) (k:Toll w s b 0):
  Toll w (r ++ s) (c+b) 0:=by simpa using h.before k
lemma drop (h:Toll (s ++ w) r b d) (k:Toll w s 0 0):
  Toll w r b d:=by
 simpa using (h.before k).of_smaller (show r≤_ from left.trans left)
end Toll
def Bill (w s:World v) (b:ι → ℝ):Prop:=
 Cap z w.price (s ++ w).price (-b) 0
lemma Bill.free (w s:World v):Bill w s 0:=by
 rw [Bill,neg_zero]
 exact cap right
lemma Bill.before (h:Bill (s ++ w) r c) (k:Bill w s b):
  Bill w (r ++ s) (c+b):=by
 rw [Bill,assoc,neg_add_rev]
 simpa using Cap.trans k h
lemma Toll.peel (h:Toll (s ++ w) r b d)
  (k:Toll w s c 0) (l:Bill (r ++ w) s c):
  Toll w r b d:=by
 have c₁:=h.before k
 have c₂:s ++ (r ++ w)≤r ++ s ++ w:=
  lub (right.trans left) (lub (left.trans left) right)
 have e:=Cap.trans l ((cap c₂).zero_trans c₁)
 rw [show -c+(b+c)=b by abel,add_zero,zero_add] at e
 exact e
def Free (w s:World v):Prop:=
 ∀ ⦃r⦄,w≤r → Toll r s 0 0
namespace Free
lemma mono (h:Free w s) (l:w≤r):Free r s:=
 fun _ le => h (l.trans le)
lemma toll (h:Free w s):Toll w s 0 0:=h le_rfl
lemma of_le (l:s≤w):Free w s:=
 fun _ le => Toll.of_le (l.trans le)
lemma self (w:World v):Free w w := .of_le le_rfl
lemma append (h:Free w r) (k:Free w s):Free w (r ++ s):=by
 intro t l
 simpa using (h (l.trans right)).before (k l)
lemma import_taps (h:Free w s)
  (k : ∀ t:World v,w≤t → s≤t → Toll t r 0 0):Free w r:=by
 intro t l
 exact (k _ (l.trans right) left).drop (h l)
end Free
def Peel (S:ι → Set Row) (w r:World v):Prop:=
 w≤r ∧ ∃ R:ι → Set Row,
  (∀ i,(R i).Finite)∧(∀ᶠ i in z.ul,Disjoint (S i) (R i)) ∧
  ∀ t:World v,(∀ᶠ i in z.ul,Disjoint (t.vars i) (R i)) →
   ∀ ⦃b d⦄,Toll r t b d → Toll w t b d
namespace Peel
variable {S:ι → Set Row}
lemma le (p:Peel S w r):w≤r:=p.1
lemma refl:Peel S w w:=
 ⟨le_rfl,fun _ => ∅, fun _ => Set.finite_empty,by simp,fun _ _ _ _ => id⟩
lemma trans (p:Peel S w r) (q:Peel S r s):Peel S w s:=by
 rcases p with ⟨l,R,f,d,k⟩
 rcases q with ⟨l',R',f',d',k'⟩
 refine ⟨l.trans l',fun i => R i∪R' i,fun i => (f i).union (f' i), ?_, ?_⟩
 · simpa [Set.disjoint_union_right] using d.and d'
 · intro t e b a h
   simp only [Set.disjoint_union_right,eventually_and] at e
   exact k t e.1 (k' t e.2 h)
lemma toll (p:Peel S w r) (v : ∀ i,s.vars i⊆S i)
  (h:Toll r s b d):Toll w s b d:=by
 obtain ⟨_,R,_,dis,k⟩:=p
 exact k s (dis.mono fun i hi => hi.mono_left (v i)) h
lemma tap {x:Run v} {a} (p:Peel (fun i => Signal.vars (x i)) w r)
  (h:Toll r (BN.tap x a) b d):Toll w (BN.tap x a) b d:=
 p.toll (by simp) h
end Peel
end BSD.H.BN
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
open World
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z}
variable {w r:World v} {x y:Run v}
def Cheap (w:World v) (p:ι → Point) (b:ℝ) (x:Run v):Prop:=
 Free w (tap x fun i => (p i,b))
variable {p q:ι → Point} {a b:ℝ}
lemma tpos (t:Temp):0<(t:ℝ):=by positivity
lemma temp_iff {t:Temp} {p:Flat.TF Point K}
  (h:LocalTF t p) {x:K}:
  p.logVal x ≤ ↑(-a/(t:ℝ)) ↔ Deep a x:=by
 rw [h.temp.le_iff (tpos _),div_mul_cancel₀ _ (tpos t).ne']
 rfl
namespace Cheap
lemma mono (h:Cheap w p b x) (l:w≤r):Cheap r p b x:=
 Free.mono h l
lemma of_mem (h : ∀ᶠ i in z.ul,(x i,p i,b)∈w.t i):
  Cheap w p b x:=
 Free.of_le (tap_le.mpr h)
lemma congr (h:Cheap w p b x)
  (e : ∀ᶠ i in z.ul,x i=y i) (f:p =ᶠ[z.ul] q):
  Cheap w q b y:=by
 intro r l
 apply (h l).of_smaller
 apply tap_le.mpr
 filter_upwards [e,f] with i e f
 simp [e,f]
lemma change_pos (h:Cheap w p b x) (f:p =ᶠ[z.ul] q):
  Cheap w q b x:=
 h.congr (.of_forall fun _ => rfl) f
lemma lower (h:Cheap w p b x) (l:a≤b):
  Cheap w p a x:=by
 apply Free.import_taps h
 intro r _ mem
 apply Cap.of_le
 filter_upwards [tap_le.mp mem] with i hi
 exact le_of_eq (Bose.price_lower _ _ _ _ (tpos _) hi l)
lemma neg (h:Cheap w p b x):Cheap w p b (-x):=by
 apply Free.import_taps h
 intro r _ mem
 apply Cap.of_le
 filter_upwards [tap_le.mp mem] with i hi
 exact le_of_eq (Bose.price_neg _ _ _ _ hi)
lemma add (h:Cheap w p b x) (k:Cheap w p b y):
  Cheap w p b (x+y):=by
 apply Free.import_taps (Free.append h k)
 intro r _ mem
 apply Cap.of_le
 filter_upwards [tap_le.mp (left.trans mem),tap_le.mp (right.trans mem)] with i hi ki
 exact le_of_eq (Bose.price_add _ _ _ _ hi ki)
lemma mul (h:Cheap w p a x) (k:Cheap w p b y):
  Cheap w p (a+b) (x*y):=by
 apply Free.import_taps (Free.append h k)
 intro r _ mem
 apply Cap.of_le
 filter_upwards [tap_le.mp (left.trans mem),tap_le.mp (right.trans mem)] with i hi ki
 exact le_of_eq (Bose.price_mul _ _ _ _ hi ki)
lemma held {a:Sym v}
  (h : ∀ᶠ i in z.ul,(v.s i).bg.Holds (p i) (a i))
  (k : ∀ᶠ i in z.ul, ∀ l,Deep b (a i l)):
  Cheap w p b (sym v a):=by
 intro r _
 apply Cap.of_le
 filter_upwards [h,k,v.ok] with i hi ki ok
 apply le_of_eq
 apply Bose.price_held _ _ _ _ hi
 intro l
 exact (temp_iff ok).mpr (ki l)
lemma scalar {c:K} (h:Deep b c):
  Cheap w p b (algebraMap K (Run v) c):=by
 rw [← (sym v).commutes]
 exact held (.of_forall fun _ _ _ _ => rfl) (.of_forall fun _ _ => h)
lemma zero:Cheap w p b 0:=by simpa using scalar (p:=p) (w:=w) (Deep.zero b)
lemma one:Cheap w p 0 1:=by simpa using scalar (p:=p) (w:=w) Deep.one
lemma root (h:Cheap w p a x) {m:ℕ} (hm:m≠0)
  (k:Cheap w p (m*b) (x^m)):Cheap w p b x:=by
 rcases le_total b a with l|l
 · exact h.lower l
 apply Free.import_taps (Free.append h k)
 intro r _ mem
 apply Cap.of_limit (z.grow.const_div_atTop ((m-1:ℝ)*(b-a)))
 filter_upwards [tap_le.mp (left.trans mem),tap_le.mp (right.trans mem)] with i hi ki
 rw [Pi.zero_apply,zero_add]
 exact Bose.price_root _ _ _ _ (tpos _) (Nat.pos_of_ne_zero hm) hi ki l
lemma deep {c:K} (h:Cheap w p b (algebraMap K (Run v) c)) (hw:w.Sound):
  Deep b c:=by
 obtain ⟨i,good,ok⟩:=((Free.toll h).sound hw |>.and v.ok).exists
 apply (temp_iff ok).mp
 apply Bose.le_of_const _ _ _ _ (a:=(p i,b)) good
 rw [append_t,tap_t,scalar_signal]; simp
end Cheap
def Val (w:World v) (c:ι → Base) (b:ℝ) (x:Run v):Prop:=
 ∀ a<b,Cheap w (locs c) a x
def Bounded (w:World v) (c:ι → Base) (x:Run v):Prop:=
 ∃ b,Val w c b x
variable {c:ι → Base}
lemma Cheap.val (h:Cheap w (locs c) b x):Val w c b x:=
 fun _ le => h.lower le.le
namespace Val
lemma mono (h:Val w c b x) (l:w≤r):Val r c b x:=
 fun _ le => (h _ le).mono l
lemma lower (h:Val w c b x) (l:a≤b):Val w c a x:=
 fun _ le => h _ (le.trans_le l)
lemma of_lt (h : ∀ a<b,Val w c a x):Val w c b x:=by
 intro a l
 obtain ⟨_,l₁,l₂⟩:=exists_between l
 exact h _ l₂ _ l₁
lemma bounded (h:Val w c b x):Bounded w c x:=⟨_,h⟩
lemma scalar {k:K} (h:Deep b k):Val w c b (algebraMap K (Run v) k):=
 (Cheap.scalar h).val
lemma deep {k:K} (h:Val w c b (algebraMap K (Run v) k)) (hw:w.Sound):
  Deep b k:=
 .of_forall_lt fun _ l => (h _ l).deep hw
lemma zero:Val w c b 0:=Cheap.zero.val
lemma one:Val w c 0 1:=Cheap.one.val
lemma add (h:Val w c b x) (k:Val w c b y):Val w c b (x+y):=
 fun _ l => (h _ l).add (k _ l)
lemma neg (h:Val w c b x):Val w c b (-x):=
 fun _ l => (h _ l).neg
lemma mul (h:Val w c a x) (k:Val w c b y):Val w c (a+b) (x*y):=by
 intro d l
 obtain ⟨e,el,er⟩:=exists_between (show d-b<a by linarith)
 exact ((h _ er).mul (k (d-e) (by linarith))).lower (by linarith)
lemma pow (h:Val w c b x) (m:ℕ):Val w c (m*b) (x^m):=by
 induction m with
 | zero => simp; exact one
 | succ m ih =>
   rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
   exact ih.mul h
lemma of_pow {m:ℕ} (hm:m≠0) (hx:Bounded w c x)
  (h:Val w c (m*b) (x^m)):Val w c b x:=by
 obtain ⟨a,hx⟩:=hx
 obtain ⟨e,le⟩:=exists_lt a
 exact fun _ l =>
  (hx _ le).root hm (h _ (mul_lt_mul_of_pos_left l (by positivity)))
end Val
namespace Bounded
lemma mono (h:Bounded w c x) (l:w≤r):Bounded r c x:=by
 obtain ⟨_,h⟩:=h
 exact (h.mono l).bounded
lemma cheap (h:Bounded w c x) : ∃ b,Cheap w (locs c) b x:=by
 obtain ⟨b,h⟩:=h
 obtain ⟨a,l⟩:=exists_lt b
 exact ⟨_,h _ l⟩
lemma scalar (k:K):Bounded w c (algebraMap K (Run v) k):=
 (Val.scalar (.of_log k)).bounded
lemma add (h:Bounded w c x) (k:Bounded w c y):Bounded w c (x+y):=by
 obtain ⟨a,h⟩:=h
 obtain ⟨b,k⟩:=k
 exact ((h.lower (min_le_left a b)).add (k.lower (min_le_right a b))).bounded
lemma mul (h:Bounded w c x) (k:Bounded w c y):Bounded w c (x*y):=by
 obtain ⟨a,h⟩:=h
 obtain ⟨b,k⟩:=k
 exact (h.mul k).bounded
end Bounded
def bounded (w:World v) (c:ι → Base):Subalgebra K (Run v) :=
 { carrier:={x | Bounded w c x}
 , add_mem':=Bounded.add
 , mul_mem':=Bounded.mul
 , algebraMap_mem':=Bounded.scalar }
def Like (w:World v) (c:ι → Base) (x y:Run v):Prop:=
 ∀ b,Val w c b (x-y)
variable {x' y':Run v}
namespace Like
lemma mono (h:Like w c x y) (l:w≤r):Like r c x y:=
 fun _ => (h _).mono l
lemma refl:Like w c x x:=by intro; rw [sub_self]; exact .zero
lemma congr (h : ∀ᶠ i in z.ul,x i=y i):Like w c x y:=by
 intro b
 refine Cheap.val (Cheap.zero.congr ?_ EventuallyEq.rfl)
 filter_upwards [h] with i e
 simp [e]
lemma symm (h:Like w c x y):Like w c y x:=
 fun b => by simpa using (h b).neg
lemma trans (h:Like w c x y) (k:Like w c y y'):Like w c x y':=
 fun b => by simpa using (h b).add (k b)
lemma val (h:Like w c x y) (k:Val w c b x):Val w c b y:=by
 simpa using (h.symm b).add k
lemma bounded (h:Like w c x y) (k:Bounded w c x):Bounded w c y:=by
 obtain ⟨_,k⟩:=k
 exact (h.val k).bounded
lemma add (h:Like w c x x') (k:Like w c y y'):
  Like w c (x+y) (x'+y'):=by
 intro b
 rw [add_sub_add_comm]
 exact (h b).add (k b)
lemma neg (h:Like w c x x'):Like w c (-x) (-x'):=by
 intro b
 rw [show -x - -x'=x'-x by abel]
 exact h.symm b
lemma sub (h:Like w c x x') (k:Like w c y y'):
  Like w c (x-y) (x'-y'):=by
 rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg
lemma mul_right (h:Like w c x x') (k:Bounded w c y):
  Like w c (x*y) (x'*y):=by
 obtain ⟨b,k⟩:=k
 intro a
 rw [← sub_mul]
 simpa using (h (a-b)).mul k
lemma mul_left (h:Like w c y y') (k:Bounded w c x):
  Like w c (x*y) (x*y'):=by
 rw [mul_comm x,mul_comm x]; exact h.mul_right k
lemma mul (h:Like w c x x') (k:Like w c y y')
  (hx:Bounded w c x) (hy:Bounded w c y):
  Like w c (x*y) (x'*y'):=
 (h.mul_right hy).trans (k.mul_left (h.bounded hx))
end Like
end BSD.H.BN
end CurveBSD
end
namespace CurveBSD.BSD.H
section
open TensorProduct
abbrev Bits (p:Nat.Primes) (D:Type*) [AddCommGroup D]:=
 Ink p ⊗[ℤ] D
namespace Bits
variable (p:Nat.Primes)
 {D D' D'':Type*} [AddCommGroup D] [AddCommGroup D'] [AddCommGroup D'']
 {M:Type*} [AddCommGroup M] [Module (Ink p) M]
def inc:D →+ Bits p D:=
 (TensorProduct.mk ℤ _ _ 1).toAddMonoidHom
lemma smul_inc (a:Ink p) (x:D):
  a•inc p x=a ⊗ₜ[ℤ] x:=by
 change a•((1:Ink p) ⊗ₜ[ℤ] x)=_
 rw [smul_tmul',smul_eq_mul,mul_one]
lemma inductionOn {p:Nat.Primes} {motive:Bits p D → Prop}
  (z:Bits p D)
  (inc : ∀ (a:Ink p) (x:D),motive (a•inc p x))
  (add : ∀ x y,motive x → motive y → motive (x+y)):motive z:=by
 refine TensorProduct.inductionOn z ?_ add
 · exact fun a x => smul_inc p a x ▸ inc a x
lemma ext {f g:Bits p D →ₗ[Ink p] M}
  (h : ∀ x,f (inc p x)=g (inc p x)):f=g:=
 LinearMap.ext fun z => inductionOn (motive:=fun w => f w=g w) z
  (fun a x => by rw [map_smul,map_smul,h])
  (fun x y hx hy => by rw [map_add,map_add,hx,hy])
def lift (f:D →+ M):Bits p D →ₗ[Ink p] M:=
 f.toIntLinearMap.liftBaseChange _
lemma lift_tmul (f:D →+ M) (a) (x):lift p f (a ⊗ₜ[ℤ] x)=a•f x:=by simp [lift]
@[simp] lemma lift_inc (f:D →+ M) (x):lift p f (inc p x)=f x:=
 (lift_tmul ..).trans (one_smul ..)
def map (f:D →+ D'):Bits p D →ₗ[Ink p] Bits p D':=
 f.toIntLinearMap.baseChange _
lemma map_tmul (f:D →+ D') (a) (x):
  map p f (a ⊗ₜ[ℤ] x)=a ⊗ₜ[ℤ] f x:=by simp [map]
@[simp] lemma map_inc (f:D →+ D') (x):map p f (inc p x)=inc p (f x):=map_tmul ..
@[simp] lemma map_id:map p (.id D) = .id:=ext p (by simp)
lemma map_comp (f:D' →+ D'') (g:D →+ D'):
  map p (f.comp g)=(map p f).comp (map p g):=ext p (by simp)
lemma map_add_hom (f g:D →+ D'):map p (f+g)=map p f+map p g:=ext p (by simp)
lemma map_surjective {f:D →+ D'} (hf:Function.Surjective f):
  Function.Surjective (map p f):=LinearMap.baseChange_surjective _ hf
lemma map_exact {f:D →+ D'} {g:D' →+ D''} (h:Function.Exact f g):
  Function.Exact (map p f) (map p g):=
 Module.Flat.lTensor_exact (Ink p) (f:=f.toIntLinearMap) (g:=g.toIntLinearMap) h
lemma map_eq_zero_nsmul {f:D →+ D'} {n:ℕ}
  (h : ∀ x,f x=0 ↔ ∃ y,x=n•y) (x:Bits p D):
  map p f x=0 ↔ ∃ y,x=n•y:=by
 let g:D →+ D:=n•(.id D)
 have hg:map p g=n•LinearMap.id:=ext p (by simp [g])
 have e:Function.Exact g f:=fun x => (h x).trans (exists_congr fun _ => eq_comm)
 rw [map_exact p e x,hg,Set.mem_range]
 exact exists_congr fun _ => eq_comm
def equiv (e:D ≃+ D'):Bits p D ≃ₗ[Ink p] Bits p D':=
 e.toIntLinearEquiv.baseChange _ _ _ _
lemma equiv_apply (e:D ≃+ D') (x):equiv p e x=map p e x:=rfl
@[simp] lemma equiv_symm (e:D ≃+ D'):(equiv p e).symm=equiv p e.symm:=rfl
@[simp] lemma equiv_inc (e:D ≃+ D') (x):equiv p e (inc p x)=inc p (e x):=
 by rw [equiv_apply,map_inc]; rfl
section
variable (D D') in
def prod:Bits p (D×D') ≃ₗ[Ink p] Bits p D×Bits p D':=
 TensorProduct.prodRight ..
@[simp] lemma prod_inc (x:D×D'):
  prod p D D' (inc p x)=(inc p x.1,inc p x.2):=by
 simp [prod,inc]
lemma prod_fst (x:Bits p (D×D')):
  (prod p D D' x).1=map p (.fst D D') x:=by
 induction x using inductionOn with
 | inc => simp
 | add x y hx hy => simp [hx,hy]
lemma prod_snd (x:Bits p (D×D')):
  (prod p D D' x).2=map p (.snd D D') x:=by
 induction x using inductionOn with
 | inc => simp
 | add x y hx hy => simp [hx,hy]
variable {ι:Type*} [Finite ι] (E:ι → Type*) [∀ i,AddCommGroup (E i)]
def pi:Bits p (∀ i,E i) ≃ₗ[Ink p] (∀ i,Bits p (E i)):=by
 classical
 letI:=Fintype.ofFinite ι
 exact TensorProduct.piRight ..
@[simp] lemma pi_inc (x : ∀ i,E i):
  pi p E (inc p x)=fun i => inc p (x i):=by
 simp [pi,inc]
lemma pi_apply (x:Bits p (∀ i,E i)) (i):
  pi p E x i=map p (Pi.evalAddMonoidHom E i) x:=by
 induction x using inductionOn with
 | inc => simp
 | add x y hx hy => simp [hx,hy]
end
def phi (j:ℤ):Bits p D ≃+ Bits p D:=
 (TensorProduct.congr
  (Font.phi j).toAddEquiv.toIntLinearEquiv
  (LinearEquiv.refl ℤ D)).toAddEquiv
lemma phi_tmul (j:ℤ) (a:Ink p) (x:D):
  phi p j (a ⊗ₜ[ℤ] x)=Font.phi j a ⊗ₜ[ℤ] x:=by simp [phi]
@[simp] lemma phi_inc (j:ℤ) (x:D):
  phi p j (inc p x)=inc p x:=by simp [inc,phi_tmul]
lemma phi_smul (j:ℤ) (a:Ink p) (x:Bits p D):
  phi p j (a•x)=Font.phi j a•phi p j x:=by
 induction x using TensorProduct.inductionOn with
 | tmul => simp [smul_tmul',phi_tmul]
 | add x y hx hy => simp [hx,hy]
lemma phi_add (i j:ℤ) (x:Bits p D):
  phi p (i+j) x=phi p i (phi p j x):=by
 induction x using inductionOn with
 | inc => simp [phi_smul,Font.phi_add]
 | add x y hx hy => simp [hx,hy]
@[simp] lemma phi_zero (x:Bits p D):phi p 0 x=x:=by
 apply (phi p 0).injective; rw [← phi_add,add_zero]
def intEquiv:Bits p ℤ ≃ₗ[Ink p] Ink p:=
 TensorProduct.AlgebraTensorModule.rid ..
@[simp] lemma intEquiv_inc (z:ℤ):intEquiv p (inc p z)=z:=by
 simp [intEquiv,inc,AlgebraTensorModule.rid_tmul,zsmul_eq_mul]
def cycle (n:ℕ):Ink p →ₗ[Ink p] Bits p (ZMod n):=
 (map p (Int.castRingHom (ZMod n)).toAddMonoidHom).comp (intEquiv p).symm.toLinearMap
lemma cycle_surjective (n:ℕ):Function.Surjective (cycle p n):=
 (map_surjective p (f:=(Int.castRingHom (ZMod n)).toAddMonoidHom)
  ZMod.intCast_surjective).comp (intEquiv p).symm.surjective
@[simp] lemma cycle_intCast (n:ℕ) (z:ℤ):cycle p n z=inc p (z:ZMod n):=by
 rw [cycle,LinearMap.comp_apply, ← intEquiv_inc,LinearEquiv.coe_coe,
  LinearEquiv.symm_apply_apply,map_inc]; rfl
lemma cycle_zero_iff (n:ℕ) (x:Ink p):
  cycle p n x=0 ↔ (n:Ink p)∣x:=by
 rw [cycle,LinearMap.comp_apply,LinearEquiv.coe_coe,
  map_eq_zero_nsmul p (n:=n) (h:=fun z => by
   change (z:ZMod n)=0 ↔ _
   rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
   simp [dvd_def])]
 rw [(intEquiv p).symm.surjective.exists]
 simp only [← map_nsmul,EmbeddingLike.apply_eq_iff_eq]
 simp [dvd_def]
@[simp] lemma cycle_one (n:ℕ):cycle p n 1=inc p (1:ZMod n):=by
 simpa using cycle_intCast p n 1
lemma cycle_apply (n:ℕ) (x:Ink p):cycle p n x=x•inc p (1:ZMod n):=by
 rw [← cycle_one, ← map_smul,smul_eq_mul,mul_one]
end Bits
end
section
structure DRow (p:Nat.Primes) (D:Type*) [AddCommGroup D] where
 k:ℕ
 read:D → Ink p
 read_add : ∀ x y,(p:Ink p)^k∣read (x+y)-read x-read y
namespace DRow
open Font Ink
variable {p:Nat.Primes} {D D' D'':Type*} [AddCommGroup D] [AddCommGroup D'] [AddCommGroup D'']
variable (r:DRow p D)
lemma read_zero:(p:Ink p)^r.k∣r.read 0:=by simpa using r.read_add 0 0
abbrev holes:Ideal (Ink p):=Ideal.span {(p:Ink p)^r.k}
def readClip:D →+ Ink p ⧸ r.holes where
 toFun x:=r.holes.mkQ (r.read x)
 map_zero':=Submodule.Quotient.mk_eq_zero _ |>.mpr (Ideal.mem_span_singleton.mpr r.read_zero)
 map_add' x y:=by
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr
   (Ideal.mem_span_singleton.mpr (by rw [← sub_sub]; exact r.read_add ..))
def clip:Bits p D →ₗ[Ink p] Ink p ⧸ r.holes:=
 Bits.lift p r.readClip
def Fits (x:Bits p D) (y:Ink p):Prop:=r.clip x=r.holes.mkQ y
lemma fits_inc (x:D):r.Fits (Bits.inc p x) (r.read x):=
 Bits.lift_inc p r.readClip x
lemma fits_zero:r.Fits 0 0:=by simp [Fits]
def lift (x:Bits p D):Ink p:=(r.clip x).out
lemma fits_lift (x:Bits p D):r.Fits x (r.lift x):=
 (Quotient.out_eq _).symm
variable {r} {x x':Bits p D} {y y':Ink p}
lemma Fits.add (h:r.Fits x y) (h':r.Fits x' y'):r.Fits (x+x') (y+y'):=
 (map_add ..).trans ((congrArg₂ _ h h').trans (map_add ..).symm)
lemma Fits.sub (h:r.Fits x y) (h':r.Fits x' y'):r.Fits (x-x') (y-y'):=
 (map_sub ..).trans ((congrArg₂ _ h h').trans (map_sub ..).symm)
lemma Fits.smul (h:r.Fits x y) (a:Ink p):r.Fits (a•x) (a*y):=by
 unfold Fits at *
 rw [map_smul,h, ← map_smul,smul_eq_mul]
lemma Fits.sum {ι:Type*} {x:ι → Bits p D} {y:ι → Ink p} {s:Finset ι}
  (h : ∀ i∈s,r.Fits (x i) (y i)):r.Fits (∑ i∈s,x i) (∑ i∈s,y i):=by
 unfold Fits; rw [map_sum,map_sum]; exact Finset.sum_congr rfl h
lemma Fits.iff (h:r.Fits x y):r.Fits x y' ↔ (p:Ink p)^r.k∣y-y':=by
 unfold Fits at *
 rw [h, ← sub_eq_zero, ← map_sub]
 exact (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton
lemma Fits.induction {P:Bits p D → Ink p → Prop} (h:r.Fits x y)
  (inc : ∀ z,P (Bits.inc p z) (r.read z))
  (pow:P 0 ((p:Ink p)^r.k))
  (add : ∀ {x x' y y'},P x y → P x' y' → P (x+x') (y+y'))
  (smul : ∀ a:Ink p, ∀ {x y},P x y → P (a•x) (a*y)):
  P x y:=by
 have H (z) : ∃ w,r.Fits z w∧P z w:=by
  induction z using Bits.inductionOn with
  | inc a z => exact ⟨_,(r.fits_inc z).smul a,smul a (inc z)⟩
  | add x x' hx hx' =>
    obtain ⟨_,h₁,h₂⟩:=hx
    obtain ⟨_,h₃,h₄⟩:=hx'
    exact ⟨_,h₁.add h₃,add h₂ h₄⟩
 obtain ⟨w,fw,pw⟩:=H x
 obtain ⟨a,ha⟩:=h.iff.mp fw
 rw [sub_eq_iff_eq_add.mp ha,mul_comm _ a]
 simpa using add (smul a pow) pw
variable (r)
def target (b:ℝ):Submodule (Ink p) (Ink p ⧸ r.holes):=
 Submodule.map r.holes.mkQ (panel p r.k b)
lemma comap_target (b:ℝ):
  Submodule.comap r.holes.mkQ (r.target b)=panel p r.k b:=by
 rw [target,Submodule.comap_map_mkQ,panel,sup_eq_right.mpr le_sup_right]
def ker (b:ℝ):Submodule (Ink p) (Bits p D):=
 (r.target b).comap r.clip
variable {a b:ℝ}
variable {r} in
lemma Fits.mem_ker (h:r.Fits x y):x∈r.ker b ↔ Depth r.k b y:=by
 unfold Fits at h
 rw [ker,Submodule.mem_comap,h, ← Submodule.mem_comap,comap_target,mem_panel]
lemma mem_ker:x∈r.ker b ↔ Depth r.k b (r.lift x):=
 (r.fits_lift x).mem_ker
lemma ker_anti (hab:a≤b):r.ker b≤r.ker a:=by
 intro z
 rw [mem_ker,mem_ker]; exact fun h => h.mono le_rfl hab
@[simp] lemma ker_posPart:r.ker b⁺ = r.ker b:=by ext; simp [mem_ker]
lemma ker_nonpos (hb:b≤0):r.ker b=⊤:=by ext; simp [mem_ker,Depth.nonpos hb]
@[simp] lemma ker_zero:r.ker 0=⊤:=ker_nonpos _ le_rfl
lemma shift (ha:0≤a):
  shade p a•x∈r.ker (a+b) ↔ x∈r.ker b:=by
 rw [((r.fits_lift x).smul _).mem_ker,mem_ker]; exact Depth.shift ha
lemma slide_le_ker:slide b ⊤≤r.ker b:=by
 rw [slide_le_iff]
 intro x _
 rw [((r.fits_lift x).smul _).mem_ker]; exact Depth.shade_smul _
def comp (f:D' →+ D):DRow p D' where
 k:=r.k
 read x:=r.read (f x)
 read_add _ _:=by rw [map_add]; exact r.read_add ..
@[simp] lemma comp_k (f:D' →+ D):(r.comp f).k=r.k:=rfl
@[simp] lemma comp_read (f:D' →+ D) (x):
  (r.comp f).read x=r.read (f x):=rfl
@[simp] lemma comp_id:r.comp (.id D)=r:=rfl
lemma fits_comp (f:D' →+ D) (x):
  (r.comp f).Fits x y ↔ r.Fits (Bits.map p f x) y:=by
 have h:(r.comp f).clip=r.clip.comp (Bits.map p f):=by
  apply Bits.ext
  intro u
  change _=r.clip (Bits.map p f (Bits.inc p u))
  rw [Bits.map_inc]
  exact ((r.comp f).fits_inc u).trans (r.fits_inc (f u)).symm
 unfold Fits
 rw [h]; rfl
lemma ker_comp (f:D' →+ D) (b:ℝ):
  (r.comp f).ker b=Submodule.comap (Bits.map p f) (r.ker b):=by
 ext x
 rw [mem_ker,Submodule.mem_comap,((r.fits_comp _ _).mp ((r.comp f).fits_lift x)).mem_ker]
 rfl
def take (k:ℕ):DRow p D where
 k:=min k r.k
 read:=r.read
 read_add x y:=dvd_trans (pow_dvd_pow _ (min_le_right ..)) (r.read_add x y)
@[simp] lemma take_k (k):(r.take k).k=min k r.k:=rfl
@[simp] lemma take_read (k):(r.take k).read=r.read:=rfl
variable {r} in
lemma Fits.take (h:r.Fits x y) (k):(r.take k).Fits x y:=by
 exact h.induction (P:=(r.take k).Fits) ((r.take k).fits_inc)
  (by rw [((r.take k).fits_zero).iff]; simp; exact pow_dvd_pow _ (min_le_right ..))
  add (fun a _ _ g => g.smul a)
lemma ker_le_take (k):r.ker b≤(r.take k).ker b:=by
 intro x; rw [mem_ker,((r.fits_lift x).take k).mem_ker]
 exact fun h => h.mono (min_le_right ..) le_rfl
def twist (j:ℤ):DRow p D where
 k:=r.k
 read x:=phi j (r.read x)
 read_add x y:=by
  simpa using map_dvd (phi j) (r.read_add x y)
@[simp] lemma twist_k (j:ℤ):(r.twist j).k=r.k:=rfl
@[simp] lemma twist_read (j:ℤ) (x):
  (r.twist j).read x=phi j (r.read x):=rfl
@[simp] lemma twist_zero:r.twist 0=r:=by
 cases r; simp [twist]
namespace Cast
lemma dvd (p:Nat.Primes) (k:ℕ) (x y:ℤ)
  (h:(x:ZMod ((p:ℕ)^k))=y):
  (p:Ink p)^k∣(x:Ink p)-y:=by
 have h':=(ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) ((p:ℕ)^k)).mp (by simp [h])
 simpa using map_dvd (Int.castRingHom (Ink p)) h'
end Cast
def cast (p:Nat.Primes) (k:ℕ):DRow p (ZMod ((p:ℕ)^k)) where
 k:=k
 read x:=x.val
 read_add x y:=by
  rw [sub_sub]
  simpa using Cast.dvd p k (x+y).val (x.val+y.val) (by simp)
variable (p) (k:ℕ)
@[simp] lemma cast_k:(cast p k).k=k:=rfl
@[simp] lemma cast_read (x):(cast p k).read x=x.val:=rfl
lemma fits_cast_int (z:ℤ):
  (cast p k).Fits (Bits.inc p (z:ZMod ((p:ℕ)^k))) z:=by
 rw [((cast p k).fits_inc _).iff,cast_k,cast_read]
 simpa using Cast.dvd p k (z:ZMod ((p:ℕ)^k)).val z (by simp)
lemma fits_cast_cycle (z:Ink p):
  (cast p k).Fits (Bits.cycle p _ z) z:=by
 rw [Bits.cycle_apply]
 simpa using (fits_cast_int p k 1).smul z
lemma comap_cast_ker_cycle:
  Submodule.comap (Bits.cycle p _) ((cast p k).ker b)=panel p k b:=by
 ext
 rw [Submodule.mem_comap,(fits_cast_cycle p k _).mem_ker,mem_panel]
 rfl
lemma cast_ker:
  (cast p k).ker b=slide b ⊤:=by
 apply le_antisymm _ (slide_le_ker _)
 intro x hx
 obtain ⟨z,rfl⟩:=Bits.cycle_surjective _ _ x
 rw [(fits_cast_cycle ..).mem_ker,cast_k,Depth.iff_exists] at hx
 obtain ⟨y,hy⟩:=hx
 rw [mem_slide_top]
 refine ⟨Bits.cycle p _ y, ?_⟩
 rw [← map_smul,eq_comm, ← sub_eq_zero, ← map_sub,Bits.cycle_zero_iff,
  Nat.cast_pow]; exact hy
variable {p}
section
variable (g:D' →+ Ink p) (f:D' →+ D)
 (s:D → D') (hs:Function.RightInverse s f)
 (hg : ∀ x,f x=0 → (p:Ink p)^k∣g x)
def descend:DRow p D where
 k:=k
 read x:=g (s x)
 read_add x y:=by
  rw [← map_sub, ← map_sub]
  exact hg _ (by simp [hs _])
@[simp] lemma descend_k:(descend k g f s hs hg).k=k:=rfl
@[simp] lemma descend_read (x):(descend k g f s hs hg).read x=g (s x):=rfl
lemma descend_dvd (x):
  (p:Ink p)^k∣(descend k g f s hs hg).read (f x)-g x:=by
 rw [descend_read, ← map_sub]
 exact hg _ (by simp [hs _])
end
end DRow
end
section
open Ink
def Dies (p:Nat.Primes) (D:Type*) [AddCommGroup D]:Prop:=
 ∃ k:ℕ, ∀ x:D,((p:ℕ)^k)•x=0
namespace Dies
variable {p:Nat.Primes} {D D':Type*} [AddCommGroup D] [AddCommGroup D']
lemma zmod (p:Nat.Primes) (k:ℕ):Dies p (ZMod ((p:ℕ)^k)):=
 ⟨k,fun _ => by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]⟩
lemma of_surjective (h:Dies p D) (f:D →+ D') (hf:Function.Surjective f):
  Dies p D':=by
 obtain ⟨k,hk⟩:=h
 exact ⟨k,fun x => by obtain ⟨y,rfl⟩:=hf x; rw [← map_nsmul,hk,map_zero]⟩
lemma prod (h:Dies p D) (h':Dies p D'):Dies p (D×D'):=by
 obtain ⟨k,hk⟩:=h
 obtain ⟨l,hl⟩:=h'
 refine ⟨k+l,fun x => Prod.ext ?_ ?_⟩
 · rw [pow_add,mul_comm,mul_smul]; simp [hk]
 · rw [pow_add,mul_smul]; simp [hl]
lemma pi {ι:Type*} [Finite ι] {D:ι → Type*} [∀ i,AddCommGroup (D i)]
  (h : ∀ i,Dies p (D i)):Dies p (∀ i,D i):=by
 choose k hk using h
 obtain ⟨m,hm⟩:=(Set.finite_range k).bddAbove
 refine ⟨m,fun x => funext fun i => ?_⟩
 rw [← Nat.sub_add_cancel (hm (Set.mem_range_self i)),pow_add,mul_smul]
 simp [hk]
end Dies
namespace Bits
structure Format (p:Nat.Primes) (D:Type) [AddCommGroup D] where
 ι:Type
 [fintype:Fintype ι]
 k:ι → ℕ
 e:D ≃+ (∀ i,ZMod ((p:ℕ)^k i))
noncomputable instance projection1178L63p1:BsdAux.TypeOf (@Format.fintype) := @Format.fintype
variable {p:Nat.Primes} {D:Type} [AddCommGroup D]
lemma format_nonempty [Finite D] (h:Dies p D):Nonempty (Format p D):=by
 obtain ⟨ι,_,n,_,⟨e⟩⟩:=AddCommGroup.equiv_directSum_zmod_of_finite' D
 let f:=e.trans (DirectSum.addEquivProd _)
 obtain ⟨k,hk⟩:=h.of_surjective f.toAddMonoidHom f.surjective
 have H (i) : ∃ l,n i=(p:ℕ)^l:=by
  have hz:((p:ℕ)^k)•(1:ZMod (n i))=0:=congrFun (hk 1) i
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff,Nat.dvd_prime_pow p.2] at hz
  obtain ⟨l,_,hl⟩:=hz
  exact ⟨l,hl⟩
 choose l hl using H
 exact ⟨⟨ι,l,f.trans (AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hl i)).toAddEquiv)⟩⟩
def format [Finite D] (h:Dies p D):Format p D:=(format_nonempty h).some
namespace Format
variable (F:Format p D)
def coord (i:F.ι):D →+ ZMod ((p:ℕ)^F.k i):=
 (Pi.evalAddMonoidHom (fun j => ZMod ((p:ℕ)^F.k j)) i).comp F.e
def row (i:F.ι):DRow p D:=
 (DRow.cast p (F.k i)).comp (F.coord i)
@[simp] lemma row_k (i:F.ι):(F.row i).k=F.k i:=rfl
@[simp] lemma row_read (i:F.ι) (x:D):
  (F.row i).read x=(F.coord i x).val:=rfl
lemma card:
  Nat.card D=(p:ℕ)^(∑ i,F.k i):=by
 rw [Nat.card_congr F.e.toEquiv,Nat.card_pi]
 simp [Nat.card_eq_fintype_card,ZMod.card,Finset.prod_pow_eq_pow_sum]
lemma sum_k:
  ∑ i,(F.k i:ℝ)=Real.log (Nat.card D)/Real.log p:=by
 rw [F.card,Nat.cast_pow,Real.log_pow,mul_div_cancel_right₀ _ (logp_pos p).ne',
  Nat.cast_sum]
def split:Bits p D ≃ₗ[Ink p] (∀ i,Bits p (ZMod ((p:ℕ)^F.k i))):=
 (Bits.equiv p F.e).trans (Bits.pi p _)
lemma split_apply (x) (i):F.split x i=Bits.map p (F.coord i) x:=by
 rw [split,LinearEquiv.trans_apply,Bits.pi_apply,Bits.equiv_apply,coord,map_comp]; rfl
lemma mem_ker (x:Bits p D) (i:F.ι) (b:ℝ):
  x∈(F.row i).ker b ↔ F.split x i∈slide b (⊤:Submodule (Ink p) _):=by
 rw [row,DRow.ker_comp,Submodule.mem_comap,DRow.cast_ker,split_apply]
lemma iInf_ker (b:ℝ):
  ⨅ i,(F.row i).ker b=slide b ⊤:=by
 apply le_antisymm _ (le_iInf fun i => (F.row i).slide_le_ker)
 intro x hx
 have hy (i:F.ι):=Ink.mem_slide_top.mp ((F.mem_ker x i b).mp (Submodule.mem_iInf _ |>.mp hx i))
 choose y hy' using hy
 obtain ⟨z,rfl⟩:=F.split.surjective y
 exact Ink.mem_slide_top.mpr ⟨z,F.split.injective (by rw [map_smul]; exact funext hy')⟩
end Format
lemma cycle_eq_zero_of_forall (k:ℕ) (x:Bits p (ZMod ((p:ℕ)^k)))
  (h : ∀ b,x∈slide b (⊤:Submodule (Ink p) _)):x=0:=by
 obtain ⟨y,rfl⟩:=cycle_surjective _ _ x
 rw [cycle_zero_iff,Nat.cast_pow]
 apply Font.Depth.pow_dvd
 intro b
 have hx:cycle p ((p:ℕ)^k) y∈(DRow.cast p k).ker b:=
  DRow.slide_le_ker _ (h b)
 exact (DRow.fits_cast_cycle ..).mem_ker.mp hx
lemma eq_zero_of_forall [Finite D] (h:Dies p D) {x:Bits p D}
  (hx : ∀ b,x∈slide b (⊤:Submodule (Ink p) _)):x=0:=by
 let F:=format h
 apply F.split.injective
 rw [map_zero]
 exact funext fun i => cycle_eq_zero_of_forall _ _ fun b =>
  (F.mem_ker x i b).mp (DRow.slide_le_ker _ (hx b))
lemma shade_smul_mem_slide_iff [Finite D] (h:Dies p D) {x:Bits p D} {a b:ℝ} (ha:0≤a):
  shade p a•x∈slide (a+b) (⊤:Submodule (Ink p) _) ↔
   x∈slide b (⊤:Submodule (Ink p) _):=by
 simp only [← (format h).iInf_ker,Submodule.mem_iInf,DRow.shift _ ha]
lemma regular [Finite D] (h:Dies p D) (a:ℝ):
  IsSMulRegular (Bits p D) (shade p a):=by
 rw [← shade_posPart]
 intro x y he
 change shade p a⁺ • x=shade p a⁺ • y at he
 exact sub_eq_zero.mp (eq_zero_of_forall h fun b =>
  (shade_smul_mem_slide_iff h (posPart_nonneg a)).mp (by rw [smul_sub,he,sub_self]; exact zero_mem _))
end Bits
namespace DRow
variable {p:Nat.Primes} {D:Type} [AddCommGroup D] [Finite D]
lemma exists_full (h:Dies p D) : ∃ S:Finset (DRow p D),
  ∀ b, ⨅ r∈S,r.ker b=slide b ⊤:=by
 classical
 let F:=Bits.format h
 exact ⟨Finset.univ.image F.row,fun b => by
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  change ⨅ r∈Set.range F.row,r.ker b=_
  rw [iInf_range,F.iInf_ker]⟩
def full (p:Nat.Primes) (D:Type) [AddCommGroup D] [Finite D]:Finset (DRow p D):=by
 classical
 exact if h:Dies p D then (exists_full h).choose else ∅
end DRow
end
section
open Ink Font
variable {p:Nat.Primes}
namespace DRow
variable {D:Type*} [AddCommGroup D]
 (r:DRow p D) {a b:ℝ}
lemma target_thin (b:ℝ):Thin (r.target b):=by
 rw [← thin_comap_surj (Submodule.mkQ_surjective r.holes),comap_target]
 exact thin_panel _ _ _
@[simp] lemma ker_thin (b:ℝ):Thin (r.ker b):=
 (r.target_thin b).comap r.clip
lemma len_ker_ker_le (a b:ℝ):
  len (r.ker a) (r.ker b)≤r.k*(b⁺ - a⁺)⁺ := by
 apply le_trans (len_comap_le r.clip (r.target a) (r.target_thin b))
 rw [← len_comap_surj (Submodule.mkQ_surjective r.holes),
  comap_target,comap_target,len_panel_panel]
lemma len_ker_le (b:ℝ):len ⊤ (r.ker b)≤r.k*b⁺ := by
 simpa using r.len_ker_ker_le 0 b
lemma len_ker_ker_le' (a b:ℝ):
  len (r.ker a) (r.ker b)≤r.k*(b-a)⁺ := by
 apply le_trans (r.len_ker_ker_le a b)
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 simp only [posPart_def]
 grind
lemma pow_mem (x:Bits p D):(p:Ink p)^r.k•x∈r.ker b:=
 ((r.fits_lift x).smul _).mem_ker.mpr (Depth.of_pow_dvd (dvd_mul_right ..))
lemma le_ker_sub_len (U:Submodule (Ink p) (Bits p D)) (b:ℝ):
  U≤r.ker (b-len U (r.ker b)):=by
 intro x hx
 rw [mem_ker]
 apply Depth.of_forall_lt
 intro a ha
 rw [lt_sub_comm] at ha
 have hn:=(len_nonneg ..).trans ha.le
 rw [← mem_ker, ← r.shift hn,sub_add_cancel]
 exact shade_mem_of_col_lt (((r.ker_thin b).lt_ofReal U).mpr ha) hx (r.pow_mem x)
lemma len_cast (p:Nat.Primes) (k:ℕ) (b:ℝ):
  len ⊤ ((cast p k).ker b)=k*b⁺ := by
 rw [← len_top_comap_surj (Bits.cycle_surjective _ _),comap_cast_ker_cycle,len_panel]
end DRow
namespace Bits
variable {D:Type} [AddCommGroup D] [Finite D]
 (h:Dies p D) {a b:ℝ} {U V:Submodule (Ink p) (Bits p D)}
include h
lemma thin_slide (b:ℝ):
  Thin (slide b (⊤:Submodule (Ink p) (Bits p D))):=by
 rw [← (format h).iInf_ker]
 exact Thin.iInf fun _ => DRow.ker_thin _ _
lemma len_slide_top (b:ℝ):
  len ⊤ (slide b (⊤:Submodule (Ink p) (Bits p D))) =
   Real.log (Nat.card D)/Real.log p*b⁺ := by
 let F:=format h
 let V (i:F.ι):=(DRow.cast p (F.k i)).ker b
 have hv (i):Thin (V i):=DRow.ker_thin _ _
 have he:slide b ⊤ =
   (Submodule.pi Set.univ V).comap (F.split:Bits p D →ₗ[Ink p] _):=by
  ext
  rw [← F.iInf_ker,Submodule.mem_iInf,Submodule.mem_comap]
  simp [F.mem_ker,Submodule.mem_pi,V,DRow.cast_ker]
 rw [he,len_top_comap_equiv,len_top_pi hv]
 simp only [V,DRow.len_cast, ← Finset.sum_mul,F.sum_k]
lemma thin_slide_iff:Thin (slide b V) ↔ Thin V:=by
 rw [Thin,col_top_slide (regular h _),ENNReal.add_ne_top]
 exact and_iff_right (thin_slide h b)
lemma len_top_slide (hv:Thin V) (b:ℝ):
  len ⊤ (slide b V)=Real.log (Nat.card D)/Real.log p*b⁺ + len ⊤ V:=by
 rw [← len_slide_top h]
 unfold len
 rw [col_top_slide (regular h _),ENNReal.toReal_add (thin_slide h b) hv]
lemma len_slide_slide (hv:Thin V) (a b:ℝ):
  len (slide a V) (slide b V) =
   Real.log (Nat.card D)/Real.log p*(b⁺ - a⁺)⁺ := by
 rcases le_total a b with hab|hab
 · have he:=len_top_add ((thin_slide_iff h).mpr hv) (slide_anti hab V)
   rw [len_top_slide h hv,len_top_slide h hv] at he
   rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono hab)),mul_sub]
   linarith
 · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono hab)),mul_zero]
   exact len_zero (slide_anti hab V)
end Bits
namespace Font
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
namespace Elim
variable {L:Type} [Fintype L] {x:L → Font p A}
def Generates (x:L → Font p A) (U:Submodule (Ink p) (L → Ink p)):Prop:=
 ∃ (J:Type) (_:Fintype J) (v:J → L → Ink p) (y:J → Font p A),
  (∀ l,x l = ∑ j,v j l•y j) ∧ ∀ j,v j∈U
lemma generates_top (x:L → Font p A):Generates x ⊤:=by
 classical
 exact ⟨L,inferInstance,fun i l => if i=l then 1 else 0,x,
  fun l => by simp,fun _ => trivial⟩
def dot (r:L → Ink p):(L → Ink p) →ₗ[Ink p] Ink p where
 toFun u := ∑ l,r l*u l
 map_add' _ _:=by simp [mul_add,Finset.sum_add_distrib]
 map_smul' c u:=by simp [mul_left_comm _ c,Finset.mul_sum]
lemma dot_eq {J:Type} [Fintype J] {v:J → L → Ink p} {y:J → Font p A}
  (h : ∀ l,x l = ∑ j,v j l•y j) (r:L → Ink p):
  ∑ l,r l•x l = ∑ j,dot r (v j)•y j:=by
 simp only [h,dot,LinearMap.coe_mk,AddHom.coe_mk,
  Finset.sum_smul,Finset.smul_sum,mul_smul]
 rw [Finset.sum_comm]
def solution (r:L → Ink p) (k:ℕ):Submodule (Ink p) (L → Ink p):=
 Submodule.comap (dot r) (Ideal.span {(p:Ink p)^k})
lemma mem {r:L → Ink p} {k:ℕ} {v:L → Ink p}:
  v∈solution r k ↔ (p:Ink p)^k∣dot r v:=
 Ideal.mem_span_singleton
lemma Generates.impose {U} (h:Generates x U)
  (r:L → Ink p) (k:ℕ) (hx:(p:Font p A)^k ∣ ∑ l,r l•x l):
  Generates x (U⊓solution r k):=by
 induction k with
 | zero => simpa [solution]
 | succ k ih =>
   obtain ⟨J,_,v,y,hxy,hv⟩:=ih (dvd_trans (pow_dvd_pow _ k.le_succ) hx)
   choose a ha using fun j => mem.mp (hv j).2
   by_cases hh : ∀ j,lead (a j)=0
   · refine ⟨J,inferInstance,v,y,hxy,fun j => ⟨(hv j).1,mem.mpr ?_⟩⟩
     rw [ha,pow_succ]
     exact mul_dvd_mul dvd_rfl ((lead_zero _).mp (hh j))
   push Not at hh
   obtain ⟨j,hj⟩:=hh
   obtain ⟨i,_,hi⟩:=Finset.univ.exists_max_image (fun j => ‖lead (a j)‖) ⟨j,Finset.mem_univ _⟩
   have hn:0 < ‖lead (a i)‖ := (norm_pos_iff.mpr hj).trans_le (hi _ (Finset.mem_univ _))
   have hb (j:J) : ∃ b,lead (a j)=lead (a i)*lead b:=by
    obtain ⟨b,hb⟩:=(Tilt.dvd_iff ..).mpr (hi j (Finset.mem_univ _))
    obtain ⟨b,rfl⟩:=lead_surjective b
    exact ⟨b,hb⟩
   choose b hb using hb
   have hz:(p:Font p A) ∣ ∑ j,b j•y j:=by
    have hz':(p:Font p A) ∣ ∑ j,a j•y j:=by
     obtain ⟨z,hz⟩:=hx
     rw [dot_eq hxy,pow_succ,mul_assoc] at hz
     simp only [ha,mul_smul, ← Finset.smul_sum] at hz
     rw [Algebra.smul_def,map_pow,map_natCast] at hz
     exact ⟨z,(p_regular.pow k).1 hz⟩
    rw [← lead_zero, ← norm_eq_zero]
    apply (mul_eq_zero.mp (show ‖lead (a i)‖ * _=0 from ?_)).resolve_left hn.ne'
    rw [← Tilt.norm_smul_tilt,norm_eq_zero, ← (lead_zero _).mpr hz']
    rw [map_sum,Finset.smul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lead_smul,lead_smul, ← mul_smul, ← hb]
   obtain ⟨z,hz⟩:=hz
   refine ⟨Option J,inferInstance,
    fun o => o.elim ((p:Ink p)•v i) fun j => v j-b j•v i,
    fun o => o.elim z y, ?_, ?_⟩
   · intro l
     rw [hxy,Fintype.sum_option]
     simp only [Option.elim_none,Option.elim_some,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
     simp_rw [mul_comm _ (v i l)]
     simp only [sub_smul,mul_smul,Finset.sum_sub_distrib, ← Finset.smul_sum,hz]
     rw [show (p:Ink p)•z=(p:Font p A)*z by rw [Algebra.smul_def,map_natCast]]
     abel
   · rintro (_|j)
     · refine ⟨U.smul_mem _ (hv i).1,mem.mpr ?_⟩
       beta_reduce
       rw [Option.elim_none,map_smul,smul_eq_mul,ha, ← mul_assoc, ← pow_succ']
       exact dvd_mul_right ..
     · refine ⟨U.sub_mem (hv j).1 (U.smul_mem _ (hv i).1),mem.mpr ?_⟩
       beta_reduce
       rw [Option.elim_some,map_sub,map_smul,smul_eq_mul,ha,ha,mul_left_comm (b j),
        ← mul_sub,pow_succ]
       apply mul_dvd_mul dvd_rfl
       rw [← lead_zero,map_sub,map_mul,hb j,mul_comm,sub_self]
lemma generates_iInf {I:Type} [Finite I] (r:I → L → Ink p) (k:I → ℕ)
  (hx : ∀ i,(p:Font p A)^k i ∣ ∑ l,r i l•x l):
  Generates x (⨅ i,solution (r i) (k i)):=by
 cases nonempty_fintype I
 suffices ∀ s:Finset I,Generates x (⨅ i∈s,solution (r i) (k i)) by
  simpa using this Finset.univ
 classical
 intro s
 induction s using Finset.induction_on with
 | empty => simpa using generates_top x
 | insert i s _ ih =>
   rw [Finset.iInf_insert,inf_comm]
   exact ih.impose _ _ (hx i)
end Elim
lemma depth_generate {I L:Type} [Finite I] [Fintype L]
  (r:I → L → Ink p) (k:I → ℕ) (b:I → ℝ) (x:L → Font p A)
  (hx : ∀ i,Depth (k i) (b i) (∑ l,r i l•x l)):
  ∃ (J:Type) (_:Fintype J) (v:J → L → Ink p) (y:J → Font p A),
   (∀ l,x l = ∑ j,v j l•y j) ∧
   (∀ j i,Depth (k i) (b i) (∑ l,r i l*v j l)):=by
 classical
 cases nonempty_fintype I
 choose w hw using fun i => Depth.iff_exists.mp (hx i)
 let s (i:I):L⊕I → Ink p:=
  Sum.elim (r i) (fun t => if i=t then -shade p (b i) else 0)
 have h (i):(p:Font p A)^k i ∣ ∑ l,s i l•Sum.elim x w l:=by
  simpa [s,Fintype.sum_sum_type,sub_eq_add_neg] using hw i
 obtain ⟨J,_,v,y,hvy,hv⟩:=Elim.generates_iInf _ _ h
 refine ⟨J,inferInstance,fun j l => v j (.inl l),y,fun l => hvy (.inl l), ?_⟩
 intro j i
 have h':=Elim.mem.mp ((Submodule.mem_iInf _).mp (hv j) i)
 apply Depth.iff_exists.mpr
 refine ⟨v j (.inr i), ?_⟩
 simpa [Elim.dot,s,Fintype.sum_sum_type,sub_eq_add_neg] using h'
lemma depth_imp {I L:Type} [Finite I] [Fintype L]
  (r:I → L → Ink p) (k:I → ℕ) (b:I → ℝ) {s:L → Ink p} {m:ℕ} {c:ℝ}
  (h : ∀ v:L → Ink p,(∀ i,Depth (k i) (b i) (∑ l,r i l*v l)) →
   Depth m c (∑ l,s l*v l))
  (x:L → Font p A) (hx : ∀ i,Depth (k i) (b i) (∑ l,r i l•x l)):
  Depth m c (∑ l,s l•x l):=by
 obtain ⟨J,_,v,y,hxy,hv⟩:=depth_generate _ _ _ _ hx
 rw [Elim.dot_eq hxy]
 apply Depth.sum
 intro j _
 rw [Algebra.smul_def]
 exact (Depth.algebraMap_iff.mpr (h _ (hv j))).mul_right _
end Font
namespace DRow
variable {I L:Type} [Finite I] [Fintype L]
 {D:Type} [AddCommGroup D] {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
 (r:I → DRow p D) (b:I → ℝ)
lemma mem_ker_sum (s:DRow p D) (c:ℝ) (d:L → D) (v:L → Ink p):
  (∑ l,v l•Bits.inc p (d l))∈s.ker c ↔ Depth s.k c (∑ l,s.read (d l)*v l):=by
 apply Fits.mem_ker
 apply Fits.sum
 intro l _
 rw [mul_comm]; exact (s.fits_inc _).smul _
lemma transfer {s:DRow p D} {c:ℝ}
  (h : ⨅ i, (r i).ker (b i) ≤ s.ker c) (d : L → D)
  (x:L → Font p A) (hx : ∀ i,Depth (r i).k (b i) (∑ l,(r i).read (d l)•x l)):
  Depth s.k c (∑ l,s.read (d l)•x l):=
 Font.depth_imp _ _ _ (fun v hv => (mem_ker_sum s c d v).mp (h ((Submodule.mem_iInf _).mpr
  fun i => (mem_ker_sum ..).mpr (hv i)))) x hx
omit [Finite I] in
lemma lower {s:DRow p D} {c:ℝ}
  (h : ⨅ i, (r i).ker (b i) ≤ s.ker c) {δ : ℝ} (hδ : 0 ≤ δ) :
  ⨅ i, (r i).ker (b i-δ) ≤ s.ker (c-δ) := by
 intro x hx
 rw [← s.shift hδ,add_sub_cancel]
 apply h
 apply (Submodule.mem_iInf _).mpr
 intro i
 simpa using ((r i).shift hδ).mpr ((Submodule.mem_iInf _).mp hx i)
end DRow
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
namespace Ink
open Font
open scoped ENNReal
variable {p:Nat.Primes}
 {M:Type*} [AddCommGroup M] [Module (Ink p) M]
 {N:Type*} [AddCommGroup N] [Module (Ink p) N]
lemma sample {D:Type*} (x:D → M) {U:Submodule (Ink p) M} (hU:Thin U)
  {k:ℕ} (hp : ∀ d,(p:Ink p)^k•x d∈U) {ε:ℝ} (hε:0<ε):
  ∃ S:Finset D, ∀ d, ∃ c:S → Ink p,
   shade p ε•x d - ∑ i:S,c i•x i∈U:=by
 classical
 let V (S:Finset D):=U⊔Submodule.span (Ink p) (Set.range (fun i:S => x i))
 obtain ⟨S,hS⟩:=exists_lt_of_ciInf_lt
  (lt_add_of_pos_right (⨅ S,len ⊤ (V S)) hε)
 refine ⟨S,fun d => ?_⟩
 let T:=insert d S
 have hm:V S≤V T:=sup_le_sup le_rfl (Submodule.span_mono (by
  rintro _ ⟨i,rfl⟩; exact ⟨⟨i,Finset.mem_insert_of_mem i.2⟩,rfl⟩))
 have hd:x d∈V T:=Submodule.mem_sup_right
  (Submodule.subset_span ⟨⟨d,Finset.mem_insert_self ..⟩,rfl⟩)
 have hv:Thin (V S):=hU.sup _
 have ht:(⨅ S,len ⊤ (V S))≤len ⊤ (V T):=
  ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact len_nonneg ..⟩ T
 have hl:col (V T) (V S)<ENNReal.ofReal ε:=by
  rw [hv.lt_ofReal]
  linarith [len_top_add hv hm]
 obtain ⟨u,hu,y,hy,e⟩:=Submodule.mem_sup.mp (shade_mem_of_col_lt hl hd
  (Submodule.mem_sup_left (hp d)))
 obtain ⟨c,rfl⟩:=(Submodule.mem_span_range_iff_exists_fun _).mp hy
 exact ⟨c,by rw [← e,add_sub_cancel_right]; exact hu⟩
end Ink
open Ink Font
variable {p:Nat.Primes} {D:Type} [AddCommGroup D]
namespace Font.Depth
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
omit [AddCommGroup D] in
lemma apply_family (f:(D → Ink p) →ₗ[Ink p] Font p A)
  {k:ℕ} {b:ℝ} {x:D → Ink p} (hx : ∀ d,Depth k b (x d)):Depth k b (f x):=by
 choose y z h using fun d => iff_exists.mp (hx d)
 refine iff_exists.mpr ⟨f y,f z, ?_⟩
 have h':x-shade p b•y=(p:Ink p)^k•z:=funext h
 rw [← map_smul, ← map_sub,h',map_smul,Algebra.smul_def,map_pow,map_natCast]
end Font.Depth
namespace DRow
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
private lemma sample_iff {S:Finset D} (c:S → D → Ink p) {ε:ℝ}
  (r:DRow p D) (b:ℝ)
  (h : ∀ d,shade p ε•Bits.inc p d - ∑ i:S,c i d•Bits.inc p (i:D)∈r.ker b)
  (f:(D → Ink p) →ₗ[Ink p] Font p A):
  Depth r.k b (shade p ε•f r.read) ↔
  Depth r.k b (∑ i:S,r.read i•f (c i)):=by
 apply Depth.iff_of_sub
 simp only [← map_smul, ← map_sum, ← map_sub]
 apply Depth.apply_family
 intro d
 refine (Fits.mem_ker ?_).mp (h d)
 rw [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply]
 apply Fits.sub ((r.fits_inc _).smul _)
 apply Fits.sum
 intro i _
 rw [Pi.smul_apply,smul_eq_mul,mul_comm]
 exact (r.fits_inc _).smul _
lemma transfer_linear {I:Type} [Finite I] (r:I → DRow p D) (b:I → ℝ)
  {s:DRow p D} {t:ℝ}
  (h : ⨅ i, (r i).ker (b i) ≤ s.ker t)
  (f:(D → Ink p) →ₗ[Ink p] Font p A)
  (hr : ∀ i,Depth (r i).k (b i) (f (r i).read)):
  Depth s.k t (f s.read):=by
 apply Depth.of_forall_lt
 intro a ha
 let U := ⨅ i,(r i).ker (b i)
 obtain ⟨k,hk⟩:=(Set.finite_range fun i => (r i).k).bddAbove
 have hp (d:D):(p:Ink p)^k•Bits.inc p d∈U:=by
  apply (Submodule.mem_iInf _).mpr; intro i
  rw [← Nat.sub_add_cancel (hk (Set.mem_range_self i)),pow_add,mul_smul]
  exact Submodule.smul_mem _ _ ((r i).pow_mem _)
 have hε:=sub_pos.mpr ha
 obtain ⟨S,hS⟩:=Ink.sample _ (Thin.iInf fun i => (r i).ker_thin (b i)) hp hε
 choose c hc using hS
 rw [← Depth.shift hε.le,sub_add_cancel,
  sample_iff (fun i d => c d i) s t (fun d => h (hc d)) f]
 apply transfer r b h
 intro i
 rw [← sample_iff (fun j d => c d j) (r i) (b i)
  (fun d => (Submodule.mem_iInf _).mp (hc d) i) f]
 exact (hr i).smul _
end DRow
namespace Listener
variable {A:BandAlg (CPlus p)} (l:Listener D A) {P:Page} {U:Cell} {q:Plane}
 {I:Type} [Finite I] (r:I → DRow p D) (b:I → ℝ) {s:DRow p D} {t:ℝ}
lemma force_depth (h : ⨅ i, (r i).ker (b i) ≤ s.ker t)
  (hr : ∀ i,Depth (r i).k (b i) (A.fontProj P U (l.font (r i).read))):
  Depth s.k t (A.fontProj P U (l.font s.read)):=
 DRow.transfer_linear _ _ h ((A.fontProj P U).comp l.font.toLinearMap) hr
open Filter in
lemma force_gdepth (h : ⨅ i, (r i).ker (b i) ≤ s.ker t)
  (hr : ∀ i,A.GDepth P q (r i).k (b i) (l.font (r i).read)):
  A.GDepth P q s.k t (l.font s.read):=by
 intro a ha
 apply cells_exists
 have hε:=sub_pos.mpr ha
 have hev : ∀ᶠ U in cells q, ∀ i,
   Depth (r i).k (b i-(t-a)) (A.fontProj P U (l.font (r i).read)):=
  eventually_all.mpr fun i => (hr i).cells (sub_lt_self _ hε)
 refine hev.mono fun U hU => ?_
 simpa using force_depth l _ _ (DRow.lower _ _ h hε.le) hU
lemma force_fee (hr : ∀ i,A.GDepth P q (r i).k (b i) (l.font (r i).read))
  (s:DRow p D) (t:ℝ):
  A.GDepth P q s.k (t-len (⨅ i,(r i).ker (b i)) (s.ker t)) (l.font s.read):=
 force_gdepth l _ _ (s.le_ker_sub_len _ _) hr
end Listener
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
open BSD.Flat
variable {ι κ K L M N D:Type} [NormedField K] [Finite L] [Finite M] [Finite N]
private lemma raw_pair {t} {p:TF Point K} (hp:LocalTF t p)
  (L:Type) [Finite L] [Nonempty L] (x y):
  (Factor.record x (id:L → L)*Factor.record y id).price p =
   ((dist x y*Real.log (Nat.card L):ℝ):EReal):=by
 classical
 by_cases e:x=y
 · rw [e,(Factor.holds_record _ _).mul_record]; simp
 · simpa [e,p.width_pair,hp.realizes x y] using
    (Factor.price_diag (Λ:=L) p {x,y} (by simp))
namespace Lens
variable {l:Lens ι K} {F G H:Reel ι K L} {P:Reel ι K M} {Q:Reel ι K N}
 {x y:ι → Point} {s:L → D}
lemma good_of_eq {a:ℝ} {f:ι → ℝ} (lim:Tendsto f l.ul (𝓝 a))
  (e:l.Each fun i p ↦ (F i).price p=(f i:EReal)):
  l.Good F∧l.press F=a:=by
 apply good_of_tendsto
 · filter_upwards [e] with i h
   exact ⟨fun j ↦ Factor.bdd_of_eq (h j),
    ⟨|f i|, fun j ↦ by simp [Factor.cost_of_eq (h j)]⟩⟩
 · apply lim.congr'
   filter_upwards [e] with i h
   simp [avg,Ensemble.avg,fun j ↦ Factor.cost_of_eq (h j)]
lemma Good.cash (h:l.Good F) {a:ℝ} {f:ι → ℝ}
  (lim:Tendsto f l.ul (𝓝 a)):
  l.Range F (Reel.cash f) a a:=
 h.range lim lim <| .of_forall fun _ _ ↦
  ⟨(Factor.price_mul_cash ..).ge,(Factor.price_mul_cash ..).le⟩
lemma record_pair [Nonempty L] (l:Lens ι K) {d:ℝ}
  (hd:Tendsto (fun i ↦ dist (x i) (y i)) l.ul (𝓝 d)):
  l.Good (Reel.record x (id:L → L)*Reel.record y id) ∧
  l.press (Reel.record x (id:L → L)*Reel.record y id)=d*Real.log (Nat.card L):=
 good_of_eq (hd.mul_const _) (l.each_tf.mono fun _ t j ↦ raw_pair (t j) _ _ _)
lemma record_id [Nonempty L] (l:Lens ι K) (x:ι → Point):
  l.Good (Reel.record x (id:L → L)) ∧
  l.press (Reel.record x (id:L → L))=0:=by
 have e:let f:=(Reel.record x (id:L → L):Reel ι K L); f*f=f:=
  funext fun _ ↦ (Factor.holds_record _ _).mul_record
 simpa only [e,zero_mul] using l.record_pair (L:=L) (x:=x) (y:=x) (d:=0)
  (by simp)
lemma good_one [Unique L] (l:Lens ι K):
  l.Good (1:Reel ι K L)∧l.press (1:Reel ι K L)=0:=by
 simpa only [show (id:L → L)=fun _ ↦ default from Subsingleton.elim ..,
  Reel.record_const] using l.record_id (L:=L) 0
lemma Good.record_nonneg (h:l.Good F) (h':l.Good (F*Reel.record x s)):
  0≤l.inc F (Reel.record x s):=
 sub_nonneg.mpr (h.mono h' (.of_forall fun _ _ ↦ Factor.le_price_record ..))
private lemma raw_record_hi [Finite D] {A:Factor Point K L}
  {t} {p:TF Point K} (hp:LocalTF t p) {x y:Point} (k:A.Holds x s)
  {d:ℝ} (le:dist x y≤d):
  (A*Factor.record y s).price p ≤
   A.price p+((d*Real.log (Nat.card D):ℝ):EReal):=by
 have nonneg (n:ℕ):0≤Real.log n:=by
  rcases n.eq_zero_or_pos with e|e
  · simp [e]
  · exact Real.log_nonneg (by exact_mod_cast e)
 refine (k.price_copy hp.realizes hp.large y).trans
  (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
   (mul_le_mul le ?_ (nonneg _) (dist_nonneg.trans le))))
 rcases (Nat.card (Set.range s)).eq_zero_or_pos with e|e
 · simpa [e] using nonneg (Nat.card D)
 · apply Real.log_le_log (by exact_mod_cast e)
   exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
lemma Good.record_of_limit [Finite D] (h:l.Good F) (k:l.Holds F x s)
  {d:ℝ} {f:ι → ℝ}
  (lim:Tendsto f l.ul (𝓝 d))
  (le : ∀ᶠ i in l.ul,dist (x i) (y i)≤f i):
  l.Range F (Reel.record y s) 0 (d*Real.log (Nat.card D)):=by
 refine h.range tendsto_const_nhds (lim.mul_const _) ?_
 filter_upwards [k,le,l.each_tf] with i k d t
 intro j
 exact ⟨by simpa using Factor.le_price_record ((l.atStep i).p j) (F i) (y i) s,
  raw_record_hi (t j) k d⟩
lemma Good.record [Finite D] (h:l.Good F) (k:l.Holds F x s)
  {d:ℝ} (le : ∀ᶠ i in l.ul,dist (x i) (y i)≤d):
  l.Range F (Reel.record y s) 0 (d*Real.log (Nat.card D)):=
 h.record_of_limit k tendsto_const_nhds le
lemma Good.record_range (h:l.Good F) (k:l.Holds F x s)
  {d:ℝ} (le : ∀ᶠ i in l.ul,dist (x i) (y i)≤d):
  l.Range F (Reel.record y s) 0 (d*Real.log (Nat.card (Set.range s))):=by
 rw [Reel.record_congr y (s:=s) (t:=Set.rangeFactorization s) (fun _ _ ↦ by rw [Subtype.ext_iff]; rfl)]
 exact h.record (k.of fun _ _ e ↦ by exact Subtype.ext e) le
private lemma raw_move [Finite D] (A:Factor Point K L)
  {t} {p:TF Point K} (hp:LocalTF t p) {x y:Point}
  {d:ℝ} (le:dist x y≤d) (s:L → D):
  (A*Factor.record y s).price p ≤
   (A*Factor.record x s).price p+((d*Real.log (Nat.card D):ℝ):EReal):=by
 refine (Factor.le_price_record p _ x s).trans ?_
 rw [mul_right_comm]
 exact raw_record_hi hp ((Factor.holds_record x s).dvd (dvd_mul_left _ _)) le
lemma Good.move_of_limit [Finite D] (h:l.Good (F*Reel.record x s))
  {d:ℝ} {f:ι → ℝ}
  (lim:Tendsto f l.ul (𝓝 d))
  (le : ∀ᶠ i in l.ul,dist (x i) (y i)≤f i):
  l.Good (F*Reel.record y s) ∧
  |l.press (F*Reel.record y s)-l.press (F*Reel.record x s)| ≤
   d*Real.log (Nat.card D):=by
 rw [abs_le]
 refine h.transfer (lim.mul_const _).neg (lim.mul_const _) ?_
 filter_upwards [le,l.each_tf] with i d t
 intro j
 refine ⟨?_,raw_move _ (t j) d _⟩
 rw [dist_comm] at d
 refine le_trans (add_le_add (raw_move (F i) (t j) d s) le_rfl) ?_
 rw [add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]
 exact le_rfl
lemma Good.move [Finite D] (h:l.Good (F*Reel.record x s))
  {d:ℝ} (le : ∀ᶠ i in l.ul,dist (x i) (y i)≤d):
  l.Good (F*Reel.record y s) ∧
  |l.press (F*Reel.record y s)-l.press (F*Reel.record x s)| ≤
   d*Real.log (Nat.card D):=
 h.move_of_limit tendsto_const_nhds le
lemma Good.of_price_add (h:l.Good F) (g:l.Good P)
  (e:l.Each fun i p ↦ (Q i).price p=(F i).price p+(P i).price p):
  l.Good Q∧l.press Q=l.press F+l.press P:=by
 have key : ∀ᶠ i in l.ul,(l.atStep i).OK (Q i)∧l.avg Q i=l.avg F i+l.avg P i:=by
  filter_upwards [e,h.ok,g.ok] with i e f p
  let t:=(l.atStep i).p
  have w j:(Q i).price (t j)=(((F i).cost (t j)+(P i).cost (t j):ℝ):EReal):=by
   rw [e j,(f.bdd j).price_eq,(p.bdd j).price_eq,EReal.coe_add]
  have eq:(fun j ↦ (Q i).cost (t j)) =
    (fun j ↦ (F i).cost (t j))+(fun j ↦ (P i).cost (t j)):=
   funext fun j ↦ Factor.cost_of_eq (w j)
  exact ⟨⟨fun j ↦ Factor.bdd_of_eq (w j),eq.symm ▸ f.dom.add p.dom⟩,
   (congrArg (l.atStep i).mean eq).trans (map_add _ _ _)⟩
 exact good_of_tendsto (key.mono fun _ ↦ And.left)
  ((h.limit.add g.limit).congr' (key.mono fun _ p ↦ p.2.symm))
lemma Good.prod (h:l.Good F) (g:l.Good P):
  l.Good (Reel.pull Prod.fst F*Reel.pull Prod.snd P) ∧
  l.press (Reel.pull Prod.fst F*Reel.pull Prod.snd P)=l.press F+l.press P:=
 h.of_price_add g (.of_forall fun _ _ ↦ Factor.price_prod ..)
private lemma each_equiv (l:Lens ι K) (F:Reel ι K L) (e:M ≃ L):
  l.Each fun i p ↦ (Reel.pull e F i).price p=(F i).price p:=
 .of_forall fun _ _ ↦ Factor.price_pull_equiv ..
@[simp] lemma press_equiv (l:Lens ι K) (F:Reel ι K L) (e:M ≃ L):
  l.press (Reel.pull e F)=l.press F:=
 press_eq (each_equiv ..)
@[simp] lemma good_equiv (e:M ≃ L):l.Good (Reel.pull e F) ↔ l.Good F:=
 ⟨fun h ↦ (h.of_eq ((each_equiv l F e).mono fun _ h j ↦ (h j).symm)).1,
  fun h ↦ (h.of_eq (each_equiv ..)).1⟩
lemma Good.prod' (h:l.Good F) (g:l.Good P) (e:N ≃ L×M):
  let Q:=Reel.pull (fun n ↦ (e n).1) F*Reel.pull (fun n ↦ (e n).2) P
  l.Good Q∧l.press Q=l.press F+l.press P:=by
 let R:=Reel.pull Prod.fst F*Reel.pull Prod.snd P
 have w:l.Good (Reel.pull e R)∧l.press (Reel.pull e R)=_:=
  ⟨(good_equiv e).mpr (h.prod g).1,(press_equiv ..).trans (h.prod g).2⟩
 simpa [R] using w
lemma good_pi {I:Type} [Fintype I] {J:I → Type} [∀ i,Finite (J i)]
  (V : ∀ i,Reel ι K (J i)) (h : ∀ i,l.Good (V i)):
  let R := ∏ i,Reel.pull (fun f : ∀ j,J j ↦ f i) (V i)
  l.Good R∧l.press R = ∑ i,l.press (V i):=by
 classical
 dsimp only
 induction hn:Fintype.card I using Nat.strong_induction_on generalizing I with
 | ind n ih =>
   cases isEmpty_or_nonempty I with
   | inl _ =>
     simp only [Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_empty]
     exact good_one _
   | inr e =>
     let i:=e.some
     have lt:Fintype.card {j // j≠i}<n:=by
      rw [← hn]
      exact Fintype.card_subtype_lt (by simp : ¬ i≠i)
     obtain ⟨g,q⟩:=ih _ lt (fun j:{j // j≠i} ↦ V j) (fun j ↦ h j) rfl
     rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,Fintype.sum_eq_add_sum_subtype_ne _ i,
      ← q]
     simpa only [map_prod,Reel.pull_pull,Equiv.piSplitAt_apply] using (h i).prod' g (Equiv.piSplitAt i J)
private lemma each_map (F:Reel ι K L) {g:ι → Base → Base}
  (hg : ∀ᶠ i in l.ul,Isometry (g i)):
  l.Each fun i p ↦ (Reel.map (fun i ↦ Space.map (g i)) F i).price p=(F i).price p:=
 (l.each_tf.and hg).mono fun _ t j ↦ Factor.price_invariant ((t.1 j).invariant _ t.2) _
lemma press_map (F:Reel ι K L) {g:ι → Base → Base}
  (hg : ∀ᶠ i in l.ul,Isometry (g i)):
  l.press (Reel.map (fun i ↦ Space.map (g i)) F)=l.press F:=
 press_eq (each_map F hg)
lemma good_map {g:ι → Base → Base}
  (hg : ∀ᶠ i in l.ul,Isometry (g i)):
  l.Good (Reel.map (fun i ↦ Space.map (g i)) F) ↔ l.Good F:=
 ⟨fun h ↦ (h.of_eq ((each_map F hg).mono fun _ h j ↦ (h j).symm)).1,
  fun h ↦ (h.of_eq (each_map F hg)).1⟩
@[simp] lemma press_shift (l:Lens ι K) (F:Reel ι K L) (d):
  l.press (Reel.shift d F)=l.press F:=
 press_map _ (.of_forall fun _ ↦ isometry_add_right _)
@[simp] lemma good_shift (d):
  l.Good (Reel.shift d F) ↔ l.Good F:=
 good_map (.of_forall fun _ ↦ isometry_add_right _)
private lemma avg_interp {t} {E:Ensemble K t} {A B C:Factor Point K L}
  {r:ℝ} (hr:r∈Set.Icc (0:ℝ) 1)
  (interp:Factor.Interp r A B C)
  (hA:E.OK A) (hB:E.OK B) (hC:E.OK C):
  E.avg C≤(1-r)*E.avg A+r*E.avg B:=by
 simp only [Ensemble.avg, ← smul_eq_mul, ← map_smul, ← map_add]
 exact E.mean.mono hC.dom ((hA.dom.smul _).add (hB.dom.smul _))
  fun j ↦ (interp.cost_le (E.tf j).realizes hr (hA.bdd j) (hB.bdd j)).2
lemma press_interp {r:ℝ} (hr:r∈Set.Icc (0:ℝ) 1)
  (interp:l.Interp r F G H)
  (hF:l.Good F) (hG:l.Good G) (hH:l.Good H):
  l.press H≤(1-r)*l.press F+r*l.press G:=by
 refine le_of_tendsto_of_tendsto hH.limit
  ((hF.limit.const_mul _).add (hG.limit.const_mul _)) ?_
 filter_upwards [interp,hF.ok,hG.ok,hH.ok] with i e a b c
 exact avg_interp hr e a b c
lemma inc_interp {X:Reel ι K L} {r:ℝ} (hr:r∈Set.Icc (0:ℝ) 1)
  (interp:l.Interp r F G H)
  (hF:l.Good (X*F)) (hG:l.Good (X*G)) (hH:l.Good (X*H)):
  l.inc X H≤(1-r)*l.inc X F+r*l.inc X G:=by
 have e:=press_interp hr ((Zoom.Interp.refl ..).mul interp) hF hG hH
 unfold inc
 linarith
end Lens
end BSD.H
end CurveBSD
end
namespace CurveBSD.BSD.H
section
variable {K P L M L' M' I:Type}
namespace Factor
variable [Field K]
open Classical in
def push [Finite L] (f:L → M) (x:Factor P K L):Factor P K M:=
 letI:=Fintype.ofFinite L
 x.matmul (Matrix.of fun m i => if f i=m then 1 else 0)
lemma push_eq [Fintype L] [DecidableEq M] (f:L → M) (x:Factor P K L):
  push f x=x.matmul (Matrix.of fun m i => if f i=m then 1 else 0):=by
 unfold push
 congr!
lemma push_of [Fintype L] [DecidableEq M] (f:L → M)
  (b:Layout P I) (a:L → I → K):
  push f (of b a)=of b (fun m j => ∑ i,if f i=m then a i j else 0):=by
 rw [push_eq,matmul_of]
 exact of_congr rfl fun _ _ => by simp [Matrix.mul_apply]
variable [Finite L]
lemma price_push [Finite M] (p:Flat.TF P K) (f:L → M) (x:Factor P K L):
  (push f x).price p=x.price p:=by
 classical
 let:=Fintype.ofFinite L
 let:=Fintype.ofFinite M
 cases x using Factor.induction
 rw [push_of,price_of,price_of]
 refine congrArg _ (funext fun j => ?_)
 rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.sum_comm]
 simp
lemma push_emerge (e:M ≃ M') (f:L → M') (x:Factor P K L):
  push (fun i => e.symm (f i)) x=pull e (push f x):=by
 classical
 let:=Fintype.ofFinite L
 cases x using Factor.induction
 simp [push_of,Equiv.symm_apply_eq]
lemma push_mul (f:L → M) (x:Factor P K L) (y:Factor P K M):
  push f (x*pull f y)=push f x*y:=by
 classical
 let:=Fintype.ofFinite L
 cases x using Factor.induction; cases y using Factor.induction
 simp only [pull_of,of_mul,push_of]
 refine of_congr rfl fun m i => ?_
 rw [Finset.sum_mul]
 refine Finset.sum_congr rfl fun l _ => ?_
 split <;> simp_all
lemma push_pair [Finite L'] (f:L → M) (g:L' → M')
  (x:Factor P K L) (y:Factor P K L'):
  push (fun p => (f p.1,g p.2)) (pull Prod.fst x*pull Prod.snd y) =
  pull Prod.fst (push f x)*pull Prod.snd (push g y):=by
 classical
 let:=Fintype.ofFinite L
 let:=Fintype.ofFinite L'
 rw [push_eq,push_eq,push_eq]
 exact matmul_kron _ _ _ _ fun (_,_) _ => by simp; split_ifs <;> grind
@[simp] theorem push_id (x:Factor P K L):push id x=x:=by
 classical
 let:=Fintype.ofFinite L
 cases x using Factor.induction
 rw [push_of]
 refine of_congr rfl fun m j => ?_
 rw [Finset.sum_eq_single m] <;> simp_all
end Factor
end
variable {K L M L' M' N I:Type} [NormedField K]
namespace Reel
def pair (X:Reel I K L) (Y:Reel I K M):Reel I K (L×M):=
 pull Prod.fst X*pull Prod.snd Y
lemma pair_mul (X Y:Reel I K L) (Z W:Reel I K M):
  pair X Z*pair Y W=pair (X*Y) (Z*W):=by
 simp only [pair,map_mul]; ac_rfl
lemma pair_record (x:I → Point):
  pair (record x id) (record x id) =
   (record x id:Reel I K (L×M)):=by
 simp only [pair,pull_record,id_eq]
 funext i
 rw [Pi.mul_apply,record_apply,record_apply,record_apply]
 let a:Factor Point K (L×M) := .record (x i) Prod.fst
 let b:Factor Point K (L×M) := .record (x i) Prod.snd
 let c:Factor Point K (L×M) := .record (x i) id
 have h:(a*b).Holds (x i) id:=by
  have f:=(Factor.holds_record (x i) Prod.fst).mul b
  have g:=(Factor.holds_record ..).dvd (dvd_mul_left b a)
  exact fun _ _ e => Prod.ext (f e) (g e)
 have k:c.Holds (x i) id:=Factor.holds_record ..
 have p:c*a=c:=(Factor.Holds.mul_record fun _ _ e => congrArg Prod.fst (k e))
 have q:c*b=c:=(Factor.Holds.mul_record fun _ _ e => congrArg Prod.snd (k e))
 exact h.mul_record.symm.trans (by change a*b*c=c; rw [mul_comm, ← mul_assoc,p,q])
lemma shift_pair (X:Reel I K L) (Y:Reel I K M) (d):
  shift d (pair X Y)=pair (shift d X) (shift d Y):=by
 simp only [pair,map_mul,pull_shift]
@[simp] lemma pull_record_equiv (e:M ≃ L) (x:I → Point):
  pull e (record x id:Reel I K L)=record x id:=by
 rw [pull_record]
 exact record_congr x fun _ _ => e.injective.eq_iff
variable [Finite L]
def push (f:L → M) (X:Reel I K L):Reel I K M:=fun i => Factor.push f (X i)
@[simp] lemma push_id (X:Reel I K L):push id X=X:=
 funext fun _ => Factor.push_id _
lemma push_emerge (e:M ≃ M') (f:L → M') (X:Reel I K L):
  push (fun i => e.symm (f i)) X=pull e (push f X):=
 funext fun _ => Factor.push_emerge ..
lemma push_mul (f:L → M) (X:Reel I K L) (Y:Reel I K M):
  push f (X*pull f Y)=push f X*Y:=
 funext fun _ => Factor.push_mul ..
lemma push_pair [Finite L'] (f:L → M) (g:L' → M')
  (X:Reel I K L) (Y:Reel I K L'):
  push (fun p => (f p.1,g p.2)) (pair X Y)=pair (push f X) (push g Y):=
 funext fun _ => Factor.push_pair ..
end Reel
namespace Lens
open Reel
variable {l:Lens I K} [Finite L] [Finite M]
lemma Good.pair {X:Reel I K L} {Y:Reel I K M} (h:l.Good X) (k:l.Good Y):
  l.Good (Reel.pair X Y)∧l.press (Reel.pair X Y)=l.press X+l.press Y:=
 h.prod k
@[simp] theorem good_push (f:L → M) {X:Reel I K L}:
  l.Good (push f X) ↔ l.Good X:=
 ⟨fun h => (h.of_eq (.of_forall fun _ _ => (Factor.price_push ..).symm)).1,
  fun h => (h.of_eq (.of_forall fun _ _ => Factor.price_push ..)).1⟩
@[simp] theorem press_push (l:Lens I K) (f:L → M) (X:Reel I K L):
  l.press (push f X)=l.press X:=
 press_eq (.of_forall fun _ _ => Factor.price_push ..)
def Stable (l:Lens I K) (X:Reel I K L):Prop:=
 ∀ ⦃C⦄,l.Good (C*record 0 id) → l.Good (C*X)
def Depth (l:Lens I K) (X Y:Reel I K L) (p:ℝ):Prop:=
 ∀ ⦃C⦄,l.Good (C*record 0 id) →
  l.Good (C*X)∧l.Good (C*Y)∧l.press (C*X)+p≤l.press (C*Y)
variable {X Y:Reel I K L} {p q:ℝ}
lemma stable_record (l:Lens I K) (x:Point):l.Stable (record (fun _ => x) (id:L → L)):=
 fun _ h => (h.move (.of_forall fun _ => show dist 0 x≤dist 0 x from le_rfl)).1
lemma Stable.wire [Nonempty L] (h:l.Stable X):
  l.Good (X*record 0 id):=by
 rw [mul_comm]
 apply h
 exact (l.record_pair (d:=0) (x:=0) (y:=0) (by simp)).1
lemma Stable.cross [Nonempty L] (h:l.Stable X) (k:l.Stable Y):
  l.Good (X*Y):=k h.wire
lemma Stable.refl (h:l.Stable X):l.Depth X X 0:=
 fun _ g => ⟨h g,h g,by rw [add_zero]⟩
namespace Depth
lemma left (h:l.Depth X Y p):l.Stable X:=fun _ g => (h g).1
lemma right (h:l.Depth X Y p):l.Stable Y:=fun _ g => (h g).2.1
lemma le [Nonempty L] (h:l.Depth X Y p) {C} (g:l.Stable C):
  l.press (X*C)+p≤l.press (Y*C):=by
 rw [mul_comm X,mul_comm Y]
 exact (h g.wire).2.2
lemma pull_use (h:l.Depth X Y p) (f:M → L) {C:Reel I K M}
  (g:l.Good (C*pull f (record 0 id))):
  l.Good (C*pull f X)∧l.Good (C*pull f Y) ∧
   l.press (C*pull f X)+p≤l.press (C*pull f Y):=by
 rw [← good_push f,push_mul] at g
 obtain ⟨a,b,e⟩:=h g
 rw [← push_mul,good_push] at a b
 rw [← push_mul, ← push_mul,press_push,press_push] at e
 exact ⟨a,b,e⟩
lemma equiv (h:l.Depth X Y p) (e:M ≃ L):l.Depth (pull e X) (pull e Y) p:=
 fun _ g => h.pull_use _ (by rw [pull_record_equiv]; exact g)
lemma pair {X' Y':Reel I K M} (h:l.Depth X Y p) (k:l.Depth X' Y' q):
  l.Depth (Reel.pair X X') (Reel.pair Y Y') (p+q):=by
 intro C g
 rw [← pair_record,Reel.pair, ← mul_assoc] at g
 have a:=k.pull_use _ g
 rw [mul_right_comm] at g
 have b:=h.pull_use _ g
 rw [mul_right_comm] at a
 have d:=h.pull_use _ a.1
 have b':=b.2.1
 rw [mul_right_comm] at b'
 have e:=k.pull_use _ b'
 rw [mul_right_comm _ _ (pull Prod.fst X),mul_right_comm _ _ (pull Prod.fst Y)] at d
 simp only [Reel.pair, ← mul_assoc, ← add_assoc]
 exact ⟨d.1,e.2.1,(add_le_add d.2.2 le_rfl).trans e.2.2⟩
end Depth
lemma Stable.pair {X':Reel I K M} (h:l.Stable X) (k:l.Stable X'):
  l.Stable (Reel.pair X X'):=(h.refl.pair k.refl).left
lemma stable_unit [Subsingleton L] (l:Lens I K):l.Stable (1:Reel I K L):=by
 have:(record 0 id:Reel I K L)=1:=by
  rw [record_congr (t:= fun _ => ()) (h:=fun _ _ => iff_of_true (Subsingleton.elim ..) rfl),record_const]
 rw [← this]; exact stable_record l 0
end Lens
namespace Reel
def reps (J:Type) [Fintype J]:Reel I K L →* Reel I K (J → L) where
 toFun X := ∏ j,pull (fun f => f j) X
 map_one':=by simp
 map_mul' _ _:=by simp [Finset.prod_mul_distrib]
lemma reps_def (J:Type) [Fintype J] (X:Reel I K L):
  reps J X = ∏ j,pull (fun f => f j) X:=rfl
variable (J:Type) [Fintype J]
lemma reps_pair (X:Reel I K L) (Y:Reel I K M):
  reps J (pair X Y) =
   pull (Equiv.arrowProdEquivProdArrow ..) (pair (reps J X) (reps J Y)):=by
 simp only [reps_def,pair,map_mul,pull_pull,map_prod]
 rfl
lemma reps_empty [IsEmpty J] (X:Reel I K L):reps J X=1:=by simp [reps_def]
lemma reps_split [DecidableEq J] (X:Reel I K L) (j:J):
  reps J X =
   pull (Equiv.piSplitAt j _) (pair X (reps {i // i≠j} X)):=by
 rw [reps_def,Fintype.prod_eq_mul_prod_subtype_ne _ j]
 simp only [reps_def,pair,map_mul,map_prod,pull_pull]
 rfl
lemma reps_record (x):
  reps J (record x (id:L → L))=(record x id:Reel I K (J → L)):=by
 classical
 induction h:Fintype.card J using Nat.strong_induction_on generalizing J with
 | ind _ ih =>
 cases isEmpty_or_nonempty J with
 | inl _ =>
   rw [reps_empty]
   symm
   rw [record_congr x (t:=fun _ => ()) (fun _ _ => iff_of_true (Subsingleton.elim ..) rfl),record_const]
 | inr e =>
   let j:=e.some
   have lt:=Fintype.card_subtype_lt (p:=(· ≠ j)) (x:=j) (by simp)
   rw [reps_split _ _ j,ih _ (h ▸ lt) _ rfl,pair_record,pull_record_equiv]
end Reel
namespace Lens
open Reel
variable {l:Lens I K} [Finite L] [Finite M] {X Y:Reel I K L} (J:Type) [Fintype J]
lemma Good.reps (h:l.Good X):
  l.Good (Reel.reps J X)∧l.press (Reel.reps J X)=Fintype.card J*l.press X:=by
 simpa [reps_def] using good_pi (fun _:J => X) (fun _ => h)
lemma Depth.reps (h:l.Depth X Y 0):
  l.Depth (Reel.reps J X) (Reel.reps J Y) 0:=by
 classical
 induction e:Fintype.card J using Nat.strong_induction_on generalizing J with
 | ind _ ih =>
 cases isEmpty_or_nonempty J with
 | inl _ =>
   rw [reps_empty,reps_empty]
   exact (l.stable_unit).refl
 | inr k =>
   let j:=k.some
   have lt:=Fintype.card_subtype_lt (p:=(· ≠ j)) (x:=j) (by simp)
   rw [reps_split _ _ j,reps_split J _ j]
   have g:=h.pair (ih _ (e ▸ lt) _ rfl)
   rw [add_zero] at g
   exact g.equiv _
lemma Stable.reps (h:l.Stable X):l.Stable (Reel.reps J X):=(h.refl.reps J).left
def pin (l:Lens I K) (X:Reel I K L):=l.press (X*record 0 id)
lemma pin_equiv (l:Lens I K) (X:Reel I K L) (e:M ≃ L):
  l.pin (pull e X)=l.pin X:=by
 rw [pin,← pull_record_equiv e, ← map_mul,press_equiv,pin]
lemma Stable.pin_pair [Nonempty L] [Nonempty M] {X':Reel I K M}
  (h:l.Stable X) (k:l.Stable X'):
  l.pin (Reel.pair X X')=l.pin X+l.pin X':=by
 rw [pin, ← pair_record,pair_mul]
 exact (h.wire.pair k.wire).2
lemma Stable.pin_reps [Nonempty L] (h:l.Stable X):
  l.pin (Reel.reps J X)=Fintype.card J*l.pin X:=by
 rw [pin, ← reps_record, ← map_mul]
 exact (h.wire.reps J).2
end Lens
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology
def pitch (x:Base) (q:Plane):ℝ:=
 ⟪x.plane,q⟫
@[simp] lemma pitch_zero:pitch 0=0:=by ext; simp [pitch]
@[simp] lemma pitch_add (x y:Base) (q):
  pitch (x+y) q=pitch x q+pitch y q:=by simp [pitch,inner_add_left]
@[simp] lemma pitch_neg (x:Base) (q):
  pitch (-x) q = -pitch x q:=by simp [pitch]
@[simp] lemma pitch_sub (x y:Base) (q):
  pitch (x-y) q=pitch x q-pitch y q:=by simp [sub_eq_add_neg]
@[simp] lemma pitch_smul (r:ℝ) (x:Base) (q):
  pitch (r•x) q=r*pitch x q:=by simp [pitch,real_inner_smul_left]
@[simp] lemma pitch_axis (e:Axis) (q):
  pitch e.val q=horizontal e q:=rfl
lemma continuous_pitch (x):Continuous (pitch x):=by
 unfold pitch; fun_prop
lemma abs_pitch_le (x q) : |pitch x q| ≤ ‖x‖ * ‖q‖ := by
 simpa [pitch] using abs_real_inner_le_norm x.plane q
structure Shell (p:Nat.Primes) where
 axis:Axis
 a:ℝ
 pos:0<a
lemma Shell.ext {p:Nat.Primes} {a₁ a₂:Shell p}
  (h1:a₁.axis=a₂.axis) (h2:a₁.a=a₂.a):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Shell.mk.injEq]
 exact ⟨h1,h2⟩
namespace Shell
lemma mp_horizontal (e:Axis):
  MeasurePreserving (horizontal e) Lam Lam:=by
 let f:=rayIso (e:=Base.plane e.val) (by simp [e.property])
 have:adj f=horizontal e:=by ext; simp [f,horizontal_apply]
 rw [← this]
 exact mp_Lam _
lemma ae_horizontal (e:Axis) (x:ℝ):
  ∀ᵐ q ∂Lam,horizontal e q≠x:=by
 refine (mp_horizontal e).quasiMeasurePreserving.ae (show ∀ᵐ y ∂Lam,y≠x from ?_)
 rw [ae_Lam]
 simp [ae_iff]
lemma ae_abs_horizontal (e:Axis) (x:ℝ):
  ∀ᵐ q ∂Lam, |horizontal e q| ≠ x:=by
 filter_upwards [ae_horizontal e x,ae_horizontal e (-x)]
  with q h h'
 rcases abs_cases (horizontal e q) with hq|hq <;> rw [hq.1]
 exact h
 exact fun h => h' (by rw [← h,neg_neg])
variable {p:Nat.Primes} (S:Shell p)
def std (p) (e:Axis):Shell p:=⟨e,1,zero_lt_one⟩
def b:ℝ:=(p:ℝ)*S.a
lemma lt:S.a<S.b:=lt_mul_of_one_lt_left S.pos (by exact_mod_cast p.property.one_lt)
lemma pos_b:0<S.b:=S.pos.trans S.lt
def region:Set Plane:={q | |horizontal S.axis q| ∈ Ioo S.a S.b}
lemma mem {q}:q∈S.region ↔ |horizontal S.axis q| ∈ Ioo S.a S.b:=Iff.rfl
lemma isOpen:IsOpen S.region:=isOpen_Ioo.preimage (by fun_prop)
lemma measurableSet:MeasurableSet S.region:=S.isOpen.measurableSet
lemma around_zero:S.regionᶜ∈𝓝 0:=by
 have : ∀ᶠ q in 𝓝 0, |horizontal S.axis q| < S.a:=
  ((horizontal _).continuous.abs.tendsto 0).eventually (gt_mem_nhds (by simpa using S.pos))
 exact this.mono fun _ h k => h.not_gt k.1
lemma zero_notMem:0∉S.region:=mem_of_mem_nhds S.around_zero
def μ:Measure Plane:=Lam.restrict S.region
lemma μ_def:S.μ=Lam.restrict S.region:=rfl
lemma ae_iff {P:Plane → Prop}:
  (∀ᵐ q ∂S.μ,P q) ↔ ∀ᵐ q ∂Lam,q∈S.region → P q:=
 ae_restrict_iff' S.measurableSet
lemma ae_region : ∀ᵐ q ∂S.μ,q∈S.region:=
 ae_restrict_mem S.measurableSet
instance:IsFiniteMeasure S.μ:=
 isFiniteMeasure_restrict.mpr (Lam_finite S.around_zero).ne
lemma μ_eq_restrict_Ioc:
  S.μ=Lam.restrict {q | |horizontal S.axis q| ∈ Ioc S.a S.b}:=by
 apply Measure.restrict_congr_set
 filter_upwards [ae_abs_horizontal S.axis S.b] with q h
 exact and_congr_right fun _ => ⟨fun g => g.le,fun g => lt_of_le_of_ne g h⟩
lemma integrable_norm:Integrable (fun q => ‖q‖) S.μ:=
 (shell_integrable S.pos (b:=S.b) (Base.plane S.axis.val)).mono_set
  (fun _ h => Ioo_subset_Icc_self h)
lemma integrable_pitch (x:Base):Integrable (pitch x) S.μ:=
 (S.integrable_norm.const_mul ‖x‖).mono' (continuous_pitch x).aestronglyMeasurable (.of_forall (abs_pitch_le x))
lemma integrable_horizontal (e:Axis):Integrable (horizontal e) S.μ:=S.integrable_pitch _
lemma integral_of_hom {f:Plane → ℝ} (hf:Continuous f)
  (hhom : ∀ (c:ℝ) x,0≤c → f (c•x)=c*f x):
  (∫ q,f q ∂S.μ)=Real.log p*Real.sqrt (2*Real.pi) *
   ∫ q,f q ∂stdGaussian Plane:=by
 have h:Base.plane S.axis.val≠0:=norm_ne_zero_iff.mp (by simp [S.axis.property])
 have e:S.b/S.a=p:=by rw [b,mul_div_cancel_right₀ _ S.pos.ne']
 rw [μ_eq_restrict_Ioc]
 simpa only [e,horizontal_apply] using (shell_integral S.pos S.lt.le h hf hhom)
lemma integral_sup_pitch {t:Finset Base} (ht:t.Nonempty):
  (∫ q,t.sup' ht (fun x => pitch x q) ∂S.μ) =
   Real.log p*gwidth t:=by
 classical
 rw [integral_of_hom, ← gwidth_image t Base.plane,gwidth_eq,dite_eq_left (ht.image _)]
 · simp only [Finset.sup'_image]
   rw [mul_assoc]
   rfl
 · apply Continuous.finset_sup'_apply ht (fun _ _ => continuous_pitch _)
 · intro c q hc
   rw [Finset.mul₀_sup' hc]
   simp [pitch,real_inner_smul_right]
lemma integral_max_pitch (x y:Base):
  (∫ q,max (pitch x q) (pitch y q) ∂S.μ) =
   Real.log p*dist x y:=by
 classical
 rw [← gwidth_pair, ← integral_sup_pitch (S:=S) (by simp)]
 simp
lemma integral_pitch (x):(∫ q,pitch x q ∂S.μ)=0:=by
 simpa using S.integral_max_pitch x x
lemma integral_pitch_pos (x):(∫ q,max (pitch x q) 0 ∂S.μ)=Real.log p * ‖x‖ := by
 simpa using S.integral_max_pitch x 0
lemma quasi_dilate {c:ℝ} (hc:0<c):
  MeasureTheory.QuasiMeasurePreserving (fun q:Plane => c•q) Lam Lam:=by
 refine ⟨(Lam_dilate hc).measurable.aemeasurable,?_⟩
 rw [(Lam_dilate hc).map_eq]
 exact fun s h => by rw [smul_apply,h,smul_zero]
lemma quasi_zpow (p:Nat.Primes) (j:ℤ):
  MeasureTheory.QuasiMeasurePreserving (fun q:Plane => (p:ℝ)^j•q) Lam Lam:=
 quasi_dilate (zpow_pos (by exact_mod_cast p.property.pos) _)
lemma ae_dilate_mem:
  ∀ᵐ q ∂Lam, ∃ j:ℤ,(p:ℝ)^j•q∈S.region:=by
 have avoid (i:ℤ):
   ∀ᵐ q ∂Lam, |horizontal S.axis ((p:ℝ)^i•q)| ≠ S.a:=
  (quasi_zpow p i).ae (ae_abs_horizontal S.axis S.a)
 filter_upwards [ae_horizontal S.axis 0,ae_all_iff.mpr avoid] with q hq avoid'
 have hp1:(1:ℝ)<p:=by exact_mod_cast p.property.one_lt
 have hp:(0:ℝ)<p:=by linarith
 obtain ⟨n,lo,hi⟩:=exists_mem_Ico_zpow (div_pos (abs_pos.mpr hq) S.pos) hp1
 refine ⟨-n,lt_of_le_of_ne ?_ (avoid' _).symm, ?_⟩
 · rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (zpow_pos hp _),zpow_neg,
    le_inv_mul_iff₀ (zpow_pos hp _)]
   exact (le_div_iff₀ S.pos).mp lo
 · rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (zpow_pos hp _),zpow_neg,
    inv_mul_lt_iff₀ (zpow_pos hp _),b, ← mul_assoc]
   rw [div_lt_iff₀ S.pos,zpow_add₀ hp.ne',zpow_one] at hi
   exact hi
lemma ae_shell_iff (P:Plane → Prop):
  (∀ᵐ q ∂Lam,P q) ↔ ∀ j:ℤ, ∀ᵐ q ∂S.μ,P ((p:ℝ)^j•q):=by
 constructor
 · intro h j
   exact S.ae_iff.mpr (((quasi_zpow p j).ae h).mono fun _ k _ => k)
 intro h
 have pull (i:ℤ):
   ∀ᵐ q ∂Lam,(p:ℝ)^i•q∈S.region → P q:=by
  have e:=(quasi_zpow p i).ae (S.ae_iff.mp (h (-i)))
  have hp:(p:ℝ)≠0:=by exact_mod_cast p.property.ne_zero
  simpa only [smul_smul, ← zpow_add₀ hp,neg_add_cancel,zpow_zero,one_smul] using e
 filter_upwards [S.ae_dilate_mem,ae_all_iff.mpr pull] with q h1 h2
 exact h1.elim h2
lemma mp:
  MeasurePreserving (horizontal S.axis) S.μ
   (Lam.restrict {r | |r| ∈ Ioc S.a S.b}):=by
 rw [μ_eq_restrict_Ioc]
 exact (mp_horizontal S.axis).restrict_preimage (measurableSet_Ioc.preimage (by fun_prop))
lemma integral_horizontal {f:ℝ → ℝ} (hf:Measurable f):
  (∫ q,f (horizontal S.axis q) ∂S.μ) =
   ∫ r in {r | |r| ∈ Ioc S.a S.b},f r ∂Lam:=by
 rw [← S.mp.map_eq,integral_map S.mp.measurable.aemeasurable hf.aestronglyMeasurable]
lemma integral_positive {f:ℝ → ℝ} (hf:Measurable f)
  (h : ∀ r<0,f r=0):
  (∫ q,f (horizontal S.axis q) ∂S.μ) =
   ∫ r in Ioc S.a S.b,f r ∂Lam:=by
 rw [S.integral_horizontal hf,
  ← integral_indicator (show MeasurableSet {r | |r| ∈ Ioc S.a S.b} from
   measurableSet_Ioc.preimage (by fun_prop)),
  ← integral_indicator measurableSet_Ioc]
 congr 1
 ext r
 by_cases hr:r<0
 · simp [Set.indicator,h r hr]
 · simp [Set.indicator,abs_of_nonneg (not_lt.mp hr)]
end Shell
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H
section
open WittVector
variable {p:Nat.Primes}
def WDepth {A:Type*} [NormedCommRing A] (k:ℕ) (w b:ℝ) (x:WittVector p A):Prop:=
 ∀ i<k,Deep (((p:ℝ)^i*w)*b) (x.coeff i)
variable {A:BandAlg (CPlus p)} {x y:WittVector p A} {k:ℕ} {w a b:ℝ}
namespace BandAlg
variable (A)
lemma teich_mul_coeff (r:A) (x:WittVector p A) (i:ℕ):
  (teichmuller p r*x).coeff i=r^((p:ℕ)^i)*x.coeff i:=by
 let y:=WittVector.mk (p:ℕ) (fun i => r^((p:ℕ)^i)*x.coeff i)
 suffices h:teichmuller p r*x=y by rw [h]
 apply A.wext; intro n
 rw [map_mul,ghostComponent_teichmuller,ghostComponent_apply,aeval_wittPolynomial,
  ghostComponent_apply,aeval_wittPolynomial,Finset.mul_sum]
 refine Finset.sum_congr rfl ?_
 intro j hj
 simp only [y,coeff_mk,mul_pow, ← pow_mul, ← pow_add,
  Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
 ring
def wash (c:ℝ):WittVector p A →+ WittVector p A:=
 AddMonoidHom.mulLeft (teichmuller p (algebraMap _ _ (Ink.hue p (-c))))
lemma wProj_wash (P:Page) (U:Cell) (c:ℝ) (x:WittVector p A):
  A.wProj P U (A.wash c x)=A.wash c (A.wProj P U x):=by
 apply A.wext; intro i
 simp [wash,ghost_wProj,ghostComponent_teichmuller,
  ← map_pow, ← Algebra.smul_def,proj_smul]
lemma wash_coeff_le (c:ℝ) (x:WittVector p A) (i:ℕ):
  ‖(A.wash c x).coeff i‖ ≤ 1 ↔ Deep ((p:ℝ)^i*c) (x.coeff i):=by
 change ‖(teichmuller p _*x).coeff i‖ ≤ 1 ↔ _
 rw [teich_mul_coeff, ← map_pow, ← Ink.hue_nat_mul,
  ← Algebra.smul_def,norm_smul,Ink.norm_hue,Nat.cast_pow,mul_neg,neg_neg,Deep,
  Real.exp_neg, ← one_div,le_div_iff₀' (Real.exp_pos _)]
end BandAlg
namespace WDepth
lemma iff:
  WDepth k w b x ↔ ∃ y:WittVector p (BallRing A),
   WQuiet k (A.wash (w*b) x-map (ballRing A).subtype y):=by
 simp only [wQuiet_sub,WDepth,map_coeff,mul_assoc, ← A.wash_coeff_le]
 constructor
 · intro h
   refine ⟨mk p (fun i => if hi:i<k then ⟨_,h i hi⟩ else 0), ?_⟩
   intro i hi
   simp only [coeff_mk,dif_pos hi]
   <;> rfl
 · rintro ⟨y,hy⟩ i hi
   rw [hy i hi]
   exact (y.coeff i).prop
@[simp] lemma zero:WDepth k w b (0:WittVector p A):=by simp [WDepth]
lemma take (h:WDepth k w b x) {m:ℕ} (le:m≤k):WDepth m w b x:=
 fun i hi => h i (hi.trans_le le)
lemma mono (h:WDepth k w b x) (hw:0≤w) (le:a≤b):WDepth k w a x:=
 fun i hi => (h i hi).mono (mul_le_mul_of_nonneg_left le (by positivity))
lemma add (h:WDepth k w b x) (g:WDepth k w b y):WDepth k w b (x+y):=by
 obtain ⟨x',hx⟩:=iff.mp h
 obtain ⟨y',hy⟩:=iff.mp g
 exact iff.mpr ⟨x'+y',by rw [map_add,map_add,add_sub_add_comm]; exact hx.add hy⟩
lemma neg (h:WDepth k w b x):WDepth k w b (-x):=by
 obtain ⟨x',hx⟩:=iff.mp h
 exact iff.mpr ⟨-x',by rw [map_neg,map_neg,neg_sub_neg, ← neg_sub]; exact hx.neg⟩
lemma sub (h:WDepth k w b x) (g:WDepth k w b y):WDepth k w b (x-y):=by
 rw [sub_eq_add_neg]; exact h.add g.neg
lemma sum {ι:Type*} {s:Finset ι} {f:ι → WittVector p A}
  (h : ∀ i∈s,WDepth k w b (f i)):
  WDepth k w b (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert i _ hi ih =>
   rw [Finset.sum_insert hi]
   rw [Finset.forall_mem_insert] at h
   exact h.1.add (ih h.2)
lemma proj (h:WDepth k w b x) (P:Page) (U:Cell):
  WDepth k w b (A.wProj P U x):=by
 obtain ⟨x',hx⟩:=iff.mp h
 refine iff.mpr ⟨A.wbProj P U x', ?_⟩
 rw [← A.wProj_wash,A.map_wbProj, ← map_sub]
 exact hx.proj P U
variable {P:Page} {U V:Cell}
lemma step (h:WDepth k w b x) (g:Deep (((p:ℝ)^k*w)*b) (x.coeff k)):
  WDepth (k+1) w b x:=by
 intro i hi
 rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
 · exact h i lt
 · exact g
lemma proj_coeff_sub (h:WDepth k w b x) (P:Page) (U:Cell):
  Deep (((p:ℝ)^k*w)*b)
   ((A.wProj P U x).coeff k-A.pr.proj P (U.dilate ((p:ℝ)^k)) (x.coeff k)):=by
 let y:=mk (p:ℕ) (fun i => if i<k then x.coeff i else 0)
 have e:y.coeff k=0:=ite_eq_right (lt_irrefl k)
 have eq (i) (hi:i<k):y.coeff i=x.coeff i:=ite_eq_left hi
 have hy:WDepth (k+1) w b y:=
  step (fun i hi => (eq i hi).symm ▸ h i hi) (by simp [e])
 have q:WQuiet k (x-y):=wQuiet_sub.mpr fun i hi => (eq i hi).symm
 have qp:=q.proj P U
 rw [map_sub] at qp
 have hp:=q.coeff_proj P U
 rw [q.coeff_of_sub,e,sub_zero,map_sub,qp.coeff_of_sub] at hp
 rw [← hp,sub_sub_cancel]
 exact hy.proj P U k (by omega)
lemma proj_step (h:WDepth k w b x):
  WDepth (k+1) w b (A.wProj P U x) ↔ Deep (((p:ℝ)^k*w)*b)
   (A.pr.proj P (U.dilate ((p:ℝ)^k)) (x.coeff k)):=by
 rw [← (h.proj_coeff_sub P U).iff_of_sub]
 exact ⟨fun g => g k (by omega),(h.proj P U).step⟩
end WDepth
namespace BandAlg
open Font
variable (A) (P:Page) (U:Cell)
lemma deep_wProj (x:Font p A) {h:ℕ}
  (hb:((p:ℝ)^k*wScale p h)*b≤Real.log p):
  Deep (((p:ℝ)^k*wScale p h)*b)
   ((A.wProj P (U.dilate (wScale p h)) (liftW h x)).coeff k) ↔
   Deep b ((A.fontProj P U x).digit k):=
 A.deep_wProj_aux P U (A.ghost_fontProj P U x) h k hb
lemma wDepth_proj (x:Font p A) {h:ℕ} (hb:wPrecise p h k b):
  WDepth k (wScale p h) b (A.wProj P (U.dilate (wScale p h)) (liftW h x)) ↔
  Depth k b (A.fontProj P U x):=
 forall_congr' fun i => forall_congr' fun hi => A.deep_wProj P U x (hb i hi)
lemma wcoeff_formula (x:WittVector p A) (n:ℕ):
  x.coeff n=((p:CPlus p)^n)⁻¹•(ghostComponent n x -
   ∑ i∈Finset.range n,(p:CPlus p)^i•(x.coeff i)^((p:ℕ)^(n-i))):=by
 have hp:(p:CPlus p)≠0:=Nat.cast_ne_zero.mpr p.2.ne_zero
 apply smul_right_injective A (pow_ne_zero n hp)
 beta_reduce
 rw [smul_inv_smul₀ (pow_ne_zero n hp),ghostComponent_apply,aeval_wittPolynomial,
  Finset.sum_range_succ]
 simp [Algebra.smul_def]
end BandAlg
namespace Shuttle
variable {B:BandAlg (CPlus p)} (s:Shuttle A B) {z:WittVector p B} {t:ℝ}
lemma rel_wcoeff
  (h : ∀ i<k,s.Rel (((p:ℝ)^i*w)*t) (ghostComponent i x) (ghostComponent i z)):
  ∀ i<k,s.Rel (((p:ℝ)^i*w)*t) (x.coeff i) (z.coeff i):=by
 intro i
 induction i using Nat.strong_induction_on with
 | ind i ih =>
   intro hi
   rw [A.wcoeff_formula x i,B.wcoeff_formula z i]
   refine s.smul _ (s.sub (h i hi) (s.sum ?_))
   intro j hj
   rw [Finset.mem_range] at hj
   apply s.smul
   simpa [← mul_assoc, ← pow_add,Nat.sub_add_cancel hj.le] using
    s.pow (ih j hj (hj.trans hi)) ((p:ℕ)^(i-j))
open scoped RealInnerProductSpace
lemma rel_wProj {P:Page} {d:Plane} {U:Cell}
  (h : ∀ i<k, ∀ V:Cell, ∀ c:ℝ,(∀ q∈V,⟪d,q⟫≤c) →
   s.Rel c (A.pr.proj P V (ghostComponent i x)) (B.pr.proj P V (ghostComponent i z)))
  (hw:0<w) (bound : ∀ q∈U,⟪d,q⟫≤t):
  ∀ i<k,s.Rel (((p:ℝ)^i*w)*t) ((A.wProj P (U.dilate w) x).coeff i)
   ((B.wProj P (U.dilate w) z).coeff i):=by
 apply s.rel_wcoeff
 intro i hi
 rw [A.ghost_wProj,B.ghost_wProj, ← Cell.dilate_mul]
 apply h i hi
 intro q hq
 have h1:=bound _ (Cell.mem_dilate.mp hq)
 rw [real_inner_smul_right] at h1
 exact (inv_mul_le_iff₀ (mul_pos (pow_pos (Ink.p_pos _) i) hw)).mp h1
lemma wDepth_proj {P:Page} {d:Plane} {U:Cell}
  (h : ∀ i<k, ∀ V:Cell, ∀ c:ℝ,(∀ q∈V,⟪d,q⟫≤c) →
   s.Rel c (A.pr.proj P V (ghostComponent i x)) (B.pr.proj P V (ghostComponent i z)))
  (hw:0<w) (bound : ∀ q∈U,⟪d,q⟫≤t) (hx:WDepth k w b x):
  WDepth k w (b-t) (B.wProj P (U.dilate w) z):=by
 intro i hi
 rw [mul_sub]
 exact s.loss (s.rel_wProj h hw bound i hi) (hx.proj P _ i hi)
end Shuttle
variable {D:Type}
namespace Font
def lifts (h:ℕ) (x:D → Ink p):WittVector p (D → CPlus p):=
 mk p (fun i d => (liftW h (x d)).coeff i)
end Font
namespace Listener
open Font
lemma liftW_font (l:Listener D A) (h:ℕ) (x:D → Ink p):
  liftW h (l.font x)=map l.toRingHom (lifts h x):=
 WittVector.ext fun i => by rw [coeff_liftW]; exact l.sharp_digit_font ..
lemma exists_wProj_word (x:WittVector p (D → CPlus p)) (P:Page) (U:Cell) (i:ℕ):
  ∃ w:TestWord (CPlus p) D, ∀ {B:BandAlg (CPlus p)} (l:Listener D B),
   (B.wProj P U (map l.toRingHom x)).coeff i=l.hear w:=by
 induction i using Nat.strong_induction_on with
 | ind i ih =>
   have:Nonempty (TestWord (CPlus p) D):=⟨.const 0⟩
   choose! w hw using ih
   refine ⟨.smul ((p:CPlus p)^i)⁻¹ (.sub
    (.proj P (U.dilate ((p:ℝ)^i)) (.atom (ghostComponent i x)))
    (.sum (Finset.range i) (fun j => .smul ((p:CPlus p)^j) (.pow (w j) ((p:ℕ)^(i-j)))))), ?_⟩
   intro B l
   rw [B.wcoeff_formula _ i,B.ghost_wProj,ghost_map,toRingHom_apply,hear_smul,hear_sub,
    hear_proj,hear_atom,hear_sum]
   congr 2
   exact Finset.sum_congr rfl fun j hj => by rw [hear_smul,hear_pow,hw j (Finset.mem_range.mp hj)]
open scoped RealInnerProductSpace
lemma Moves.deep_wProj {B:BandAlg (CPlus p)} {l:Listener D A} {l':Listener D B}
  {d:Plane} (h:Moves d l l')
  {P:Page} {U:Cell} {i:ℕ} {t:ℝ} {x:WittVector p (D → CPlus p)}
  (hw:0<w) (bound : ∀ q∈U,⟪d,q⟫≤t)
  (hx:Deep (((p:ℝ)^i*w)*b)
   ((A.wProj P (U.dilate w) (map l.toRingHom x)).coeff i)):
  Deep (((p:ℝ)^i*w)*(b-t))
   ((B.wProj P (U.dilate w) (map l'.toRingHom x)).coeff i):=by
 obtain ⟨s,hs⟩:=h
 rw [mul_sub]
 refine s.loss (s.rel_wProj ?_ hw bound i (Nat.lt_succ_self i)) hx
 intro j _ V c hv
 rw [ghost_map,ghost_map]
 exact hs _ P V c hv
end Listener
open Font
lemma DigitProbe.nonempty_impl (x:D → Ink p) (P:Page) (U:Cell) (i:ℕ) (b:ℝ):
  Nonempty (DigitProbe x P U i b):=by
 obtain ⟨h,hb⟩:=exists_wPrecise p (i+1) b
 obtain ⟨z,hz⟩:=Listener.exists_wProj_word (lifts h x) P (U.dilate (wScale p h)) i
 refine ⟨{
  w:=(p:ℝ)^i*wScale p h
  pos:=mul_pos (pow_pos (Ink.p_pos _) _) (wScale_pos ..)
  word:=z
  support := ?_
  deep := ?_
  refine_cell := ?_
  move := ?_
 }⟩
 · intro B l
   rw [← hz,Cell.dilate_mul,B.wProj_support]
 · intro B l c hc
   rw [← hz, ← l.liftW_font]
   exact B.deep_wProj P U _ (hb.mono le_rfl hc i (Nat.lt_succ_self _))
 · intro B l c V hc le hx hy
   rw [← B.wDepth_proj P U _ (hb.mono i.le_succ hc)] at hx
   rw [← B.wDepth_proj P V _ (hb.mono le_rfl hc)] at hy
   rw [← hz, ← l.liftW_font,Cell.dilate_mul, ← hx.proj_step,B.wProj_mono]
   · exact hy
   · exact Cell.dilate_mono le _
 · intro B C l l' d c t m bound
   rw [← hz, ← hz]
   exact m.deep_wProj (wScale_pos ..) bound
end
section
open NumberField
namespace Ink
section
variable (p:Nat.Primes) {R S:Type*} [CommRing R] [CommRing S]
 [Algebra (Ink p) R] [Algebra (Ink p) S]
 {k:ℕ} {b:ℝ} {x:R}
lemma mem_panelOn':
  x∈panelOn p R k b ↔
   ∃ y,algebraMap _ _ (shade p b)∣x-(p:R)^k*y:=by
 rw [mem_panelOn]; simp only [Algebra.smul_def]
 constructor <;> rintro ⟨y,z,h⟩ <;> exact ⟨z,y,by rw [← h]; abel⟩
lemma panelOn_map (f:R →ₗ[Ink p] S) (hx:x∈panelOn p R k b):
  f x∈panelOn p S k b:=by
 obtain ⟨y,z,h⟩:=mem_panelOn.mp hx
 refine mem_panelOn.mpr ⟨f y,f z,?_⟩
 rw [← map_smul, ← map_sub,h, ← map_natCast (algebraMap (Ink p) R),
  ← map_pow, ← Algebra.smul_def,map_smul,Algebra.smul_def,map_pow,map_natCast]
lemma panelOn_mono {l:ℕ} {a:ℝ} (h:l≤k) (h':a≤b):
  panelOn p R k b≤panelOn p R l a:=Ideal.map_mono (panel_mono h h')
end
end Ink
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
variable {j:ℤ} {σ:K →+* CPlus p} {m k:ℕ} {a b:ℝ}
namespace Twist
open Ink Font
variable {x y:Twist (Font p A) K}
variable {ι:Type*} (B:Module.Basis ι ℤ (𝓞 K))
lemma mem_panel:
  x∈panelOn p _ k b ↔ ∀ i,Depth k b (coeff B i x):=by
 simp only [Depth.iff_panel]
 constructor
 · exact fun h i => panelOn_map p ((coeff B i).restrictScalars (Ink p)) h
 · intro h
   let:=Module.Finite.finite_basis B
   let:=Fintype.ofFinite ι
   rw [← sum_coeff B x]
   exact sum_mem fun i _ => panelOn_map p
    ((LinearMap.toSpanSingleton (Font p A) _ (inc (Font p A) (B i))).restrictScalars (Ink p)) (h i)
lemma shade_dvd:
  algebraMap _ _ (shade p b)∣x ↔ ∀ k,x∈panelOn p _ k b:=by
 constructor
 · rintro ⟨y,rfl⟩ k
   rw [← smul_eq]
   exact shade_smul_mem_panelOn _
 · intro h
   let B:=RingOfIntegers.basis K
   choose y hy using fun i => Depth.all_count.mp (fun k => (mem_panel B).mp (h k) i)
   refine ⟨∑ i,y i•inc _ (B i), ?_⟩
   symm
   rw [← smul_eq,Finset.smul_sum]
   simpa only [← smul_assoc,hy] using sum_coeff B x
lemma panel_p_mul:
  (p:Twist (Font p A) K)*x∈panelOn p _ (k+1) b ↔ x∈panelOn p _ k b:=by
 rw [← map_natCast (algebraMap (Font p A) _), ← smul_eq]
 simp only [mem_panel (RingOfIntegers.basis K),map_smul,smul_eq_mul,Depth.p_mul]
lemma shade_dvd_pow_mul:
  algebraMap _ _ (shade p b)∣(p:Twist (Font p A) K)^k*x ↔
   algebraMap _ _ (shade p b)∣x:=by
 refine ⟨?_,fun h => dvd_mul_of_dvd_right h _⟩
 induction k with
 | zero => simp
 | succ k ih =>
   intro h; apply ih
   rw [shade_dvd]
   intro n
   apply panel_p_mul.mp
   rw [← mul_assoc, ← pow_succ']
   exact shade_dvd.mp h _
lemma tint_iff:
  Tint j σ m b x ↔
  ∃ y,algebraMap _ _ (shade p b)∣x-base _ (beta j σ)^m*y:=by
 simp only [Tint,Tag,smul_eq]
 constructor <;> rintro ⟨y,z,h⟩ <;> exact ⟨z,y,by rw [← h]; abel⟩
lemma tag_p:
  Tag j σ 1
   ((p:Twist (Font p A) K)-algebraMap _ _ (shade p (Real.log p/(p:ℝ)^j))):=by
 have hw:=pz_pos p j
 rw [Tag.one_order,map_sub,map_natCast,
  IsScalarTower.algebraMap_apply (Ink p) (Font p A),eval_left,Font.ghost_algebraMap,
  ghost_shade,posPart_of_nonneg (div_pos (logp_pos p) hw).le,mul_div_cancel₀ _ hw.ne',
  hue_log,map_natCast,sub_self]
lemma tint_pow (hb:b≤((k:ℝ)-m+1)*(Real.log p/(p:ℝ)^j)):
  Tint j σ m b ((p:Twist (Font p A) K)^k):=by
 let v:=Real.log p/(p:ℝ)^j
 have hv:0<v:=div_pos (logp_pos p) (pz_pos p j)
 change b≤_*v at hb
 induction k generalizing m b with
 | zero =>
   cases m with
   | zero => simp
   | succ m =>
     apply Tint.nonpos (hb.trans (mul_nonpos_of_nonpos_of_nonneg _ hv.le))
     push_cast; linarith
 | succ k ih =>
   cases m with
   | zero => simp
   | succ m =>
     push_cast at hb
     let s:=algebraMap _ (Twist (Font p A) K) (Ink.shade p v)
     rw [pow_succ]
     nth_rw 2 [← sub_add_cancel (p:Twist (Font p A) K) s]
     rw [mul_add]
     apply Tint.add
     · apply Tint.mul_order (ih (by linarith)) tag_p.tint
     · rw [← sub_add_cancel b v]
       exact Tint.mul (ih (by push_cast; linarith)) (by
        convert Tint.shade_smul (p:=p) (j:=j) (σ:=σ) (m:=m+1) (b:=v)
         (1:Twist (Font p A) K) using 1
        rw [smul_eq,mul_one])
end Twist
namespace Ink
open Twist
def Nib (j:ℤ) (σ:K →+* CPlus p) (m:ℕ) (b:ℝ) (k:ℕ)
  (c:Twist (Ink p) K):Prop:=
 algebraMap _ _ (shade p b)∣(p:Twist (Ink p) K)^k-(beta j σ)^m*c
lemma exists_nib_iff:(∃ c,Nib j σ m b k c) ↔ Tint j σ m b ((p:Twist (Ink p) K)^k):=by
 simp [tint_iff,Nib]
lemma exists_nib (hb:b≤((k:ℝ)-m+1)*(Real.log p/(p:ℝ)^j)):
  ∃ c,Nib j σ m b k c:=exists_nib_iff.mpr (tint_pow hb)
lemma exists_some_nib (j:ℤ) (σ:K →+* CPlus p) (m:ℕ) (b:ℝ):
  ∃ k c,Nib j σ m b k c:=by
 have hv:=div_pos (logp_pos p) (pz_pos p j)
 obtain ⟨k,h⟩:=exists_nat_gt (b/(Real.log p/(p:ℝ)^j)+m)
 exact ⟨k,exists_nib ((div_le_iff₀ hv).mp (by linarith))⟩
namespace Nib
variable {c:Twist (Ink p) K} {x:Twist (Font p A) K}
lemma mono (h:Nib j σ m b k c) (hab:a≤b):Nib j σ m a k c:=
 dvd_trans (map_dvd _ (Ink.shade_dvd _ hab)) h
lemma base_dvd (h:Nib j σ m b k c):
  algebraMap _ _ (shade p b)∣(p:Twist (Font p A) K)^k-base _ (beta j σ)^m*base _ c:=by
 have h':=map_dvd (base (Font p A)) h
 rwa [base_left,map_sub,map_pow,map_natCast,map_mul,map_pow] at h'
lemma tint (h:Nib j σ m b k c):
  Tint j σ m b x ↔ base _ c*x∈panelOn p _ k b:=by
 let d:=base (Font p A) (beta j σ)^m
 let s:=(p:Twist (Font p A) K)^k
 have hd:algebraMap _ _ (shade p b)∣s-d*base _ c:=h.base_dvd
 rw [tint_iff,mem_panelOn']
 change (∃ y,_∣x-d*y) ↔ ∃ y,_∣base _ c*x-s*y
 constructor
 · rintro ⟨y,hx⟩
   refine ⟨y,?_⟩
   rw [show base _ c*x-s*y=base _ c*(x-d*y)-(s-d*base _ c)*y by ring]
   exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hd _)
 · rintro ⟨y,hx⟩
   refine ⟨y,(shade_dvd_pow_mul (k:=k)).mp ?_⟩
   change _∣s*_
   rw [show s*(x-d*y)=(s-d*base _ c)*x+d*(base _ c*x-s*y) by ring]
   exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hx _)
lemma coeff_tint {ι:Type*} (h:Nib j σ m b k c) (B:Module.Basis ι ℤ (𝓞 K)):
  Tint j σ m b x ↔ ∀ i,Font.Depth k b (coeff B i (base _ c*x)):=by
 rw [h.tint,Twist.mem_panel B]
lemma panel_le (h:Nib j σ m b k c):
  panelOn p (Twist (Font p A) K) k b≤tintIdeal j σ A m b:=
 fun _ hx => mem_tintIdeal.mpr (h.tint.mpr (Ideal.mul_mem_left _ _ hx))
end Nib
end Ink
namespace Twist
open Ink
variable {x:Twist (Font p A) K}
lemma tint_beta_mul:
  Tint j σ (m+1) b (base _ (beta j σ)*x) ↔ Tint j σ m b x:=by
 obtain ⟨k,c,h⟩:=exists_some_nib j σ (m+1) b
 have h':Nib j σ m b k (beta j σ*c):=
  by simpa [Nib,pow_succ,mul_assoc] using h
 rw [h.tint,h'.tint,map_mul, ← mul_assoc,mul_comm (base _ c)]
omit [FontFrame p A] in
lemma eval_norm_le (j:ℤ) (σ:K →+* CPlus p) (x:Twist (Font p A) K):
  ‖eval j σ x‖ ≤ 1:=by
 let B:=RingOfIntegers.basis K
 have bound (y:Twist (Font p A) K):
   ‖eval j σ y‖ ≤ ∑ i, ‖σ (B i)‖ := by
  rw [← sum_coeff B y,map_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [eval_smul,eval_inc]
  refine (norm_mul_le ..).trans ?_
  rw [norm_algebraMap']
  exact mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)
 by_contra! hn
 obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (∑ i, ‖σ (B i)‖) hn
 apply h.not_ge
 rw [← WNice.power_norm, ← map_pow]
 exact bound _
lemma Tint.deep_eval (h : Tint j σ m b x) (hm : 0 < m) :
  Deep ((p:ℝ)^j*b) (eval j σ x):=by
 obtain ⟨y,h⟩:=h
 have he:=h.eval_zero hm
 rw [map_sub,sub_eq_zero] at he
 rw [he,eval_ink_smul,Deep,norm_smul,norm_ghost_shade]
 apply (mul_le_of_le_one_right (Real.exp_pos _).le (eval_norm_le ..)).trans
 gcongr
 exact le_sup_left
lemma tag_iff_tint:Tag j σ m x ↔ ∀ b,Tint j σ m b x:=by
 refine ⟨fun h _ => h.tint, ?_⟩
 induction m generalizing x with
 | zero => simp
 | succ m ih =>
   intro h
   have he:eval j σ x=0:=
    Deep.eq_zero fun b => by
     simpa only [mul_div_cancel₀ _ (pz_pos ..).ne'] using
      (h (b/(p:ℝ)^j)).deep_eval (by omega)
   obtain ⟨y,rfl⟩:=(base_beta_dvd ..).mpr he
   have hy:=ih (x:=y) (fun b => tint_beta_mul.mp (h b))
   rw [Tag,pow_succ']
   exact mul_dvd_mul_left _ hy
lemma tag_beta_mul:
  Tag j σ (m+1) (base _ (beta j σ)*x) ↔ Tag j σ m x:=by
 simp [tag_iff_tint,tint_beta_mul]
end Twist
end
section
open scoped RealInnerProductSpace
open NumberField Font Twist
variable {p:Nat.Primes} {D:Type}
variable {A B C:BandAlg (CPlus p)} {l:Listener D A} {l':Listener D B}
 {l'':Listener D C} {d e q:Plane}
section
variable (x:D → Ink p) (P:Page) (U:Cell) (i:ℕ) (b:ℝ)
lemma DigitProbe.nonempty:Nonempty (DigitProbe x P U i b):=by
 exact DigitProbe.nonempty_impl ..
def digitProbe:DigitProbe x P U i b:=Classical.choice (DigitProbe.nonempty ..)
lemma ClosedTest.digit:ClosedTest (fun {A:BandAlg (CPlus p)} (l:Listener D A) =>
  Deep b ((A.fontProj P U (l.font x)).digit i)):=
 let z:=digitProbe x P U i b
 (hear z.word (z.w*b)).congr (fun _ => z.deep le_rfl)
lemma ClosedTest.depth:ClosedTest (fun {A:BandAlg (CPlus p)} (l:Listener D A) =>
  Depth i b (A.fontProj P U (l.font x))):=
 all (fun _ => all (fun _ => digit ..))
end
variable {P:Page} {U:Cell} {m:ℕ} {a b t:ℝ}
namespace Listener
variable {x:D → Ink p}
lemma Refines.depth (h:l'.Refines l) (hx:Depth m b (A.fontProj P U (l.font x))):
  Depth m b (B.fontProj P U (l'.font x)):=h.test (ClosedTest.depth ..) hx
lemma Refines.gDepth (h:l'.Refines l) (hx:A.GDepth P q m b (l.font x)):
  B.GDepth P q m b (l'.font x):=by
 intro _ lt
 obtain ⟨U,m,g⟩:=hx _ lt
 exact ⟨U,m,h.depth g⟩
lemma Moves.depth (h:Moves d l l') (bound : ∀ q∈U,⟪d,q⟫≤t)
  (hx:Depth m b (A.fontProj P U (l.font x))):
  Depth m (b-t) (B.fontProj P U (l'.font x)):=by
 intro i hi
 let z:=digitProbe x P U i (max b (b-t))
 apply (z.deep (le_max_right ..)).mp
 exact z.move h bound ((z.deep (le_max_left ..)).mpr (hx i hi))
lemma Moves.gDepth (h:Moves d l l') (hx:A.GDepth P q m b (l.font x)):
  B.GDepth P q m (b-⟪d,q⟫) (l'.font x):=
 germ_step (F:=fun c V => Depth m c (A.fontProj P V (l.font x)))
  (fun _ _ _ => Depth.refine_cell) (fun _ _ _ => h.depth) hx
end Listener
variable {K:Type} [Field K] [NumberField K] {σ:K →+* CPlus p} {j:ℤ}
namespace Ink.Nib
variable {ι:Type*} {k:ℕ} {c:Twist (Ink p) K} {x:Twist (Font p A) K}
lemma cell (h:Ink.Nib j σ m b k c) (M:Module.Basis ι ℤ (𝓞 K)):
  Tint j σ m b (A.twistProj P U x) ↔
  ∀ i,Depth k b (A.fontProj P U (coeff M i (base _ c*x))):=by
 rw [h.coeff_tint M, ← A.twistProj_base_mul]
 simp only [BandAlg.coeff_twistProj]
lemma germ (h:Ink.Nib j σ m b k c) (M:Module.Basis ι ℤ (𝓞 K)):
  A.GTint P q j σ m b x ↔
  ∀ i,A.GDepth P q k b (coeff M i (base _ c*x)):=by
 constructor
 · intro hx i a lt
   obtain ⟨V,m,g⟩:=hx a lt
   exact ⟨V,m,((h.mono lt.le).cell M).mp g i⟩
 · intro hx a lt
   apply cells_exists
   let:=Module.Finite.finite_basis M
   simp only [(h.mono lt.le).cell M,Filter.eventually_all]
   exact fun i => (hx i).cells lt
lemma twist (h:Ink.Nib j σ m b k c) (M:Module.Basis ι ℤ (𝓞 K))
  (x:D → Twist (Ink p) K):
  Tint j σ m b (A.twistProj P U (l.twist x)) ↔
  ∀ i,Depth k b (A.fontProj P U (l.font (fun d => coeff M i (c*x d)))):=by
 rw [h.cell M, ← Listener.twist_mul_const]
 simp only [Listener.coeff_twist]
lemma germ_twist (h:Ink.Nib j σ m b k c) (M:Module.Basis ι ℤ (𝓞 K))
  (x:D → Twist (Ink p) K):
  A.GTint P q j σ m b (l.twist x) ↔
  ∀ i,A.GDepth P q k b (l.font (fun d => coeff M i (c*x d))):=by
 rw [h.germ M, ← Listener.twist_mul_const]
 simp only [Listener.coeff_twist]
end Ink.Nib
section
variable (x:D → Twist (Ink p) K) (P:Page) (U:Cell) (j:ℤ)
 (σ:K →+* CPlus p) (m:ℕ) (b:ℝ)
lemma ClosedTest.tint:ClosedTest (fun {A:BandAlg (CPlus p)} (l:Listener D A) =>
  Tint j σ m b (A.twistProj P U (l.twist x))):=by
 obtain ⟨k,c,h⟩:=Ink.exists_some_nib j σ m b
 exact of_iff (all (fun i => depth (fun d => coeff (RingOfIntegers.basis K) i (c*x d)) P U k b))
  (fun _ => h.twist _ _)
lemma ClosedTest.tag:ClosedTest (fun {A:BandAlg (CPlus p)} (l:Listener D A) =>
  Tag j σ m (A.twistProj P U (l.twist x))):=by
 simp only [tag_iff_tint]; exact all (fun _ => tint ..)
end
namespace Listener
variable {x:D → Twist (Ink p) K}
lemma Refines.tint (h:l'.Refines l) (hx:Tint j σ m b (A.twistProj P U (l.twist x))):
  Tint j σ m b (B.twistProj P U (l'.twist x)):=h.test (ClosedTest.tint ..) hx
lemma Refines.gTint (h:l'.Refines l) (hx:A.GTint P q j σ m b (l.twist x)):
  B.GTint P q j σ m b (l'.twist x):=by
 intro _ lt
 obtain ⟨U,m,g⟩:=hx _ lt
 exact ⟨U,m,h.tint g⟩
lemma Moves.tint (h:Moves d l l') (bound : ∀ q∈U,⟪d,q⟫≤t)
  (hx:Tint j σ m b (A.twistProj P U (l.twist x))):
  Tint j σ m (b-t) (B.twistProj P U (l'.twist x)):=by
 obtain ⟨k,c,g⟩:=Ink.exists_some_nib j σ m (max b (b-t))
 rw [(g.mono (le_max_left ..)).twist (RingOfIntegers.basis K)] at hx
 rw [(g.mono (le_max_right ..)).twist (RingOfIntegers.basis K)]
 exact fun i => h.depth bound (hx i)
lemma Moves.gTint (h:Moves d l l') (hx:A.GTint P q j σ m b (l.twist x)):
  B.GTint P q j σ m (b-⟪d,q⟫) (l'.twist x):=
 germ_step (F:=fun c V => Tint j σ m c (A.twistProj P V (l.twist x)))
  (fun _ _ _ => Tint.refine_cell) (fun _ _ _ => h.tint) hx
lemma Moves.tag (h:Moves d l l') (bound : ∀ q∈U,⟪d,q⟫≤t)
  (hx:Tag j σ m (A.twistProj P U (l.twist x))):
  Tag j σ m (B.twistProj P U (l'.twist x)):=by
 rw [tag_iff_tint]
 intro a
 rw [← add_sub_cancel_right a t]
 exact h.tint bound hx.tint
lemma Moves.tag_collar (h:Moves d l l') (side:Moves e l'' l')
  (bound : ∀ q∈U,⟪d+e,q⟫≤b)
  (hx:Tag j σ m (A.twistProj P U (l.twist x))):
  Tag j σ m (B.twistProj P U (l'.twist x)):=by
 rw [tag_iff_tint]
 intro a
 rw [← B.twistPrism_proj]
 refine collar_step _ _ (Tint j σ m a) (0-a) (fun _ _ => Tint.add) bound ?_ ?_
 · intro V le t' ht
   exact (h.tag ht (hx.refine_cell le)).tint
 · intro V le ht
   rw [← sub_sub_cancel 0 a,B.twistPrism_proj]
   exact side.tint ht .zero_bound
end Listener
namespace BandAlg
variable {y:Twist (Font p A) K}
end BandAlg
end
section
open NumberField
open scoped ENNReal
namespace Ink
open Twist
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
lemma beta_dvd_xi (j:ℤ) (σ:K →+* CPlus p):
  beta j σ∣algebraMap _ _ (xi p j):=by
 rw [beta_dvd,eval_left,ghost_xi]
lemma beta_regular (j:ℤ) (σ:K →+* CPlus p):
  IsRegular (beta j σ):=by
 have:=Module.Free.of_basis (Twist.basis (Ink p) K)
 have h (x y:Twist (Ink p) K) (he:beta j σ*x=beta j σ*y):x=y:=by
  obtain ⟨c,hc⟩:=beta_dvd_xi j σ
  apply IsSMulRegular.of_ne_zero (xi_ne_zero p j)
  beta_reduce
  rw [Twist.smul_eq,Twist.smul_eq,hc,mul_comm _ c,mul_assoc,mul_assoc,he]
 exact ⟨fun x y => h x y,fun x y he => h x y (by rw [mul_comm,mul_comm _ y]; exact he)⟩
lemma beta_die (j:ℤ) (σ:K →+* CPlus p):
  Die j (eval j σ) (beta j σ):=
 ⟨fun _ => eval_left .., eval_norm_le j σ,beta_dvd _ _,beta_regular ..⟩
variable (j:ℤ) (σ:K →+* CPlus p)
lemma col_beta_shade (m:ℕ) (b:ℝ):
  col ⊤ (pair p (beta j σ^m) (algebraMap _ _ (shade p b))) =
   m*ENNReal.ofReal b:=
 (beta_die ..).col_shade ..
lemma col_beta_pow (m k:ℕ):
  col ⊤ (pair p (beta j σ^m) ((p:Twist (Ink p) K)^k)) =
   m*ENNReal.ofReal (k*(Real.log p/(p:ℝ)^j)):=
 (beta_die ..).col_p ..
lemma pow_mem_pair_pow {R:Type*} [CommRing R] [Algebra (Ink p) R] {a b x:R}
  (h:x∈pair p a b) (m n:ℕ):x^(m+n)∈pair p (a^m) (b^n):=by
 unfold pair; rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
 exact Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow h _)
lemma shade_mem_beta_pow {m k:ℕ} {b:ℝ}
  (hb:(m+k:ℝ)*(Real.log p/(p:ℝ)^j)≤b):
  algebraMap _ _ (shade p b)∈pair p (beta j σ^m) ((p:Twist (Ink p) K)^k):=by
 let v:=Real.log p/(p:ℝ)^j
 have hv:=div_pos (logp_pos p) (pz_pos p j)
 have h:algebraMap _ _ (shade p v)∈pair p (beta j σ) (p:Twist (Ink p) K):=by
  rw [(beta_die ..).mem,(beta_die ..).norm_shade,posPart_of_nonneg hv.le,
   mul_div_cancel₀ _ (pz_pos p j).ne',map_natCast,CPlus.norm_p,exp_neg_logp]
 rw [← Nat.cast_add] at hb
 obtain ⟨x,hx⟩:=Ink.shade_dvd _ hb
 rw [hx,shade_nat_mul,map_mul,map_pow,mul_comm]
 exact pair_mul (pow_mem_pair_pow h m k) _
def tintSub (m:ℕ) (b:ℝ):Submodule (Ink p) (Twist (Ink p) K):=
 pair p (beta j σ^m) (algebraMap _ _ (shade p b))
lemma col_tintSub (m:ℕ) (b:ℝ):
  col ⊤ (tintSub j σ m b)=m*ENNReal.ofReal b:=col_beta_shade ..
@[simp] lemma thin_tintSub (m:ℕ) (b:ℝ):Thin (tintSub j σ m b):=by
 rw [Thin,col_tintSub]; exact ENNReal.mul_ne_top (by simp) (by simp)
lemma len_tintSub (m:ℕ) (b:ℝ):
  len ⊤ (tintSub j σ m b)=m*b⁺ := by
 simp [len,col_tintSub,ENNReal.toReal_ofReal',posPart_def]
variable {j σ} {m k:ℕ} {a b:ℝ} {x:Twist (Ink p) K}
lemma mem_tintSub:x∈tintSub j σ m b ↔ Tint j σ m b x:=by
 rw [tintSub,mem_pair,tint_iff,base_self]
lemma tintSub_anti (hab:a≤b):tintSub j σ m b≤tintSub j σ m a:=
 fun _ hx => mem_tintSub.mpr ((mem_tintSub.mp hx).mono le_rfl hab)
lemma len_tintSub_tintSub:
  len (tintSub j σ m a) (tintSub j σ m b)=m*(b⁺ - a⁺)⁺ := by
 rcases le_total a b with h | h
 · rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono h)),
    mul_sub, ← len_tintSub j σ, ← len_tintSub j σ,
    ← len_top_add (thin_tintSub _ _ _ b) (tintSub_anti h)]
   ring
 · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono h)),mul_zero]
   exact len_zero (tintSub_anti h)
def twPanel (p:Nat.Primes) (K:Type) [Field K] [NumberField K] (k:ℕ) (b:ℝ):
  Submodule (Ink p) (Twist (Ink p) K):=
 (panelOn p _ k b).restrictScalars _
lemma mem_twPanel {ι:Type*} (B:Module.Basis ι ℤ (𝓞 K)):
  x∈twPanel p K k b ↔ ∀ i,Font.Depth k b (coeff B i x):=
 Twist.mem_panel B
lemma twPanel_anti (hab:a≤b):twPanel p K k b≤twPanel p K k a:=
 fun _ hx => panelOn_mono _ le_rfl hab hx
section
variable (p K k b)
lemma col_twPanel:
  col ⊤ (twPanel p K k b)=Module.finrank ℚ K * k*ENNReal.ofReal b:=by
 let e:=(Twist.basis (Ink p) K).equivFun
 have hc:Fintype.card (Ix K)=Module.finrank ℚ K:=
  (Module.finrank_eq_card_basis (RingOfIntegers.basis K)).symm.trans (RingOfIntegers.rank K)
 have h:twPanel p K k b =
   (Submodule.pi Set.univ (fun _ => panel p k b)).comap e.toLinearMap:=by
  ext
  rw [mem_twPanel (RingOfIntegers.basis K),Submodule.mem_comap]
  simp only [Submodule.mem_pi,Set.mem_univ,forall_true_left,Ink.mem_panel]
  rfl
 rw [h,col_top_comap_equiv,col_top_pi]
 simp [col_panel,hc,mul_assoc]
@[simp] lemma thin_twPanel:Thin (twPanel p K k b):=by
 rw [Thin,col_twPanel]
 exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)
lemma len_twPanel:
  len ⊤ (twPanel p K k b)=Module.finrank ℚ K * k*b⁺ := by
 simp [len,col_twPanel,ENNReal.toReal_ofReal',posPart_def]
end
lemma len_twPanel_twPanel:
  len (twPanel p K k a) (twPanel p K k b)=Module.finrank ℚ K * k*(b⁺ - a⁺)⁺ := by
 rcases le_total a b with h | h
 · rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono h)),
    mul_sub, ← len_twPanel p, ← len_twPanel p,
    ← len_top_add (thin_twPanel p K k b) (twPanel_anti h)]
   ring
 · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono h)),mul_zero]
   exact len_zero (twPanel_anti h)
namespace Nib
variable {c:Twist (Ink p) K}
lemma twPanel_le (h:Nib j σ m b k c):
  twPanel p K k b≤tintSub j σ m b:=
 fun _ hx => mem_tintSub.mpr (mem_tintIdeal.mp (h.panel_le hx))
lemma sup (h:Nib j σ m b k c) (hab:a≤b):
  twPanel p K k a⊔tintSub j σ m b=tintSub j σ m a:=by
 refine le_antisymm (sup_le (h.mono hab).twPanel_le (tintSub_anti hab)) ?_
 intro x hx
 obtain ⟨y,hy⟩:=mem_tintSub.mp hx
 exact Submodule.mem_sup.mpr
  ⟨_,shade_smul_mem_panelOn _,_,mem_tintSub.mpr hy.tint,by abel⟩
lemma len_twPanel_tintSub (h:Nib j σ m b k c) (a:ℝ):
  len (twPanel p K k a) (tintSub j σ m b)=m*(b⁺ - a⁺)⁺ := by
 rcases le_total a b with hab | hba
 · rw [← len_sup_right,h.sup hab,len_tintSub_tintSub]
 · rw [len_zero ((twPanel_anti hba).trans h.twPanel_le),
    posPart_of_nonpos (sub_nonpos.mpr (posPart_mono hba)),mul_zero]
lemma saving (h:Nib j σ m b k c) (a:ℝ) {z:ℝ} (hbz:b≤z):
  len (twPanel p K k a⊓tintSub j σ m b) (twPanel p K k z) =
   Module.finrank ℚ K * k*(z⁺ - a⁺)⁺ - m*(b⁺ - a⁺)⁺ := by
 rw [← len_twPanel_twPanel (p:=p), ← h.len_twPanel_tintSub,
   eq_sub_iff_add_eq,add_comm,
   len_inf_add _ (thin_tintSub _ _ _ _) (thin_twPanel _ _ _ _),
   inf_eq_right.mpr ((twPanel_anti hbz).trans h.twPanel_le)]
end Nib
section Scalar
variable (j σ m k)
lemma range_pow_sup_tintSub (hb:(m+k:ℝ)*(Real.log p/(p:ℝ)^j)≤b):
  (LinearMap.mulLeft (Ink p) ((p:Twist (Ink p) K)^k)).range⊔tintSub j σ m b =
   pair p (beta j σ^m) ((p:Twist (Ink p) K)^k):=by
 unfold tintSub
 apply le_antisymm
 · apply sup_le
   · rintro _ ⟨x,rfl⟩; exact right_mem_pair ⟨x,rfl⟩
   · exact pair_le (left_mem_pair dvd_rfl) (shade_mem_beta_pow _ _ hb)
 · intro x hx
   obtain ⟨y,z,h⟩:=mem_pair.mp hx
   exact Submodule.mem_sup.mpr
    ⟨_,⟨z,rfl⟩,_,left_mem_pair ⟨y,rfl⟩,by rw [LinearMap.mulLeft_apply,← h]; abel⟩
lemma len_comap_pow_tintSub (hb:(m+k:ℝ)*(Real.log p/(p:ℝ)^j)≤b):
  len ⊤ ((tintSub j σ m b).comap (LinearMap.mulLeft (Ink p) ((p:Twist (Ink p) K)^k))) =
   m*b-m*(k*(Real.log p/(p:ℝ)^j)):=by
 have hv:=div_pos (logp_pos p) (pz_pos p j)
 have hb0:0≤b:=le_trans (by positivity) hb
 have h:=len_top_exact (LinearMap.mulLeft (Ink p) ((p:Twist (Ink p) K)^k))
  (thin_tintSub j σ m b)
 rw [range_pow_sup_tintSub _ _ _ _ hb,len_tintSub,posPart_of_nonneg hb0,
  len,col_beta_pow,ENNReal.toReal_mul,ENNReal.toReal_natCast,
  ENNReal.toReal_ofReal (by positivity)] at h
 rw [eq_sub_iff_add_eq,add_comm]
 exact h
end Scalar
end Ink
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real MeasureTheory Filter Set
open scoped Topology
structure Stack {I:Type} (f:(I → ℝ) → ℝ):Prop where
 mono:Monotone f
 clip : ∀ x,f (x⊔0)=f x
 hom : ∀ x {c:ℝ},0≤c → f (c•x)=c*f x
 submod : ∀ x y,f (x⊔y)+f (x⊓y)≤f x+f y
namespace Stack
variable {I:Type} [Fintype I] {f:(I → ℝ) → ℝ}
omit [Fintype I] in
lemma zero (h:Stack f):f 0=0:=by
 simpa using h.hom 0 (le_refl 0)
omit [Fintype I] in
lemma nonneg (h:Stack f) (x):0≤f x:=by
 rw [← h.clip, ← h.zero]
 exact h.mono le_sup_right
private lemma near (h:Stack f) (x y):
  f x≤(1+√(dist x y))*f y+(√(dist x y)+dist x y)*f 1:=by
 let d:=dist x y
 have hd:0≤d:=dist_nonneg
 have cmp:x≤(1+√d)•y⊔(√d+d)•(1:I → ℝ):=by
  intro i
  have hxy:x i-y i≤d:=by
   rw [← sub_nonneg]
   have k:=dist_le_pi_dist x y i
   rw [dist_eq] at k
   exact sub_nonneg.mpr ((le_abs_self _).trans k)
  change x i ≤ max ((1+√d) * y i) ((√d+d) * 1)
  rcases le_total (y i) (√d) with k | k
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by nlinarith [sq_sqrt hd,sqrt_nonneg d])
 rw [← h.hom y (by positivity), ← h.hom 1 (by positivity)]
 apply (h.mono cmp).trans
 exact (le_add_of_nonneg_right (h.nonneg _)).trans (h.submod ..)
lemma continuous (h:Stack f):Continuous f:=by
 rw [continuous_iff_continuousAt]
 intro x
 have td:Tendsto (dist x) (𝓝 x) (𝓝 0):=by
  simpa using (show Continuous (dist x) from continuous_const.dist continuous_id).tendsto x
 have te:Tendsto (fun y => 1+√(dist x y)) (𝓝 x) (𝓝 1):=by
  simpa using td.sqrt.const_add 1
 have terr:Tendsto (fun y => (√(dist x y)+dist x y)*f 1) (𝓝 x) (𝓝 0):=by
  simpa using (td.sqrt.add td).mul_const (f 1)
 have tl:=((terr.const_sub (f x)).div te (by simp))
 have tu:=(te.mul_const (f x)).add terr
 rw [sub_zero,div_one] at tl
 rw [one_mul,add_zero] at tu
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tl tu
 · intro y
   dsimp only
   apply (div_le_iff₀ (show 0<1 + √(dist x y) by positivity)).mpr
   rw [mul_comm (f y)]
   exact sub_le_iff_le_add.mpr (h.near x y)
 · intro y
   dsimp only
   rw [dist_comm]
   exact h.near y x
variable {x:I → ℝ}
private lemma line (x u:I → ℝ) (t:ℝ):
  HasDerivAt (fun s => x+s•u) u t:=by
 simpa using ((hasDerivAt_id' t).smul_const u).const_add x
private lemma lineDeriv (g:ContDiffAt ℝ 2 f x) (u:I → ℝ):
  HasDerivAt (fun t:ℝ => f (x+t•u)) (fderiv ℝ f x u) 0:=
 (g.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
  (line x u 0) (by simp)
private lemma lineGrad (g:ContDiffAt ℝ 2 f x) (u:I → ℝ):
  HasDerivAt (fun t:ℝ => fderiv ℝ f (x+t•u)) (fderiv ℝ (fderiv ℝ f) x u) 0:=
 ((g.fderiv_right (m:=1) le_rfl).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
  (line x u 0) (by simp)
private lemma nearby (g:ContDiffAt ℝ 2 f x) (u:I → ℝ):
  ∀ᶠ t:ℝ in 𝓝 0,ContDiffAt ℝ 2 f (x+t•u):=
 have hl:Tendsto (fun t:ℝ => x+t•u) (𝓝 0) (𝓝 x):=by
  simpa using (line x u 0).continuousAt.tendsto
 hl.eventually (g.eventually (by decide))
private lemma kills (h:Stack f) (g:ContDiffAt ℝ 2 f x) (u:I → ℝ):
  fderiv ℝ (fderiv ℝ f) x u x=0:=by
 have radial (y:I → ℝ) (k:ContDiffAt ℝ 2 f y):fderiv ℝ f y y=f y:=by
  have a:HasDerivAt (fun t:ℝ => (1+t)*f y) (f y) 0:=by
   simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (f y)
  apply (lineDeriv k y).unique (a.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (by norm_num:(-1:ℝ)<0)] with t ht
  rw [← h.hom y (by linarith),add_smul,one_smul]
 have d:=(lineGrad g u).clm_apply (line x u 0)
 have e:=(lineDeriv g u).unique (d.congr_of_eventuallyEq
  ((nearby g u).mono fun t ht => (radial _ ht).symm))
 simpa using e.symm
private lemma cross (h:Stack f) (g:ContDiffAt ℝ 2 f x)
  {u v:I → ℝ} (hu:0≤u) (hv:0≤v) (dis : ∀ i,u i=0∨v i=0):
  fderiv ℝ (fderiv ℝ f) x u v≤0:=by
 have d:=(lineGrad g u).clm_apply (hasDerivAt_const 0 v)
 simp only [map_zero,add_zero] at d
 apply le_of_tendsto d.tendsto_slope_zero_right
 filter_upwards [eventually_mem_nhdsWithin,(nearby g u).filter_mono nhdsWithin_le_nhds]
  with t (ht:0<t) k
 simp only [smul_eq_mul,zero_add,zero_smul,add_zero]
 apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
 apply sub_nonpos.mpr
 apply le_of_tendsto_of_tendsto (lineDeriv k v).tendsto_slope_zero_right
  (lineDeriv g v).tendsto_slope_zero_right
 filter_upwards [eventually_mem_nhdsWithin] with s (hs:0<s)
 simp only [smul_eq_mul,zero_add,zero_smul,add_zero]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have sup_le:x+t•u+s•v≤(x+t•u)⊔(x+s•v):=by
  intro i
  change x i + t * u i + s * v i ≤ max (x i + t * u i) (x i + s * v i)
  rcases dis i with z|z <;> simp [z]
 have inf_le:x≤(x+t•u)⊓(x+s•v):=
  le_inf (le_add_of_nonneg_right (smul_nonneg ht.le hu))
   (le_add_of_nonneg_right (smul_nonneg hs.le hv))
 linarith [h.mono sup_le,h.mono inf_le,h.submod (x+t•u) (x+s•v)]
private lemma hessian (h:Stack f) (g:ContDiffAt ℝ 2 f x)
  (hx : ∀ i,0<x i) (v:I → ℝ):
  0≤fderiv ℝ (fderiv ℝ f) x v v:=by
 classical
 let H:=fderiv ℝ (fderiv ℝ f) x
 let b i:=v i/x i
 let e (i j:I):=if i=j then x j else 0
 have ep i:0≤e i:=by
  intro j; unfold e; split; exact (hx j).le; exact le_rfl
 have X : ∑ i,e i=x:=by ext; simp [e]
 have Y : ∑ i,b i•e i=v:=by ext i; simp [b,e,(hx i).ne']
 let w i j:=H (e i) (e j)
 have symm i j:w i j=w j i:=
  (g.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq ..
 have row i : ∑ j,w i j=0:=by
  unfold w; rw [← map_sum,X]; exact h.kills g _
 have off i j (hne:i≠j):w i j≤0:=by
  refine h.cross g (ep i) (ep j) (fun k => ?_)
  by_cases z:i=k
  · subst k; simp [e,Ne.symm hne]
  · simp [e,z]
 let r i j:=b i*(b j*w i j)-(b i)^2*w i j
 have eq : ∑ i, ∑ j,r i j=H v v:=by
  rw [← Y,map_sum H,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold r
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ ((b i)^2),row,mul_zero,sub_zero]
  rw [map_smul,smul_apply,map_sum,Finset.smul_sum]
  simp [w]
 have pos:0 ≤ ∑ i, ∑ j,(r i j+r j i):=by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  unfold r
  rw [symm j i]
  have a:0 ≤ -(b i-b j)^2*w i j:=by
   by_cases z:i=j
   · simp [z]
   · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (off _ _ z)
  exact a.trans_eq (by ring)
 simp only [Finset.sum_add_distrib,eq] at pos
 rw [Finset.sum_comm,eq] at pos
 change 0≤H v v
 linarith
private def cone (I:Type):={x:I → ℝ | ∀ i,0<x i}
omit [Fintype I] in
private lemma convex_cone:Convex ℝ (cone I):=by
 intro x hx y hy a b ha hb hab i
 change 0<a*x i+b*y i
 exact convex_Ioi (0:ℝ) (show x i∈Ioi 0 from hx i) (show y i∈Ioi 0 from hy i) ha hb hab
private lemma interior_convex (h:Stack f) (g : ∀ x∈cone I,ContDiffAt ℝ 2 f x):
  ConvexOn ℝ (cone I) f:=by
 refine ⟨convex_cone, ?_⟩
 intro x hx y hy a b ha hb hab
 let v:=y-x
 let z (t:ℝ):=x+t•v
 have mix t:z t=(1-t)•x+t•y:=by unfold z v; module
 have p t (ht:t∈Icc 0 1):z t∈cone I:=by
  rw [mix]; exact convex_cone hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
 let d t:=fderiv ℝ f (z t) v
 let r t:=fderiv ℝ (fderiv ℝ f) (z t) v v
 have df t (ht:t∈Icc 0 1):HasDerivAt (f∘z) (d t) t:=
  ((g _ (p t ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (line x v t)
 have dd t (ht:t∈Icc 0 1):HasDerivAt d (r t) t:=by
  have k:=((g _ (p t ht)).fderiv_right (m:=1) le_rfl).differentiableAt (by decide)
  simpa using (k.hasFDerivAt.comp_hasDerivAt t (line x v t)).clm_apply (hasDerivAt_const t v)
 have k:ConvexOn ℝ (Icc (0:ℝ) 1) (f∘z):=
  convexOn_of_hasDerivWithinAt2_nonneg (f':=d) (f'':=r) (convex_Icc ..)
   (fun t ht => (df t ht).continuousAt.continuousWithinAt)
   (fun t ht => (df t (interior_subset ht)).hasDerivWithinAt)
   (fun t ht => (dd t (interior_subset ht)).hasDerivWithinAt)
   (fun t ht => h.hessian (g _ (p t (interior_subset ht))) (p t (interior_subset ht)) v)
 have:=k.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
 simpa [mix,show 1-b=a by linarith]
private def ex (x:I → ℝ):I → ℝ:=fun i => exp (x i)
omit [Fintype I] in
private lemma continuous_ex:Continuous (ex (I:=I)):=by unfold ex; fun_prop
private def blur (φ:ContDiffBump (0:I → ℝ)) (f:(I → ℝ) → ℝ) (x:I → ℝ):=
 ∫ t,φ.normed volume t*f (x*ex (-t))
private lemma blurry (h:Stack f) (φ:ContDiffBump (0:I → ℝ)):Stack (blur φ f):=by
 have hi (x:I → ℝ):Integrable (fun t => φ.normed volume t*f (x*ex (-t))):=
  (φ.continuous_normed.mul (h.continuous.comp (continuous_const.mul
   (continuous_ex.comp continuous_neg)))).integrable_of_hasCompactSupport
    (φ.hasCompactSupport_normed.mul_right)
 have sup (x y t:I → ℝ):(x⊔y)*ex t=x*ex t⊔y*ex t:=by
  ext; exact max_mul_of_nonneg _ _ (exp_pos _).le
 unfold blur
 constructor
 · intro x y hxy
   exact integral_mono (hi x) (hi y) fun _ => mul_le_mul_of_nonneg_left
    (h.mono (fun i => mul_le_mul_of_nonneg_right (hxy i) (exp_pos _).le)) (φ.nonneg_normed _)
 · intro x; simp only [sup,zero_mul,h.clip]
 · intro x c hc; rw [← integral_const_mul]
   exact integral_congr_ae (.of_forall fun t => by simp [h.hom _ hc]; ring)
 · intro x y
   rw [← integral_add (hi _) (hi _), ← integral_add (hi _) (hi _)]
   refine integral_mono ((hi (x⊔y)).add (hi (x⊓y))) ((hi x).add (hi y)) fun t => ?_
   have inf:(x⊓y)*ex (-t)=x*ex (-t)⊓y*ex (-t):=by
    ext; exact min_mul_of_nonneg _ _ (exp_pos _).le
   simp only [sup,inf, ← mul_add]
   exact mul_le_mul_of_nonneg_left (h.submod ..) (φ.nonneg_normed _)
private def lg (x:I → ℝ):I → ℝ:=fun i => log (x i)
open ContinuousLinearMap
private lemma blur_eq (φ:ContDiffBump (0:I → ℝ)) (hx:x∈cone I):
  blur φ f x=convolution (φ.normed volume) (f∘ex) (lsmul ℝ ℝ) volume (lg x):=by
 have eq t:ex (lg x-t)=x*ex (-t):=by
  ext i
  change exp (log (x i) + -(t i))=_
  rw [exp_add,exp_log (hx i)]
  rfl
 simp only [convolution_def,Function.comp_apply,eq]
 rfl
private lemma smooth (h:Stack f) (φ:ContDiffBump (0:I → ℝ)) (hx:x∈cone I):
  ContDiffAt ℝ 2 (blur φ f) x:=by
 have k:ContDiff ℝ 2 (convolution (φ.normed volume) (f∘ex) (lsmul ℝ ℝ) volume):=
  φ.hasCompactSupport_normed.contDiff_convolution_left (n:=2) _ φ.contDiff_normed
   ((h.continuous.comp continuous_ex).locallyIntegrable)
 have l:ContDiffAt ℝ 2 lg x:=by
  rw [contDiffAt_pi]
  intro i
  have k:ContDiffAt ℝ 2 (· i) x:=by fun_prop
  exact k.log (hx i).ne'
 apply (k.contDiffAt.comp _ l).congr_of_eventuallyEq
 have ev : ∀ᶠ y in 𝓝 x, ∀ i,0<y i:=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx i))
 exact ev.mono fun _ k => blur_eq φ k
private lemma convex_open (h:Stack f):ConvexOn ℝ (cone I) f:=by
 let φ (n:ℕ):ContDiffBump (0:I → ℝ):=
  ⟨1/(n+1)/2,1/(n+1),by positivity,half_lt_self (by positivity)⟩
 have ht:Tendsto (fun n => (φ n).rOut) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 have lim x (hx:x∈cone I):Tendsto (fun n => blur (φ n) f x) atTop (𝓝 (f x)):=by
  have k:ex (lg x)=x:=funext fun i => exp_log (hx i)
  simpa only [blur_eq _ hx,Function.comp_apply,k] using
   ContDiffBump.convolution_tendsto_right_of_continuous (μ:=volume)
    ht (h.continuous.comp continuous_ex) (lg x)
 refine ⟨convex_cone, ?_⟩
 intro x hx y hy a b ha hb hab
 exact le_of_tendsto_of_tendsto' (lim _ (convex_cone hx hy ha hb hab))
  (((lim _ hx).const_smul a).add ((lim _ hy).const_smul b))
  fun n => ((h.blurry _).interior_convex (fun _ k => h.smooth _ k)).2 hx hy ha hb hab
lemma convex (h:Stack f):ConvexOn ℝ univ f:=by
 refine ⟨convex_univ, ?_⟩
 intro x _ y _ a b ha hb hab
 let push (x:I → ℝ) (t:ℝ):=x⊔t•(1:I → ℝ)
 have lim z:Tendsto (fun t => f (push z t)) (𝓝[>] 0) (𝓝 (f z)):=by
  have k:Continuous (fun t => f (push z t)):=
   h.continuous.comp (continuous_pi fun i => continuous_const.sup (continuous_id.mul continuous_const))
  simpa [push,h.clip] using (k.tendsto 0).mono_left nhdsWithin_le_nhds
 apply ge_of_tendsto (((lim x).const_smul a).add ((lim y).const_smul b))
 filter_upwards [eventually_mem_nhdsWithin] with t (ht:0<t)
 have k z:push z t∈cone I:=fun i =>
  (mul_pos ht zero_lt_one).trans_le (le_max_right ..)
 exact (h.mono (add_le_add (smul_le_smul_of_nonneg_left le_sup_left ha)
  (smul_le_smul_of_nonneg_left le_sup_left hb))).trans
  (h.convex_open.2 (k x) (k y) ha hb hab)
end Stack
end CurveBSD.BSD.H.Row.Exchange
end
namespace CurveBSD.BSD.P1
open scoped ComplexConjugate
def InStrip (s:ℂ):Prop:=0<s.re∧s.re<1
@[simp] theorem inStrip_conj {s:ℂ}:InStrip (conj s) ↔ InStrip s:=Iff.rfl
@[simp] theorem inStrip_one_sub {s:ℂ}:InStrip (1-s) ↔ InStrip s:=by
 simp only [InStrip,Complex.sub_re,Complex.one_re,sub_pos,sub_lt_self_iff]
 exact and_comm
def center (y:ℝ):ℂ:=1/2+Complex.I*y
@[simp] theorem center_re (y:ℝ):(center y).re=1/2:=by
 simp [center]
@[simp] theorem center_im (y:ℝ):(center y).im=y:=by
 simp [center]
@[simp] theorem conj_center (y:ℝ):conj (center y)=center (-y):=by
 apply Complex.ext <;> simp
@[simp] theorem one_sub_center (y:ℝ):1-center y=center (-y):=by
 apply Complex.ext <;> norm_num
@[simp] theorem inStrip_center (y:ℝ):InStrip (center y):=by
 norm_num [InStrip]
lemma center_im_eq {s:ℂ} (hs:s.re=1/2):center s.im=s:=by
 apply Complex.ext <;> simp [hs]
lemma center_injective:Function.Injective center:=
 Function.LeftInverse.injective center_im
end CurveBSD.BSD.P1
end
