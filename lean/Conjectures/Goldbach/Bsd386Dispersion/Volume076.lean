import Conjectures.Goldbach.Bsd386Dispersion.Volume069
import Conjectures.Goldbach.Bsd386Dispersion.Volume075
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Gates.Token
section
def credit (s:ℕ):=
 if Active s then ⌈(s+50000:ℝ)/2000000⌉₊ else 0
@[simp] lemma credit_zero:credit 0=0:=ite_eq_right (by decide)
lemma credit_paid {s} (hs:Paid s):credit s≤1:=by
 have:(s:ℝ)<1000000:=by exact_mod_cast hs.2
 rw [credit,ite_eq_left hs.1,Nat.ceil_le]
 push_cast
 linarith
lemma credit_ge {s} (hs:Active s):s+50000≤2000000*(credit s:ℝ):=by
 rw [credit,ite_eq_left hs,mul_comm,← div_le_iff₀ (by norm_num:(0:ℝ)<2000000)]
 exact Nat.le_ceil _
lemma credit_root {m} (hm : 0 < m) : 2*m ≤ credit (root m) := by
 suffices 2*m≤(credit (root m):ℝ) by exact_mod_cast this
 have h:=credit_ge (root_active hm)
 rw [show (root m:ℝ)=10000000*m by simp [root]] at h
 linarith [Nat.cast_nonneg (α:=ℝ) m]
structure Node where
 s:ℕ
 big : 1000000 ≤ s
namespace Node
variable (n:Node)
lemma active:Active n.s:=le_trans (by decide) n.big
lemma pos:0<n.s:=lt_of_lt_of_le (by decide) n.active
lemma big':1000000≤(n.s:ℝ):=by exact_mod_cast n.big
def knob:Knob where
 t:=4/5
 h:=1/(10*n.s)
 left:=by norm_num
 right:=le_rfl
 pos:=by have:=n.pos; positivity
 tiny:=one_div_le_one_div_of_le (by norm_num) (by linarith [n.big'])
lemma sharp:10*n.s*n.knob.h=1:=by
 have:=n.pos
 change 10*n.s*(1/(10*(n.s:ℝ)))=1
 field_simp
lemma frac {f} (g:n.knob.Allowed f) (i):f i≤0.85:=by
 have e:n.knob.t=4/5:=rfl
 rcases g i with h|⟨j,d,h⟩
 · linarith [n.knob.tiny]
 have x:=f.sum
 rw [sum_slot i] at x
 rcases (slot_cases i j).resolve_left d with rfl|rfl <;>
  linarith [n.knob.tiny,f.nn (i+1),f.nn (i+2)]
def child (f:Frac) (i:Slot):ℕ:=
 if 10001≤n.s*f i then ⌊n.s*f i-1⌋₊ else 0
variable {f:Frac}
private lemma child_split (f) (i):
  Active (n.child f i)∧n.child f i+1≤n.s*f i∧n.s*f i≤n.child f i+2 ∨
   n.child f i=0∧n.s*f i≤10001:=by
 unfold child
 split
 · rename_i h
   exact .inl ⟨Nat.le_floor (by push_cast; linarith),
    le_sub_iff_add_le.mp (Nat.floor_le (by linarith)),
    by linarith [Nat.lt_floor_add_one (n.s*f i-1)]⟩
 · exact .inr ⟨rfl,by linarith⟩
lemma child_idle {i} (h : ¬ Active (n.child f i)):n.child f i=0:=
 (n.child_split f i).elim (fun a => (h a.1).elim) (·.1)
lemma child_lt (f) (i):n.child f i<n.s:=by
 rcases n.child_split f i with ⟨_,a,_⟩ | ⟨e,_⟩
 · have h:=a.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (f.le_one i))
   exact_mod_cast h
 · rw [e]; exact n.pos
private lemma child_active {i} (h:Active (n.child f i)):
  n.child f i+1≤n.s*f i∧n.s*f i≤n.child f i+2:=by
 rcases n.child_split f i with a | ⟨e,_⟩
 · exact a.2
 · exact ((by decide : ¬ Active 0) (e ▸ h)).elim
lemma child_le (f) (i):(n.child f i:ℝ)≤n.s*f i:=by
 rcases n.child_split f i with ⟨_,a,_⟩ | ⟨e,_⟩
 · linarith
 · rw [e,Nat.cast_zero]
   exact mul_nonneg (Nat.cast_nonneg _) (f.nn i)
lemma sum_lt (f) : ∑ i,n.child f i<n.s:=by
 by_cases h : ∃ i,Active (n.child f i)
 · suffices (∑ i,(n.child f i:ℝ))<n.s by exact_mod_cast this
   obtain ⟨i,hi⟩:=h
   exact lt_of_lt_of_eq (Finset.sum_lt_sum (fun j _ => n.child_le f j)
    ⟨i,Finset.mem_univ _,by linarith [(n.child_active hi).1]⟩)
     (by rw [← Finset.mul_sum,f.sum,mul_one])
 · push Not at h
   simpa [fun i => n.child_idle (h i).not_ge] using n.pos
private lemma pair (g:n.knob.Allowed f):
  ∃ i:Slot,0.06≤f i∧0.06≤f (i+1):=by
 have z:=f.sum3
 by_cases a:0.06≤f 0
 · by_cases b:0.06≤f 1
   · exact ⟨0,a,b⟩
   · exact ⟨2,by linarith [n.frac g 0],a⟩
 · refine ⟨1,by linarith [n.frac g 2], ?_⟩
   change 0.06≤f 2
   linarith [n.frac g 1]
private lemma large {i} (hi:0.06≤f i):
  n.s*f i+49998≤2000000*(credit (n.child f i):ℝ) ∧
  (n.s:ℝ)+1≤20*(n.child f i+1):=by
 have h:=mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n.s)
 rcases n.child_split f i with ⟨a,_,b⟩ | ⟨_,c⟩
 · exact ⟨by linarith [credit_ge a],by linarith [n.big']⟩
 · exfalso
   linarith [n.big']
private lemma small (f) (i):
  n.s*f i-10001≤2000000*(credit (n.child f i):ℝ):=by
 rcases n.child_split f i with ⟨a,_,b⟩ | ⟨e,c⟩
 · linarith [credit_ge a]
 · simp [e,c]
lemma credit_le (g:n.knob.Allowed f):
  credit n.s ≤ ∑ i,credit (n.child f i):=by
 obtain ⟨i,a,b⟩:=n.pair g
 have z:=f.sum
 rw [sum_slot i] at z
 have hz:=congrArg (fun t:ℝ => n.s*t) z
 rw [credit,ite_eq_left n.active,Nat.ceil_le,sum_slot i]
 push_cast
 linarith only [hz,(n.large a).1,(n.large b).1,n.small f (i+2)]
lemma product_ge (g:n.knob.Allowed f):
  ((n.s:ℝ)+1)^2≤400 * ∏ i,((n.child f i:ℝ)+1):=by
 obtain ⟨i,a,b⟩:=n.pair g
 have hi:(1:ℝ)≤(n.child f (i+2):ℝ)+1:=by simp
 rw [prod_slot i,pow_two]
 apply (mul_le_mul (n.large a).2 (n.large b).2 (by positivity) (by positivity)).trans
 rw [mul_mul_mul_comm,show (20:ℝ)*20=400 by norm_num,← mul_assoc (_+1:ℝ)]
 exact mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_right (by positivity) hi) (by norm_num)
lemma near (g:n.knob.Allowed f) {I J:Band} (sub:J.sub (window n.s I))
  {i} (hi:Active (n.child f i)) {r} (hr:NearFrac n.knob.h J (f i) r):
  r∈(window (n.child f i) I).range:=by
 obtain ⟨u,v⟩:=n.child_active hi
 have hx:=n.frac g i
 have eq:=n.sharp
 have hp:=n.knob.pos
 have ht:=n.knob.tiny
 have a:n.child f i-32<(f i-2*n.knob.h)*(n.s-32:ℝ):=by
  linarith only [u,hx,eq,hp]
 have b:(f i+2*n.knob.h)*(n.s+32:ℝ)<n.child f i+32:=by
  linarith only [v,hx,eq,ht]
 have nn:0≤f i-2*n.knob.h:=by
  apply nonneg_of_mul_nonneg_right _ (show 0<(n.s:ℝ) by exact_mod_cast n.pos)
  linarith only [eq,u,Nat.cast_nonneg (α:=ℝ) (n.child f i)]
 rw [Band.range,window_a hi,window_b hi]
 rw [Band.sub,window_a n.active,window_b n.active] at sub
 constructor
 · apply (mul_lt_mul_of_pos_right a I.pos).trans_le
   rw [mul_assoc]
   exact (mul_le_mul_of_nonneg_left sub.1 nn).trans hr.1
 · apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right b I.pos_b)
   rw [mul_assoc]
   exact hr.2.trans (mul_le_mul_of_nonneg_left (J.lt.le.trans sub.2)
    (add_nonneg (f.nn i) (by positivity)))
end Node
inductive Mood where
 | tag
 | quiet
def Mood.grade:Mood → ℕ → ℕ → ℕ
 | .tag => fun s j => credit s-j
 | .quiet => fun _ j => j
@[simp] lemma grade_zero (m:Mood):m.grade 0 0=0:=by
 cases m <;> simp [Mood.grade]
lemma Node.grade_le (n:Node) {f} (g:n.knob.Allowed f) (m:Mood) (j:Triple ℕ):
  m.grade n.s (∑ i,j i) ≤ ∑ i,m.grade (n.child f i) (j i):=by
 cases m with
 | quiet => exact le_rfl
 | tag =>
   simp only [Mood.grade,tsub_le_iff_right,← Finset.sum_add_distrib]
   exact (n.credit_le g).trans (Finset.sum_le_sum fun _ _ => le_tsub_add)
end
section
open Spectral
variable {R:Type} [CommRing R] [Spectra R]
def Start (D:ℕ) (b:R) (z:ℕ → R) (g:FilterInk R) (I:Band):Mood → Prop
 | .tag => ∀ s,Paid s → g 1 (listen (window s I) ((D:R)*b+z s))
 | .quiet => ∀ s,Paid s → g 1 (listen (window s I) (z s))
variable {W:Type} [CommRing W]
def Color (t:Test W) (D:ℕ) (b:W) (z:ℕ → W) (s:ℕ) (c:ℕ → W):=
 Active s → t b^2=t b →
  ∀ (g:FilterInk t.R) (I:Band) (p:Mood),
   Start D (t b) (fun a => t (z a)) g I p → ∀ j,
    g (p.grade s j) (listen (window s I) (t (jet D s j c)))
def leaf (b:W) (z:ℕ → W) (s:ℕ) (k:ℕ):=
 if k=0 then b else if k=1∧Active s then z s else 0
@[simp] lemma leaf_zero (b:W) (z s):leaf b z s 0=b:=ite_eq_left rfl
variable {D s:ℕ} {b:W} {z:ℕ → W}
private lemma jet_leaf (hs:Active s) (j):
  jet D s j (leaf b z s) =
   if j=0 then ((D:ℤ)^(s-1))•((D:W)*b+z s)
   else if j=1 then ((D:ℤ)^(s-1))•z s else 0:=by
 have h : 1 ≤ s := le_trans (by decide) hs
 have e:jet D s j (leaf b z s) =
   weight D s j 0•b+weight D s j 1•z s:=by
  have sub:({0,1}:Finset ℕ)⊆Finset.Iic s:=by
   intro n hn; simp at hn; rcases hn with rfl|rfl <;> simp [h]
  rw [jet,← Finset.sum_subset sub]
  · simp [leaf,hs]
  · intro n _ hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    simp [leaf,hn.1,hn.2]
 rw [e]
 match j with
 | 0 =>
   have hD:(D:W)^s=(D:W)^(s-1)*D:=by
    rw [← pow_succ,Nat.sub_add_cancel h]
   simp [weight,hD,mul_assoc]
 | 1 => simp [weight]
 | k+2 =>
   simp [weight,Nat.choose_eq_zero_of_lt (show 1<k+2 by omega)]
lemma color_leaf (hs:s<1000000) (t:Test W):
  Color t D b z s (leaf b z s):=by
 intro a _ g I p hp j
 have paid:Paid s:=⟨a,hs⟩
 cases p with
 | tag =>
   simp only [Mood.grade]
   by_cases je:j=0
   · subst j
     rw [jet_leaf a,ite_eq_left rfl,map_zsmul,map_add,map_mul,map_natCast,
      map_zsmul,tsub_zero]
     exact Ink.zsmul _ _ (g.lower (credit_paid paid) (hp s paid))
   · rw [tsub_eq_zero_of_le ((credit_paid paid).trans (by omega))]
     exact g.all _
 | quiet =>
   rw [jet_leaf a]
   split_ifs with e e'
   · subst j; exact g.all _
   · subst j
     rw [map_zsmul,map_zsmul]
     exact Ink.zsmul _ _ (hp s paid)
   · rw [map_zero,map_zero]
     exact Ink.zero _
lemma Color.valid {t : Test W} {m} (hm : 0 < m) {c} (hc : Color t D b z (root m) c)
  (hc0:c 0=b) (bit:t b^2=t b):
  Valid m D (t b) (fun s => t (z s)) (t (trunc D (root m) m c)):=by
 have a:=root_active hm
 constructor
 · intro g I hz
   rw [trunc,map_sum,map_sum]
   apply Ink.sum
   intro j hj
   rw [map_zsmul,map_zsmul]
   apply Ink.zsmul
   refine g.lower ?_ (hc a bit g I .tag hz j)
   have h:=credit_root hm
   simp only [Mood.grade]
   rw [Finset.mem_range] at hj
   omega
 · intro g hz J
   obtain ⟨I,hi⟩:=exists_window a J
   apply Ink.on_sub _ hi
   have e:(D:t.R)^root m*t b=t (((D:ℤ)^root m)•c 0):=by
    simp [hc0]
   rw [e, ← map_sub,trunc_sub D (root_ge m),map_neg,map_neg,map_sum,map_sum]
   apply Ink.neg
   apply Ink.sum
   intro j hj
   rw [map_zsmul,map_zsmul]
   apply Ink.zsmul
   exact g.lower (hm.trans_le (Finset.mem_Icc.mp hj).1)
    (hc a bit g I .quiet (fun s h => hz s h _) j)
def twist (i:Slot) (k:ℕ) (x:W):=
 if i=2 then (if k=0 then (3:W) else 0)-(x+x) else x
lemma map_twist (t:Test W) (i k) (x):
  t (twist i k x)=twist i k (t x):=by
 unfold twist
 split_ifs <;> simp [map_ofNat]
private lemma listen_three [Spectral R] (I:Band):
  listen I (3:R)=0:=by
 have u:listen I (1:R)=0:=
  listen_eq_zero compat_empty fun _ v r => (I.pos.trans_le r.1).ne' (live_one v)
 rw [show (3:R)=1+1+1 by ring,map_add,map_add,u,add_zero,add_zero]
lemma Color.twist {t:Test W} {c} (hc:Color t D b z s c) (i):
  Color t D b z s (fun k => twist i k (c k)):=by
 by_cases hi:i=2
 · intro hs bit g I p hp j
   let f:W →+ t.R:=(listen (window s I)).comp t.eval.toAddMonoidHom
   change g _ (f _)
   have e (k):f (Token.twist i k (c k))=(-(f+f)) (c k):=by
    let l:=listen (R:=t.R) (window s I)
    change l (t _) = -(l (t _)+l (t _))
    rw [map_twist,Token.twist,ite_eq_left hi]
    split <;> simp [l,listen_three]
   simp only [map_jet,e]
   rw [← map_jet]
   have a:=hc hs bit g I p hp j
   exact Ink.neg _ (Ink.add _ a a)
 · simpa [Token.twist,hi]
private lemma kernel_three [Spectral R] (k:Knob) (I c) (x:R):
  listen I (k.kernel I c 3 x)=0:=by
 have u:listen I (k.kernel I c 1 x)=0:=by
  apply listen_eq_zero compat_empty
  intro z v _
  obtain ⟨_,_,a,_,_,p⟩:=k.kernel_live free_empty v
  exact ((k.mid I).pos.trans_le p).ne' (live_one a)
 rw [show (3:R)=1+1+1 by ring,
  (k.lace I c).add_left,(k.lace I c).add_left,map_add,map_add,u,add_zero,add_zero]
lemma residual_twist [Spectral R] (k:Knob) (I c) {x:R} (bit:x^2=x):
  listen I (k.residual I c (fun i => twist i 0 x))=listen I x:=by
 rw [pow_two] at bit
 let y:=3-(x+x)
 have xy:x*y=x:=by
  rw [show y=3-(x+x) by rfl,mul_sub,mul_add,bit]
  ring
 rw [k.residual_eval,prod_slot 0,sum_slot 0,← add_assoc]
 let K:=k.kernel (R:=R) I c
 change listen I (x*(x*y)-(K x (x*y)+K x (y*x)+K y (x*x)))=_
 have a (u v:R):K u x+K v x=K (u+v) x:=((k.lace I c).add_left ..).symm
 rw [mul_comm y x,xy,bit,a,a,show x+x+y=3 by dsimp [y]; abel,map_sub,kernel_three,sub_zero]
end
namespace Node
variable (n:Node)
abbrev Idx:=Slot×Fin n.s×Fin n.s
def origin (i:Slot):n.Idx:=
 ⟨i,⟨0,n.pos⟩,⟨0,n.pos⟩⟩
def addr (f:Frac) (i:Slot) (k:ℕ):n.Idx:=
 if k=0 then n.origin i
 else (i,⟨_,n.child_lt f i⟩,⟨k % n.s,Nat.mod_lt _ n.pos⟩)
def addrs (f) (k:Triple ℕ) (i:Slot):=n.addr f i (k i)
@[simp] lemma addrs_zero (f):n.addrs f 0=n.origin:=by
 funext i
 simp [addrs,addr]
lemma addr_scale (f i k):
  (n.addr f i k).2.1.val=0∨(n.addr f i k).2.1.val=n.child f i:=by
 unfold addr
 split
 · exact .inl rfl
 · exact .inr rfl
variable {W:Type} [CommRing W]
def word (c:ℕ → ℕ → W) (a:n.Idx):=
 twist a.1 a.2.2 (c a.2.1 a.2.2)
variable {b:W} {c:ℕ → ℕ → W}
lemma word_addr (hc : ∀ s<n.s,c s 0=b)
  (f i k) (h:k≤n.child f i):
  n.word c (n.addr f i k)=twist i k (c (n.child f i) k):=by
 have lt:=n.child_lt f i
 by_cases e:k=0
 · subst k
   simp [addr,origin,word,hc 0 n.pos,hc _ lt]
 · simp [addr,e,word,Nat.mod_eq_of_lt (h.trans_lt lt)]
open Classical in
def kept (H:Hoard n.Idx W):Finset H.deck:=
 {d | n.knob.Allowed (H.frac d)}
omit [CommRing W] in
lemma mem_kept (H:Hoard n.Idx W) (d):
  d∈n.kept H ↔ n.knob.Allowed (H.frac d):=by
 simp [kept]
def update (H:Hoard n.Idx W) (b:W) (k:ℕ):=
 if k=0 then b
 else ∑ d∈n.kept H, ∑ m∈group (n.child (H.frac d)) k,H.out d (n.addrs (H.frac d) m)
@[simp] lemma update_zero (H:Hoard n.Idx W):n.update H b 0=b:=ite_eq_left rfl
abbrev Slip (c:ℕ → ℕ → W) (H:Hoard n.Idx W) (t:Test W) (J:Band):=
 Law n.knob J (fun a => t (n.word c a)) H.frac (fun d q => t (H.out d q))
variable {n} {H:Hoard n.Idx W} {t:Test W} {J:Band} (L:n.Slip c H t J)
include L in
private lemma positive (hc : ∀ s<n.s,c s 0=b) (bit:t b^2=t b) (k):
  listen J (t (n.update H b k)) =
  ∑ d∈n.kept H, ∑ m∈group (n.child (H.frac d)) k,listen J (t (H.out d (n.addrs (H.frac d) m))):=by
 by_cases e:k=0
 · subst k
   simp only [update_zero,group_zero,Finset.sum_singleton,addrs_zero]
   rw [Finset.sum_subset (Finset.subset_univ _), ← map_sum,L.sum_pay n.origin]
   · simp only [word,origin,hc 0 n.pos,map_twist]
     exact (residual_twist _ _ _ bit).symm
   · intro d _ hd
     rw [L.pay]
     by_contra nz
     exact hd ((n.mem_kept H d).mpr (L.fires d n.origin _ (fun _ => .refl _) nz).1)
 · simp only [update,ite_eq_right e,map_sum]
private def piece (I:Band) (d:H.deck) (i:Slot) (k:ℕ):t.R:=
 let x:=L.part d i (n.addr (H.frac d) i k)
 if Active ((n.child (H.frac d)) i) then listen (window ((n.child (H.frac d)) i) I) x else x
variable {I:Band}
private lemma localize (sub:J.sub (window n.s I))
  {d:H.deck} (g:n.knob.Allowed (H.frac d)) (m):
  listen J (t (H.out d (n.addrs (H.frac d) m))) =
   L.form d (fun i => piece L I d i (m i)):=by
 rw [L.pay]
 refine L.form_eq d _ _ _ (fun _ => .refl _) ?_ ?_
 · intro i
   dsimp only [piece]
   split
   · exact .listen _ _
   · exact .refl _
 · intro i z hz near
   dsimp only [piece,addrs] at hz
   split at hz
   · rename_i a
     obtain ⟨lo,hi⟩:=n.near g sub a near
     exact (live_rest hz).2.elim lo.not_ge hi.not_ge
   · rw [sub_self] at hz
     exact Spectral.live_zero hz
private lemma listened (sub:J.sub (window n.s I))
  (hc : ∀ s<n.s,c s 0=b) (bit:t b^2=t b) (D j):
  listen J (t (jet D n.s j (n.update H b))) =
   ∑ d∈n.kept H,jet D n.s j (fun k =>
    ∑ m∈group (n.child (H.frac d)) k,L.form d (fun i => piece L I d i (m i))):=by
 rw [map_jet,map_jet, ← jet_sum]
 refine jet_congr (fun k _ => ?_)
 rw [positive L hc bit k]
 exact Finset.sum_congr rfl fun d hd =>
  Finset.sum_congr rfl fun m _ => localize L sub ((n.mem_kept H d).mp hd) m
variable {D:ℕ} {z:ℕ → W} {g:FilterInk t.R} {p:Mood}
private lemma piece_color (hc : ∀ s<n.s,c s 0=b) (bit:t b^2=t b)
  (ih : ∀ s<n.s,Color t D b z s (c s))
  (hz:Start D (t b) (fun s => t (z s)) g I p)
  (d:H.deck) (i:Slot) {j} (hj:j≤(n.child (H.frac d)) i):
  g (p.grade ((n.child (H.frac d)) i) j) (jet D ((n.child (H.frac d)) i) j (piece L I d i)):=by
 by_cases a:Active ((n.child (H.frac d)) i)
 · have h:=(ih _ (n.child_lt _ i)).twist i a bit g I p hz j
   obtain ⟨op,w,e⟩:=L.proj d i (window ((n.child (H.frac d)) i) I)
   have h':=w.on_ink h
   rw [map_jet,map_jet,map_jet] at h'
   convert h' using 1
   refine jet_congr ?_
   intro k hk
   dsimp only [piece]
   simp only [ite_eq_left a,e,n.word_addr hc _ _ _ hk]
 · have e:=n.child_idle a
   rw [e] at hj
   rw [e,Nat.eq_zero_of_le_zero hj,grade_zero]
   exact g.all _
lemma color_update (hc : ∀ s<n.s,c s 0=b)
  (ih : ∀ s<n.s,Color t D b z s (c s))
  (v:H.Valid n.knob (n.word c) t):
  Color t D b z n.s (n.update H b):=by
 intro _ bit g I p hz j
 apply Ink.by_thin _ _ n.knob.pos
 intro J sub thin
 obtain ⟨L⟩:=v J thin
 rw [listened L sub hc bit]
 apply Ink.sum
 intro d hd
 rw [jet_conv (n.sum_lt _).le (L.form d) (piece L I d)]
 apply Ink.zsmul
 apply Ink.sum
 intro k hk
 obtain ⟨h,rfl⟩:=mem_group.mp hk
 exact g.lower (n.grade_le ((n.mem_kept H d).mp hd) p k)
  (L.color d g.toScaleInk _ _ (fun i => piece_color L hc bit ih hz d i (h i)))
end CurveBSD.BSD.H.Gates.Token.Node
section
open Filter
namespace CurveBSD.BSD.H.Gates
open Filter
variable (k:Knob) {W:Type} [CommRing W] [Shop W] {M:Clock W} {d:ℕ}
private lemma residual_run {x:Triple W} {B:Triple ℝ}
  (bx : ∀ i,M.Fits d (x i) (B i)) (hh:1/M d≤k.h):
  M.Run d (d+17) (fun u =>
   ∃ z,M.Fits (d+17) z (∏ i,B i) ∧
    ∀ t∈u, ∀ I,Thin k.h I → ∀ᶠ c in cues,
     listen I (t z)=listen I (k.residual I c (fun i => t (x i)))):=by
 have arm (i:Slot):=k.run (d:=d+1)
  ((one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))).trans hh)
  ((bx i).mono (by omega)) ((bx (i+1)).mul (bx (i+2)) (by omega))
 have card (e):Fintype.card Slot≤M e:=
  le_trans (by norm_num [Slot]) (M.huge _)
 refine (Clock.Run.many arm (by omega) (by omega) (card d)).bind ?_
 intro u hu
 choose v ev y f c using hu
 have wy (i):M.Fits (d+15) (y i) (∏ i,B i):=by rw [prod_slot i]; exact f i
 have wx:M.Fits (d+16) (∏ i,x i) (∏ i,B i):=by
  rw [prod_slot 0 x,prod_slot 0 B]
  exact ((bx _).mono (show d≤d+1 by omega)).mul
   ((bx _).mul (bx _) (by omega)) (by omega)
 refine .pure (by omega)
  ⟨_,wx.sub (.total wy (by omega) (card _)) (by omega),fun t ht I hi => ?_⟩
 filter_upwards [eventually_all.mpr fun i => c i t (ev i ht.1) I hi] with p sel
 rw [k.residual_eval]
 simp only [map_sub,map_prod,map_sum,sel,map_mul]
private lemma fill_run {x:Triple W} {B:Triple ℝ}
  {T} (C:Comb T) (p:Patch k.h T) (j:C.deck)
  (bx : ∀ i,M.Fits d (x i) (B i)) (hh:1/M d≤k.h)
  (hc:C.grid.n≤M d):
  M.Run d (d+23) (fun u =>
   ∃ z,M.Fits (d+23) z (∏ i,B i) ∧
    ∀ t∈u,C.Filled k p j (fun i => t (x i)) (t z)):=by
 refine (residual_run k bx hh).bind ?_
 rintro u ⟨z,f,r⟩
 have run:=C.grid.run p.line C.axes j f (hc.trans (M.mono (by omega)))
 rw [C.length] at run
 refine run.map ?_
 rintro v ⟨y,g,s⟩
 refine ⟨y,g,fun t ht I hi => ?_⟩
 filter_upwards [r t ht.1 I hi,cues_small (s t ht.2 I)] with c e b
 rw [C.tile_eval,b,e]
 rfl
private lemma comb (M:Clock W) (d:ℕ):
  ∃ C:Comb (M d),C.deck.card≤M (d+2)∧C.grid.n≤M (d+1):=by
 classical
 obtain ⟨grid,num,fine⟩:=Mesh.fine (Span.bound_full (M d) (M.nn d))
 let C:Comb (M d):={
  pos:=M.pos d
  grid:=grid
  fine:=fine
  axes:=Finset.univ.toList
  mem:=by simp
  length:=by simp [Auxiliary,Slot]}
 refine ⟨C,?_, ?_⟩
 · rw [Comb.deck,Mesh.card_deck,C.length]
   exact (pow_le_pow_left₀ (by positivity) num _).trans
    (M.step (by omega) (by decide))
 · change (grid.n:ℝ)≤_
   linarith
variable {α:Type} [Fintype α]
private lemma card_triple (M:Clock W) {e}
  (hc:Fintype.card α≤M d) (de:d<e):
  Fintype.card (Triple α)≤M e:=by
 have h:(Fintype.card α:ℝ)^3≤M e:=
  (pow_le_pow_left₀ (by positivity) hc _).trans (M.step de (by decide))
 simpa [Triple,Slot] using h
open Fan
lemma run_deposits {x:α → W} {B:α → ℝ}
  (hh:1/M d≤k.h) (hc:Fintype.card α≤M d)
  (bx : ∀ a,M.Fits d (x a) (B a)):
  M.Run d (d+153) (fun u =>
   ∃ H:Hoard α W,H.deck.card≤M (d+153) ∧
    (∀ j q,M.Fits (d+153) (H.out j q) (∏ i,B (q i))) ∧
    ∀ t∈u,H.Valid k x t):=by
 have f:Fit M B d (Scene.mk Set.univ (fun _ => x)):=⟨hc,fun _ => bx⟩
 refine Clock.Run.bind (f.patch hh) ?_
 rintro u ⟨D,s,cd,sc,h⟩
 choose p hp using fun i => (h i).2
 obtain ⟨C,cc,cn⟩:=comb M (d+125)
 have d127:D.card≤M (d+127):=
  cd.trans ((div_le_self (M.nn _) (M.one d)).trans (M.mono (by omega)))
 have d128:Fintype.card (D×C.deck)≤M (d+128):=by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact (mul_le_mul d127 cc C.deck.card_nn (M.nn _)).trans (M.step_mul (by omega))
 have d129:Fintype.card ((D×C.deck)×Triple α)≤M (d+129):=by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact (mul_le_mul d128 (card_triple M hc (show d<d+128 by omega))
   (Nat.cast_nonneg _) (M.nn _)).trans (M.step_mul (by omega))
 have run (z:(D×C.deck)×Triple α):=
  fill_run (d:=d+130) k C (p z.1.1) z.1.2
   (fun i => ((h z.1.1).1.fits i (z.2 i)).mono (by omega))
   ((one_div_le_one_div_of_le (M.pos d) (M.mono (by omega))).trans hh)
   (cn.trans (M.mono (by omega)))
 refine Clock.Run.before ?_ (show d+125≤d+129 by omega)
 refine (Clock.Run.many run (by omega) (by omega) d129).map ?_
 intro v hv
 choose w ew y by' fill using hv
 let out (d:D×C.deck) (q:Triple α):=y (d,q)
 exact ⟨⟨.of (D×C.deck),(fun d:D×C.deck => C.frac (p d.1) d.2),out⟩,
  d128.trans (M.mono (by omega)),fun i q => by' (i,q),
  fun t ht => C.assemble k p out sc hp ht.1
   (fun i q => fill (i,q) t (ew (i,q) ht.2))⟩
end CurveBSD.BSD.H.Gates
end
namespace CurveBSD.BSD.H.Gates
section
namespace Cubic
variable {R:Type} [CommRing R] [Spectra R] {k:Knob} {I J:Band}
variable {α ι:Type} [Fintype ι] {x:α → R} {frac:ι → Frac} {out}
variable (L:Law k I x frac out)
private lemma low_same (k:Knob) (I c) (x:R) (i j:Slot):
  k.residual I c (fun a => low k.h I i a x) =
   k.residual I c (fun a => low k.h I j a x):=by
 rw [k.residual_eval,k.residual_eval,prod_slot i,prod_slot j,sum_slot i,sum_slot j]
 have e (a:Slot):
   a+1+1=a+2∧a+1+2=a∧a+2+1=a∧a+2+2=a+1:=
  by fin_cases a <;> decide
 simp [e,low]
private lemma sum_delta (q:Triple α) (ops:Triple (R →+ R)) (J:Band):
  ∑ d,delta L d q J ops =
   listen I (k.residual I L.cue (fun j => ops j (x (q j)))) -
   listen I (k.residual I L.cue (fun j => ops j (listen J (x (q j))))):=by
 simp only [delta,Finset.sum_sub_distrib]
 rw [L.sum ops q]
 exact congrArg (_ - ·) (L.sum (fun j => (ops j).comp (listen J)) q)
variable [Spectral R]
private def winners {ι:Type} [Fintype ι] (f:ι → Frac) (i:Slot):Finset ι:=
 Finset.univ.filter (fun d => vote (f d)=i)
private lemma triple_vote (ht:k.t=1/3) (w:Spans 3 k.h I J) (a:α):
  ∑ d,delta L d (fun _ => a) J (fun _ => .id R) =
  3 * ∑ d∈winners frac 0,delta L d (fun _ => a) J (fun _ => .id R):=by
 let g:=fun d => delta L d (fun _ => a) J (fun _ => .id R)
 have eq (i) : ∑ d∈winners frac i,g d = ∑ d∈winners frac 0,g d:=by
  simp only [g,winners,Finset.sum_filter,vote_rule L _ _ ht w,sum_delta]
  rw [low_same _ _ _ _ i 0,low_same _ _ _ _ i 0]
 change ∑ d,g d=3 * ∑ d∈winners frac 0,g d
 calc
  _ = ∑ i:Slot, ∑ d∈winners frac i,g d:=by
   simp only [winners,Finset.sum_filter]
   rw [Finset.sum_comm]
   simp
  _ = ∑ _:Slot, ∑ d∈winners frac 0,g d:=
   Finset.sum_congr rfl (fun i _ => eq i)
  _=_:=by simp [Slot]
private def recipe {ι R:Type} [Fintype ι] [CommRing R]
  (f:ι → Frac) (y:ι → R):=
 (∑ d,y d)-3*(∑ d∈winners f 0,y d)
private lemma cut_formula (ht:k.t=1/3) (w:Spans 3 k.h I J) (a:α):
  listen I (recipe frac (fun d => out d (fun _ => a))) =
  listen I (k.residual I L.cue (fun _ => listen J (x a))) -
   3 * ∑ d∈winners frac 0,L.form d (fun i => listen J (L.part d i a)):=by
 have m (v:R):listen I (3*v)=3*listen I v:=by
  rw [show (3:R)=1+1+1 by ring]
  simp [add_mul]
 rw [recipe,map_sub,L.sum_pay (fun _ => a),m,map_sum]
 simp only [L.pay]
 have eq:=triple_vote L ht w a
 rw [sum_delta] at eq
 simp only [AddMonoidHom.id_apply,delta,Finset.sum_sub_distrib,mul_sub] at eq
 exact sub_eq_sub_iff_sub_eq_sub.mpr eq
include L in
private lemma cube_ink (ht:k.t=1/3) (w:Spans 3 k.h I J)
  (a:α) (g:ScaleInk R) (hx:g 1 (listen J (x a))):
  ∃ z,g 3 z ∧
   listen I (recipe frac (fun d => out d (fun _ => a))) =
    listen I ((listen J (x a))^3+3*z):=by
 let b:=listen J (x a)
 let u:=k.kernel I L.cue b (b*b)
 let v := ∑ d∈winners frac 0,L.form d (fun i => listen J (L.part d i a))
 have r:k.residual I L.cue (fun _ => b)=b^3-3*u:=by
  simp [k.residual_eval,u,Slot]
 have hu:g 3 u:=
  (k.lace _ _).mix (g.mix 1 (1+1)) hx (g.mix 1 1 hx hx)
 have hv:g 3 v:=by
  refine (g 3).sum fun d _ => ?_
  rw [show 3 = ∑ _:Slot,(1:ℕ) by simp [Slot]]
  exact L.color d g _ _ (fun _ => L.part_ink hx _ _)
 refine ⟨-u-v,(g 3).sub ((g 3).neg hu) hv,?_⟩
 rw [show (listen J (x a))^3+3*(-u-v)=(b^3-3*u)-3*v by unfold b; ring,
  ← listen_idem I (recipe ..),cut_formula L ht w,r,map_sub,listen_idem,
  ← map_sub]
end Cubic
variable {W:Type} [CommRing W] [Shop W]
namespace Cubic
private lemma width {M:Clock W} {d} {ι} [Fintype ι] (f:ι → Frac)
  {y:ι → W} {A} (h : ∀ i,M.Fits d (y i) A)
  (hc:Fintype.card ι≤M d) (ha:0≤A):
  Small (recipe f y) (A*M (d+1)):=by
 have sum (s:Finset ι):Small (∑ i∈s,y i) (A*(M d)^2):=by
  refine (Shop.Small.sum (fun i (_:i∈s) => (h i).small)).mono ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm,sq]
  exact mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans hc) (M.nn _)) ha
 have v:=(sum Finset.univ).sub ((sum (winners f 0)).natCast_mul 3)
 norm_num only [Nat.cast_ofNat] at v
 refine v.mono ?_
 calc
  _=A*(4*M d^2):=by ring
  _≤A*(M d)^3:=by
   rw [pow_succ' _ 2]; gcongr; linarith [M.huge d]
  _≤_:=mul_le_mul_of_nonneg_left (M.step (by omega) (by decide)) ha
end Cubic
lemma cube_run {M:Clock W} {d} {x:W} {B}
  (hx:M.Fits d x B) {h} (hf:Fine h) (hh:1/M d≤h):
  M.Run d (d+153) (fun u =>
   ∃ y,Small y (B^3*M (d+154)) ∧ ∀ t∈u,Power 3 h (t x) (t y)):=by
 let k:Knob:=⟨1/3,h,le_rfl,by norm_num,hf.1,hf.2.trans (by norm_num)⟩
 refine (run_deposits k hh (by simpa using M.one d) (fun _:Unit => hx)).map ?_
 rintro u ⟨H,c,f,hv⟩
 let q:Triple Unit:=fun _ => ()
 refine ⟨Cubic.recipe H.frac (fun i => H.out i q), ?_, ?_⟩
 · have w (i):M.Fits (d+153) (H.out i q) (B^3):=by simpa [Slot] using f i q
   exact Cubic.width _ w c (pow_nonneg hx.nom.nn _)
 · intro t ht I hi J w g hg
   obtain ⟨L⟩:=hv t ht I hi
   obtain ⟨z,hz,e⟩:=Cubic.cube_ink L rfl w () g hg
   exact ⟨z,hz,by simpa [q,Cubic.recipe,map_ofNat] using e⟩
end
section
namespace Knob
variable (k:Knob)
variable {R:Type} [CommRing R] [Spectra R]
def duo (I:Band) (c:Cue) (x y:R):=
 x*y-k.kernel I c x y-k.kernel I c y x
lemma duo_comm (I c) (x y:R):k.duo I c x y=k.duo I c y x:=by
 unfold duo; ring
lemma duo_add (I c) (x y z:R):
  k.duo I c (x+y) z=k.duo I c x z+k.duo I c y z:=by
 rw [duo,duo,duo,(k.lace I c).add_left,(k.lace I c).add_right,add_mul]
 abel
variable [Spectral R] {I J:Band}
lemma duo_high (ht:k.t=1/2) (hi:Thin k.h I)
  (hj:Spans 2 k.h I J) (c) (x y:R):
  listen I (k.duo I c (upper J.b x) y)=0:=by
 refine listen_eq_zero compat_empty ?_
 intro z hz r
 have h:=hj.2
 norm_num at h
 rcases live_sub hz with a | b
 · obtain ⟨u,w,hu,-,-,p⟩:=k.sub_kernel_live free_empty a
   dsimp [mid] at p
   rw [ht] at p
   linarith [mul_pos k.pos I.pos,(Spectral.live_upper hu).2]
 · obtain ⟨u,w,-,hw,s,p⟩:=k.kernel_live free_empty b
   dsimp [mid] at p
   rw [ht] at p
   linarith [mul_pos k.pos I.pos,(Spectral.live_upper hw).2,s.r_eq,r.2.trans hi]
lemma duo_low (ht:k.t=1/2)
  (hj:Spans 2 k.h I J) (c) (x y:R):
  listen I (k.duo I c (lo J.a x) y)=0:=by
 rw [k.duo_comm]
 refine listen_eq_zero compat_empty ?_
 intro z hz r
 have h:=hj.1
 norm_num at h
 rcases live_sub hz with a | b
 · obtain ⟨u,w,-,hw,s,p⟩:=k.sub_kernel_live free_empty a
   dsimp [mid] at p
   rw [ht] at p
   linarith [mul_pos k.pos I.pos,(Spectral.live_lo hw).2,s.r_eq,r.1]
 · obtain ⟨u,w,hu,-,-,p⟩:=k.kernel_live free_empty b
   dsimp [mid] at p
   rw [ht] at p
   linarith [mul_pos k.pos I.pos,(Spectral.live_lo hu).2]
lemma duo_local (ht:k.t=1/2) (hi:Thin k.h I)
  (hj:Spans 2 k.h I J) (c) (x y:R):
  listen I (k.duo I c x y)=listen I (k.duo I c (listen J x) y):=by
 nth_rw 1 [show x=listen J x+lo J.a x+upper J.b x by
  rw [listen_apply,upper_apply]; abel]
 rw [duo_add,duo_add,map_add,map_add,k.duo_high ht hi hj,k.duo_low ht hj,add_zero,add_zero]
lemma square (ht:k.t=1/2) {x y:R} (q:k.Selects x x y):
  Power 2 k.h x (x*x-y-y):=by
 intro I hi J hj g hx
 obtain ⟨c,e⟩:=(q I hi).exists
 refine ⟨_,(g 2).neg ((k.lace I c).mix (g.mix 1 1) hx hx), ?_⟩
 calc
  _=listen I (k.duo I c x x):=by simp [duo,e]
  _=listen I (k.duo I c (listen J x) (listen J x)):=by
   rw [k.duo_local ht hi hj,k.duo_comm,k.duo_local ht hi hj]
  _=_:=by rw [duo]; congr 1; push_cast; ring
end Knob
variable {W:Type} [CommRing W] [Shop W] [Digits W]
lemma offer_square {N h} (hN:base W≤N) (hh:Fine h) (hmin:1/N≤h)
  {B} {x:W} (hB:1≤B) (hx:Small x B):
  Offers N (B^2*N^(Knob.exponent+1)) (fun t z => Power 2 h (t x) (t z)):=by
 let k:Knob:=⟨1/2,h,by norm_num,by norm_num,hh.1,hh.2.trans (by norm_num)⟩
 refine Ticket.Buys.map (k.offer hN hmin hB hx hB hx) ?_
 rintro u ⟨y,hy,c⟩
 refine ⟨x*x-y-y,(((hx.mul hx).sub hy).sub hy).mono ?_, ?_⟩
 · have big:=Shop.base_ge.trans hN
   rw [pow_succ N, ← sq]
   generalize Knob.exponent=n
   have a:1≤N^n:=one_le_pow₀ (by linarith)
   linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg B),
    mul_le_mul_of_nonneg_left (show 3≤N by linarith)
     (show 0≤B^2*N^n by positivity)]
 · intro t ht
   rw [map_sub,map_sub,map_mul]
   exact k.square rfl (c t ht)
end
section
variable {W:Type} [CommRing W] [Shop W] [Digits W]
namespace Clock
def cost (i:ℕ):=(show ∃ n:ℕ,n=100^i from ⟨_,rfl⟩).choose
omit [Digits W] in
lemma start_read {N} (hN:base W≤N) (i):start N hN i=N^cost i:=by
 have:cost i=100^i:=(show ∃ n:ℕ,n=100^i from ⟨_,rfl⟩).choose_spec
 rw [this]; rfl
end Clock
def PrimeChoice (p:ℕ):=p=2∨p=3
lemma PrimeChoice.prime {p} (hp:PrimeChoice p):p.Prime:=by
 rcases hp with rfl|rfl <;> decide
omit [Digits W] in
private lemma offer_cube {N h B} (hN:base W≤N)
  (hf:Fine h) (hh:1/N≤h)
  (hB:1≤B) (bl:Real.log B≤N) {x:W} (hx:Small x B):
  Offers N (B^3*N^(Clock.cost 154)) (fun t y => Power 3 h (t x) (t y)):=by
 let M:=Clock.start N hN
 have e:M 0=N:=Clock.start_zero ..
 have b:M.Nom 0 B:=⟨hB,by rwa [e]⟩
 have g:=(cube_run (b.fits hx) hf (by rwa [e])).buys
 have w:M (0+154)=N^Clock.cost 154:=Clock.start_read hN 154
 rw [e,w] at g
 exact g
lemma uniform_power:
  ∃ c:ℕ, ∀ {W:Type} [CommRing W] [Shop W] [Digits W] {p} (_:PrimeChoice p)
   {N h B},base W≤N → Fine h → 1/N≤h →
   1≤B → (p=3 → Real.log B≤N) →
   ∀ x:W,Small x B →
    Offers N (B^p*N^c) (fun t y => Power p h (t x) (t y)):=by
 refine ⟨max (Knob.exponent+1) (Clock.cost 154), ?_⟩
 intro W _ _ _ p hp N h B hn hf hh hb bl x hx
 have np:1≤N:=le_trans (by norm_num) (Shop.base_ge.trans hn)
 rcases hp with rfl | rfl
 · exact (offer_square hn hf hh hb hx).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ np (le_max_left _ _)) (by positivity))
 · exact (offer_cube hn hf hh hb (bl rfl) hx).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ np (le_max_right _ _)) (by positivity))
def powerCost:=uniform_power.choose
lemma powerGate {p} (hp:PrimeChoice p) {N h B}
  (hN:base W≤N) (hf:Fine h) (hh:1/N≤h)
  (hB:1≤B) (bl:p=3 → Real.log B≤N)
  {x:W} (hx:Small x B):
  Offers N (B^p*N^powerCost) (fun t y => Power p h (t x) (t y)):=
 uniform_power.choose_spec hp hN hf hh hB bl x hx
end
section
variable {R:Type} [CommRing R] [Spectra R]
def FilterInk.by (g:FilterInk R) (m:ℕ):FilterInk R where
 ink n:=g (n*m)
 mix i j:=by simpa only [add_mul] using g.mix (i*m) (j*m)
 all:=by simpa using g.all
 lower h:=g.lower (Nat.mul_le_mul_right _ h)
lemma FilterInk.mul_left (g:FilterInk R) {n x} (hx:g n x) (y):
  g n (y*x):=by simpa using g.mix _ _ (g.all y) hx
lemma PrimeChoice.two {p} (hp:PrimeChoice p):2≤(p:ℝ):=by
 exact_mod_cast hp.prime.two_le
lemma PrimeChoice.three {p} (hp:PrimeChoice p):(p:ℝ)≤3:=by
 rcases hp with rfl|rfl <;> norm_num
namespace PrefixGate
def combine {S:Type} [CommRing S] {p:ℕ} (π:S) (y:Fin p → S):=
 ∑ i,π^i.val*y i
def Scalar (π:R) := ∀ I x,listen I (π*x)=π*listen I x
lemma Scalar.pow {π:R} (h:Scalar π) (n):Scalar (π^n):=by
 induction n with
 | zero => simp [Scalar]
 | succ n ih =>
   intro I x
   rw [pow_succ,mul_assoc,ih,h,mul_assoc]
def Recover (p:ℕ) (π:R) (L:ℕ → R → Prop):=
 ∀ (h:ℝ),Fine h → ∀ (x y:Fin p → R),(∀ i,Power p h (x i) (y i)) →
  ∀ d,L (p*d) (combine π y) → ∀ i,L d (x i)
def band (N:ℝ) (s:ℕ) (I:Band):Band:=
 if h:1000≤N∧0<s then
  have p:0<N:=lt_of_lt_of_le (by norm_num) h.1
  have q:0<s-1/N:=by
   rw [sub_pos,div_lt_iff₀ p]
   exact lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) h.1)
    (le_mul_of_one_le_left p.le (by exact_mod_cast h.2))
  ⟨(s-1/N)*I.a,(s+1/N)*I.b,mul_pos q I.pos,
   (mul_lt_mul_of_pos_left I.lt q).trans (mul_lt_mul_of_pos_right
    (by linarith [one_div_pos.mpr p]) I.pos_b)⟩
 else I
variable {N:ℝ} {p s:ℕ}
lemma band_a (hn:1000≤N) (hs:0<s) (I):
  (band N s I).a=(s-1/N)*I.a:=by simp [band,hn,hs]
lemma band_b (hn:1000≤N) (hs:0<s) (I):
  (band N s I).b=(s+1/N)*I.b:=by simp [band,hn,hs]
structure Valid (p:ℕ) (N:ℝ) (π:R) {m:ℕ} (x:Fin m → R) (y:R):Prop where
 tag:Scalar π → ∀ (g:FilterInk R) (I:Band),
  (∀ i,g 1 (listen (band N 1 I) (x i))) →
  g m (listen (band N m I) y)
 level (L):Recover p π L →
  ∀ d,L (m*d) y → ∀ i,L d (x i)
variable {π:R}
lemma single (x:Fin 1 → R):Valid p N π x (x 0) where
 tag _ _ _ h:=h 0
 level _ _ d h i:=by
  rw [Subsingleton.elim i 0]
  simpa using h
lemma spans (hn:1000≤N) (hs:0<s) (hp:PrimeChoice p)
  {h} (hf:Fine h) (hh:h*s≤(1/N)/10000)
  {I J} (hj:Band.sub J (band N (p*s) I)):
  Spans p h J (band N s I):=by
 have m:=Nat.mul_pos hp.prime.pos hs
 rw [Band.sub,band_a hn m,band_b hn m,Nat.cast_mul] at hj
 rw [Spans,band_a hn hs,band_b hn hs]
 have np:0<1/N:=one_div_pos.mpr (by linarith)
 have pp:0<(p:ℝ):=by linarith [hp.two]
 have l:1/3≤1/(p:ℝ):=one_div_le_one_div_of_le pp hp.three
 have u:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp.two
 have a:(1/(p:ℝ))*((p:ℝ)*s)=s:=by field_simp
 have b:=mul_le_mul_of_nonneg_right u np.le
 have c:=mul_le_mul hp.three hh (mul_nonneg hf.1.le (Nat.cast_nonneg _)) (by norm_num)
 constructor
 · apply le_trans _ (mul_le_mul_of_nonneg_left hj.1 (by linarith [hf.2]))
   rw [← mul_assoc]
   apply mul_le_mul_of_nonneg_right _ I.pos.le
   linarith only [np,a,b,c,mul_nonneg hf.1.le np.le]
 · apply le_trans (mul_le_mul_of_nonneg_left (J.lt.le.trans hj.2) (by linarith [hf.1]))
   rw [← mul_assoc]
   apply mul_le_mul_of_nonneg_right _ I.pos_b.le
   linarith only [np,a,b,c,mul_le_mul_of_nonneg_right hf.2 np.le]
lemma step (hn:1000≤N) (hs:0<s) (hp:PrimeChoice p)
  {h} (hf:Fine h) (hh:h*s≤(1/N)/10000)
  {x:Fin (p*s) → R} {a b:Fin p → R}
  (v : ∀ i,Valid p N π (fun j => x (finProdFinEquiv (i,j))) (a i))
  (pw : ∀ i,Power p h (a i) (b i)):
  Valid p N π x (combine π b) where
 tag sc g I hx:=by
  apply Ink.by_thin _ _ hf.1
  intro J sub thin
  rw [combine,map_sum]
  apply Ink.sum
  intro i _
  rw [sc.pow]
  have hz:=(v i).tag sc g I (fun j => hx _)
  have pass:=(pw i).ink hp.prime.pos thin (spans hn hs hp hf hh sub)
   (g:=(g.by s).toScaleInk) (by change g (1*s) _; simpa)
  exact g.mul_left pass _
 level L recov d hout k:=by
  rw [mul_assoc] at hout
  obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective k
  exact (v i).level L recov d (recov h hf a b pw _ hout i) j
end PrefixGate
end
namespace Token
def C:=Clock.cost 155
structure Purse (W:Type) [CommRing W] [Shop W] where
 N:ℝ
 rich:base W≤N
 enough:C≤N
variable {W:Type} [CommRing W] [Shop W]
namespace Purse
variable (P:Purse W)
lemma huge:1000≤P.N:=Shop.base_ge.trans P.rich
lemma two:2≤P.N:=le_trans (by norm_num) P.huge
lemma one:1≤P.N:=one_le_two.trans P.two
lemma pos:0<P.N:=zero_lt_one.trans_le P.one
def bound (s:ℕ):=((P.N^2)^s/(s+1))^C
@[simp] lemma bound_zero:P.bound 0=1:=by simp [bound]
lemma bound_ge (s):1≤P.bound s:=by
 refine one_le_pow₀ ((one_le_div (by positivity:(0:ℝ)<s+1)).mpr ?_)
 have h:s+1≤(2:ℝ)^s:=by exact_mod_cast (show s+1≤2^s from Nat.lt_two_pow_self)
 exact h.trans (pow_le_pow_left₀ (by norm_num)
  (P.two.trans (le_self_pow₀ P.one (by decide))) _)
lemma bp (s):0<P.bound s:=zero_lt_one.trans_le (P.bound_ge s)
lemma bound_le (s):P.bound s≤((P.N^2)^s)^C:=by
 apply pow_le_pow_left₀ (by positivity)
 exact div_le_self (by positivity) (by simp)
def spent (s:ℕ):=1/P.N-1/(P.N*(s+1))
@[simp] lemma spent_zero:P.spent 0=0:=by simp [spent]
lemma spent_le (s):P.spent s≤1/P.N:=by
 have:=P.pos; exact sub_le_self _ (by positivity)
lemma spend (s):1/(P.N*(s+1))^2≤P.spent (s+1)-P.spent s:=by
 have p:=P.pos
 have e:P.spent (s+1)-P.spent s=1/(P.N*(s+1)*(s+1+1)):=by
  unfold spent
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  ring
 rw [e,sq]
 apply one_div_le_one_div_of_le (by positivity)
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 refine le_trans (b:=(2:ℝ)*(s+1)) ?_ (mul_le_mul_of_nonneg_right P.two (by positivity))
 linarith
variable (n:Node)
def clock:Clock W:=
 .start (P.N*(n.s+1))
  (P.rich.trans (le_mul_of_one_le_right P.pos.le (by simp)))
lemma zero:(P.clock n) 0=P.N*(n.s+1):=Clock.start_zero ..
lemma more:P.N≤(P.clock n) 0:=by
 rw [P.zero]; exact le_mul_of_one_le_right P.pos.le (by simp)
lemma count:n.s+1≤(P.clock n) 0:=by
 rw [P.zero]; exact le_mul_of_one_le_left (by positivity) P.one
lemma size:(n.s:ℝ)≤(P.clock n) 0:=(le_add_of_nonneg_right zero_le_one).trans (P.count n)
lemma pay:1/((P.clock n) 1)≤P.spent (n.s+1)-P.spent n.s:=by
 refine le_trans ?_ (P.spend _)
 rw [← P.zero n]
 exact one_div_le_one_div_of_le (pow_pos ((P.clock n).pos _) _) ((P.clock n).step (by decide) (by decide))
lemma knob:1/((P.clock n) 1)≤n.knob.h:=by
 have hs:=n.pos
 change (1:ℝ)/_≤1/(10*n.s)
 apply one_div_le_one_div_of_le (by positivity)
 exact (mul_le_mul (le_trans (by norm_num) ((P.clock n).huge 0)) (P.size n)
  (by positivity) ((P.clock n).nn _)).trans ((P.clock n).step_mul (by decide))
lemma card:Fintype.card n.Idx≤(P.clock n) 1:=by
 simp only [Node.Idx,Slot,Fintype.card_prod,Fintype.card_fin]
 push_cast
 apply le_trans _ ((P.clock n).step (show 0<1 by decide) (show 3≤100 by decide))
 rw [pow_succ',pow_two]
 exact mul_le_mul (le_trans (by norm_num) ((P.clock n).huge _))
  (mul_self_le_mul_self (by positivity) (P.size n)) (by positivity) ((P.clock n).nn _)
lemma nom {s} (h:s<n.s):(P.clock n).Nom 1 (P.bound s):=by
 refine ⟨P.bound_ge s,(Real.log_le_log (P.bp _) (P.bound_le _)).trans ?_⟩
 rw [Real.log_pow,Real.log_pow,Real.log_pow]
 push_cast
 calc
  _≤(P.clock n) 0*((P.clock n) 0*((P.clock n) 0*(P.clock n) 0)):=by
   have:=Real.log_nonneg P.one
   have:=(P.clock n).nn 0
   gcongr
   · exact P.enough.trans (P.more n)
   · exact (Nat.cast_le.mpr h.le).trans (P.size n)
   · exact (P.clock n).two _
   · exact (Real.log_le_self P.pos.le).trans (P.more n)
  _=(P.clock n) 0^4:=by ring
  _≤_:=(P.clock n).step (by decide) (by decide)
def price (a:n.Idx):=P.bound a.2.1.val
lemma word_fits (one:Small (1:W) 1) {c:ℕ → ℕ → W}
  (h : ∀ s<n.s, ∀ k,Small (c s k) (P.bound s)) (a):
  (P.clock n).Fits 1 (n.word c a) (P.price n a):=by
 have hx:=h _ a.2.1.isLt a.2.2.val
 have b:=P.nom n a.2.1.isLt
 unfold price Node.word twist
 split
 · refine ⟨b,?_⟩
   have hy:Small (if a.2.2.val=0 then (3:W) else 0) 3:=by
    split
    · simpa using one.natCast_mul 3
    · exact Shop.zero.mono (by norm_num)
   refine (hy.sub (hx.add hx)).mono ?_
   refine le_trans ?_ (mul_le_mul_of_nonneg_left ((P.clock n).huge _) b.nn)
   linarith only [b.ge]
 · exact b.fits hx
private lemma gain {s t:ℕ} (h:t<s) {y:ℝ} (hy:0<y)
  (w:((s:ℝ)+1)^2≤400*y):
  (P.N^2)^t/y*(P.N*(s+1))≤(P.N^2)^s/(s+1):=by
 have p:=P.pos
 rw [div_mul_eq_mul_div,div_le_div_iff₀ hy (by positivity)]
 calc
  _=(P.N^2)^t*P.N*((s:ℝ)+1)^2:=by ring
  _≤(P.N^2)^t*P.N*(P.N*y):=mul_le_mul_of_nonneg_left (w.trans
   (mul_le_mul_of_nonneg_right (le_trans (by norm_num) P.huge) hy.le)) (by positivity)
  _=(P.N^2)^(t+1)*y:=by rw [pow_succ]; ring
  _≤_:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ P.one) h) hy.le
lemma growth {f} (g:n.knob.Allowed f):
  (∏ i,P.bound (n.child f i))*(P.clock n) 155≤P.bound n.s:=by
 have e:(P.clock n) 155=(P.N*(n.s+1))^C:=Clock.start_read _ 155
 unfold bound
 rw [e,Finset.prod_pow, ← mul_pow]
 have p:=P.pos
 apply pow_le_pow_left₀ (by positivity)
 rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
 exact P.gain (n.sum_lt _) (Finset.prod_pos (by intros; positivity)) (n.product_ge g)
lemma price_prod (f) (m):
  ∏ i,P.price n (n.addrs f m i) ≤ ∏ i,P.bound (n.child f i):=by
 unfold price Node.addrs
 refine Finset.prod_le_prod₀ (fun i _ => (P.bp _).le) ?_
 intro i _
 rcases n.addr_scale f i (m i) with e|e
 · rw [e,P.bound_zero]; exact P.bound_ge _
 · rw [e]
lemma group_count (f) (k):
  (group (n.child f) k).card≤(P.clock n) 154:=by
 refine (Nat.cast_le.mpr (card_group _ k)).trans ?_
 push_cast
 calc
  _ ≤ ∏ _i:Slot,(P.clock n) 0:=Finset.prod_le_prod₀ (by intros; positivity)
   (fun i _ => le_trans (by exact_mod_cast n.child_lt f i) (P.size n))
  _=(P.clock n) 0^3:=by simp [Slot]
  _≤_:=(P.clock n).step (by decide) (by decide)
lemma small_update (H:Hoard n.Idx W) {b} (hb:Small b 1)
  (card:H.deck.card≤(P.clock n) 154)
  (w : ∀ d q,(P.clock n).Fits 154 (H.out d q) (∏ i,P.price n (q i))) (k):
  Small (n.update H b k) (P.bound n.s):=by
 unfold Node.update
 split
 · exact hb.mono (P.bound_ge _)
 have cnt:(n.kept H).card≤(P.clock n) 154:=
  le_trans (Nat.cast_le.mpr (Finset.card_le_univ _)) card
 have gr:=fun f => P.growth n (f:=f)
 have gc:=fun f => P.group_count n f k
 generalize P.clock n=R0 at cnt w gr gc
 have p:=R0.pos 154
 have eq:R0 154*(P.bound n.s/R0 154)=P.bound n.s:=mul_div_cancel₀ _ p.ne'
 rw [← eq]
 refine small_sum (div_nonneg (P.bp _).le p.le) cnt ?_
 intro d hd
 let B := ∏ i,P.bound (n.child (H.frac d) i)
 have bnn:0≤B:=Finset.prod_nonneg (fun i _ => (P.bp _).le)
 have cost:R0 154*(B*R0 154)≤P.bound n.s/R0 154:=by
  rw [le_div_iff₀ p,mul_left_comm,mul_assoc,← pow_two,← pow_succ]
  exact (mul_le_mul_of_nonneg_left
   (R0.step (show 154<155 by decide) (by decide)) bnn).trans
   (gr _ ((n.mem_kept H d).mp hd))
 exact (small_sum (mul_nonneg bnn p.le) (gc _) (fun m _ =>
  (w d _).small.mono (mul_le_mul_of_nonneg_right (P.price_prod n _ m) p.le))).mono cost
end Purse
def expense:=10000000*(2+2*C)
lemma C_le:C≤expense:=by unfold expense; omega
namespace Purse
variable (P:Purse W)
lemma tail {D : ℕ} (hd : P.N ^ expense ≤ (D : ℝ)) {m} (hm : 0 < m) :
  8^root m*(D:ℝ)^(root m-m)*P.bound (root m)≤(D:ℝ)^root m/P.N:=by
 have p:=P.pos
 have a:P.N≤P.N^root m:=le_self_pow₀ P.one (hm.trans_le (root_ge m)).ne'
 have h:8^root m*P.bound (root m)*P.N≤(D:ℝ)^m:=
  calc
   _≤P.N^root m*(((P.N^2)^root m)^C)*P.N^root m:=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num)
     (le_trans (by norm_num) P.huge) _) (P.bound_le _) (P.bp _).le (by positivity))
     a p.le (by positivity)
   _=(P.N^expense)^m:=by
    simp only [← pow_mul, ← pow_add]
    congr 1
    unfold root expense
    ring
   _≤_:=pow_le_pow_left₀ (by positivity) hd _
 rw [le_div_iff₀ p,mul_comm (8^_),mul_assoc _ (8^_),mul_assoc]
 exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
  (by rw [← pow_add,Nat.sub_add_cancel (root_ge _)])
end Purse
end CurveBSD.BSD.H.Gates.Token
end
section
open Filter
namespace CurveBSD
open Filter Topology Real
namespace BSD.P2.Tape
open CurveBSD.BSD.P2.H
variable {A:Arith}
variable [Shifts A] (T:Tape A) [T.Good]
variable {B:ℕ → FreqBox} {x w:ℝ}
lemma tendsto_deviation_face_single [H.Good A] (F:Level) (g:F.G)
  (hB:ThinBox x B) (hw:0<w):
  Tendsto (fun n =>
   let P:=(B n).pole (.single F g)
   let X:=face (T.cut w P)
   (H0 X (-(exp x*w))+H1 X (-(exp x*w)))/P.width)
   atTop (𝓝 0):=by
 exact K10.Far.Lens.focused T w F g hB hw
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.H.Row
open Flat
open Mat hiding pull pull_one
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
variable {g l:Lot J} {e:Axis}
open Band Plane
variable {x y x' y':Band m A} {z w:Band m B}
variable {p q:Plane m A} {u:Plane m B}
omit [Field K] in
lemma Lot.mul_comm (g l:Lot J):g*l=l*g:=Subtype.ext (funext fun j => Nat.mul_comm (g.val j) (l.val j))
def Weaves (e:Axis) (g l:Lot J) (x:Band m A) (z:Band m B):=
 bill e (g*l) (bind x z) =
  bill e g x*l.size m B+g.size m A*bill e l z
namespace Weaves
lemma symm (h:Weaves e g l x z) (hx:Ready e g x) (hz:Ready e l z):
  Weaves e l g z x:=by
 unfold Weaves
 rw [Lot.mul_comm,← hx.bind_swap hz,(hx.bound hz).value_frame (m.frame_mat _)]
 exact h.trans (by ring)
lemma frayed (hp:Frayed e g p) (hz:Ready e l z):
  Weaves e g l (sheet p) z:=by
 obtain ⟨C,u,hu,rfl⟩:=hz.out
 let s:=m.split_left B C
 have hf:=s.right hu.fits
 unfold Weaves
 rw [hp.ready.bind_pull' hu.ready s,bind_sheet,
  ((hp.ten hu).bid_pull (s.kronL A)).value,
  hp.value,(hu.bid_pull s).value,
  kron_ten,act_one,hp.full.V_ten hu.full,hp.full.V_ten (hu.proj s).full,
  Lot.size_add hz.fits hf]
 ring
lemma pair (hp:Aligned e g p) (hu:Aligned e l u)
  {i:Mat A C K} {r:Mat A' A K} (s:m.Split i r)
  {j:Mat B D K} {a:Mat B' B K} (t:m.Split j a):
  Weaves e g l (pull i (sheet p)) (pull j (sheet u)):=by
 obtain ⟨_,hp⟩:=hp; obtain ⟨_,hu⟩:=hu
 obtain ⟨_,k⟩:=s.kronIncl t
 unfold Weaves
 rw [bind_presentation s t,(hp.ten hu).constraint k,
  hp.constraint s,hu.constraint t,
  tr_kron,kron_ten,(hp.flip.aligned.frayed.proj s.tr).full.V_ten
   (hu.flip.aligned.frayed.proj t.tr).full]
 ring
lemma gap (hx:Ready e g x) (hz:Ready e l z)
  {i:Mat A C K} {r:Mat D A K} (s:m.Split i r)
  (h:Weaves e g l x z) (h':Weaves e g l (push r x) z):
  Weaves e g l (pull i x) z ↔
   bill e (g*l) (push ((Mat.kron r (1:Mat B B K))) (bind x z)) =
   bill e (g*l) (bind (push r x) z):=by
 have k:=(hx.bound hz).grade (s.kronR B)
 unfold Weaves at *
 rw [← hx.bind_pull hz s,h,s.size hx.fits,
  ← hx.grade s] at k
 constructor <;> intro he <;> linarith
lemma gap_frayed (hp:Frayed e g p) (hz:Ready e l z)
  {i:Mat A C K} {r:Mat D A K} (s:m.Split i r):
  Weaves e g l (pull i (sheet p)) z ↔
   bill e (g*l) (push ((Mat.kron r (1:Mat B B K))) (bind (sheet p) z)) =
   bill e (g*l) (bind (push r (sheet p)) z):=
 gap hp.ready hz s (frayed hp hz)
  (by rw [s.pushes]; exact frayed (hp.proj s) hz)
lemma bootstrap (hx:Ready e g x) (hz:Ready e l z)
  (h : ∀ {C D E} {p:Plane m D},Aligned e g p →
   ∀ {i:Mat D C K} {r:Mat E D K},m.Split i r →
    Weaves e g l (pull i (sheet p)) z):
  Weaves e g l x z:=by
 obtain ⟨C,p,hp,rfl⟩:=hx.out
 let s:=m.split_left A C
 rw [gap_frayed hp hz s]
 have L:=(hp.ready.bound hz).proj (s.kronR B)
 apply (L.mono ((hp.ready.proj s).bound hz) (bind_push_L s.hp.limited _ _)).antisymm
 obtain ⟨D,q,hq,rfl⟩:=hp.out
 let t:=m.split_right (A+C) D
 obtain ⟨_,k⟩:=t.proj s
 have hk:=(gap_frayed hq.frayed hz k).mp (h hq k)
 rw [← t.pushes,push_push, ← hk]
 rw [← t.pushes] at L
 have R:=(hq.frayed.ready.bound hz).proj (k.kronR B)
 apply R.mono L
 simpa [kron_mm] using push_mono ((Mat.kron (snd A C K) (1:Mat B B K)))
  (bind_push_L t.hp.limited (sheet q) z)
lemma all (hx:Ready e g x) (hz:Ready e l z):Weaves e g l x z:=by
 apply bootstrap hx hz
 intro _ _ _ _ hp _ _ s
 have hy:=hp.frayed.ready.restrict s
 apply symm _ hz hy
 apply bootstrap hz hy
 intro _ _ _ _ hu _ _ t
 exact pair hu hp t s
end Weaves
namespace Ready
lemma value_bind (hx:Ready e g x) (hz:Ready e l z):
  bill e (g*l) (bind x z)=bill e g x*l.size m B+g.size m A*bill e l z:=
 Weaves.all hx hz
lemma value_bind_proj (hx:Ready e g x) (hz:Ready e l z)
  {i:Mat A C K} {r:Mat D A K} (s:m.Split i r):
  bill e (g*l) (push ((Mat.kron r (1:Mat B B K))) (bind x z)) =
  bill e (g*l) (bind (push r x) z):=
 (Weaves.gap hx hz s (Weaves.all hx hz) (Weaves.all (hx.proj s) hz)).mp
  (Weaves.all (hx.restrict s) hz)
lemma value_bind_sup_push {y:Band m C}
  (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e l z)
  {a:Mat A C K} (ha:m.Limited a):
  bill e (g*l) (bind x z⊔push ((Mat.kron a (1:Mat B B K))) (bind y z)) =
  bill e (g*l) (bind (x⊔push a y) z):=by
 have h:=((hx.blocks hy).basis ha.shear).value_bind_proj hz (m.split_right A C)
 have k:=bind_basis ha.shear (m.frame_one B).basis (blockSum x y) z
 rw [push_one] at k
 rw [← k,bind_blocks,push_push,kron_mm] at h
 simpa [kron_mm] using h
lemma value_bind_sup (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e l z):
  bill e (g*l) (bind x z⊔bind y z)=bill e (g*l) (bind (x⊔y) z):=by
 simpa using hx.value_bind_sup_push hy hz (m.limited_one _)
end Ready
lemma gain.tensor {y:Band m C}
  (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e l z)
  {a:Mat C A K} (ha:m.Limited a):
  gain e (g*l) (bind x z) ((Mat.kron a (1:Mat B B K))) (bind y z) =
  gain e g x a y*l.size m B:=by
 unfold gain
 rw [hy.value_bind_sup_push hx hz ha,(hy.sup_push hx ha).value_bind hz,hy.value_bind hz]
 ring
lemma gain.bind_id (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e l z):
  gain e (g*l) (bind x z) 1 (bind y z)=gain e g x 1 y*l.size m B:=by
 simpa using gain.tensor hx hy hz (m.limited_one _)
end CurveBSD.BSD.H.Row
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical
variable {I J K R:Type} [Nonempty I] [Field K] {M:Menu I} [CommRing R] [CharZero R]
 {X Y Z W X' Y' Z':M.rig R}
structure Venue (J K:Type) [Field K] (_M:Menu I) (R:Type) [CommRing R] where
 hub:Hub J K
 axis:Axis
 index:J → I
 cast:R →+* K
 good (j r):(hub.p j).logVal (cast r)≤0
namespace Venue
variable (v:Venue J K M R)
abbrev shape (X:M.rig R):Shape J:=X.shape.pull v.index
abbrev lot (X:M.rig R):Lot J:=
 ⟨X.grade∘v.index,fun _ => X.grade_pos _⟩
lemma lot_eq (h:Gd X Y):v.lot X=v.lot Y:=
 Subtype.ext (congrArg (· ∘ v.index) ((rig_gd ..).mp h))
lemma card (X:M.rig R) (j):
  (v.shape X).card j=cnt X*(v.lot X).val j:=
 (X.card _).trans (mul_comm ..)
lemma fits (X:M.rig R):(v.lot X).Fits (v.shape X):=Lot.fits (v.card X)
lemma size_wt (X:M.rig R):
  (v.lot X).size v.hub (v.shape X)=wt X:=
 Lot.size_eq (v.card X)
lemma size_pos (X:M.rig R):
  0<(v.lot X).size v.hub (v.shape X):=by rw [v.size_wt]; exact wt_pos X
lemma lot_tensor (X Y:M.rig R):
  v.lot (X ⊗ Y)=v.lot X*v.lot Y:=rfl
section
variable {A B C D:Shape I}
def scalarMap:Mat A B R →+ Mat (A.pull v.index) (B.pull v.index) K where
 toFun a:=Mat.map v.cast (a.pull v.index)
 map_zero':=map_zero _
 map_add' _ _:=map_add ..
omit [Nonempty I] [CharZero R] in
lemma scalarMap_ok (a:Mat A B R):v.hub.OK (v.scalarMap a):=
 Hub.ok_of_ev (.of_forall fun _ _ _ => v.good ..)
omit [Nonempty I] [CharZero R] in
lemma scalarMap_one:v.scalarMap (1:Mat A A R)=1:=Mat.map_one _
omit [Nonempty I] [CharZero R] in
lemma scalarMap_mm (a:Mat A B R) (b:Mat B C R):
  v.scalarMap ((Mat.mm a b))=(Mat.mm (v.scalarMap a) (v.scalarMap b)):=
 Mat.map_mm v.cast (a.pull v.index) (b.pull v.index)
omit [Nonempty I] [CharZero R] in
lemma scalarMap_cols (a:Mat A B R) (b:Mat A D R):
  v.scalarMap (cols a b)=cols (v.scalarMap a) (v.scalarMap b):=
 Mat.map_cols v.cast (a.pull v.index) (b.pull v.index)
end
def mat:(X ⟶ Y) →+ Mat (v.shape Y) (v.shape X) K:=v.scalarMap.comp Reg.matAdd
lemma ok (f:X ⟶ Y):v.hub.OK (v.mat f):=v.scalarMap_ok _
@[simp] theorem mat_id:v.mat (𝟙 X)=1:=v.scalarMap_one
lemma mat_comp (f:X ⟶ Y) (g:Y ⟶ Z):
  v.mat (f ≫ g)=(Mat.mm (v.mat g) (v.mat f)):=v.scalarMap_mm (Reg.mat g) (Reg.mat f)
lemma mat_tensor (f:X ⟶ X') (g:Y ⟶ Y'):
  v.mat (f ⊗ₘ g)=(Mat.kron (v.mat f) (v.mat g)):=
 Mat.map_kron v.cast ((Reg.mat f).pull v.index) ((Reg.mat g).pull v.index)
lemma mat_right (f:X ⟶ X') (Y:M.rig R):
  v.mat (f ▷ Y)=(Mat.kron (v.mat f) ((1:Mat (v.shape Y) (v.shape Y) K))):=by
 rw [← v.mat_id,← v.mat_tensor]
 rfl
def pullIx (e:Reg.Renum X Y):Reindex (v.shape X) (v.shape Y):=
 fun j => e.reix (v.index j)
lemma mat_perm (e:Reg.Renum X Y):
  v.mat (Menu.perm e).hom=(v.pullIx e).mat K:=
 Mat.map_mat v.cast (v.pullIx e)
lemma mat_assoc (X Y Z:M.rig R):
  v.mat (α_ X Y Z).hom=(Reindex.assoc (v.shape X) (v.shape Y) (v.shape Z)).mat K:=
 v.mat_perm (Reg.Renum.assoc X Y Z)
lemma mat_braid (X Y:M.rig R):
  v.mat (β_ X Y).hom=(Reindex.swap (v.shape X) (v.shape Y)).mat K:=
 v.mat_perm (Reg.Renum.swap X Y)
lemma frame (e:X ≅ Y):v.hub.Frame (v.mat e.hom) (v.mat e.inv):=
 ⟨⟨by rw [← mat_comp,e.inv_hom_id,mat_id],by rw [← mat_comp,e.hom_inv_id,mat_id]⟩,v.ok _,v.ok _⟩
lemma parts (s:SumFrame X Y Z):
  v.hub.Parts (v.mat s.inl) (v.mat s.snd) (v.mat s.fst) (v.mat s.inr):=by
 refine ⟨v.ok _,v.ok _,v.ok _,v.ok _,?_,?_,?_,?_,?_⟩
 all_goals rw [← mat_comp]
 rw [s.inl_snd,map_zero];rw [s.inl_fst,mat_id];rw [s.inr_snd,mat_id];rw [s.inr_fst,map_zero];rw [← mat_comp,← map_add,s.total,mat_id]
lemma mat_inl (h:X.grade=Y.grade):
  v.mat (Menu.frame h).inl=inl (v.shape X) (v.shape Y) K:=
 Mat.map_inl v.cast (A:=v.shape X) (B:=v.shape Y)
abbrev Bands (X:M.rig R):=Band v.hub (v.shape X)
def pair (s:SumFrame X Y Z) (x:v.Bands X) (y:v.Bands Y):v.Bands Z:=
 push (v.mat s.inl) x⊔push (v.mat s.inr) y
section
variable (s:SumFrame X Y Z) (x x':v.Bands X) (y y':v.Bands Y)
lemma pair_cols:v.pair s x y =
  push (cols (v.mat s.inl) (v.mat s.inr)) (blockSum x y):=
 (push_cols ..).symm
lemma pair_pull:v.pair s x y =
  pull (v.mat s.fst) x⊓pull (v.mat s.snd) y:=by
 rw [pair_cols,← (v.parts s).frame.symm.pull_eq,pull_rows]
lemma pair_blank:
  v.pair s (blank _ _) (blank _ _)=blank _ _:=by
 rw [pair_cols,blockSum_blank,(v.parts s).frame.blank_eq]
lemma pair_sup:
  v.pair s (x⊔x') (y⊔y')=v.pair s x y⊔v.pair s x' y':=by
 simp only [pair,push_sup]; exact sup_sup_sup_comm ..
lemma pair_inf:
  v.pair s (x⊓x') (y⊓y')=v.pair s x y⊓v.pair s x' y':=by
 simp only [pair_pull,pull_inf]; exact inf_inf_inf_comm ..
lemma pair_raise (t):
  v.pair s (raise t x) (raise t y)=raise t (v.pair s x y):=by simp [pair]
lemma pair_swap:v.pair s.swap y x=v.pair s x y:=sup_comm ..
lemma pair_map (t:SumFrame X' Y' Z') (e:X ≅ X') (f:Y ≅ Y'):
  push (v.mat (s.mapIso t e f).hom) (v.pair s x y) =
   v.pair t (push (v.mat e.hom) x) (push (v.mat f.hom) y):=by
 simp [pair];rw [← mat_comp,← mat_comp,← mat_comp,← mat_comp,s.inl_mapIso_hom,s.inr_mapIso_hom]
lemma pair_bind (z:v.Bands W):
  bind (v.pair s x y) z=v.pair (s.right W) (bind x z) (bind y z):=by
 rw [pair_cols]
 have h:=bind_basis (v.parts s).frame.basis (v.hub.frame_one (v.shape W)).basis
  (blockSum x y) z
 rw [push_one] at h
 rw [← h,bind_blocks]
 simp only [push_sup,push_push,kron_mm,cols_inl,cols_inr,one_mm,← v.mat_right]
 rfl
end
lemma pair_assoc (s:SumFrame X' Z W) (l:SumFrame X Y X') (r:SumFrame Y Z Y')
  (x:v.Bands X) (y:v.Bands Y) (z:v.Bands Z):
  v.pair (s.assoc l r) x (v.pair r y z)=v.pair s (v.pair l x y) z:=by
 simp [pair,sup_assoc,SumFrame.assoc];rw [← mat_comp,← mat_comp,← mat_comp,← mat_comp,r.inl_desc,r.inr_desc]
lemma shear_id (s:SumFrame X X Z) {x y:v.Bands X} (h:x≤y):
  push (v.mat (s.shearIso (𝟙 X)).hom) (v.pair s x y)=v.pair s x y:=by
 apply le_antisymm
 · simp [pair];rw [← mat_comp,← mat_comp];simp
   exact (push_add _ _ _).trans (sup_le_sup le_rfl (push_mono _ h))
 · rw [← (v.frame _).symm.pull_eq,← push_le]
   simp [pair];rw [← mat_comp,← mat_comp];simp
   rw [sub_eq_add_neg]
   refine (push_add _ _ _).trans ?_
   rw [push_neg]; exact sup_le_sup le_rfl (push_mono _ h)
section
variable (s:SumFrame X Y Z) (z:v.Bands Z)
lemma le_upper:
  z≤v.pair s (push (v.mat s.fst) z) (push (v.mat s.snd) z):=by
 rw [pair_pull]; exact le_inf (le_pull_push _ _) (le_pull_push _ _)
lemma lower_le:
  v.pair s (pull (v.mat s.inl) z) (pull (v.mat s.inr) z)≤z:=
 sup_le (push_pull_le _ _) (push_pull_le _ _)
lemma upper_le (x:v.Bands X):
  v.pair s (push (v.mat s.fst) z) (push (v.mat s.snd) z) ≤
   z⊔v.pair s x (push (v.mat s.snd) z):=by
 simp only [pair,push_push]
 refine sup_le ?_ (le_sup_of_le_right le_sup_right)
 rw [eq_sub_of_add_eq (v.parts s).total,sub_eq_add_neg]
 refine (push_add _ _ _).trans ?_
 rw [push_one,push_neg]; exact sup_le_sup le_rfl le_sup_right
lemma le_lower (y:v.Bands Y):
  z⊓v.pair s (pull (v.mat s.inl) z) y ≤
   v.pair s (pull (v.mat s.inl) z) (pull (v.mat s.inr) z):=by
 simp only [pair_pull,pull_pull]
 refine le_inf (inf_le_of_right_le inf_le_left) ?_
 rw [eq_sub_of_add_eq (v.parts s).swap.total,sub_eq_add_neg,← push_le]
 refine (push_add _ _ _).trans ?_
 rw [push_one,push_neg]
 exact sup_le inf_le_left (by rw [push_le];exact inf_le_of_right_le inf_le_left)
end
abbrev Valid (X:M.rig R) (x:v.Bands X):=Ready v.axis (v.lot X) x
abbrev total (X:M.rig R) (x:v.Bands X):=bill v.axis (v.lot X) x
variable {x:v.Bands X} {y:v.Bands Y} {z:v.Bands Z}
lemma valid_act (e:X ≅ Y) (hx:v.Valid X x):
  v.Valid Y (push (v.mat e.hom) x):=by
 unfold Valid
 rw [← v.lot_eq (gd_iso e)]
 exact hx.basis (v.frame e).basis
lemma total_act (e:X ≅ Y) (hx:v.Valid X x):
  v.total Y (push (v.mat e.hom) x)=v.total X x:=by
 unfold total
 rw [← v.lot_eq (gd_iso e)]
 exact hx.value_frame (v.frame e)
lemma valid_bind (hx:v.Valid X x) (hy:v.Valid Y y):
  v.Valid (X ⊗ Y) (bind x y):=hx.bound hy
lemma total_bind (hx:v.Valid X x) (hy:v.Valid Y y):
  v.total (X ⊗ Y) (bind x y)=v.total X x*wt Y+wt X*v.total Y y:=by
 rw [← v.size_wt,← v.size_wt]; exact hx.value_bind hy
variable (s:SumFrame X Y Z)
lemma valid_pair (hx:v.Valid X x) (hy:v.Valid Y y):
  v.Valid Z (v.pair s x y):=by
 unfold Valid at hx hy
 rw [v.lot_eq s.gd₁] at hx; rw [v.lot_eq s.gd₂] at hy
 rw [pair_cols]
 exact (hx.blocks hy).basis (v.parts s).frame.basis
lemma total_pair (hx:v.Valid X x) (hy:v.Valid Y y):
  v.total Z (v.pair s x y)=v.total X x+v.total Y y:=by
 unfold total
 unfold Valid at hx hy
 rw [v.lot_eq s.gd₁] at hx ⊢; rw [v.lot_eq s.gd₂] at hy ⊢
 rw [pair_cols,(hx.blocks hy).value_frame (v.parts s).frame,hx.value_blocks hy]
lemma valid_proj (hz:v.Valid Z z):
  v.Valid X (push (v.mat s.fst) z):=by
 unfold Valid at hz
 rw [← v.lot_eq s.gd₁] at hz
 exact hz.proj (v.parts s).swap.split
lemma valid_restr (hz:v.Valid Z z):
  v.Valid Y (pull (v.mat s.inr) z):=by
 unfold Valid at hz
 rw [← v.lot_eq s.gd₂] at hz
 exact hz.restrict (v.parts s).swap.split
lemma total_grade (hz:v.Valid Z z):
  v.total Y (pull (v.mat s.inr) z)+v.total X (push (v.mat s.fst) z)=v.total Z z:=by
 unfold total
 rw [v.lot_eq s.gd₁,v.lot_eq s.gd₂]
 exact hz.grade (v.parts s).swap.split
end Venue
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical
variable {I J K R:Type} [Nonempty I] [Field K] {M:Menu I} [CommRing R] [CharZero R]
 {X Y Z W X' Y' Z':M.rig R}
namespace Venue
variable (v:Venue J K M R)
def ideal (X:M.rig R) (x:v.Bands X):Set (v.Bands X):=
 {y | v.Valid X y∧gain v.axis (v.lot X) y 1 x=0}
def Seat (X:M.rig R):=
 {s:Set (v.Bands X) // ∃ x,v.Valid X x∧s=v.ideal X x}
instance:PartialOrder (v.Seat X):=by unfold Seat; infer_instance
def usher (X:M.rig R) {x} (hx:v.Valid X x):v.Seat X:=
 ⟨v.ideal X x,x,hx,rfl⟩
variable {v}
structure Holds (s:v.Seat X) (x:v.Bands X):Prop where
 ok:v.Valid X x
 seated:s=v.usher X ok
lemma holds_usher (v:Venue J K M R) (X:M.rig R) {x} (hx:v.Valid X x):
  Holds (v.usher X hx) x:=⟨hx,rfl⟩
namespace Seat
lemma exists_rep (s:v.Seat X) : ∃ x,Holds s x:=by
 obtain ⟨_,hx,e⟩:=s.property
 exact ⟨_,hx,Subtype.ext e⟩
def rep (s:v.Seat X):=s.exists_rep.choose
lemma holds (s:v.Seat X):Holds s s.rep:=s.exists_rep.choose_spec
def sum (s:v.Seat X):=v.total X s.rep
end Seat
variable {s t u:v.Seat X} {x y z:v.Bands X}
namespace Holds
section
variable (hx:Holds s x) (hy:Holds t y)
include hx hy
lemma eq (h:x=y):s=t:=by subst y; rw [hx.seated,hy.seated]
lemma le_iff:
  s≤t ↔ gain v.axis (v.lot X) x 1 y=0:=by
 rw [hx.seated,hy.seated]
 change v.ideal X x⊆v.ideal X y ↔ _
 refine ⟨fun h => (h (a:=x) ⟨hx.ok,by simp [gain.one]⟩).2, ?_⟩
 rintro h z ⟨hz,g⟩
 have ha:=v.hub.limited_one (v.shape X)
 refine ⟨hz,le_antisymm ?_ (gain.nonneg hz hy.ok ha)⟩
 simpa [g,h] using gain.mm hz hx.ok hy.ok ha ha
lemma le (h:x≤y):s≤t:=
 (hx.le_iff hy).mpr (gain.vanishes (by simpa))
lemma le_iff_sup:
  s≤t ↔ v.total X (x⊔y)=v.total X y:=by
 rw [hx.le_iff hy,gain.one,sup_comm,sub_eq_zero]
lemma le_iff_inf:
  s≤t ↔ v.total X (x⊓y)=v.total X x:=by
 rw [hx.le_iff hy,gain.loss hx.ok hy.ok (v.hub.limited_one _),pull_one,sub_eq_zero,eq_comm]
lemma total_le (h:s≤t):v.total X x≤v.total X y:=
 ((hx.ok.mono (hx.ok.sup hy.ok) le_sup_left).trans_eq ((hx.le_iff_sup hy).mp h))
lemma total_eq (h:s=t):v.total X x=v.total X y:=
 (hx.total_le hy h.le).antisymm (hy.total_le hx h.ge)
lemma eq_of (h:s≤t) (e:v.total X x=v.total X y):s=t:=
 h.antisymm <| (hy.le_iff_sup hx).mpr (by rw [sup_comm,(hx.le_iff_sup hy).mp h,e])
end
lemma sum (hx:Holds s x):s.sum=v.total X x:=s.holds.total_eq hx rfl
lemma grow (hx:Holds s x) (hy:v.Valid X y) (h:x≤y) (e:v.total X x=v.total X y):
  Holds s y:=⟨hy,hx.eq_of (v.holds_usher ..) (hx.le (v.holds_usher ..) h) e⟩
end Holds
lemma strict_sum:StrictMono (Seat.sum:v.Seat X → ℝ):=
 fun s t h => (s.holds.total_le t.holds h.le).lt_of_ne (fun e => h.ne (s.holds.eq_of t.holds h.le e))
lemma sup_char (hx:Holds s x) (hy:Holds t y):
  v.usher X (hx.ok.sup hy.ok)≤u ↔ s≤u∧t≤u:=by
 have hh:=v.holds_usher X (hx.ok.sup hy.ok)
 refine ⟨fun h => ⟨(hx.le hh le_sup_left).trans h,(hy.le hh le_sup_right).trans h⟩,?_⟩
 obtain ⟨z,hz⟩:=u.exists_rep
 rintro ⟨h,k⟩
 rw [hh.le_iff_sup hz,sup_assoc]
 have hz':=hz.grow (hy.ok.sup hz.ok) le_sup_right ((hy.le_iff_sup hz).mp k).symm
 rw [(hx.le_iff_sup hz').mp h,hz'.total_eq hz rfl]
lemma inf_char (hx:Holds s x) (hy:Holds t y):
  u ≤ v.usher X (hx.ok.inf hy.ok) ↔ u ≤ s ∧ u ≤ t := by
 have hh:=v.holds_usher X (hx.ok.inf hy.ok)
 refine ⟨fun h => ⟨h.trans (hh.le hx inf_le_left),h.trans (hh.le hy inf_le_right)⟩,?_⟩
 obtain ⟨z,hz⟩:=u.exists_rep
 rintro ⟨h,k⟩
 rw [hz.le_iff_inf hh,← inf_assoc]
 have h':=v.holds_usher X (hz.ok.inf hx.ok)
 have hk:=(h'.le hz inf_le_left).trans k
 rw [(h'.le_iff_inf hy).mp hk,(hz.le_iff_inf hx).mp h]
instance:Lattice (v.Seat X) where
 sup s t:=v.usher X (s.holds.ok.sup t.holds.ok)
 inf s t:=v.usher X (s.holds.ok.inf t.holds.ok)
 le_sup_left s t:=((sup_char s.holds t.holds).mp le_rfl).1
 le_sup_right s t:=((sup_char s.holds t.holds).mp le_rfl).2
 sup_le s t _ h k:=(sup_char s.holds t.holds).mpr ⟨h,k⟩
 inf_le_left s t:=((inf_char s.holds t.holds).mp le_rfl).1
 inf_le_right s t:=((inf_char s.holds t.holds).mp le_rfl).2
 le_inf _ s t h k:=(inf_char s.holds t.holds).mpr ⟨h,k⟩
lemma Holds.sup (hx:Holds s x) (hy:Holds t y):
  Holds (s⊔t) (x⊔y):=
 ⟨hx.ok.sup hy.ok,le_antisymm
  (sup_le_iff.mpr ((sup_char hx hy).mp le_rfl))
  ((sup_char hx hy).mpr ⟨le_sup_left,le_sup_right⟩)⟩
lemma Holds.inf (hx:Holds s x) (hy:Holds t y):
  Holds (s⊓t) (x⊓y):=
 ⟨hx.ok.inf hy.ok,le_antisymm
  ((inf_char hx hy).mpr ⟨inf_le_left,inf_le_right⟩)
  (le_inf_iff.mpr ((inf_char hx hy).mp le_rfl))⟩
lemma Holds.larger (hx:Holds s x) (hy:Holds t y) (h:s≤t):
  Holds t (x⊔y):=(sup_eq_right.mpr h) ▸ hx.sup hy
lemma Holds.both (hx:Holds s x) (hy:Holds s y):
  ∃ z,Holds s z∧x≤z∧y≤z:=⟨_,hx.larger hy le_rfl,le_sup_left,le_sup_right⟩
lemma desc (f:v.Bands X → v.Bands Y)
  (ok : ∀ {x},v.Valid X x → v.Valid Y (f x))
  (mono:Monotone f)
  (val : ∀ {x y},v.Valid X x → v.Valid X y → x≤y → v.total X x=v.total X y →
   v.total Y (f x)=v.total Y (f y)) (hx:Holds s x):
  Holds (v.usher Y (ok s.holds.ok)) (f x):=by
 obtain ⟨z,hz,xz,rz⟩:=hx.both s.holds
 have eq {w} (hw:Holds s w) (wz:w≤z):
   v.usher Y (ok hw.ok)=v.usher Y (ok hz.ok):=
  ((v.holds_usher Y (ok hw.ok)).grow (ok hz.ok) (mono wz)
   (val hw.ok hz.ok wz (hw.total_eq hz rfl))).seated
 exact ⟨ok hx.ok,(eq s.holds rz).trans (eq hx xz).symm⟩
lemma desc₂ (f:v.Bands X → v.Bands Y → v.Bands Z)
  (ok : ∀ {x y},v.Valid X x → v.Valid Y y → v.Valid Z (f x y))
  (mono : ∀ {x x' y y'},x≤x' → y≤y' → f x y≤f x' y')
  (val : ∀ {x x' y y'},v.Valid X x → v.Valid X x' → v.Valid Y y → v.Valid Y y' →
   v.total X x=v.total X x' → v.total Y y=v.total Y y' →
   v.total Z (f x y)=v.total Z (f x' y'))
  {t:v.Seat Y} {y} (hx:Holds s x) (hy:Holds t y):
  Holds (v.usher Z (ok s.holds.ok t.holds.ok)) (f x y):=by
 have h:=desc (f x) (ok hx.ok) (fun _ _ => mono le_rfl)
  (fun a b _ => val hx.ok hx.ok a b rfl) hy
 have k:=desc (fun w => f w t.rep) (fun a => ok a t.holds.ok)
  (fun _ _ g => mono g le_rfl)
  (fun a b _ e => val a b t.holds.ok t.holds.ok e rfl) hx
 exact ⟨ok hx.ok hy.ok,k.seated.trans h.seated⟩
def liftBy (c) (s:v.Seat X):=v.usher X (s.holds.ok.raise c)
lemma Holds.lift (hx:Holds s x) (c):Holds (liftBy c s) (raise c x):=
 desc _ (fun h => h.raise c) (raise_mono c) (fun h k _ e => by
  unfold total at *
  rw [h.value_raise,k.value_raise,e]) hx
instance:Zero (v.Seat X):=⟨v.usher X (Ready.origin (v.fits X))⟩
lemma holds_zero (v:Venue J K M R) (X:M.rig R):
  Holds (0:v.Seat X) (blank _ _):=v.holds_usher X _
instance:Shifted (v.Seat X) where
 mass:=1
 vol s:=s.sum/wt X
 shift:=liftBy
 mass_nonneg:=zero_le_one
 vol_mono _ _ h:=div_le_div_of_nonneg_right (strict_sum.monotone h) (wt_pos _).le
 vol_modular s t:=by
  obtain ⟨x,hx⟩:=s.exists_rep
  obtain ⟨y,hy⟩:=t.exists_rep
  rw [add_comm,← add_div,← add_div,(hx.inf hy).sum,(hx.sup hy).sum,hx.sum,hy.sum]
  exact congrArg (· / _) (hx.ok.modular hy.ok)
 shift_zero s:=(s.holds.lift _).eq s.holds s.holds.ok.raise_zero
 shift_shift _ _ s:=((s.holds.lift _).lift _).eq (s.holds.lift _) (s.holds.ok.raise_raise ..)
 vol_shift _ s:=by
  obtain ⟨x,hx⟩:=s.exists_rep
  rw [(hx.lift _).sum,hx.sum]
  unfold total
  rw [hx.ok.value_raise,v.size_wt,add_div,mul_div_cancel_right₀ _ (wt_pos _).ne',mul_one]
 shift_mono {_ d s t} h k:=
  (s.holds.lift _).le ((s.holds.larger t.holds k).lift _)
   ((s.holds.ok.raise_le h).trans (raise_mono d le_sup_left))
lemma Holds.shift (hx:Holds s x) (c):Holds (shift c s) (raise c x):=hx.lift c
lemma Holds.vol (hx:Holds s x):
  vol s=v.total X x/wt X:=by rw [← hx.sum]; rfl
instance:Based (v.Seat X):=⟨by rw [(v.holds_zero X).vol,total,bill_blank (v.fits X),zero_div]⟩
lemma Holds.gap (hx:Holds s x) (hy:Holds t y):
  gap s t=gain v.axis (v.lot X) x 1 y/wt X:=by
 rw [H2.gap,sup_comm,(hy.sup hx).vol,hy.vol,gain.one,sub_div]
lemma Holds.call (hx:Holds s x) (hy:Holds t y) (c):
  H2.gap s (H2.Shifted.shift c t)=curve v.axis (v.lot X) x 1 y (-c)/wt X:=by
 rw [← gap_shift_shift (-c),shift_shift,neg_add_cancel,shift_zero]
 exact (hx.shift _).gap hy
lemma strict_vol:StrictMono (vol:v.Seat X → ℝ):=
 fun _ _ h => div_lt_div_of_pos_right (strict_sum h) (wt_pos _)
instance:FiniteArea (v.Seat X) where
 integrable_gap t s:=by
  obtain ⟨x,hx⟩:=s.exists_rep
  obtain ⟨y,hy⟩:=t.exists_rep
  simp only [hx.call hy]
  exact (curve.tail_neg hx.ok hy.ok (v.hub.limited_one _) 0).integrable.div_const _
instance:MetricSpace (v.Seat X):=areaMetric strict_vol
instance:Loose (v.Seat X):=areaLoose strict_vol
instance:Tight (v.Seat X):=areaTight strict_vol
end Venue
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical
variable {I J K R:Type} [Nonempty I] [Field K] {M:Menu I} [CommRing R] [CharZero R]
 {X Y Z W X' Y' Z':M.rig R}
namespace Venue
variable (v:Venue J K M R)
variable {v} {a a':v.Seat X} {b b':v.Seat Y} {c:v.Seat Z}
 {x:v.Bands X} {y:v.Bands Y} {z:v.Bands Z}
def act (e:X ≅ Y) (a:v.Seat X):v.Seat Y:=
 v.usher Y (v.valid_act e a.holds.ok)
def ten (a:v.Seat X) (b:v.Seat Y):v.Seat (X ⊗ Y):=
 v.usher _ (v.valid_bind a.holds.ok b.holds.ok)
def blk (s:SumFrame X Y Z) (a:v.Seat X) (b:v.Seat Y):v.Seat Z:=
 v.usher Z (v.valid_pair s a.holds.ok b.holds.ok)
def proj (s:SumFrame X Y Z) (c:v.Seat Z):v.Seat X:=
 v.usher X (v.valid_proj s c.holds.ok)
def restr (s:SumFrame X Y Z) (c:v.Seat Z):v.Seat Y:=
 v.usher Y (v.valid_restr s c.holds.ok)
lemma Holds.act (e:X ≅ Y) (hx:Holds a x):
  Holds (act e a) (push (v.mat e.hom) x):=
 desc _ (v.valid_act e) (push_mono _) (fun h k _ g => by
  rw [v.total_act e h,v.total_act e k,g]) hx
lemma Holds.ten (hx:Holds a x) (hy:Holds b y):
  Holds (ten a b) (bind x y):=
 desc₂ _ v.valid_bind (fun h k => bind_mono h k)
  (fun h k g l e f => by rw [v.total_bind h g,v.total_bind k l,e,f]) hx hy
section
variable (s:SumFrame X Y Z)
lemma Holds.blk (hx:Holds a x) (hy:Holds b y):
  Holds (blk s a b) (v.pair s x y):=
 desc₂ _ (v.valid_pair s) (fun h k => sup_le_sup (push_mono _ h) (push_mono _ k))
  (fun h k g l e f => by rw [v.total_pair s h g,v.total_pair s k l,e,f]) hx hy
private lemma grade_eq {w:v.Bands Z} (hz:v.Valid Z z) (hw:v.Valid Z w)
  (h:z≤w) (e:v.total Z z=v.total Z w):
  v.total X (push (v.mat s.fst) z)=v.total X (push (v.mat s.fst) w) ∧
   v.total Y (pull (v.mat s.inr) z)=v.total Y (pull (v.mat s.inr) w):=by
 have hl:=(v.valid_proj s hz).mono (v.valid_proj s hw) (push_mono _ h)
 have hr:=(v.valid_restr s hz).mono (v.valid_restr s hw) (pull_mono _ h)
 rw [← v.total_grade s hz,← v.total_grade s hw] at e
 unfold total at *
 constructor <;> linarith
lemma Holds.proj (hz:Holds c z):
  Holds (proj s c) (push (v.mat s.fst) z):=
 desc _ (v.valid_proj s) (push_mono _) (fun h k g e => (grade_eq s h k g e).1) hz
lemma Holds.restr (hz:Holds c z):
  Holds (restr s c) (pull (v.mat s.inr) z):=
 desc _ (v.valid_restr s) (pull_mono _) (fun h k g e => (grade_eq s h k g e).2) hz
end
namespace Laws
lemma act_refl (a:v.Seat X):act (.refl _) a=a:=
 (a.holds.act _).eq a.holds (by simp;rw [mat_id,push_one])
lemma act_trans (e:X ≅ Y) (f:Y ≅ Z) (a:v.Seat X):
  act (e ≪≫ f) a=act f (act e a):=
 (a.holds.act _).eq ((a.holds.act e).act f) (by simp;rw [mat_comp])
lemma act_zero (v:Venue J K M R) (e:X ≅ Y):
  act e (0:v.Seat X)=0:=
 ((v.holds_zero _).act e).eq (v.holds_zero _) (v.frame e).blank_eq
lemma act_sup (e:X ≅ Y) (a a':v.Seat X):
  act e (a⊔a')=act e a⊔act e a':=
 ((a.holds.sup a'.holds).act e).eq ((a.holds.act e).sup (a'.holds.act e)) (push_sup ..)
lemma act_shift (e:X ≅ Y) (t) (a:v.Seat X):
  act e (shift t a)=shift t (act e a):=
 ((a.holds.shift _).act e).eq ((a.holds.act e).shift _) (push_raise ..)
lemma vol_act (e:X ≅ Y) (a:v.Seat X):
  vol (act e a)=vol a:=by
 rw [(a.holds.act e).vol,a.holds.vol,v.total_act e a.holds.ok,wt_iso e]
lemma act_tensor (e:X ≅ X') (f:Y ≅ Y') (a:v.Seat X) (b:v.Seat Y):
  act (e ⊗ᵢ f) (ten a b)=ten (act e a) (act f b):=by
 apply ((a.holds.ten b.holds).act _).eq ((a.holds.act e).ten (b.holds.act f))
 rw [tensorIso_hom,mat_tensor]
 exact bind_basis (v.frame e).basis (v.frame f).basis _ _
lemma act_assoc (a:v.Seat X) (b:v.Seat Y) (c:v.Seat Z):
  act (α_ X Y Z) (ten (ten a b) c)=ten a (ten b c):=by
 apply (((a.holds.ten b.holds).ten c.holds).act _).eq (a.holds.ten (b.holds.ten c.holds))
 rw [v.mat_assoc]
 exact a.holds.ok.bind_assoc b.holds.ok c.holds.ok
lemma act_braid (a:v.Seat X) (b:v.Seat Y):
  act (β_ X Y) (ten a b)=ten b a:=by
 apply ((a.holds.ten b.holds).act _).eq (b.holds.ten a.holds)
 rw [v.mat_braid]
 exact a.holds.ok.bind_swap b.holds.ok
lemma ten_zero_zero (v:Venue J K M R) (X Y:M.rig R):
  ten (0:v.Seat X) (0:v.Seat Y)=0:=
 ((v.holds_zero _).ten (v.holds_zero _)).eq (v.holds_zero _) bind_blank
lemma inf_ten (a a':v.Seat X) (b:v.Seat Y):
  ten (a⊓a') b=ten a b⊓ten a' b:=
 ((a.holds.inf a'.holds).ten b.holds).eq
  ((a.holds.ten b.holds).inf (a'.holds.ten b.holds))
  (a.holds.ok.bind_inf a'.holds.ok b.holds.ok)
lemma shift_ten (t) (a:v.Seat X) (b:v.Seat Y):
  ten (shift t a) b=shift t (ten a b):=
 ((a.holds.shift _).ten b.holds).eq ((a.holds.ten b.holds).shift _) (bind_raise ..)
lemma sup_ten (a a':v.Seat X) (b:v.Seat Y):
  ten (a⊔a') b=ten a b⊔ten a' b:=by
 have h:=(a.holds.sup a'.holds).ten b.holds
 have k:=(a.holds.ten b.holds).sup (a'.holds.ten b.holds)
 exact (k.eq_of h (k.le h (sup_le (bind_mono le_sup_left le_rfl)
  (bind_mono le_sup_right le_rfl))) (a.holds.ok.value_bind_sup a'.holds.ok b.holds.ok)).symm
lemma gap_ten (a a':v.Seat X) (b:v.Seat Y):
  gap (ten a b) (ten a' b)=gap a a':=by
 rw [(a.holds.ten b.holds).gap (a'.holds.ten b.holds),a.holds.gap a'.holds,
  v.lot_tensor,gain.bind_id a.holds.ok a'.holds.ok b.holds.ok,v.size_wt,wt_tensor]
 exact mul_div_mul_right _ _ (wt_pos _).ne'
private lemma of_gap (f:v.Seat X → v.Seat Y)
  (hg : ∀ a b,gap (f a) (f b)=gap a b)
  (hs : ∀ t a,f (shift t a)=shift t (f a)) (a b):
  dist (f a) (f b)=dist a b:=by
 change areaDist _ _=areaDist _ _
 simp only [areaDist,area,← hs,hg]
lemma dist_act (e:X ≅ Y) (a a':v.Seat X):
  dist (act e a) (act e a')=dist a a':=
 of_gap _ (fun _ _ => by simp [gap,← act_sup,vol_act]) (act_shift e) _ _
lemma dist_ten_right (a a':v.Seat X) (b:v.Seat Y):
  dist (ten a b) (ten a' b)=dist a a':=
 of_gap (ten · b) (fun _ _ => gap_ten ..) (fun _ _ => shift_ten ..) _ _
lemma dist_ten_left (a:v.Seat X) (b b':v.Seat Y):
  dist (ten a b) (ten a b')=dist b b':=by
 rw [← dist_act (β_ X Y),act_braid,act_braid,dist_ten_right]
lemma blk_zero (v:Venue J K M R) (s:SumFrame X Y Z):
  blk s (0:v.Seat X) 0=0:=
 ((v.holds_zero _).blk s (v.holds_zero _)).eq (v.holds_zero _) (v.pair_blank s)
section
variable (s:SumFrame X Y Z)
lemma blk_sup (a a':v.Seat X) (b b':v.Seat Y):
  blk s (a⊔a') (b⊔b')=blk s a b⊔blk s a' b':=
 ((a.holds.sup a'.holds).blk s (b.holds.sup b'.holds)).eq
  ((a.holds.blk s b.holds).sup (a'.holds.blk s b'.holds)) (v.pair_sup ..)
lemma blk_inf (a a':v.Seat X) (b b':v.Seat Y):
  blk s (a⊓a') (b⊓b')=blk s a b⊓blk s a' b':=
 ((a.holds.inf a'.holds).blk s (b.holds.inf b'.holds)).eq
  ((a.holds.blk s b.holds).inf (a'.holds.blk s b'.holds)) (v.pair_inf ..)
lemma blk_shift (t) (a:v.Seat X) (b:v.Seat Y):
  blk s (shift t a) (shift t b)=shift t (blk s a b):=
 ((a.holds.shift t).blk s (b.holds.shift t)).eq ((a.holds.blk s b.holds).shift t)
  (v.pair_raise ..)
lemma blk_swap (b:v.Seat Y) (a:v.Seat X):
  blk s.swap b a=blk s a b:=
 (b.holds.blk _ a.holds).eq (a.holds.blk s b.holds) (v.pair_swap ..)
lemma vol_blk (a:v.Seat X) (b:v.Seat Y):
  vol (blk s a b)=share X Y*vol a+share Y X*vol b:=by
 rw [(a.holds.blk s b.holds).vol,a.holds.vol,b.holds.vol,v.total_pair s a.holds.ok b.holds.ok]
 unfold share
 rw [add_comm (wt Y),← s.wt_eq]
 field_simp [(wt_pos _).ne']
lemma gap_blk (a a':v.Seat X) (b b':v.Seat Y):
  gap (blk s a b) (blk s a' b')=share X Y*gap a a'+share Y X*gap b b':=by
 simp only [gap,← blk_sup,vol_blk]
 ring
open MeasureTheory
lemma area_blk (a a':v.Seat X) (b b':v.Seat Y):
  area (blk s a b) (blk s a' b')=share X Y*area a a'+share Y X*area b b':=by
 simp only [area,← blk_shift,gap_blk]
 rw [integral_add ((integrable_gap ..).const_mul _) ((integrable_gap ..).const_mul _),
   integral_const_mul,integral_const_mul]
 ring
lemma dist_blk_sq (a:v.Seat X) (b:v.Seat Y) (a' b'):
  dist (blk s a b) (blk s a' b')^2=share X Y*dist a a'^2+share Y X*dist b b'^2:=by
 simp only [← (near _ _).area_sum,area_blk]
 ring
lemma act_mapIso_blk (t:SumFrame X' Y' Z') (e:X ≅ X') (f:Y ≅ Y')
  (a:v.Seat X) (b:v.Seat Y):
  act (s.mapIso t e f) (blk s a b)=blk t (act e a) (act f b):=
 ((a.holds.blk s b.holds).act _).eq ((a.holds.act e).blk t (b.holds.act f)) (v.pair_map ..)
lemma blk_ten (a:v.Seat X) (b:v.Seat Y) (c:v.Seat W):
  ten (blk s a b) c=blk (s.right W) (ten a c) (ten b c):=
 ((a.holds.blk s b.holds).ten c.holds).eq
  ((a.holds.ten c.holds).blk _ (b.holds.ten c.holds)) (v.pair_bind ..)
lemma le_upper (c:v.Seat Z):
  c≤blk s (proj s c) (proj s.swap c):=
 c.holds.le ((c.holds.proj s).blk s (c.holds.proj _)) (v.le_upper s _)
lemma upper_le (c:v.Seat Z) (a:v.Seat X):
  blk s (proj s c) (proj s.swap c)≤c⊔blk s a (proj s.swap c):=
 ((c.holds.proj s).blk s (c.holds.proj _)).le
  (c.holds.sup (a.holds.blk s (c.holds.proj _))) (v.upper_le s _ _)
lemma lower_le (c:v.Seat Z):
  blk s (restr s.swap c) (restr s c)≤c:=
 ((c.holds.restr _).blk s (c.holds.restr s)).le c.holds (v.lower_le s _)
lemma le_lower (c:v.Seat Z) (b:v.Seat Y):
  c⊓blk s (restr s.swap c) b≤blk s (restr s.swap c) (restr s c):=
 (c.holds.inf ((c.holds.restr _).blk s b.holds)).le
  ((c.holds.restr _).blk s (c.holds.restr s)) (v.le_lower s _ _)
end
lemma blk_assoc (s:SumFrame X' Z W) (l:SumFrame X Y X') (r:SumFrame Y Z Y')
  (a:v.Seat X) (b:v.Seat Y) (c:v.Seat Z):
  blk (s.assoc l r) a (blk r b c)=blk s (blk l a b) c:=
 (a.holds.blk _ (b.holds.blk r c.holds)).eq ((a.holds.blk l b.holds).blk s c.holds)
  (v.pair_assoc ..)
lemma shear_id (s:SumFrame X X Z) (h:a≤a'):
  act (s.shearIso (𝟙 X)) (blk s a a')=blk s a a':=by
 have k:=a.holds.blk s (a.holds.larger a'.holds h)
 exact (k.act _).eq k (v.shear_id s le_sup_left)
end Laws
abbrev raw (v:Venue J K M R):Raw (M.rig R) where
 pt:=v.Seat
 act:=act
 ten:=ten
 mass_eq _:=rfl
 blk:=blk
 proj:=proj
 restr:=restr
 act_refl:=Laws.act_refl
 act_trans:=Laws.act_trans
 dist_act:=Laws.dist_act
 dist_ten_left:=Laws.dist_ten_left
 dist_ten_right:=Laws.dist_ten_right
 act_tensor:=Laws.act_tensor
 act_assoc:=Laws.act_assoc
 act_braid:=Laws.act_braid
 act_zero:=Laws.act_zero v
 act_sup:=Laws.act_sup
 act_shift:=Laws.act_shift
 ten_zero_zero:=Laws.ten_zero_zero v
 sup_ten:=Laws.sup_ten
 inf_ten:=Laws.inf_ten
 shift_ten:=Laws.shift_ten
 blk_zero:=Laws.blk_zero v
 blk_sup:=Laws.blk_sup
 blk_inf:=Laws.blk_inf
 blk_shift:=Laws.blk_shift
 dist_blk_sq:=Laws.dist_blk_sq
 blk_swap:=Laws.blk_swap
 blk_assoc:=Laws.blk_assoc
 act_mapIso_blk:=Laws.act_mapIso_blk
 blk_ten:=Laws.blk_ten
 shear_id s:=Laws.shear_id s
 le_upper:=Laws.le_upper
 upper_le:=Laws.upper_le
 lower_le:=Laws.lower_le
 le_lower:=Laws.le_lower
instance:Tight (v.raw.pt X):=by change Tight (v.Seat X); infer_instance
end Venue
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat
open Mat hiding pull pull_one
open Band Plane Filter Topology MeasureTheory
open scoped Classical
variable {J K:Type} [Field K] {A B C D E F:Shape J} {m:Hub J K}
variable {g:Lot J} {e:Axis} {d:ℝ}
namespace gain
variable {x:Band m A} {y:Band m B} {z:Band m C} {w:Band m D}
lemma cols {a:Mat B A K} {c:Mat B C K}:
  gain e g (blockSum x z) (cols a c) y =
   gain e g z c y+gain e g x a (y⊔push c z):=by
 unfold gain; rw [push_cols,sup_comm (push a x),← sup_assoc]; ring
lemma rows (hx:Ready e g x) (hy:Ready e g y) (hw:Ready e g w)
  {a:Mat B A K} {b:Mat D A K} (ha:m.Limited a) (hb:m.Limited b):
  gain e g x (rows a b) (blockSum y w) =
   gain e g x b w+gain e g (x⊓pull b w) a y:=by
 rw [loss hx (hy.blocks hw) (ha.rows hb),loss hx hw hb,
  loss (hx.inf_pull hw hb) hy ha,pull_rows,inf_comm (pull a y),← inf_assoc]
 ring
lemma into (hx:Ready e g x) (hy:Ready e g y)
  {i:Mat B C K} (hz:Ready e g (pull i y)) (hi:m.Limited i)
  {a:Mat C A K} (ha:m.Limited a):
  gain e g x a (pull i y)=gain e g x ((Mat.mm i a)) y:=by
 rw [loss hx hz ha,loss hx hy (hi.mm ha),pull_pull]
lemma out {p:Mat C A K} {a:Mat B C K}:
  gain e g (push p x) a y=gain e g x ((Mat.mm a p)) y:=by
 rw [gain,gain,push_push]
lemma block (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z) (hw:Ready e g w)
  {a:Mat B A K} {b:Mat D A K} {c:Mat B C K}
  (ha:m.Limited a) (hb:m.Limited b) (hc:m.Limited c):
  gain e g (blockSum x z) (block a c b 0) (blockSum y w)
   - gain e g x b w-gain e g z c y =
   gain e g (x⊓pull b w) a (y⊔push c z):=by
 rw [show Mat.block a c b (0:Mat D C K) =
   Mat.cols (Mat.rows a b) ((Mat.mm (inl B D K) c)) by
    apply ext_rows <;> apply ext_cols <;> simp,cols]
 rw [← into hz (hy.blocks hw) (by simpa) (m.limited_inl B D) hc,inl_blockSum]
 rw [← push_push,show blockSum y w⊔push (inl _ _ K) (push c z)
  = blockSum (y⊔push c z) w by simp only [blockSum,push_sup];ac_rfl]
 rw [rows hx (hy.sup_push hz hc) hw ha hb]
 ring
lemma neg {a:Mat B A K}:
  gain e g x (-a) y=gain e g x a y:=by simp [gain]
end gain
variable {x:Band m A} {y:Band m B} {z:Band m C} {w:Band m D}
variable {a:Mat B A K} {b:Mat C B K}
namespace earnings
lemma neg:
  earnings e g d x (-a) y=earnings e g d x a y:=by
 simp only [earnings,curve,gain.neg]
lemma cash (hx:Ready e g x) (t:ℝ):
  earnings e g d x (m.cash t•a) y=Real.exp (t/d)*earnings e g d x a y:=by
 rw [← raised hx]
 simp only [earnings,curve,gain.cash,hx.raise_raise,add_comm t]
lemma unit (hx:Ready e g x) (hd:0<d):
  earnings e g d x 1 x=g.size m A:=by
 conv_rhs => rw [← one_mul (g.size m A), ← Real.exp_zero, ← zero_div d, ← kernel_mgf hd]
 rw [earnings, ← integral_mul_const]
 refine integral_congr_ae (.of_forall fun s => ?_)
 simp only [curve,gain.one,zero_sub,neg_neg,mul_assoc]
 rcases le_total 0 s with h|h
 · rw [posPart_of_nonneg h,
    sup_eq_right.mpr (hx.raise_zero.ge.trans (hx.raise_le h)),hx.value_raise,add_sub_cancel_left]
 · rw [posPart_of_nonpos h,
    sup_eq_left.mpr ((hx.raise_le h).trans_eq hx.raise_zero),sub_self,zero_mul]
lemma add (hx:Ready e g x) (hy:Ready e g y)
  {c:Mat B A K} (ha:m.Limited a) (hc:m.Limited c) (hd:0<d):
  earnings e g d x (a+c) y≤earnings e g d x a y+earnings e g d x c y:=by
 unfold earnings
 have ia:=curve.integrable hx hy ha hd
 have ic:=curve.integrable hx hy hc hd
 rw [← integral_add ia ic]
 refine integral_mono (curve.integrable hx hy (ha.add hc) hd) (ia.add ic) fun s => ?_
 rw [← mul_add]
 exact mul_le_mul_of_nonneg_left (gain.add (hx.raise s) hy ha hc) (kernel_nonneg ..)
lemma tendsto (hx:Ready e g x) (hy:Ready e g y)
  {c:Mat B A K} (ha:m.Limited a) (hc:m.Limited c) (hd:0<d):
  Tendsto (fun t => earnings e g d x (a+m.cash t•c) y) atBot
   (𝓝 (earnings e g d x a y)):=by
 have h:Tendsto (fun t => earnings e g d x (m.cash t•c) y) atBot (𝓝 0):=by
  simp_rw [cash hx]
  simpa using (Real.tendsto_exp_atBot.comp
   (tendsto_id.atBot_div_const hd)).mul_const (earnings e g d x c y)
 rw [tendsto_iff_norm_sub_tendsto_zero]
 refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h
 rw [Real.norm_eq_abs,abs_sub_le_iff]
 refine ⟨(sub_le_iff_le_add'.mpr (add hx hy ha (hc.cash t) hd)),sub_le_iff_le_add'.mpr ?_⟩
 simpa [neg] using add hx hy (ha.add (hc.cash t)) (hc.cash t).neg hd
lemma pre (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z)
  (ha:m.Limited a) (hb:m.Limited b)
  (h:gain e g x a y=0) (hd:0<d):
  earnings e g d x ((Mat.mm b a)) z≤earnings e g d y b z:=by
 refine integral_mono (curve.integrable hx hz (hb.mm ha) hd)
  (curve.integrable hy hz hb hd) fun s => mul_le_mul_of_nonneg_left ?_ (kernel_nonneg ..)
 apply (gain.mm (hx.raise s) (hy.raise s) hz ha hb).trans_eq
 rw [gain.raised _ hx hy ha,h,zero_add,curve]
lemma post (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z)
  (ha:m.Limited a) (hb:m.Limited b)
  (h:gain e g y b z=0) (hd:0<d):
  earnings e g d x ((Mat.mm b a)) z≤earnings e g d x a y:=by
 refine integral_mono (curve.integrable hx hz (hb.mm ha) hd)
  (curve.integrable hx hy ha hd) fun s => mul_le_mul_of_nonneg_left ?_ (kernel_nonneg ..)
 apply (gain.mm (hx.raise s) hy hz ha hb).trans_eq
 rw [h,add_zero,curve]
lemma via (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z)
  (ha:m.Limited a) (hb:m.Limited b) (hxy:push a x≤y)
  {r:ℝ} (hyz:push b (raise r y)≤z) (hd:0<d):
  earnings e g d x ((Mat.mm b a)) z≤Real.exp (-r/d)*g.size m B:=by
 apply (pre hx hy hz ha hb (gain.vanishes hxy) hd).trans
 have:=post hy (hy.raise r) hz (m.limited_one _) hb (gain.vanishes hyz) hd
 rw [mm_one] at this
 apply this.trans_eq
 rw [← unit (hy.raise r) hd, ← raised (hy.raise r),hy.raise_raise,
  neg_add_cancel,hy.raise_zero]
end earnings
def Covered (x:Band m A) (a:Mat B A K) (y:Band m B)
  (z:Band m C) (c:Mat D C K) (w:Band m D):Prop:=
 ∃ i p,m.Limited i∧m.Limited p ∧
  push i x≤z∧push p w≤y∧a=(Mat.mm p (Mat.mm c i))
namespace Covered
variable {c:Mat D C K} {u:Band m E} {v:Band m F}
lemma le (h:Covered x a y z c w)
  (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z) (hw:Ready e g w)
  (hc:m.Limited c) (hd:0<d):
  earnings e g d x a y≤earnings e g d z c w:=by
 obtain ⟨_,_,hi,hp,hx',hy',rfl⟩:=h
 exact (earnings.post hx hw hy (hc.mm hi) hp (gain.vanishes hy') hd).trans
  (earnings.pre hx hz hw hi hc (gain.vanishes hx') hd)
lemma tensor (h:Covered x a y z c w) (b:Mat F E K):
  Covered (bind x u) ((Mat.kron a b)) (bind y v) (bind z u) ((Mat.kron c b)) (bind w v):=by
 obtain ⟨_,_,hi,hp,hx,hy,rfl⟩:=h
 exact ⟨_,_,hi.kron (m.limited_one _),hp.kron (m.limited_one _),
  (bind_push_L hi x u).trans (bind_mono hx le_rfl),
  (bind_push_L hp w v).trans (bind_mono hy le_rfl),by rw [kron_mm,kron_mm,mm_one,one_mm]⟩
lemma square (hx:Ready e g x) (hy:Ready e g y) (ha:m.Limited a):
  ∃ C,g.Whole C ∧ ∃ (z:Band m C),Ready e g z ∧ ∃ (c:Mat C C K),m.Limited c ∧
   (Mat.mm c c)=0∧Covered x a y z c z∧Covered z c z x a y:=by
 obtain ⟨F,hF⟩:=(hx.blocks hy).fits.pad
 have hi:=(m.limited_inl (A+B) F).mm (m.limited_inl A B)
 have hj:=(m.limited_inl (A+B) F).mm (m.limited_inr A B)
 have hp:=(m.limited_fst A B).mm (m.limited_fst (A+B) F)
 have hq:=(m.limited_snd A B).mm (m.limited_fst (A+B) F)
 refine ⟨_,hF,_,(hx.blocks hy).blocks (Ready.origin hF.fits.right),
  _,hj.mm (ha.mm hp), ?_,⟨_,_,hi,hq, ?_, ?_, ?_⟩,⟨_,_,hp,hj, ?_, ?_,rfl⟩⟩
 · simp
 · rw [push_le, ← pull_pull,inl_blockSum,inl_blockSum]
 · rw [← push_push,fst_blockSum,snd_blockSum]
 · simp
 · rw [← push_push,fst_blockSum,fst_blockSum]
 · rw [push_le, ← pull_pull,inl_blockSum,inr_blockSum]
end Covered
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
open scoped CompactlySupported
lemma extension {X ι:Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {l:Filter ι} [l.NeBot]
  {μ:ι → Measure X} {c:ℝ≥0∞} (hc:c≠⊤) (hm : ∀ i,μ i univ=c):
  ∃ π:Measure X, ∀ s,IsCompact s → IsClopen s → ∀ b,(∀ᶠ i in l,μ i s=b) → π s=b:=by
 have hi (i):IsFiniteMeasure (μ i):=⟨by rw [hm]; exact hc.lt_top⟩
 let u:=Ultrafilter.of l
 have hex (f:C_c(X,ℝ)) : ∃ r,Tendsto (fun i => ∫ x,f x ∂μ i) u (𝓝 r):=by
  obtain ⟨M,hM⟩:=f.hasCompactSupport.exists_bound_of_continuous f.continuous
  obtain ⟨r,_,hr⟩:=(isCompact_closedBall 0 (M*c.toReal)).ultrafilter_le_nhds'
   (u.map (fun i => ∫ x,f x ∂μ i)) (show ∀ᶠ i in u, ∫ x,f x ∂μ i∈_ from
    Eventually.of_forall fun i => by
     rw [Metric.mem_closedBall,dist_zero_right, ← hm i]
     exact norm_integral_le_of_norm_le_const (.of_forall hM))
  exact ⟨r,hr⟩
 choose a ha using hex
 let b:C_c(X,ℝ) →ₗ[ℝ] ℝ:={
  toFun:=a
  map_add':=fun f g => tendsto_nhds_unique (ha _) (by
   simp only [CompactlySupportedContinuousMap.coe_add,Pi.add_apply,
    integral_add f.integrable g.integrable]
   exact (ha f).add (ha g))
  map_smul':=fun r f => tendsto_nhds_unique (ha _) (by
   simp only [CompactlySupportedContinuousMap.coe_smul,Pi.smul_apply,integral_smul]
   exact (ha f).const_smul _)
 }
 let P:C_c(X,ℝ) →ₚ[ℝ] ℝ := .mk₀ b (fun f hf =>
  ge_of_tendsto (ha f) (.of_forall fun _ => integral_nonneg hf))
 refine ⟨RealRMK.rieszMeasure P, ?_⟩
 intro s hs hso d hd
 let f:C_c(X,ℝ):=⟨⟨s.indicator fun _ => 1,hso.continuous_indicator continuous_const⟩,
  .of_support_subset_isCompact hs support_indicator_subset⟩
 have eq (ν:Measure X) : ∫ x,f x ∂ν=(ν s).toReal:=by
  simp [f,integral_indicator hso.isClosed.measurableSet,Measure.real]
 obtain ⟨i,hi⟩:=hd.exists
 rw [← ENNReal.toReal_eq_toReal_iff' (hs.measure_ne_top) (hi ▸ measure_ne_top _ _),
  ← eq,RealRMK.integral_rieszMeasure]
 refine tendsto_nhds_unique (ha f) (tendsto_const_nhds.congr' ?_)
 filter_upwards [hd.filter_mono (Ultrafilter.of_le l)] with i hi
 rw [eq,hi]
end CurveBSD.BSD.P2.Wild.Casting
end
namespace CurveBSD.BSD.H.Approx
open H2 P2 P2.Gauss
variable {d:Type}
structure Experiment (d:Type) where
 a:ℕ
 b:ℕ
 m:ℕ
 F:Gauss.Format (Gauss.Point d) (Fin m)
 D:Fin m → Matrix (Fin b) (Fin a) ℤ
 W:Matrix (Fin b) (Fin a) ℤ
 t:Fin m → ℤ
namespace Experiment
variable (E:Experiment d)
def s (x:Fin E.m×Fin E.a×Fin E.b):ℤ:=
 E.D x.1 x.2.2 x.2.1+E.t x.1*E.W x.2.2 x.2.1
def price (p:SVal d):ℝ:=p E.F (fun i => ↑(E.t i))
def budget (p:SVal d):ℝ:=
 p (E.F.prod (ends (Fin E.a) (Fin E.b))) (fun x => ↑(E.s x))
def rate (p:SVal d) (w M:ℝ):=
 (E.budget p^w⁻¹+E.m*(Real.exp (-M)*E.b)^w⁻¹)^w/E.price p+Real.exp (-M)*E.b
def law (k r:ℝ):Law where
 a:=E.a
 b:=E.b
 m:=E.m
 M:=E.D
 W:=E.W
 k:=k
 c:=r*(1-k)
end Experiment
def divisionLaw (n:ℕ):Law where
 a:=1
 b:=1
 m:=1
 M _:=Matrix.of (fun _ _ => ↑n)
 W:=Matrix.of (fun _ _ => 1)
 k:=0
 c:=0
open scoped Classical in
def tagWidth (p:SVal d) (T:Finset (Gauss.Point d)):=
 Real.log (p (Gauss.Format.pi (fun x:T => (x:Gauss.Point d)))
  (fun a:T → Bool => if ∃ i,a=fun _ => i then 1 else 0))/Real.log 2
def Heats (p:SVal d) (l:Set Law):Prop:=
 ∀ T:Finset (Gauss.Point d),0∈T → e∈T → 1≤tagWidth p T ∧
  ∀ E:Experiment d,E.s≠0 → E.t≠0 → E.F.On T →
   ∀ M≥(1:ℝ),E.law (1-M⁻¹) (E.rate p (tagWidth p T) M)∈l
structure Warm (l:Set Law):Prop where
 division (n:ℕ):0<n → divisionLaw n∈l
 choice (d:Type) [Fintype d] [Nonempty d]:
  ∃ p:SVal d,Geometric p∧Geometric (reversed p)∧Heats p l
lemma Warm.mono {l l':Set Law} (h:Warm l) (s:l⊆l'):Warm l' where
 division n hn:=s (h.division n hn)
 choice d _ _:=by
  obtain ⟨p,f,g,t⟩:=h.choice d
  exact ⟨p,f,g,fun T h0 h1 =>
   ⟨(t T h0 h1).1,fun E hs ht hf M hm => s ((t T h0 h1).2 E hs ht hf M hm)⟩⟩
end CurveBSD.BSD.H.Approx
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Real Filter Finset MeasureTheory
namespace Moments
variable {ι:Type} [Fintype ι]
lemma refresh [DecidableEq ι] (μ:Measure ℝ) [IsProbabilityMeasure μ] (i:ι):
  MeasurePreserving (fun p ↦ Function.update p.1 i p.2)
   ((Measure.pi (fun _:ι ↦ μ)).prod μ) (Measure.pi (fun _:ι ↦ μ)):=by
 have hm:Measurable (fun p:(ι → ℝ)×ℝ ↦ Function.update p.1 i p.2):=by
  fun_prop
 refine ⟨hm,(Measure.pi_eq fun s hs ↦ ?_).symm⟩
 rw [Measure.map_apply hm (.univ_pi hs)]
 let t:=Function.update s i Set.univ
 have e:(fun p:(ι → ℝ)×ℝ ↦ Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
   = Set.univ.pi t ×ˢ s i:=by
  ext p
  simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_,by simpa using h i⟩
    by_cases hj:j=i
    · simp [hj,t]
    · simpa [t,Function.update_of_ne hj] using h j
  · rintro ⟨h,k⟩ j
    by_cases hj:j=i
    · simpa [hj]
    · simpa [t,Function.update_of_ne hj] using h j
 rw [e,Measure.prod_prod,Measure.pi_pi,
  ← prod_erase_mul _ _ (mem_univ i),show t i=Set.univ from Function.update_self ..,
  measure_univ,mul_one]
 conv_rhs => rw [← prod_erase_mul _ _ (mem_univ i)]
 congr 1
 exact prod_congr rfl fun j hj ↦ by simp [t,Function.update_of_ne (mem_erase.mp hj).1]
lemma refresh_cube [DecidableEq ι] (i:ι) (f:(ι → ℝ) → ℝ) (hc:Continuous f):
  (∫ x in Set.Icc 0 1,f x) =
   ∫ x in Set.Icc 0 1, ∫ t in Set.Icc (0:ℝ) 1,f (Function.update x i t):=by
 let μ:=volume.restrict (Set.Icc (0:ℝ) 1)
 let ν:=volume.restrict (Set.Icc (0:ι → ℝ) 1)
 have:IsProbabilityMeasure μ:=⟨by simp [μ]⟩
 have h:MeasurePreserving (fun p ↦ Function.update p.1 i p.2) (ν.prod μ) ν:=by
  have e:ν=Measure.pi (fun _ ↦ μ):=by
   unfold ν
   rw [← Set.pi_univ_Icc]
   exact Measure.restrict_pi_pi _ _
  rw [e]
  exact refresh μ i
 calc
  (∫ x,f x ∂ν) = ∫ p,f (Function.update p.1 i p.2) ∂ν.prod μ:=by
   conv_lhs => rw [← h.map_eq]
   exact integral_map h.measurable.aemeasurable hc.aestronglyMeasurable
  _=_:=integral_prod _ ((h.integrable_comp hc.aestronglyMeasurable).mpr
   (hc.continuousOn.integrableOn_compact isCompact_Icc))
private lemma segment {a k:ℝ} (hk:1≤k) (ha:a≤1) {n:ℕ} (hn:0<n):
  (∫ t in Set.Icc (0:ℝ) 1,(max 0 (a-k*t))^n) =
  (max 0 a)^(n+1)/((n+1:ℝ)*k):=by
 have kpos:0<k:=zero_lt_one.trans_le hk
 rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
 have vanish (u:ℝ) (hu:a/k≤u) (hu':u≤1):
   (∫ t in u..1,(max 0 (a-k*t))^n)=0:=by
  calc
   _ = ∫ _t in u..1,(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu'] at ht
    have:=(div_le_iff₀ kpos).mp (hu.trans ht.1)
    dsimp
    rw [max_eq_left (by linarith),zero_pow hn.ne']
   _=0:=intervalIntegral.integral_zero
 rcases le_total a 0 with h|h
 · rw [vanish 0 ((div_nonpos_of_nonpos_of_nonneg h kpos.le)) zero_le_one,max_eq_left h]
   simp
 rw [max_eq_right h]
 have hk0:0≤a/k:=div_nonneg h kpos.le
 have hk1:a/k≤1:=(div_le_one kpos).mpr (ha.trans hk)
 have cont:Continuous (fun t ↦ (max 0 (a-k*t))^n):=by fun_prop
 rw [← intervalIntegral.integral_add_adjacent_intervals
   (cont.intervalIntegrable 0 (a/k)) (cont.intervalIntegrable _ _),vanish _ le_rfl hk1,add_zero]
 let F (t:ℝ) := -((a-k*t)^(n+1))/((n+1:ℝ)*k)
 calc
  _=F (a/k)-F 0:=by
   apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (cont.intervalIntegrable _ _)
   intro t ht
   rw [Set.uIcc_of_le hk0] at ht
   have tp:=(le_div_iff₀ kpos).mp ht.2
   rw [max_eq_right (by linarith)]
   have d:HasDerivAt (fun t ↦ a-k*t) (-k) t:=by
    simpa using ((hasDerivAt_id' t).const_mul k).const_sub a
   convert! ((d.pow (n+1)).neg.div_const ((n+1:ℝ)*k)) using 1
   simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
   field_simp
  _=_:=by simp [F,mul_div_cancel₀ a kpos.ne',neg_div]
lemma simplex_power (k:ι → ℝ) (hk : ∀ i,1≤k i) (s:Finset ι) (n:ℕ) (hn:0<n):
  (∫ x in Set.Icc (0:ι → ℝ) 1,(max 0 (1-∑ i∈s,k i*x i))^n) =
   (∏ i∈s,(k i)⁻¹)*(n.factorial:ℝ)/(s.card+n).factorial:=by
 classical
 induction s using Finset.induction_on generalizing n with
 | empty =>
   have:(n.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos n).ne'
   simp [Measure.real,Real.volume_Icc_pi,this]
 | @insert i s hi ih =>
   rw [refresh_cube i _ (by fun_prop)]
   let a (x:ι → ℝ):=1-∑ j∈s,k j*x j
   have a_le x (hx:x∈Set.Icc 0 1):a x≤1:=
    sub_le_self _ (sum_nonneg fun j _ ↦ mul_nonneg (zero_le_one.trans (hk j)) (hx.1 j))
   have eq x t:1 - ∑ j∈insert i s,k j*Function.update x i t j=a x-k i*t:=by
    unfold a
    rw [sum_insert hi,Function.update_self,add_comm, ← sub_sub]
    congr 2
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j≠i by rintro rfl; contradiction)]
   simp_rw [eq]
   calc
    _ = ∫ x in Set.Icc 0 1,(max 0 (a x))^(n+1)/((n+1:ℝ)*k i):=
     setIntegral_congr_fun measurableSet_Icc fun x hx ↦ segment (hk i) (a_le x hx) hn
    _=_:=by
     unfold a
     rw [integral_div,ih _ (Nat.succ_pos n),Nat.factorial_succ,
      card_insert_of_notMem hi,prod_insert hi,
      show s.card+1+n=s.card+(n+1) by omega]
     push_cast
     have:0<k i:=zero_lt_one.trans_le (hk i)
     field_simp
end Moments
open P2 SharedCat Primary
variable {ι:Type} [Fintype ι]
lemma positiveMoment_congr (μ ν:Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (h : ∀ t,0≤t → μ.real (Set.Ioi t)=ν.real (Set.Ioi t))
  (n:ℕ) (hn:0<n):
  ∫ x,(max 0 x)^n ∂μ = ∫ x,(max 0 x)^n ∂ν:=by
 have h' t ht:=(ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  (h t ht)
 have e:μ.restrict (Set.Ioi 0)=ν.restrict (Set.Ioi 0):=by
  apply Measure.ext_of_Iic
  intro t
  rw [← Set.compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
   measure_compl measurableSet_Ioi (measure_ne_top _ _),
   Measure.restrict_apply_univ,Measure.restrict_apply_univ,
   Measure.restrict_apply measurableSet_Ioi,Measure.restrict_apply measurableSet_Ioi,
   Set.Ioi_inter_Ioi,h' _ le_rfl,h' _ (le_max_right _ _)]
 have half (ρ:Measure ℝ):
   ∫ x in Set.Ioi 0,(max 0 x)^n ∂ρ = ∫ x,(max 0 x)^n ∂ρ:=by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  rcases lt_or_ge 0 x with hx|hx
  · simp [hx]
  · rw [Set.indicator_of_notMem (show x∉Set.Ioi 0 from not_lt.mpr hx),
     max_eq_left hx,zero_pow hn.ne']
 rw [← half μ,e,half]
lemma simplexValue_moment (k:ι → ℝ) (hk : ∀ i,1≤k i) (n:ℕ) (hn:0<n):
  (∫ x in Set.Icc (0:P2.Primary.Axis ι → ℝ) 1,(max 0 (simplexValue k x))^n) =
   (∏ i,(k i)⁻¹)*n.factorial/(Nat.card ι+1+n).factorial:=by
 let w:P2.Primary.Axis ι → ℝ:=WithBot.recBotCoe 1 k
 have e x:simplexValue k x=1 - ∑ i,w i*x i:=by
  rw [sum_axis]; simp [w,simplexValue,sub_sub]
 simp_rw [e]
 rw [Moments.simplex_power w _ _ n hn,card_univ,prod_axis]
 · have card:Fintype.card (P2.Primary.Axis ι)=Nat.card ι+1:=by
    change Fintype.card (Option ι)=_
    simp [Nat.card_eq_fintype_card]
   simp [card,w]
 · intro i
   induction i using WithBot.recBotCoe
   · exact le_rfl
   · exact hk _
variable {I:P2.Primary.Ink ι}
 {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 {W:ℝ} {g:P2.Primary.Layout I X}
lemma simplex_moment (hg:g.Good W) {a:Blob I} (hb:a.B.μ≤W)
  (hk : ∀ i,1≤a.k i) (n:ℕ) (hn:0<n):
  (∫ x,x^n ∂(g.simplex a).law) =
   size (g.pad a.tint a.B) *
    ((∏ i,(a.k i)⁻¹)*n.factorial/(Nat.card ι+1+n).factorial):=by
 have ha:a.OK W:=⟨hb,fun i ↦ zero_le_one.trans (hk i)⟩
 let c:NNReal:=⟨size (g.pad a.tint a.B),size_nonneg _⟩
 let μ:=volume.restrict (Set.Icc (0:P2.Primary.Axis ι → ℝ) 1)
 have:IsProbabilityMeasure μ:=⟨by simp [μ,Real.volume_Icc_pi]⟩
 have tail t (ht:0≤t):(g.simplex a).law.real (Set.Ioi t) =
   (c•μ.map (simplexValue a.k)).real (Set.Ioi t):=by
  rw [Score.law_Ioi,hg.simplex_strict_size ha ht,Measure.real,Measure.smul_apply,
   Measure.map_apply (continuous_simplexValue _).measurable measurableSet_Ioi]
  unfold μ
  rw [Measure.restrict_apply' measurableSet_Icc,Set.inter_comm,
   ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]
  rfl
 calc
  _ = ∫ x,(max 0 x)^n ∂(g.simplex a).law:=by
   apply integral_congr_ae
   filter_upwards [((g.simplex a).const_le_iff_ae 0).mp (g.simplex_nonneg a)] with x hx
   rw [max_eq_right hx]
  _ = ∫ x,(max 0 x)^n ∂(c•μ.map (simplexValue a.k)):=
   positiveMoment_congr _ _ tail n hn
  _=_:=by
   unfold μ
   rw [integral_smul_nnreal_measure,integral_map (continuous_simplexValue a.k).aemeasurable (by fun_prop),
    simplexValue_moment _ hk n hn]
   rfl
lemma simplex_inner_self (hg:g.Good W) {a:Blob I} (hb:a.B.μ≤W)
  (hk : ∀ i,1≤a.k i):
  (g.simplex a).inner (g.simplex a) =
   size (g.pad a.tint a.B) *
    ((∏ i,(a.k i)⁻¹)*2/(Nat.card ι+1+2).factorial):=by
 rw [Score.inner_self,simplex_moment hg hb hk 2 (by decide)]
 norm_num
variable {r:Round ι}
structure Stage.Shape (s:Stage r) (a:Blob I):Prop where
 height:a.B.h=s.h
 len:a.B.len=s.ℓ
 tint:I.frac a.tint=r.tint
 slope:a.k=fun i:ι ↦ (s.v i)⁻¹
namespace Stage.Shape
variable {s:Stage r} {a:Blob I} (ha:s.Shape a)
include ha
lemma usable (hr:r.Ok):a.B.μ≤r.W:=by
 rw [FreqBox.μ,ha.height,ha.len]
 linarith only [hr.h_mul s,hr.W_pos]
lemma one_le (hr:r.Ok) (i):1≤a.k i:=by
 rw [ha.slope]
 apply (one_le_inv₀ (hr.v_pos s i)).mpr
 exact (hr.v_le s i).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)
lemma ok (hr:r.Ok):a.OK r.W:=
 ⟨ha.usable hr,fun i ↦ zero_le_one.trans (ha.one_le hr i)⟩
variable (hr:r.Ok) (hg:g.Good r.W)
include hr hg
omit [CompleteSpace X] in
lemma volume:
  size (g.pad a.tint a.B)*(∏ i,(a.k i)⁻¹) =
   size (⊤:X)*s.V:=by
 rw [hg.pad_size _ (ha.usable hr),ha.tint,ha.slope,FreqBox.μ,
  ha.height,ha.len,Round.Ok.V_eq,s.v_bot]
 simp only [inv_inv]
 ring
lemma trace:(g.simplex a).trace=size (⊤:X)*s.m:=by
 have h:=simplex_moment hg (ha.usable hr) (ha.one_le hr) 1 (by decide)
 simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one] at h
 rw [Score.trace,h, ← mul_div_assoc,ha.volume hr hg,Stage.m,Round.D,mul_div_assoc]
lemma inner_self:
  (g.simplex a).inner (g.simplex a)=size (⊤:X)*s.σ^2:=by
 rw [simplex_inner_self hg (ha.usable hr) (ha.one_le hr), ← mul_div_assoc,
  ← mul_assoc,ha.volume hr hg,hr.σ_sq,Stage.m]
 change _/((r.D+1+1).factorial:ℝ)=_
 rw [Nat.factorial_succ]
 push_cast
 rw [show (r.D:ℝ)+1+1=r.D+2 by ring]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
end Stage.Shape
lemma simplex_L2 (g:P2.Primary.Layout I X) (a):(g.simplex a).L2:=
 Score.Bounded.l2 ⟨0,1,g.simplex_nonneg a,g.simplex_le_one a⟩
lemma simplex_inner_integral (g:P2.Primary.Layout I X) (a b):
  (g.simplex a).inner (g.simplex b) =
   ∫ v in Set.Ioc (0:ℝ) 1, ∫ u in Set.Ioc (0:ℝ) 1,
    size ((g.simplex a).level u⊓(g.simplex b).level v):=by
 rw [Score.inner_interval (simplex_L2 g a) zero_le_one (g.simplex_nonneg b) (g.simplex_le_one b),
  intervalIntegral.integral_of_le zero_le_one,zero_mul,zero_add]
 simp_rw [Score.deg_interval zero_le_one (g.simplex_nonneg a) (g.simplex_le_one a),
  intervalIntegral.integral_of_le zero_le_one,zero_mul,zero_add]
lemma band_inter (hg:g.Good W) (B:FreqBox) (hu:B.μ≤W)
  (a:Blob I) (k:0≤a.k) (b c:FreqBox)
  (ha:a.B≤B) (hb:b≤B) (hc:c≤B)
  (bh:b.h=a.B.h) (ch:c.h=a.B.h)
  (meet:a.B.band∩b.band=c.band):
  (g.simplex a).inner (g.simplex {a with B:=b}) =
   (g.simplex {a with B:=c}).inner (g.simplex {a with B:=c}):=by
 rw [simplex_inner_integral,simplex_inner_integral]
 apply setIntegral_congr_fun measurableSet_Ioc
 intro v hv
 apply setIntegral_congr_fun measurableSet_Ioc
 intro u hu'
 let C:=Chart.plain hg hu a.tint a.paint
 let d:ι → Bool:=fun _ ↦ false
 have ra:=C.R_level (a:=a) k ha rfl d rfl hu'.1
 have rb:=C.R_level (a:={a with B:=b}) k hb rfl d rfl hv.1
 have rc (t:ℝ) (ht:0<t):=C.R_level (a:={a with B:=c}) k hc rfl d rfl ht
 dsimp only
 congr 1
 apply (ra.inf rb).eq ((rc u hu'.1).inf (rc v hv.1))
 apply Eventually.of_forall
 intro p
 change (u≤Chart.score B a.B d a.k p∧v≤Chart.score B b d a.k p) ↔
  (u≤Chart.score B c d a.k p∧v≤Chart.score B c d a.k p)
 have test (J:FreqBox) (hJ:J.h=a.B.h) {t:ℝ} (ht:0<t):
   t≤Chart.score B J d a.k p ↔
    Chart.band B p ∈ J.band ∧ t ≤ simplexValue a.k (Chart.ages B a.B d p) := by
  have age:Chart.ages B J d p=Chart.ages B a.B d p:=by
   unfold Chart.ages; rw [hJ]
  by_cases hp:Chart.band B p∈J.band <;> simp [Chart.score,hp,age,not_le.mpr ht]
 rw [test a.B rfl hu'.1,test b bh hv.1,test c ch hu'.1,test c ch hv.1, ← meet,Set.mem_inter_iff]
 tauto
namespace Stage.Shape
variable {s:Stage r} {a b:Blob I} (ha:s.Shape a)
include ha
private lemma overlap_sorted (hb:s.Shape b) (hr:r.Ok) (hg:g.Good r.W)
  (ht:a.tint=b.tint) (hp:a.paint=b.paint)
  (hab:a.B.x≤b.B.x) (hd:b.B.x-a.B.x<s.ℓ):
  (g.simplex a).inner (g.simplex b) =
   size (⊤:X)*s.σ^2*(1-(b.B.x-a.B.x)/s.ℓ):=by
 have ax:a.B.y-a.B.x=s.ℓ:=ha.len
 have bx:b.B.y-b.B.x=s.ℓ:=hb.len
 have hh:=hb.height.trans ha.height.symm
 have hy:a.B.y≤b.B.y:=by linarith only [hab,ax,bx]
 have len:b.B.y-a.B.x≤2*s.ℓ:=by linarith only [bx,hd]
 have span:b.B.y-a.B.x≤0.54:=by linarith only [len,hr.ℓ_small s]
 let B:FreqBox:=⟨a.B.x,b.B.y,a.B.h,a.B.xy.trans_le hy,span,a.B.pos⟩
 let c:FreqBox:=⟨b.B.x,a.B.y,a.B.h,by linarith only [hd,ax],
  (sub_le_sub hy hab).trans span,a.B.pos⟩
 have hu:B.μ≤r.W:=by
  change a.B.h*_≤_
  rw [ha.height]
  exact (mul_le_mul_of_nonneg_left len s.h_pos.le).trans (hr.h_mul s)
 have aB:a.B≤B:=⟨FreqBox.band_subset.mpr ⟨le_rfl,hy⟩,le_rfl⟩
 have bB:b.B≤B:=⟨FreqBox.band_subset.mpr ⟨hab,le_rfl⟩,hh.le⟩
 have cB:c≤B:=⟨FreqBox.band_subset.mpr ⟨hab,hy⟩,le_rfl⟩
 have meet:a.B.band∩b.B.band=c.band:=by
  rw [FreqBox.band,FreqBox.band,Set.Ico_inter_Ico,max_eq_right hab,min_eq_left hy]; rfl
 have uc:=(FreqBox.μ_mono cB).trans hu
 have eb:b={a with B:=b.B}:=
  Blob.ext rfl ht.symm hp.symm (hb.slope.trans ha.slope.symm)
 have len_c:c.len=a.B.len*(1-(b.B.x-a.B.x)/s.ℓ):=by
  rw [ha.len,mul_sub,mul_div_cancel₀ _ s.ℓ_pos.ne']
  unfold FreqBox.len
  dsimp [c]; linear_combination ax
 conv_lhs => rw [eb]
 rw [band_inter hg B hu a (ha.ok hr).nn b.B c aB bB cB hh rfl meet,
  ← ha.inner_self hr hg,
  simplex_inner_self hg (a:={a with B:=c}) uc (ha.one_le hr),
  simplex_inner_self hg (ha.usable hr) (ha.one_le hr)]
 dsimp only
 rw [hg.pad_size _ uc,hg.pad_size _ (ha.usable hr),
  FreqBox.μ,FreqBox.μ,len_c,show c.h=a.B.h from rfl]
 ring
lemma overlap (hb:s.Shape b) (hr:r.Ok) (hg:g.Good r.W)
  (ht:a.tint=b.tint) (hp:a.paint=b.paint)
  (hd : |a.B.x-b.B.x| < s.ℓ):
  (g.simplex a).inner (g.simplex b) =
   size (⊤:X)*s.σ^2*(1 - |a.B.x-b.B.x| / s.ℓ):=by
 rcases le_total a.B.x b.B.x with h|h
 · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hd ⊢
   exact ha.overlap_sorted hb hr hg ht hp h hd
 · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd ⊢
   rw [Score.inner_comm]
   exact hb.overlap_sorted ha hr hg ht.symm hp.symm h hd
end Stage.Shape
end CurveBSD.BSD.H.Restrict
end
section
open Filter
namespace CurveBSD.BSD.H.Restrict.Move
open Real MeasureTheory SharedCat P2 Primary
namespace Box
variable {ι:Type} [Fintype ι]
def uniform:Measure ℝ:=volume.restrict (.Icc 0 1)
instance:IsProbabilityMeasure uniform:=by
 constructor; simp [uniform]
open Set Function
def law:Measure (ι → ℝ):=Measure.pi (fun _ => uniform)
instance:IsProbabilityMeasure (law (ι:=ι)):=by unfold law; infer_instance
lemma refresh [DecidableEq ι] (i:ι):
  MeasurePreserving (fun p => update p.2 i p.1) (uniform.prod law) law:=by
 exact (Moments.refresh uniform i).comp Measure.measurePreserving_swap
variable (S:Finset ι) (d:ι → ℝ)
def region (t:ℝ):Set (ι → ℝ):={y | t + ∑ i∈S,d i*y i<1}
omit [Fintype ι] in
lemma measurable_region (t):MeasurableSet (region S d t):=
 measurableSet_lt (by fun_prop) measurable_const
def vol (t:ℝ):ℝ:=law.real (region S d t)
lemma anti:Antitone (vol S d):=
 fun _ _ h => measureReal_mono (fun _ hy => lt_of_le_of_lt (add_le_add h le_rfl) hy)
lemma nonneg (t):0≤vol S d t:=measureReal_nonneg
lemma le_one (t):vol S d t≤1:=measureReal_le_one
lemma zero {t} (h:1≤t):vol ∅ d t=0:=by
 simp [vol,region,not_lt.mpr h]
lemma congr {e:ι → ℝ} (he : ∀ i∈S,d i=e i):vol S d=vol S e:=by
 funext t
 have eq (y:ι → ℝ) : ∑ i∈S,d i*y i = ∑ i∈S,e i*y i:=
  Finset.sum_congr rfl fun i hi => by rw [he i hi]
 simp [vol,region,eq]
lemma slice [DecidableEq ι] {i} (hi:i∈S) (t):
  vol S d t = ∫ x in (0:ℝ)..1,vol (S.erase i) d (t+d i*x):=by
 have h:=measurable_region S d t
 have hp:=h.preimage (refresh i).measurable
 rw [vol,Measure.real, ← (refresh i).measure_preimage h.nullMeasurableSet,
  Measure.prod_apply hp, ← integral_toReal (measurable_measure_prodMk_left hp).aemeasurable
   (.of_forall fun _ => measure_lt_top ..)]
 have eq (x:ℝ):Prod.mk x ⁻¹' ((fun p => update p.2 i p.1) ⁻¹' region S d t)
   = region (S.erase i) d (t+d i*x):=by
  ext y
  simp only [mem_preimage,region,Set.mem_ofPred]
  rw [← Finset.add_sum_erase _ _ hi,update_self, ← add_assoc,
   Finset.sum_congr rfl (fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1])]
 simp_rw [eq]
 rw [uniform,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
 rfl
lemma law_eq:law (ι:=ι)=volume.restrict (Icc 0 1):=by
 rw [← pi_univ_Icc]
 exact (Measure.restrict_pi_pi (fun _ => volume) _).symm
lemma simplex {d:WithBot ι → ℝ} (h:d ⊥=1) (t):
  vol Finset.univ d t=simplexVol (fun i:ι => d i) t:=by
 rw [vol,law_eq,Measure.real,Measure.restrict_apply (measurable_region ..),
  simplexVol,Measure.real]
 refine congrArg (fun s => (volume s).toReal) ?_
 ext y
 have h' : ∑ i,d i*y i=d ⊥*y ⊥ + ∑ i:ι,d i*y i:=
  Fintype.sum_option (fun i => d i*y i)
 simp only [mem_inter_iff,region,Set.mem_ofPred,simplexValue,h',h,one_mul,Cube]
 rw [and_comm,sub_sub,lt_sub_iff_add_lt]
lemma simplex_le {d:WithBot ι → ℝ} (h:1≤d ⊥) (t):
  simplexVol (fun i:ι => d i) t/d ⊥≤vol Finset.univ d t:=by
 classical
 let e:WithBot ι → ℝ:=WithBot.recBotCoe 1 (fun i => d i)
 have he:e ⊥=1:=rfl
 let S:Finset (WithBot ι):=Finset.univ.erase ⊥
 have he':vol S e=vol S d:=by
  apply congr
  intro i hi
  induction i using WithBot.recBotCoe
  · exact ((Finset.mem_erase.mp hi).1 rfl).elim
  · rfl
 change simplexVol (fun i:ι => e i) t/_≤_
 rw [← simplex he,div_le_iff₀' (zero_lt_one.trans_le h),
  slice _ e (Finset.mem_univ ⊥),slice _ d (Finset.mem_univ ⊥),he']
 simp_rw [he,one_mul]
 rw [← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left
  (fun x => vol S d (t+x)),mul_zero,mul_one]
 exact intervalIntegral.integral_mono_interval le_rfl zero_le_one h
  (.of_forall fun _ => nonneg ..)
  ((anti S d).comp_monotone (fun _ _ h => add_le_add le_rfl h)).intervalIntegrable
end Box
namespace Box
open Set Filter Topology
variable {ι:Type} [Fintype ι]
variable (S:Finset ι) (d:ι → ℝ)
lemma vol_limit (t):Tendsto (fun s:Ioi t => vol S d s) atBot (𝓝 (vol S d t)):=by
 have a:Antitone (region S d):=
  fun _ _ h _ hy => lt_of_le_of_lt (add_le_add h le_rfl) hy
 have lim:=tendsto_measure_iUnion_atBot (μ:=law)
  (a.comp_monotone (Subtype.mono_coe (p:=(· ∈ Ioi t))))
 have e:(⋃ s:Ioi t,region S d s)=region S d t:=by
  apply le_antisymm (iUnion_subset fun s => a (le_of_lt s.2))
  intro y hy
  change t + ∑ i∈S,d i*y i<1 at hy
  obtain ⟨s,h,k⟩:=exists_between (lt_sub_iff_add_lt.mpr hy)
  exact mem_iUnion.mpr ⟨⟨s,h⟩,lt_sub_iff_add_lt.mp k⟩
 simp only [Function.comp_def,e] at lim
 exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
end Box
open Cascade
structure Profile where
 m:ℝ → ℝ
 gap:ℝ → ℝ → ℝ
namespace Profile
structure Sound (p:Profile):Prop where
 mass:Antitone p.m
 anti (t):Antitone (p.gap t)
 nn (t z):0≤p.gap t z
 le (t z):p.gap t z≤p.m z
 mono {t u}:t≤u → ∀ z,p.gap t z≤p.gap u z
 hit (t):Antitone (fun z => p.m z-p.gap t z)
lemma Sound.nonneg {p:Profile} (hp:Sound p) (z):0≤p.m z:=
 (hp.nn 0 z).trans (hp.le 0 z)
structure Last (p:Profile) (e w:ℝ):Prop extends Sound p where
 upper (z) : |z| ≤ w → p.m z≤(1+e)*decay z
 terminal (z) : |z| ≤ w → ∀ t,t+e≤1 → p.gap t z≤e
structure Test (e w z h:ℝ) (n:ℕ):Prop where
 window : |z| ≤ w
 lo:e≤h
 hi:h≤w
 count:(n:ℝ)≤w
structure Step (p q:Profile) (e w d:ℝ):Prop extends Sound p where
 pos:0<d
 rank (z h n):Test e w z h n →
  (1-5*e)*right z h n p.m≤q.m z+e
 test (z h n):Test e w z h n → ∀ t,
  (1-5*e)*right z h n (p.gap t) ≤
   (∫ y in (0:ℝ)..1,q.gap (t+d*y+e) z)+e
variable {ι:Type} [LinearOrder ι]
def Upper (S:Finset ι):Prop := ∀ i∈S, ∀ j,i≤j → j∈S
structure Run (e w:ℝ) (d:ι → ℝ) (x:Finset ι → Profile):Prop where
 last:Last (x ∅) e w
 step {S:Finset ι} {i}:Upper S → i∈S → (∀ j∈S,i≤j) →
  Step (x S) (x (S.erase i)) e w (d i)
open Filter Topology
variable {α:Type} {v:Ultrafilter α} {p q:α → Profile}
variable {e w:α → ℝ}
structure RangeOK (v:Ultrafilter α) (e w:α → ℝ):Prop where
 small:Tendsto e v (𝓝 0)
 large:Tendsto w v atTop
lemma RangeOK.discount (r:RangeOK v e w):
  Tendsto (fun i => 1-5*e i) v (𝓝 1):=by
 simpa using (r.small.const_mul 5).const_sub 1
lemma RangeOK.test (r:RangeOK v e w) (z) {h} (hh:0<h) (n):
  ∀ᶠ i in v,Test (e i) (w i) z h n:=by
 filter_upwards [r.large.eventually (eventually_ge_atTop |z|),
  r.small.eventually (ge_mem_nhds hh),r.large.eventually (eventually_ge_atTop h),
  r.large.eventually (eventually_ge_atTop (n:ℝ))] using fun _ a b c d => ⟨a,b,c,d⟩
def limit (v:Ultrafilter α) (p:α → Profile):Profile where
 m z:=limUnder v (fun i => (p i).m z)
 gap t z:=limUnder v (fun i => (p i).gap t z)
structure Safe (v:Ultrafilter α) (p:α → Profile):Prop where
 valid : ∀ᶠ i in v,(p i).Sound
 mass (z):Tendsto (fun i => (p i).m z) v (𝓝 ((limit v p).m z))
 fade:Fade (limit v p).m
namespace Safe
private lemma squeezed {f g:α → ℝ} {x:ℝ}
  (hg:Tendsto g v (𝓝 x)) (hf : ∀ᶠ i in v,f i∈Set.Icc 0 (g i)):
  Tendsto f v (𝓝 (limUnder v f)):=by
 have h : ∀ᶠ i in v,f i∈Set.Icc 0 (x+1):=by
  filter_upwards [hf,hg.eventually (ge_mem_nhds (lt_add_one x))]
   using fun _ h k => ⟨h.1,h.2.trans k⟩
 obtain ⟨y,_,hy⟩:=isCompact_Icc.ultrafilter_le_nhds (v.map f) (le_principal_iff.mpr h)
 exact tendsto_nhds_limUnder ⟨y,hy⟩
private lemma make (hp : ∀ᶠ i in v,(p i).Sound) (c:ℝ)
  (bound : ∀ z, ∃ f x,Tendsto f v (𝓝 x)∧x≤c*decay z ∧ ∀ᶠ i in v,(p i).m z≤f i):
  Safe v p:=by
 have m (z):Tendsto (fun i => (p i).m z) v (𝓝 ((limit v p).m z)):=by
  obtain ⟨_,_,h,_,b⟩:=bound z
  exact squeezed h ((hp.and b).mono fun _ k => ⟨k.1.nonneg _,k.2⟩)
 refine ⟨hp,m,(fun z => ge_of_tendsto (m z) (hp.mono fun _ h => h.nonneg z)),
  (fun _ _ k => le_of_tendsto_of_tendsto (m _) (m _) ?_),c,?_⟩
 · exact hp.mono fun _ h => h.mass k
 · intro z
   obtain ⟨_,_,h,d,b⟩:=bound z
   exact (le_of_tendsto_of_tendsto (m z) h b).trans d
lemma gap (hp:Safe v p) (t z):
  Tendsto (fun i => (p i).gap t z) v (𝓝 ((limit v p).gap t z)):=
 squeezed (hp.mass z) (hp.valid.mono fun _ h => ⟨h.nn _ _,h.le _ _⟩)
lemma gap_le (hp:Safe v p) (t z):(limit v p).gap t z≤(limit v p).m z:=
 le_of_tendsto_of_tendsto (hp.gap ..) (hp.mass _) (hp.valid.mono fun _ h => h.le _ _)
lemma fade_gap (hp:Safe v p) (t):Fade ((limit v p).gap t):=
 let ⟨c,hc⟩:=hp.fade.bound
 ⟨fun _ => ge_of_tendsto (hp.gap ..) (hp.valid.mono fun _ h => h.nn _ _),
  fun _ _ k => le_of_tendsto_of_tendsto (hp.gap ..) (hp.gap ..)
   (hp.valid.mono fun _ h => h.anti _ k),c,fun z => (hp.gap_le t z).trans (hc z)⟩
variable (r:RangeOK v e w) {d:ℝ} (s : ∀ᶠ i in v,Step (p i) (q i) (e i) (w i) d)
include r s
lemma previous (hq:Safe v q):Safe v p:=by
 obtain ⟨c,hc⟩:=hq.fade.bound
 refine make (s.mono fun _ h => h.toSound) (c*exp 1) fun z =>
  ⟨_,_,((hq.mass (z-1)).add r.small).div r.discount one_ne_zero, ?_,?_⟩
 · rw [add_zero,div_one,mul_assoc]
   simpa [decay,sub_eq_neg_add,exp_add,mul_comm] using hc (z-1)
 · filter_upwards [s,r.discount.eventually (lt_mem_nhds zero_lt_one),
    r.test (z-1) zero_lt_one 1] with i hi he k
   rw [Pi.div_apply,le_div_iff₀' he]
   simpa [right] using hi.rank _ _ _ k
lemma mass_move (hp:Safe v p) (hq:Safe v q) (z):
  B (limit v p).m z≤(limit v q).m z:=by
 apply B_le_of_right hp.fade
 intro h hh n
 simpa using le_of_tendsto_of_tendsto
  (r.discount.mul (right_tendsto hp.mass z h n)) ((hq.mass z).add r.small)
  ((s.and (r.test z hh n)).mono fun _ k => k.1.rank _ _ _ k.2)
lemma gap_move (hp:Safe v p) (hq:Safe v q) {t u} (htu:t<u)
  {a:ℝ} (ha:0<a) {k:ℕ} (hk:a*k=1-0) (z):
  B ((limit v p).gap t) z≤right 0 a k (fun y => (limit v q).gap (u+d*y) z):=by
 apply B_le_of_right (hp.fade_gap t)
 intro h hh n
 have lo:=r.discount.mul (right_tendsto (hp.gap t) z h n)
 have hi:=(right_tendsto (fun y => hq.gap (u+d*y) z) 0 a k).add r.small
 rw [one_mul] at lo
 rw [add_zero] at hi
 apply le_of_tendsto_of_tendsto lo hi
 filter_upwards [s,r.test z hh n,hq.valid,r.small.eventually (ge_mem_nhds (sub_pos.mpr htu))]
  with i hi k' hq' he
 apply (hi.test _ _ _ k' t).trans
 apply add_le_add _ le_rfl
 refine (right_upper ?_ ha.le hk).trans (right_le _ ha.le k ?_)
 · intro x y hxy; apply hq'.mono
   gcongr; exact hi.pos.le
 · intro y; apply hq'.mono
   linear_combination he
end Safe
variable [Fintype ι]
structure Sharp (d:ι → ℝ) (S:Finset ι) (x:Profile):Prop where
 match_rank:x.m=decay
 cube (t z):iter S.card (x.gap t) z+decay z*Box.vol S d t≤decay z
structure Matched (v:Ultrafilter α) (d:ι → ℝ) (S:Finset ι)
  (p:α → Profile):Prop extends Safe v p,Sharp d S (limit v p)
variable {d:ι → ℝ} (r:RangeOK v e w)
include r
omit [LinearOrder ι] in
private lemma last (l : ∀ᶠ i in v,Last (p i) (e i) (w i)):
  Safe v p∧(decay≤(limit v p).m → Sharp d ∅ (limit v p)):=by
 have hz (z:ℝ):=l.and (r.large.eventually (eventually_ge_atTop |z|))
 have hi (z:ℝ):=(r.small.const_add 1).mul_const (decay z)
 have bound (z):=(hz z).mono fun _ h => h.1.upper _ h.2
 have hp:=Safe.make (l.mono fun _ h => h.toSound) _ (fun z => ⟨_,_,hi z,le_rfl,bound z⟩)
 have m (z):(limit v p).m z≤decay z:=by
  simpa using le_of_tendsto_of_tendsto (hp.mass z) (hi z) (bound z)
 refine ⟨hp,fun h => ⟨le_antisymm m h,fun t z => ?_⟩⟩
 change (limit v p).gap t z+_≤_
 rcases lt_or_ge t 1 with ht|ht
 · have g:(limit v p).gap t z≤0:=by
    apply le_of_tendsto_of_tendsto (hp.gap ..) r.small
    filter_upwards [hz z,r.small.eventually (ge_mem_nhds (sub_pos.mpr ht))]
     using fun _ h k => h.1.terminal z h.2 t (by linear_combination k)
   exact (add_le_of_nonpos_left g).trans
    (mul_le_of_le_one_right (decay_nn _) (Box.le_one ..))
 · rw [Box.zero _ ht,mul_zero,add_zero]
   exact (hp.gap_le ..).trans (m z)
private lemma step {S:Finset ι} {j} (hj:j∈S)
  (s : ∀ᶠ i in v,Step (p i) (q i) (e i) (w i) (d j))
  (hp:Safe v p) (hq:Safe v q) (sharp:Sharp d (S.erase j) (limit v q)) (t z):
  iter S.card ((limit v p).gap t) z+decay z*Box.vol S d t≤decay z:=by
 have dj:=s.exists.choose_spec.pos
 rw [← le_sub_iff_add_le']
 apply le_of_tendsto ((Box.vol_limit S d t).const_mul (decay z))
 filter_upwards with u
 rw [Box.slice S d hj, ← intervalIntegral.integral_const_mul]
 apply integral_le_of_right _ zero_lt_one
 · intro a ha k hk
   let n:=(S.erase j).card
   have f (y:ℝ):=hq.fade_gap (u+d j*y)
   have h1:=iter_le n (fade_B (hp.fade_gap t)) (fade_right 0 ha.le k f)
    (hp.gap_move r s hq u.2 ha hk) z
   rw [iter_right n 0 ha.le k f] at h1
   rw [← Finset.card_erase_add_one hj,iter_succ,le_sub_iff_add_le']
   apply (add_le_add h1 le_rfl).trans
   rw [← right_add]
   apply (right_le 0 ha.le k (fun _ => sharp.cube ..)).trans
   simp [right_const,hk]
 · exact fun _ _ k => mul_le_mul_of_nonneg_left (Box.anti _ _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left k dj.le))) (decay_nn _)
open Finset
private lemma running {x:Finset ι → α → Profile}
  (run : ∀ᶠ i in v,Run (e i) (w i) d (x · i))
  {S} (up:Upper S):
  Safe v (x S)∧(decay≤(limit v (x S)).m →
   ∀ I⊆S,Upper I → Matched v d I (x I)):=by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
   rcases S.eq_empty_or_nonempty with rfl|hne
   · obtain ⟨hp,ih'⟩:=last (d:=d) r (run.mono fun _ h => h.last)
     refine ⟨hp,fun h I inc _ => ?_⟩
     rw [subset_empty.mp inc]; exact ⟨hp,ih' h⟩
   let j:=S.min' hne
   have hj:j∈S:=S.min'_mem _
   have uk:Upper (S.erase j):=by
    intro a ha b l
    obtain ⟨ne,ha⟩:=mem_erase.mp ha
    exact mem_erase.mpr ⟨(lt_of_lt_of_le (lt_of_le_of_ne (S.min'_le a ha) ne.symm) l).ne',
     up a ha b l⟩
   obtain ⟨hq,next⟩:=ih _ (erase_ssubset hj) uk
   have s:=run.mono fun _ h => h.step up hj (S.min'_le)
   have hp:=hq.previous r s
   refine ⟨hp,fun h => ?_⟩
   have m:=hp.mass_move r s hq
   have lo:=B_le fade_decay hp.fade h
   rw [B_decay] at lo
   specialize next (fun z => (lo z).trans (m z))
   intro I inc upper
   by_cases ji:j∈I
   · have:I=S:=Subset.antisymm inc fun a ha => upper j ji a (S.min'_le a ha)
     rw [this]
     have sharp:=(next _ Subset.rfl uk).toSharp
     rw [sharp.match_rank] at m
     have eq:=of_B_eq hp.fade fade_decay (by unfold decay; fun_prop)
      (B_decay.trans (le_antisymm lo m)).symm
     exact ⟨hp,eq,step r hj s hp hq sharp⟩
   · exact next I (fun a ha => mem_erase.mpr ⟨fun e => ji (e ▸ ha),inc ha⟩) upper
lemma matching {x:Finset ι → α → Profile}
  (run : ∀ᶠ i in v,Run (e i) (w i) d (x · i))
  (lower : ∀ z, ∀ c<decay z, ∀ᶠ i in v,c≤(x univ i).m z)
  {S} (up:Upper S):
  Matched v d S (x S):=
 let ⟨hp,sharp⟩:=running r run (S:=univ) (fun _ _ _ _ => mem_univ _)
 sharp (fun z => le_of_forall_lt_imp_le_of_dense
  (fun _ h => ge_of_tendsto (hp.mass z) (lower z _ h))) S (subset_univ _) up
omit r
namespace Matched
variable {S:Finset ι}
omit [LinearOrder ι]
lemma rank (hp:Matched v d S p) (z):Tendsto (fun i => (p i).m z) v (𝓝 (decay z)):=by
 rw [← hp.match_rank]
 exact hp.mass z
end Matched
def budget (p:Profile) (W a z:ℝ) := ∫ t in a..1,W*(p.m z-p.gap t z)
lemma Sound.hit_anti {x:Profile} (h:x.Sound) {W:ℝ} (hW:0≤W) (z):
  Antitone (fun t => W*(x.m z-x.gap t z)):=
 fun _ _ k => mul_le_mul_of_nonneg_left (sub_le_sub_left (h.mono k z) _) hW
omit [LinearOrder ι] in
lemma Matched.coverage {S} (hp:Matched v d S p)
  {W a:ℝ} (hW:0≤W) (ha:a<1) {c:ℝ → ℝ}
  (hc : ∀ z,Tendsto (fun i => (p i).budget W a z) v (𝓝 (c z))):
  Fade c ∧ ∀ z,
   (∫ t in a..1, W * (decay z * Box.vol S d t)) ≤ iter S.card c z := by
 have fd:Fade c:=by
  refine ⟨fun z => ge_of_tendsto (hc z) ?_,fun x y k =>
   le_of_tendsto_of_tendsto (hc y) (hc x) ?_,(1-a)*W,fun z => ?_⟩
  · filter_upwards [hp.valid] with i hi
    exact intervalIntegral.integral_nonneg ha.le fun _ _ =>
     mul_nonneg hW (sub_nonneg.mpr (hi.le ..))
  · filter_upwards [hp.valid] with i hi
    exact intervalIntegral.integral_mono_on ha.le (hi.hit_anti hW _).intervalIntegrable
     (hi.hit_anti hW _).intervalIntegrable
     (fun t _ => mul_le_mul_of_nonneg_left (hi.hit t k) hW)
  · apply le_of_tendsto_of_tendsto (hc z) ((hp.rank z).const_mul _)
    filter_upwards [hp.valid] with i hi
    rw [mul_assoc, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on ha.le (hi.hit_anti hW _).intervalIntegrable
     intervalIntegrable_const (fun _ _ =>
      mul_le_mul_of_nonneg_left (sub_le_self _ (hi.nn ..)) hW)
 refine ⟨fd,fun z => integral_le_of_right
  (fun _ _ k => mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left (Box.anti S d k) (decay_nn z)) hW) ha ?_⟩
 intro h hh n span
 have data (x):(h*n*W)*decay x ≤
   c x+right a h n (fun t => W*(limit v p).gap t x):=by
  apply le_of_tendsto_of_tendsto ((hp.rank x).const_mul _)
   ((hc x).add (right_tendsto (fun t => (hp.gap t x).const_mul W) ..))
  filter_upwards [hp.valid] with i hi
  refine le_trans ?_ (add_le_add (right_lower (hi.hit_anti hW _) hh.le span) le_rfl)
  rw [← right_add,mul_assoc, ← right_const]
  exact right_le _ hh.le _ (fun _ => by rw [← mul_add,sub_add_cancel])
 have f (t):=(hp.fade_gap t).mul hW
 have fr:=fade_right a hh.le n f
 have low:=iter_le S.card (fade_decay.mul (by positivity:0≤h*n*W))
  (fd.add fr) data z
 rw [iter_add _ fd fr,iter_right _ _ hh.le n f,iter_mul,iter_decay] at low
 dsimp only at low
 rw [mul_assoc, ← right_const a] at low
 refine le_of_add_le_add_right (le_trans ?_ low)
 rw [add_comm,← right_add]
 refine right_le a hh.le n fun t => ?_
 rw [iter_mul, ← mul_add]
 exact mul_le_mul_of_nonneg_left (hp.cube t z) hW
end Profile
end CurveBSD.BSD.H.Restrict.Move
end
namespace CurveBSD.BSD.P2.Gauss
section
namespace Adapter
open Flat MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace Classical
variable {d:Type} [Fintype d]
abbrev E (d:Type):=EuclideanSpace ℝ (Unit⊕d)
def chart:Plane d ≃L[ℝ] E d:=
 LinearEquiv.toContinuousLinearEquiv {
  toFun:=fun x => toLp 2 (Sum.elim (fun _ => x.1) x.2)
  invFun:=fun y => (y (.inl ()),fun i => y (.inr i))
  left_inv:=fun _ => rfl
  right_inv:=by intro y; ext (_|_) <;> rfl
  map_add':=by intros; ext (_|_) <;> rfl
  map_smul':=by intros; ext (_|_) <;> rfl }
lemma inner_chart (x y:Plane d):
  ⟪chart x,chart y⟫=x.1*y.1 + ∑ i,x.2 i*y.2 i:=by
 have h (z:Plane d):chart z=toLp 2 (Sum.elim (fun _:Unit => z.1) z.2):=rfl
 simp [PiLp.inner_apply,Fintype.sum_sum_type,h,mul_comm]
lemma norm_chart (x:Plane d):
  ‖chart x‖ = Real.sqrt (x.1^2 + ∑ i,(x.2 i)^2):=by
 rw [← Real.sqrt_sq (norm_nonneg (chart x)), ← real_inner_self_eq_norm_sq,
  inner_chart]
 simp [sq]
lemma dist_chart (x y:Plane d):
  dist (chart x) (chart y)=Real.sqrt ((x.1-y.1)^2 + ∑ i,(x.2 i-y.2 i)^2):=by
 rw [dist_eq_norm_sub, ← map_sub,norm_chart]; rfl
private lemma mp_chart (μ:Measure ℝ) [SigmaFinite μ] (ν:Measure (E d))
  (h:MeasurePreserving (toLp 2) (Measure.pi fun _ => μ) ν):
  MeasurePreserving chart (μ.prod (Measure.pi fun _ => μ)) ν:=by
 have h':=h.comp ((measurePreserving_sumPiEquivProdPi_symm
   (X:=fun _ => ℝ) (fun _ => μ)).comp
  ((measurePreserving_piUnique (X:=fun _ => ℝ) (fun _ => μ)).symm.prod
   (MeasurePreserving.id _)))
 convert h' using 1
 funext x
 ext (_|_) <;> rfl
lemma width_chart (s:Finset (Plane d)):
  width s=H.gwidth (s.image chart):=by
 have h:=mp_chart (gaussianReal 0 1) (stdGaussian (E d))
  ⟨by fun_prop,map_pi_eq_stdGaussian⟩
 unfold width
 rw [H.gwidth_eq]
 by_cases hs:s.Nonempty
 · rw [dite_eq_left hs,dite_eq_left (hs.image _)]
   rw [← h.integral_comp chart.toHomeomorph.measurableEmbedding]
   simp [Finset.sup'_image,inner_chart,mul_comm]
 · simp [hs]
section
variable (v:H.Axis)
private lemma dist_space (x y:H.Space H.Base d):
  dist x y=Real.sqrt (dist x.fst y.fst^2 + ∑ i,dist (x.snd i) (y.snd i)^2):=by
 rw [prod_dist_eq_add (p:=2) (by norm_num),PiLp.dist_eq_sum (p:=2) (by norm_num) x.snd]
 norm_num [← Real.sqrt_eq_rpow]
 rw [Real.sq_sqrt (by positivity)]
lemma dist_zero (x:Point d):dist (axisPlace v x) 0=pointNorm x:=by
 rw [dist_space]
 simp [norm_smul,v.property,pointNorm]
variable (P:Page d)
private def line (i:d):H.TLine:=⟨_,_,P.ne i⟩
omit [Fintype d] in
private lemma line_eq (i:d) (x:Plane d):
  ((P.place x).2 i).asH=(line P i).place (x.2 i):=by
 simp [Page.place,line,H.TLine.place,apply_ite Tripod.asH]
lemma dist_page (x y:Plane d):
  dist (axisPlace v (P.place x)) (axisPlace v (P.place y)) =
   dist (chart x) (chart y):=by
 rw [dist_chart,dist_space]
 simp only [axisPlace_fst,axisPlace_snd,line_eq,H.TLine.dist_place,Real.dist_eq,sq_abs]
 simp [dist_eq_norm_sub,← sub_smul,norm_smul,v.property,Page.place]
omit [Fintype d] in
lemma dil_page (x:Plane d) {t:ℝ} (ht:0<t):
  H.Space.dilate t (axisPlace v (P.place x))=axisPlace v (P.place (t•x)):=by
 apply H.Space.ext
 · simp [Page.place,mul_smul]
 · apply PiLp.ext; intro i; simp [line_eq,H.TLine.dilate_place _ ht.le]
end
private lemma width_bound (p:TF (Point d) ℚ) (hl:p.Large)
  (hd : ∀ x,p.dist x 0=pointNorm x) (s:Finset (Point d)):
  p.width s ≤ max 1 (∑ x ∈ s, pointNorm x) := by
 apply le_max_of_le_right
 apply (p.width_mono (Finset.subset_insert (0:Point d) s)).trans
 induction s using Finset.induction_on with
 | empty => simp
 | @insert x s hx ih =>
   have h:=p.width_submod hl {x,0} (insert 0 s) ⟨0,by simp⟩
   rw [Finset.sum_insert hx,show insert 0 (insert x s)=({x,0}:Finset _)∪insert 0 s by
    ext; simp; tauto]
   apply (le_add_of_nonneg_left (p.width_nonneg _)).trans (h.trans ?_)
   rw [p.width_pair,hd]
   gcongr
section
variable (v:H.Axis) (q:TF (H.Space H.Base d) ℚ)
  (hd:q.Realizes) (ht:q.Triv) (hh:q.Homogeneous H.Space.dilate)
include hd ht in
lemma page_width (P:Page d) (s:Finset (Plane d)):
  ((q.pull (axisPlace v)).pull P.place).width s=width s:=by
 rw [width_chart]
 let p:=(q.pull (axisPlace v)).pull P.place
 have h:(p.pull chart.symm).Realizes:=by
  intro x y
  simp only [p,TF.pull_dist,hd _ _,dist_page,ContinuousLinearEquiv.apply_symm_apply]
 have l:(p.pull chart.symm).Large:=
  TF.large_of_triv (by simpa [p])
 rw [← TF.width_eq _ h l,p.pull_width chart.symm,Finset.image_image]
 simp [p,Function.comp_def]
include hh in
omit [Fintype d] in
private lemma val_hom (P:Page d) (u:ℝ) (hu:0<u)
  {I:Type} (F:Format (Plane d) I) (a:I → ℚ):
  val (q.pull (axisPlace v)) (F.map (fun x => P.place (u•x))) a =
   (val (q.pull (axisPlace v)) (F.map P.place) a)^u:=by
 by_cases ha:a=0
 · simp [ha,val_zero,Real.zero_rpow hu.ne']
 have:=F.finite
 let t:=Ten.of ((F.map P.place).asH.map (axisPlace v)) a
 have hn:t.NZ:=ha
 change (wbExp (q.on ((F.map (fun x => P.place (u•x))).asH.map (axisPlace v)) a):ℝ)
  = (wbExp (q t):ℝ)^u
 rw [show (F.map (fun x => P.place (u•x))).asH.map (axisPlace v)
   = ((F.map P.place).asH.map (axisPlace v)).map (H.Space.dilate u) by
    simp [H.Format.map_map,dil_page v P _ hu]]
 change (wbExp (q (t.push (H.Space.dilate u))):ℝ)=_
 rw [← q.coe_real hn, ← q.coe_real ((t.push_nz _).mpr hn), ← exp_scale hu,wbScale_coe,hh hu]
include hd ht hh in
lemma geometric:Geometric (val (q.pull (axisPlace v))):=by
 let p:=q.pull (axisPlace v)
 have hd0 (x):p.dist x 0=pointNorm x:=by simp [p,hd _ _,Adapter.dist_zero]
 have de:p.dist e 0=1:=by
  rw [hd0]
  simp [pointNorm,e,show Tripod.rad 0=0 from rfl]
 have t:p.Triv:=ht
 exact {
  toScalar:=scalar p t de
  add:=fun s => val_add p s (width_bound p (TF.large_of_triv t) hd0 s)
  width_nonneg:=fun s => by rw [width_chart]; exact H.gwidth_nonneg _
  width_pair:=fun x y => by
   rw [width_chart,Finset.image_insert,Finset.image_singleton,H.gwidth_pair,dist_chart]
  homogeneity:=val_hom v q hh
  page_law:=fun P s hs _ _ _ _ _ A => by rw [val_page _ P s hs A,page_width v q hd ht]
 }
end
end Adapter
open Flat
variable {d K:Type} [Fintype d] [Field K] [CharZero K]
lemma axisVal_geometric_impl (v:H.Axis) (p:TF (H.Space H.Base d) K)
  (hd:p.Realizes) (ht:p.Triv) (hh:p.Homogeneous H.Space.dilate):
  Geometric (axisVal v p):=by
 apply Adapter.geometric v (p.pullCoeff (Rat.castHom K))
 · intro x y; rw [TF.pullCoeff_dist]; exact hd x y
 · apply LogVal.ext
   intro x
   by_cases hx:x=0
   · simp [hx]
   unfold TF.Triv at ht
   simp [ht,LogVal.trivial,hx]
 · intro t h a
   exact hh h (a.mapCoeff (Rat.castHom K))
end
section
open Flat
variable {d K:Type} [Fintype d] [Field K] [CharZero K]
lemma axisVal_geometric (v:H.Axis) (p:TF (H.Space H.Base d) K)
  (hd:p.Realizes) (ht:p.Triv) (hh:p.Homogeneous H.Space.dilate):
  Geometric (axisVal v p):=by
 exact axisVal_geometric_impl v p hd ht hh
end
end CurveBSD.BSD.P2.Gauss
end
