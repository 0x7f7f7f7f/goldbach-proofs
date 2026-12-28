import Conjectures.Goldbach.Bsd386Dispersion.Volume006
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD
section
open Flat H
open H.Format
variable {P Q K I J Λ Γ:Type} [Field K]
namespace Flat.TF
variable (p:TF P K)
variable {L:Layout P I} {M:Layout P J} {a:I → K} {b:J → K}
lemma price_kernel₀ (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(L.score i-M.score j))
  (hf : ∀ j,(Function.support (fun i => a i*k i j)).Finite)
  (hb : ∀ j,b j = ∑ᶠ i,a i*k i j):
  p.price M b≤p.price L a:=by
 simpa using p.price_kernel (δ:=0) k hs (by simpa) hf hb
lemma price_pad (L:Layout P I) (a:I → K)
  {F:Format P J} {f} (hf:F.Morph L.fmt f)
  (hi:Function.Injective f) (ha:Function.support a⊆Set.range f):
  p.price (L.pull hf) (fun j => a (f j))=p.price L a:=by
 classical
 refine le_antisymm (p.price_select f hf (fun _ => rfl) (fun _ _ => le_rfl)) ?_
 apply p.price_kernel₀ (fun j i => if f j=i then 1 else 0)
 · exact Sep.delta _ _ (hf.comp morph_fst) morph_snd
 · intro j i
   split
   · subst i; simp
   simp
 · intro i
   refine ((Set.finite_singleton i).preimage hi.injOn).subset ?_
   intro j h
   by_contra e
   exact h (by simp [show f j≠i from e])
 · intro i
   by_cases h:i∈Set.range f
   · obtain ⟨j,rfl⟩:=h
     rw [finsum_eq_single _ j]
     · simp
     · intro i e; simp [hi.ne e]
   · simp [show a i=0 from by_contra fun g => h (ha g),
      show ∀ j,f j≠i from fun j hj => h ⟨j,hj⟩]
lemma price_congr
  {L':Layout P I} {a':I → K}
  (hf:L.fmt=L'.fmt) (ha : ∀ i,a i=a' i)
  (hc : ∀ i,a i≠0 → L.score i=L'.score i):
  p.price L a=p.price L' a':=by
 rw [←funext ha]
 exact le_antisymm (p.price_mono hf fun i hi => (hc i hi).le)
  (p.price_mono hf.symm fun i hi => (hc i hi).ge)
end Flat.TF
namespace H.Match
variable {L:Layout P I} {M:Layout P J} {a:Λ → I → K} {b:Λ → J → K}
lemma price [Finite Λ] (p:TF P K) {r} (h:Match L a M b r):
  p.price L (fun i => ∑ᶠ l,a l i)=p.price M (fun j => ∑ᶠ l,b l j):=by
 let F:=L.fmt.prod M.fmt
 let S:Set (I×J):={x | r x.1 x.2}
 let H:=F.hull S
 have box:F.Rect H:=F.rect_hull S
 let f (x:H):=x.val.1
 let g (x:H):=x.val.2
 have hf:(F.sub box).Morph L.fmt f:=fun _ _ _ e => e.1
 have hg:(F.sub box).Morph M.fmt g:=fun _ _ _ e => e.2
 have reflect (x y:H):f x=f y ↔ g x=g y:=by
  have sep {D:Type} (F:Format P D) {x y}:x=y ↔ ∀ q,F.agrees q x y:=
   ⟨by rintro rfl; exact fun _ => F.refl .., F.sep⟩
  rw [sep L.fmt,sep M.fmt]
  refine forall_congr' fun q => ?_
  obtain ⟨i,hi,xi⟩:=x.2.2 q
  obtain ⟨j,hj,yj⟩:=y.2.2 q
  have change {D:Type} (F:Format P D) {x y z w}
    (a:F.agrees q x y) (b:F.agrees q z w):
    F.agrees q x z ↔ F.agrees q y w:=
   ⟨fun e => F.trans (F.symm a) (F.trans e b),fun e => F.trans a (F.trans e (F.symm b))⟩
  exact (change L.fmt xi.1 yj.1).trans
   ((h.agrees hi hj q).trans (change M.fmt xi.2 yj.2).symm)
 have fi:Function.Injective f:=
  fun x y e => Subtype.ext (Prod.ext e ((reflect x y).mp e))
 have gi:Function.Injective g:=
  fun x y e => Subtype.ext (Prod.ext ((reflect x y).mpr e) e)
 let A i := ∑ᶠ l,a l i
 let B i := ∑ᶠ l,b l i
 have left (i) (hi:A i≠0) : ∃ x,f x=i∧r (f x) (g x):=by
  obtain ⟨l,hl⟩ : ∃ l,a l i≠0:=
   by_contra fun e => hi (finsum_eq_zero_of_forall_eq_zero (by simpa using e))
  obtain ⟨j,hj⟩:=h.left hl
  exact ⟨⟨(i,j),F.subset_hull S hj⟩,rfl,hj⟩
 have right (i) (hi:B i≠0) : ∃ x,g x=i∧r (f x) (g x):=by
  obtain ⟨l,hl⟩ : ∃ l,b l i≠0:=
   by_contra fun e => hi (finsum_eq_zero_of_forall_eq_zero (by simpa using e))
  obtain ⟨j,hj⟩:=h.right hl
  exact ⟨⟨(j,i),F.subset_hull S hj⟩,rfl,hj⟩
 rw [←p.price_pad L A hf fi (fun _ hi => (left _ hi).imp fun _ => And.left),
   ←p.price_pad M B hg gi (fun _ hi => (right _ hi).imp fun _ => And.left)]
 have rel (x) (hx:A (f x)≠0):r (f x) (g x):=by
  obtain ⟨y,e,g⟩:=left _ hx
  exact fi e ▸ g
 refine p.price_congr rfl (fun x => ?_) (fun x hx => h.score (rel x hx))
 by_cases he:r (f x) (g x)
 · exact finsum_congr (h.entry he)
 refine (by_contra fun hx => he (rel x hx):A (f x)=0).trans ?_
 symm; by_contra hx
 obtain ⟨y,e,g⟩:=right _ hx
 exact he (gi e ▸ g)
end H.Match
namespace H.Factor
variable [Finite Λ]
lemma price_of (p:TF P K) (L:Layout P I) (a:Λ → I → K):
  (of L a).price p=p.price L (fun i => ∑ᶠ l,a l i):=by
 obtain ⟨_,h⟩:=of_eq.mp (of_repr (of L a))
 exact h.price p
lemma price_of_kernel (p:TF P K)
  {L:Layout P I} {M:Layout P J} {a:Λ → I → K} {b:Λ → J → K}
  {δ:ℝ} (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(δ+L.score i-M.score j))
  (hf : ∀ l j,(Function.support (fun i => a l i*k i j)).Finite)
  (hb : ∀ l j,b l j = ∑ᶠ i,a l i*k i j):
  (of M b).price p≤(of L a).price p+δ:=by
 let:=Fintype.ofFinite Λ
 rw [price_of,price_of]
 refine p.price_kernel k hs hc ?_ ?_
 · intro j
   refine (Set.finite_iUnion fun l => hf l j).subset ?_
   intro i hi
   by_contra! h
   exact hi (by
    simp only [finsum_mul]
    exact finsum_eq_zero_of_forall_eq_zero (fun l => by_contra fun e => h (Set.mem_iUnion.mpr ⟨l,e⟩)))
 · intro j
   simp only [hb,finsum_mul]
   simp only [finsum_eq_sum_of_fintype]
   exact sum_finsum_comm _ _ (fun _ _ => hf _ _)
lemma price_kernel (p:TF P K) (C:Factor P K Λ)
  {L:Layout P I} {M:Layout P J} {a:Λ → I → K} {b:Λ → J → K}
  {δ:ℝ} (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(δ+L.score i-M.score j))
  (hf : ∀ l j,(Function.support (fun i => a l i*k i j)).Finite)
  (hb : ∀ l j,b l j = ∑ᶠ i,a l i*k i j):
  (C*of M b).price p≤(C*of L a).price p+δ:=by
 classical
 refine Factor.induction (motive:=fun C => (C*of M b).price p≤(C*of L a).price p+(δ:EReal)) C ?_
 intro D N c
 rw [of_mul,of_mul]
 have fin (l:Λ) (j:D×J):
   (Function.support fun i:D×I =>
    c l i.1*a l i.2*((if i.1=j.1 then 1 else 0)*k i.2 j.2)).Finite:=by
  refine ((hf l j.2).image (Prod.mk j.1)).subset ?_
  rintro ⟨d,i⟩ h
  by_cases e:d=j.1
  · subst d
    simp only [Function.mem_support,ite_eq_left,one_mul,mul_assoc] at h
    exact ⟨i,right_ne_zero_of_mul h,rfl⟩
  · simp [e] at h
 apply price_of_kernel p (fun x y => (if x.1=y.1 then 1 else 0)*k x.2 y.2)
 · exact (Sep.delta _ _ (morph_fst.comp morph_fst) (morph_fst.comp morph_snd)).mul
    (hs.comp _ ((morph_snd.comp morph_fst).prod (morph_snd.comp morph_snd)))
 · rintro ⟨d,i⟩ ⟨e,j⟩
   by_cases h:d=e
   · subst e
     simpa [show δ+(N.score d+L.score i)-(N.score d+M.score j) =
      δ+L.score i-M.score j by ring] using hc i j
   · simp [h]
 · exact fin
 · rintro l ⟨d,j⟩
   rw [finsum_curry _ (fin l (d,j)),finsum_eq_single _ d]
   · simp [hb,mul_finsum,mul_assoc]
   · intro y hy
     simp [hy]
lemma price_kernel₀ (p:TF P K) (C:Factor P K Λ)
  {L:Layout P I} {M:Layout P J} {a:Λ → I → K} {b:Λ → J → K}
  (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(L.score i-M.score j))
  (hf : ∀ l j,(Function.support (fun i => a l i*k i j)).Finite)
  (hb : ∀ l j,b l j = ∑ᶠ i,a l i*k i j):
  (C*of M b).price p≤(C*of L a).price p:=by
 simpa using price_kernel p C (δ:=0) k hs (by simpa) hf hb
lemma price_select (p:TF P K) (C:Factor P K Λ)
  {L:Layout P I} {M:Layout P J} {a:Λ → I → K} {b:Λ → J → K}
  (f:J → I) (hf:M.fmt.Morph L.fmt f)
  (hb : ∀ l j,b l j=a l (f j))
  (hc : ∀ l j,b l j≠0 → M.score j≤L.score (f j)):
  (C*of M b).price p≤(C*of L a).price p:=by
 refine Factor.induction (motive:=fun C => (C*of M b).price p≤(C*of L a).price p) C ?_
 intro D N c
 rw [of_mul,of_mul,price_of,price_of]
 refine p.price_select (fun x => (x.1,f x.2))
  (morph_fst.prod (hf.comp morph_snd)) (by simp [hb]) (fun x hx => ?_)
 obtain ⟨l,hl⟩ : ∃ l,c l x.1*b l x.2≠0:=
  by_contra fun e => hx (finsum_eq_zero_of_forall_eq_zero (fun l => by_contra fun g => e ⟨l,g⟩))
 exact add_le_add le_rfl (hc l x.2 (right_ne_zero_of_mul hl))
variable (p:TF P K)
@[simp] theorem price_mul_cash (A:Factor P K Λ) (c:ℝ):
  (A*cash c).price p=A.price p+c:=by
 refine Factor.induction (motive:=fun A => (A*cash c).price p=A.price p+c) A ?_
 intros; rw [of_mul_cash,price_of,price_of,p.price_shift]
@[simp] theorem price_cash_mul (A:Factor P K Λ) (c:ℝ):
  (cash c*A).price p=c+A.price p:=by
 rw [mul_comm,price_mul_cash,add_comm]
lemma price_one:
  (1:Factor P K Λ).price p=wbIncl (p.logVal (Nat.card Λ:K)):=by
 let:=Fintype.ofFinite Λ
 rw [one_def,price_of,p.price_tiny _ _ ()]
 simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
lemma price_pull_equiv [Finite Γ] (e:Γ ≃ Λ) (A:Factor P K Λ):
  (pull e A).price p=A.price p:=by
 cases A using Factor.induction
 rw [pull_of,price_of,price_of]
 congr 1; funext _
 exact finsum_eq_of_bijective e e.bijective (fun _ => rfl)
lemma price_prod [Finite Γ] (A:Factor P K Λ) (B:Factor P K Γ):
  (pull (@Prod.fst Λ Γ) A*pull Prod.snd B).price p =
   A.price p+B.price p:=by
 let:=Fintype.ofFinite Λ
 let:=Fintype.ofFinite Γ
 cases A using Factor.induction; cases B using Factor.induction
 rw [pull_of,pull_of,of_mul,price_of,price_of,price_of,←p.price_prod]
 congr 1; funext _
 simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
 exact Finset.sum_comm
lemma price_mul_const (A:Factor P K Λ) (B:Factor P K Unit):
  (A*pull (fun _ => ()) B).price p=A.price p+B.price p:=by
 rw [←price_prod,←price_pull_equiv p (Equiv.prodPUnit Λ).symm
  (pull _ A*pull _ B),map_mul,pull_pull,pull_pull]
 change _=Factor.price (pull id A*_) _
 rw [pull_id]
lemma price_mul_fixed (A:Factor P K Λ) (L:Layout P I) (a:I → K):
  (A*of L (fun _ => a)).price p=A.price p+p.price L a:=by
 simpa [price_of,finsum_unique] using price_mul_const p A (of L (fun _ => a))
lemma price_pi {T:Type} [Fintype T] {Λ:T → Type} [∀ t,Finite (Λ t)]
  (A : ∀ t,Factor P K (Λ t)):
  (∏ t,pull (fun l : ∀ t,Λ t => l t) (A t)).price p = ∑ t,(A t).price p:=by
 classical
 let : ∀ t,Fintype (Λ t):=fun t => Fintype.ofFinite _
 rw [←show (fun t => of _ _)=A from funext (fun t => of_repr (A t))]
 simp only [pull_of,prod_of,price_of, ← TF.price_pi]
 congr 1; funext i
 simp [finsum_eq_sum_of_fintype,Fintype.prod_sum]
lemma price_map (f:Q → P) (A:Factor Q K Λ):
  (map f A).price p=A.price (p.pull f):=by
 cases A using Factor.induction; rw [map_of,price_of,price_of,TF.price_pull]
lemma price_mapCoeff {k:Type} [Field k] (f:k →+* K) (A:Factor P k Λ):
  (Factor.mapCoeff f A).price p=A.price (p.pullCoeff f):=by
 let:=Fintype.ofFinite Λ
 cases A using Factor.induction; rw [mapCoeff_of,price_of,price_of,TF.price_pullCoeff]
 simp [finsum_eq_sum_of_fintype]
lemma price_scale (u:ℝ) (hu:0<u) (A:Factor P K Λ):
  (scale u A).price (p.scale u hu)=u*A.price p:=by
 cases A using Factor.induction; rw [scale_of,price_of,price_of,TF.price_scale]
variable {p}
lemma price_invariant {f} (hf:p.Invariant f) (A:Factor P K Λ):
  (map f A).price p=A.price p:=by
 rw [price_map,show p.pull f=p from TF.ext hf]
lemma price_homogeneous {dil} (hp:p.Homogeneous dil)
  {u} (hu:0<u) (A:Factor P K Λ):
  (map (dil u) (scale u A)).price p=u*A.price p:=by
 rw [price_map,←price_scale p u hu]
 suffices p.pull (dil u)=p.scale u hu by rw [this]
 apply TF.ext
 intro a
 by_cases h:a.NZ
 · rw [←TF.coe_real _ h, ←TF.coe_real _ h,TF.pull_real,TF.scale_real,hp hu a]
 rw [(TF.eq_bot_iff ..).mpr h,(TF.eq_bot_iff ..).mpr h]
section
variable [PseudoMetricSpace P] {u:ℝ} {A B C:Factor P K Λ}
lemma Interp.price_le (h:Interp u A B C) (hp:p.Realizes) (hu:u∈Set.Icc (0:ℝ) 1):
  C.price p ≤ ↑(1-u)*A.price p+u*B.price p:=by
 obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩:=h
 simp only [price_of]
 exact p.price_interp hp hu h _
lemma Interp.cost_le (h:Interp u A B C) (hp:p.Realizes) (hu:u∈Set.Icc (0:ℝ) 1)
  (ha:A.Bdd p) (hb:B.Bdd p):
  C.Bdd p∧C.cost p≤(1-u)*A.cost p+u*B.cost p:=by
 have hi:=h.price_le hp hu
 rw [ha.price_eq,hb.price_eq,←EReal.coe_mul,←EReal.coe_mul,←EReal.coe_add] at hi
 have hc:C.Bdd p:=by
  refine ⟨?_,(lt_of_le_of_lt hi (EReal.coe_lt_top _)).ne⟩
  obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩:=h
  simpa [price_of] using ha.ne_bot
 exact ⟨hc,hc.le_iff.mp hi⟩
end
variable (p)
lemma le_price_record (A:Factor P K Λ) (x:P) (f:Λ → I):
  A.price p≤(A*record x f).price p:=by
 classical
 rw [record_def]
 nth_rw 1 [←mul_one A]
 rw [one_def]
 apply price_kernel₀ p A (fun _ _ => 1)
 · exact Sep.const _
 · simp
 · intro l j
   refine (Set.finite_singleton (f l)).subset ?_
   intro i h
   simp at h
   exact h.symm
 · intro l j
   rw [finsum_eq_single _ (f l)]
   · simp
   · intro i h; simp [Ne.symm h]
omit [Finite Λ] in
lemma prod_record_univ {T:Type} [Fintype T]
  (x:T → P) (f:Λ → I) [DecidableEq I]:
  ∏ t,record (x t) f =
   of ((Format.legs x).layout)
    (fun l i => if ∀ t,f l=i t then (1:K) else 0):=by
 classical
 simp only [record_def,prod_of]
 refine of_congr (Layout.ext rfl ?_) ?_
 · funext; simp
 · intro l i; simp [Finset.prod_boole]
omit [Finite Λ] in
lemma prod_record (s:Finset P) (f:Λ → I) [DecidableEq I]:
  ∏ x∈s,record x f =
   of ((Format.legs ((↑):s → P)).layout)
    (fun l i => if ∀ t,f l=i t then (1:K) else 0):=by
 rw [←s.prod_attach]
 exact prod_record_univ _ f
lemma price_diag [Nonempty Λ] (s:Finset P) (hs:s.Nonempty):
  (∏ x∈s,record x (id:Λ → Λ)).price p =
   ↑(p.width s*Real.log (Nat.card Λ)):=by
 classical
 rw [prod_record,price_of,p.price_eq_eval,p.eval_const,WithBot.coe_zero,add_zero,
  ← wbIncl_coe,← p.diag s Λ]
 change _=wbIncl (p.on (Format.legs ((↑):s → P))
   (fun i:s → Λ => if ∃ x,i=fun _ => x then 1 else 0))
 congr 2; funext i
 split
 next h =>
  obtain ⟨x,rfl⟩:=h
  rw [finsum_eq_single _ x]
  · simp
  · intro y hy
    have:Nonempty ↑s:=hs.to_subtype
    simp [hy]
 next h =>
  refine finsum_eq_zero_of_forall_eq_zero fun x => ite_eq_right (fun e => h ⟨x, ?_⟩)
  exact funext fun t => (e t).symm
@[simp] theorem price_record_id [Nonempty Λ] (x:P):
  (record x (id:Λ → Λ)).price p=0:=by
 simpa using price_diag (Λ:=Λ) p {x} (by simp)
end H.Factor
end
namespace H.Bose
section
open MvPolynomial hiding vars rename
open scoped Classical
variable {P Q K R S Λ Γ I J:Type} [Field K]
open Flat
variable [Finite Λ] (p:TF P K) (t:ℝ) (ρ:R → Pair P) (A:Factor P K Λ)
lemma kernel
  {L:Layout P I} {M:Layout P J} {a:Λ → I → K} {b:Λ → J → K}
  {δ:ℝ} (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(δ+L.score i-M.score j))
  (hb : ∀ l j, ∃ s:Finset I,
   (∀ i,a l i≠0 → k i j≠0 → i∈s) ∧
   b l j = ∑ i∈s,a l i*k i j):
  (A*Factor.of M b).price p≤(A*Factor.of L a).price p+δ:=by
 choose s ha hb using hb
 have hf l j:Function.support (fun i => a l i*k i j)⊆s l j:=
  fun i h => (mul_ne_zero_iff.mp h).elim (ha l j i)
 exact Factor.price_kernel p A k hs hc
  (fun l j => (s l j).finite_toSet.subset (hf l j))
  (fun l j => (hb l j).trans (finsum_eq_sum_of_support_subset _ (hf l j)).symm)
lemma select
  {L:Layout P I} {M:Layout P J} {a:Λ → I → K} {b:Λ → J → K}
  (f:J → I) (w:J → K)
  (hf:M.fmt.Morph L.fmt f) (hw:M.fmt.Sep w)
  (hc : ∀ j,p.logVal (w j) ≤ ↑(L.score (f j)-M.score j))
  (hb : ∀ l j,b l j=a l (f j)*w j):
  (A*Factor.of M b).price p≤(A*Factor.of L a).price p:=by
 rw [← add_zero ((A*Factor.of L a).price p:EReal),← EReal.coe_zero]
 refine kernel p A (fun i j => (if i=f j then 1 else 0)*w j)
  ((Format.Sep.delta _ _ Format.morph_fst (fun _ _ _ h => hf h.2)).mul hw.snd) ?_ ?_
 · intro i j
   by_cases h:i=f j
   · simpa [h] using hc j
   · simp [h]
 · intro l j
   exact ⟨{f j},by simp; exact fun _ _ h _ => h,by simp [hb]⟩
lemma price_local
  {L:Layout P I} {M:Layout P J}
  {a:Λ → I → MvPolynomial R K} {b:Λ → J → MvPolynomial R K}
  (D:Factor P (MvPolynomial R K) Λ) {δ:ℝ} (x:P)
  (hL : ∀ i j,L.fmt.agrees x i j → i=j)
  (hM : ∀ i j,M.fmt.agrees x i j → i=j)
  (hb : ∀ j, ∃ (d:Finset I) (w:I → K),
   (∀ i∈d,p.logVal (w i) ≤ ↑(δ+L.score i-M.score j)) ∧
   ∀ l,b l j = ∑ i∈d,a l i*C (w i)):
  (A*pack t ρ (Factor.of M b*D)).price p ≤
   (A*pack t ρ (Factor.of L a*D)).price p+δ:=by
 cases D using Factor.induction with | of T N c =>
 rw [Factor.of_mul,Factor.of_mul,pack_of,pack_of]
 choose d w hw e using hb
 refine kernel p A (fun i j =>
  (if (i.1.2,i.2)=(j.1.2,j.2) then 1 else 0) *
  (if i.1.1∈d j.1.1 then w j.1.1 i.1.1 else 0)) ?_ ?_ ?_
 · refine Format.Sep.mul (Format.Sep.delta (G:=(N.prod (rows t ρ)).fmt) _ _
    (fun _ _ _ h => ⟨h.1.1.2,h.1.2⟩) (fun _ _ _ h => ⟨h.2.1.2,h.2.2⟩))
    (Format.Local.sep (p:=x) ?_)
   intro _ _ h
   beta_reduce
   rw [hL _ _ h.1.1.1,hM _ _ h.2.1.1]
 · intro i j
   split
   · rename_i e
     split
     · rename_i h
       rw [one_mul]
       refine (hw _ _ h).trans (WithBot.coe_le_coe.mpr ?_)
       obtain ⟨g,h⟩:=Prod.mk.inj e
       simp only [Layout.prod_score,g,h]
       exact le_of_eq (by ring)
     · simp
   · simp
 · rintro l ⟨⟨j,z⟩,m⟩
   refine ⟨(d j).image (fun i => ((i,z),m)),?_,?_⟩
   · rintro ⟨⟨i,y⟩,n⟩ _ h
     simp at h
     obtain ⟨hi,rfl,rfl,-⟩:=h
     exact Finset.mem_image_of_mem _ hi
   · simp only [e,Finset.sum_mul,coeff_sum]
     rw [Finset.sum_image (by intro i _ i' _ g; exact congrArg (fun z => z.1.1) g)]
     refine Finset.sum_congr rfl fun i hi => ?_
     rw [mul_right_comm]
     simp [hi]
     rw [mul_comm,coeff_C_mul,mul_comm]
def val (s:Bose P R K Λ):EReal:=
 (A*fac t ρ s).price p
variable {s s':Bose P R K Λ} {z w:Signal R K Λ}
lemma val_nil:val p t ρ A []=A.price p:=by rw [val,fac_nil_impl,mul_one]
lemma val_perm (h:s.Perm s'):val p t ρ A s=val p t ρ A s':=by
 rw [val,val,fac_perm_impl t ρ h]
lemma le_cons (a):val p t ρ A s≤val p t ρ A (a::s):=by
 rw [val,val,fac_pf,fac_pf,pf_cons]
 cases pf t s using Factor.induction
 rw [pack_of,tap,Factor.of_mul,pack_of]
 exact Factor.price_select p A (fun i => ((0,i.1),i.2))
  (fun _ _ _ h => ⟨⟨fun _ => rfl,h.1⟩,h.2⟩) (by simp) (by simp [leg])
lemma le_of_plus0 {a b:EReal} (h:a≤b + ↑(0:ℝ)):a≤b:=by simpa using h
lemma val_dup {a} (h:a∈s):val p t ρ A (a::s)=val p t ρ A s:=by
 refine le_antisymm ?_ (le_cons ..)
 have e:=List.perm_cons_erase h
 rw [val_perm p t ρ A (e.cons a),val_perm p t ρ A e]
 rw [val,val,fac_pf,fac_pf,pf_cons,pf_cons,←mul_assoc,tap,Factor.of_mul]
 apply le_of_plus0
 refine price_local p t ρ A _ (δ:=0) a.2.1 (fun _ _ h => h rfl)
  (fun _ _ h => Prod.ext (h.1 rfl) (h.2 rfl)) ?_
 intro j
 exact ⟨{j.1+j.2},fun _ => 1,by simp [leg,mul_add],by simp [pow_add]⟩
lemma le_append (s s':Bose P R K Λ):val p t ρ A s≤val p t ρ A (s' ++ s):=by
 induction s' with
 | nil => exact le_rfl
 | cons a _ ih => exact ih.trans (le_cons ..)
lemma price_mono_impl (h:s⊆s'):val p t ρ A s≤val p t ρ A s':=by
 refine (le_append p t ρ A s s').trans ?_
 rw [val_perm p t ρ A List.perm_append_comm]
 induction s with
 | nil => exact le_rfl
 | cons a s ih =>
   obtain ⟨ha,hs⟩:=List.cons_subset.mp h
   rw [List.cons_append,val_dup p t ρ A (List.mem_append_right s ha)]
   exact ih hs
lemma val_two {x:P} {a b:ℝ} (h:(z,x,a)∈s) (g:(w,x,b)∈s)
  {v:Signal R K Λ} {c δ:ℝ}
  (hv : ∀ j:ℕ, ∃ (d:Finset (ℕ×ℕ)) (f:ℕ×ℕ → K),
   (∀ i∈d,p.logVal (f i) ≤ ↑(δ+(a/t*i.1+b/t*i.2)-c/t*j)) ∧
   ∀ l,v l^j = ∑ i∈d,z l^i.1*w l^i.2*C (f i)):
  val p t ρ A ((v,x,c)::s)≤val p t ρ A s+δ:=by
 conv_rhs =>
  rw [←val_dup p t ρ A g,←val_dup p t ρ A (List.mem_cons_of_mem (w,x,b) h)]
 rw [val,val,fac_pf,fac_pf,pf_cons,pf_cons,pf_cons,←mul_assoc,tap,tap,tap,Factor.of_mul]
 exact price_local p t ρ A _ x (fun _ _ h => Prod.ext (h.1 rfl) (h.2 rfl))
  (fun _ _ h => h rfl) hv
lemma price_mul_impl {x:P} {a b:ℝ} (h:(z,x,a)∈s) (g:(w,x,b)∈s):
  val p t ρ A ((z*w,x,a+b) :: s)=val p t ρ A s:=by
 refine le_antisymm (le_of_plus0 (val_two p t ρ A h g ?_)) (le_cons ..)
 intro j
 exact ⟨{(j,j)},fun _ => 1,by simp [add_div,add_mul],by simp [mul_pow]⟩
lemma log_nat (v:LogVal K) (n:ℕ):v n≤0:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Nat.cast_succ]; exact (v.map_add_le_max ..).trans (max_le ih (by simp))
lemma log_neg_one (v:LogVal K):v (-1)=0:=by
 have h:=v.map_mul (-1) (-1)
 simp at h
 generalize v.toFun (-1)=a at h ⊢
 cases a <;> simp [←WithBot.coe_zero,←WithBot.coe_add] at h ⊢
 linarith
lemma log_pow (v:LogVal K) (x:K) (n:ℕ):v (x^n)=n•v x:=by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,v.map_mul,ih,succ_nsmul]
lemma price_add_impl {a} (h:(z,a)∈s) (g:(w,a)∈s):
  val p t ρ A ((z+w,a) :: s)=val p t ρ A s:=by
 refine le_antisymm (le_of_plus0 (val_two p t ρ A h g ?_)) (le_cons ..)
 intro j
 refine ⟨(Finset.range (j+1)).image (fun m => (m,j-m)),fun i => j.choose i.1,?_,?_⟩
 · intro i hi
   obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hi
   have:=Nat.le_of_lt_succ (Finset.mem_range.mp hm)
   simpa [Nat.cast_sub this,mul_sub] using log_nat p.logVal (j.choose m)
 · intro l
   rw [Pi.add_apply,add_pow,Finset.sum_image (by intro _ _ _ _ e; exact congrArg Prod.fst e)]
   simp
lemma price_neg_impl {a} (h:(z,a)∈s):
  val p t ρ A ((-z,a) :: s)=val p t ρ A s:=by
 refine le_antisymm (le_of_plus0 (val_two p t ρ A h h ?_)) (le_cons ..)
 intro j
 exact ⟨{(j,0)},fun _ => (-1)^j,by simp [log_pow,log_neg_one],
  by simp [←mul_pow]⟩
lemma price_lower_impl {x:P} {a b:ℝ} (ht:0<t) (h:(z,x,a)∈s) (hb:b≤a):
  val p t ρ A ((z,x,b) :: s)=val p t ρ A s:=by
 refine le_antisymm (le_of_plus0 (val_two p t ρ A h h ?_)) (le_cons ..)
 intro j
 refine ⟨{(j,0)},fun _ => 1,?_,by simp⟩
 simp [←WithBot.coe_zero]
 exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
theorem price_root_impl {x : P} {a b : ℝ} {m : ℕ} (ht : 0 < t) (hm : 0 < m)
  (h:(z,x,a)∈s) (g:(z^m,x,m*b)∈s) (hab:a≤b):
  val p t ρ A ((z,x,b) :: s)≤val p t ρ A s + ↑(((m:ℝ)-1)*(b-a)/t):=by
 refine val_two p t ρ A h g ?_
 intro j
 refine ⟨{(j % m,j/m)},fun _ => 1,?_,by simp [←pow_mul,←pow_add,Nat.mod_add_div]⟩
 simp [←WithBot.coe_zero]
 have e:(j:ℝ)=(j % m:ℕ)+(m:ℝ)*(j/m:ℕ):=by
  exact_mod_cast (Nat.mod_add_div j m).symm
 rw [e]
 have f : ((j % m : ℕ):ℝ) ≤ m - 1 := by
  rw [le_sub_iff_add_le]; exact_mod_cast Nat.mod_lt j hm
 have g:=div_nonneg (mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr hab)) ht.le
 rw [← sub_nonneg]
 convert g using 1
 ring
omit [Finite Λ] in
lemma fac_const (v:Λ → K) (a:Pair P):
  fac t ρ ((Signal.C v,a)::s) =
   Factor.of (leg t a) (fun l j => v l^j)*fac t ρ s:=by
 rw [← List.singleton_append,fac_append_impl t ρ (by simp),fac_pf,pf_cons,pf_nil,mul_one,tap]
 congr 1
 convert pack_C t ρ _ using 2
 simp
lemma price_held_impl {a:Pair P} {v:Λ → K}
  (h:A.Holds a.1 v) (hz : ∀ l,p.logVal (v l) ≤ ↑(-a.2/t)):
  val p t ρ A ((Signal.C v,a) :: s)=val p t ρ A s:=by
 refine le_antisymm ?_ (le_cons ..)
 rw [val,val,fac_const,mul_comm (Factor.of ..),←mul_assoc]
 let f:Λ → Set.range v:=Set.rangeFactorization v
 have hv:(A*fac t ρ s).Holds a.1 f:=
  fun _ _ e => Subtype.ext ((h.mul _) e)
 conv_rhs => rw [←hv.mul_record,Factor.record_def]
 refine le_of_plus0 (kernel p _ (fun i j => i.1^j) ?_ ?_ ?_)
 · refine Format.Local.sep (p:=a.1) ?_
   exact fun _ _ g => congrArg₂ _ (congrArg Subtype.val (g.1 rfl)) (g.2 rfl)
 · rintro ⟨_,l,rfl⟩ j
   rw [log_pow]
   refine (nsmul_le_nsmul_right (hz l) j).trans ?_
   rw [←WithBot.coe_nsmul]
   simp [leg,nsmul_eq_mul,neg_div,mul_comm]
 · intro l j
   refine ⟨{f l},fun i hi _ => ?_,by simp [f]⟩
   contrapose! hi
   simp at hi
   simp [Ne.symm hi]
lemma le_of_const_impl {a:Pair P} {v:K}
  (hb:(A*fac t ρ s).Bdd p) (h:(Signal.C (fun _ => v),a)∈s):
  p.logVal v ≤ ↑(-a.2/t):=by
 have e:=(val_dup p t ρ A h).le
 rw [val,val,fac_const,mul_comm (Factor.of ..),←mul_assoc,
   Factor.price_mul_fixed,hb.price_eq] at e
 have f:=(p.entry_le_price (leg t a) (fun j => v^j) 1).trans
  (show _≤0 from EReal.addLECancellable_coe ((A*fac t ρ s).cost p)
   (by rwa [add_zero]))
 rw [neg_div,←wbIncl.le_iff_le]
 apply EReal.addLECancellable_coe (a.2/t)
 simpa [leg,←EReal.coe_neg,←EReal.coe_add,add_comm] using f
lemma price_row_impl (r):
  val p t ρ A ((Signal.X r,ρ r) :: s)=val p t ρ A s:=by
 refine le_antisymm ?_ (le_cons ..)
 rw [val,val,fac_pf,fac_pf,pf_cons,tap]
 cases pf t s using Factor.induction with | of I L c =>
 rw [Factor.of_mul,pack_of,pack_of]
 refine select p A (fun j => (j.1.2,j.2-Finsupp.single r j.1.1))
  (fun j => if j.1.1≤j.2 r then 1 else 0) ?_ ?_ ?_ ?_
 · intro x i j h
   refine ⟨h.1.2,fun s hs => ?_⟩
   dsimp
   rw [h.2 s hs]
   by_cases e:r=s
   · subst s; rw [h.1.1 hs]
   · simp [e]
 · refine Format.Local.sep (p:=(ρ r).1) ?_
   intro i j h
   beta_reduce
   rw [h.1.1 rfl,h.2 r rfl]
 · rintro ⟨⟨m,i⟩,n⟩
   split
   · rename_i h
     have e:=rows_add t ρ (n-Finsupp.single r m) (Finsupp.single r m)
     rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)] at e
     simp only [Layout.prod_score]
     rw [e]
     simp [leg,neg_div,←WithBot.coe_zero]
     linarith
   · simp
 · rintro l ⟨⟨m,i⟩,n⟩
   simp [X_pow_eq_monomial,coeff_monomial_mul',Finsupp.single_le_iff]
end
section
open MvPolynomial hiding vars rename
open scoped Classical
variable {P Q K R S Λ Γ I J:Type} [Field K]
open Flat
section
variable [Finite Λ] (p:TF P K) (t:ℝ) (ρ:R → Pair P)
variable (A:Factor P K Λ) {s s':Bose P R K Λ}
lemma val_mono (h:s⊆s'):val p t ρ A s≤val p t ρ A s':=
 price_mono_impl p t ρ A h
lemma val_congr (h : ∀ a,a∈s ↔ a∈s'):val p t ρ A s=val p t ρ A s':=
 le_antisymm (val_mono _ _ _ _ <| fun _ => (h _).mp)
  (val_mono _ _ _ _ <| fun _ => (h _).mpr)
def Has (s:Bose P R K Λ) (z:Signal R K Λ) (a:Pair P):Prop:=
 ∀ ⦃u⦄,s⊆u → val p t ρ A ((z,a)::u)=val p t ρ A u
namespace Has
variable {p t ρ A}
variable {z w:Signal R K Λ} {a:Pair P}
lemma mono (h:Has p t ρ A s z a) (g:s⊆s'):Has p t ρ A s' z a:=
 fun _ e => h (fun _ h => e (g h))
lemma mem (h:(z,a)∈s):Has p t ρ A s z a:=
 fun _ g => val_dup p t ρ A (g h)
lemma eq (h:Has p t ρ A s z a):
  val p t ρ A ((z,a)::s)=val p t ρ A s:=h (by exact fun _ h => h)
lemma append (h : ∀ a∈s',Has p t ρ A s a.1 a.2):
  val p t ρ A (s' ++ s)=val p t ρ A s:=by
 induction s' with
 | nil => rfl
 | cons a s' ih =>
   exact (h a (by simp) (u:=s' ++ s) (List.subset_append_right s' _)).trans
    (ih fun _ g => h _ (List.mem_cons_of_mem _ g))
lemma bound (h : ∀ a∈s',Has p t ρ A s a.1 a.2):
  val p t ρ A s'≤val p t ρ A s:=
 (val_mono _ _ _ _ (List.subset_append_left _ _)).trans_eq (append h)
lemma via (h:Has p t ρ A s' z a)
  (g : ∀ a∈s',Has p t ρ A s a.1 a.2):Has p t ρ A s z a:=by
 intro u hu
 refine le_antisymm ((val_mono p t ρ A
  (List.cons_subset_cons _ (List.subset_append_right s' _))).trans_eq ?_) (le_cons ..)
 exact (h (List.subset_append_left _ _)).trans (append (fun _ ha => (g _ ha).mono hu))
lemma row (r:R):Has p t ρ A s (Signal.X r) (ρ r):=
 fun _ _ => price_row_impl ..
lemma held {v:Λ → K} (h:A.Holds a.1 v) (hz : ∀ l,p.logVal (v l) ≤ ↑(-a.2/t)):
  Has p t ρ A s (Signal.C v) a:=fun _ _ => price_held_impl _ _ _ _ h hz
lemma zero:Has p t ρ A s 0 a:=by
 rw [←Signal.C.map_zero]
 exact held (fun _ _ _ => rfl) (by simp)
lemma neg (h:Has p t ρ A s z a):Has p t ρ A s (-z) a:=
 via (s':=[(z,a)]) (fun _ g => price_neg_impl _ _ _ _ (g (by simp))) (by simpa)
lemma lower {x:P} {c d:ℝ} (ht:0<t) (h:Has p t ρ A s z (x,d)) (hc:c≤d):
  Has p t ρ A s z (x,c):=
 via (s':=[(z,x,d)]) (fun _ g => price_lower_impl _ _ _ _ ht (g (by simp)) hc) (by simpa)
lemma add (h:Has p t ρ A s z a) (g:Has p t ρ A s w a):
  Has p t ρ A s (z+w) a:=by
 apply via (s':=[(z,a),(w,a)])
 · exact fun _ e => price_add_impl _ _ _ _ (e (by simp)) (e (by simp))
 · rintro x hx
   simp at hx; rcases hx with rfl|rfl <;> assumption
lemma sub (h:Has p t ρ A s z a) (g:Has p t ρ A s w a):
  Has p t ρ A s (z-w) a:=by simpa [sub_eq_add_neg] using h.add g.neg
def group (p:TF P K) (t:ℝ) (ρ:R → Pair P) (A:Factor P K Λ) (s:Bose P R K Λ) (a:Pair P):
  AddSubgroup (Signal R K Λ) :=
 { carrier:={z | Has p t ρ A s z a}
 , add_mem':=add
 , neg_mem':=neg
 , zero_mem':=zero }
end Has
variable [PseudoMetricSpace P] {p}
lemma val_interp (hp:p.Realizes) {u:ℝ} (hu:u∈Set.Icc (0:ℝ) 1)
  {ρ₁ ρ₂ ρ₃:R → Pair P} {a b c:Bose P R K Λ}
  (hs:Zip3 (Tap.Interp u) a b c)
  (hr : ∀ r,Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)):
  val p t ρ₃ A c ≤ ↑(1-u)*val p t ρ₁ A a+u*val p t ρ₂ A b:=
 ((Factor.Interp.refl _ A).mul
  (fac_interp_impl _ hs (fun _ _ => hr _))).price_le hp hu
variable {t ρ A}
lemma Has.interp (hp:p.Realizes) {u:ℝ} (hu:u∈Set.Icc (0:ℝ) 1)
  {a b c:Pair P} (hi:Pair.Interp u a b c)
  {z} (ha:Has p t ρ A s z a) (hb:Has p t ρ A s z b):
  Has p t ρ A s z c:=by
 intro d e
 have h:=val_interp t A hp hu (a:=(z,a)::d) (b:=(z,b)::d) (c:=(z,c)::d)
  (.cons ⟨rfl,rfl,hi⟩ (.of_refl (fun _ _ => .refl ..))) (fun r => .refl _ (ρ r))
 rw [ha e,hb e] at h
 refine le_antisymm (h.trans ?_) (le_cons ..)
 rw [← EReal.right_distrib_of_nonneg,←EReal.coe_add,sub_add_cancel,EReal.coe_one,one_mul]
 · exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hu.2)
 · exact EReal.coe_nonneg.mpr hu.1
end
def wt (d:R → ℤ) (m:R →₀ ℕ):ℤ:=m.sum fun r k => d r*k
lemma wt_add (d:R → ℤ) (m n):wt d (m+n)=wt d m+wt d n:=by
 unfold wt
 exact Finsupp.sum_add_index' (by simp) (by simp [mul_add])
structure High (d:R → ℤ) (x:ℤ) (a b:Signal R K Λ):Prop where
 vanish (l:Λ) (m) (h:x<wt d m):AddMonoidAlgebra.coeff (a l) m=0
 eq (l:Λ) (m):AddMonoidAlgebra.coeff (b l) m=if wt d m=x then AddMonoidAlgebra.coeff (a l) m else 0
namespace High
variable {d:R → ℤ} {x y:ℤ} {a b a' b':Signal R K Λ}
lemma zero:High d x (0:Signal R K Λ) 0 where
 vanish:=by simp
 eq:=by simp
lemma neg (h:High d x a b):High d x (-a) (-b) where
 vanish l m hm:=by simp [h.vanish l m hm]
 eq l m:=by by_cases e:wt d m=x <;> simp [h.eq,e]
lemma add (h:High d x a b) (g:High d x a' b'):
  High d x (a+a') (b+b') where
 vanish l m hm:=by simp [h.vanish l m hm,g.vanish l m hm]
 eq l m:=by by_cases e:wt d m=x <;> simp [h.eq,g.eq,e]
lemma mul (h:High d x a b) (g:High d y a' b'):
  High d (x+y) (a*a') (b*b') where
 vanish l m e:=by
  rw [Pi.mul_apply,coeff_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mem_antidiagonal.mp hi,wt_add] at e
  by_cases h':x<wt d i.1
  · rw [h.vanish _ _ h',zero_mul]
  · rw [g.vanish _ _ (by omega),mul_zero]
 eq l m:=by
  simp only [Pi.mul_apply,coeff_mul]
  split
  · rename_i e
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mem_antidiagonal.mp hi,wt_add] at e
    rw [h.eq,g.eq]
    rcases lt_trichotomy x (wt d i.1) with h'|h'|h'
    · simp [h.vanish _ _ h']
    · simp [h'.symm,show wt d i.2=y by omega]
    · simp [g.vanish l i.2 (by omega)]
  · rename_i e
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mem_antidiagonal.mp hi,wt_add] at e
    rw [h.eq,g.eq]
    split_ifs <;> first | omega | simp
lemma self (h : ∀ l m,AddMonoidAlgebra.coeff (a l) m≠0 → wt d m=x):
  High d x a a where
 vanish l m hm:=by by_contra e; exact hm.ne' (h _ _ e)
 eq l m:=by split; rfl; exact not_ne_iff.mp (mt (h _ _) ‹_›)
lemma vars_zero (h : ∀ r∈a.vars,d r=0):
  High d 0 a a:=by
 refine self (fun l m hm => Finset.sum_eq_zero ?_)
 intro r hr
 have g:=h r ⟨l,(mem_vars_iff_mem_support _).mpr ⟨m,mem_support_iff.mpr hm,hr⟩⟩
 simp [g]
lemma one:High d 0 (1:Signal R K Λ) 1:=
 vars_zero (by simp [Signal.vars])
lemma X (r:R):High d (d r) (Signal.X r:Signal R K Λ) (Signal.X r):=by
 refine self (fun l m hm => ?_)
 simp [coeff_X] at hm
 subst m
 simp [wt]
lemma drop (h:High d x a b) (e:x<y):High d y a 0 where
 vanish l m hm:=h.vanish _ _ (e.trans hm)
 eq l m:=by
  simp only [Pi.zero_apply,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  split
  · rw [h.vanish _ _ (by omega)]
  · rfl
lemma pow (h:High d x a b) (n:ℕ):High d (n*x) (a^n) (b^n):=by
 induction n with
 | zero => simpa using (one (d:=d) (K:=K) (Λ:=Λ))
 | succ n ih => simpa [pow_succ,add_mul] using ih.mul h
end High
def FacePair (d:R → ℤ) (a b:Tap P R K Λ):Prop:=
 a.2=b.2 ∧ ∃ x,High d x a.1 b.1
abbrev Face (d:R → ℤ):=List.Forall₂ (FacePair d (P:=P) (K:=K) (Λ:=Λ))
variable {d:R → ℤ} {s s':Bose P R K Λ}
lemma pf_face (t:ℝ) (h:Face d s s'):
  ∃ (I:Type) (L:Layout P I) (a b:Λ → I → MvPolynomial R K) (x:I → ℤ),
   pf t s=Factor.of L a∧pf t s'=Factor.of L b∧L.fmt.ASep x ∧
   ∀ i,High d (x i) (a · i) (b · i):=by
 induction h with
 | nil =>
   rw [pf_nil,Factor.one_def]
   exact ⟨_,_,_,_,fun _ => 0,rfl,rfl,(fun _ _ _ => rfl),fun _ => High.one⟩
 | cons ha _ ih =>
   obtain ⟨e,y,hy⟩:=ha
   obtain ⟨I,L,a,b,x,f,g,hx,h⟩:=ih
   rw [pf_cons,pf_cons,f,g,tap,tap,e,Factor.of_mul,Factor.of_mul]
   refine ⟨_,_,_,_,fun i:ℕ×I => i.1*y+x i.2,rfl,rfl,Format.ASep.add ?_ hx.snd,
    fun i => (hy.pow i.1).mul (h i.2)⟩
   exact Format.Local.asep (fun _ _ h => congrArg (fun n:ℕ => (n:ℤ)*y) (h.1 rfl))
lemma val_face [Finite Λ] (p:TF P K) (t:ℝ) (ρ:R → Pair P) (A:Factor P K Λ)
  (h:Face d s s'):
  val p t ρ A s'≤val p t ρ A s:=by
 obtain ⟨I,L,a,b,x,f,g,hx,h⟩:=pf_face t h
 cases A using Factor.induction with | of J M c =>
 rw [val,val,fac_pf,fac_pf,f,g,pack_of,pack_of,Factor.of_mul,Factor.of_mul,
   Factor.price_of,Factor.price_of]
 let y:=fun i:J×I×(R →₀ ℕ) => wt d i.2.2 + -x i.2.1
 have hw:(rows t ρ).fmt.ASep (wt d):=Format.degrees_asep _ _ (wt_add d)
 have hn:L.fmt.ASep (fun i => -x i):=by intro u i j; rw [←neg_add,←neg_add,hx]
 refine le_trans ?_ (p.price_face _ _ y 0 (hw.snd.add hn.fst).snd ?_)
 · apply le_of_eq; congr 1
   funext i
   simp [Set.indicator,y,←sub_eq_add_neg,sub_eq_zero,(h _).eq]
   split <;> simp [*]
 · intro i hi
   by_contra! e
   have:x i.2.1<wt d i.2.2:=by simpa [y,←sub_eq_add_neg] using e
   simp [(h _).vanish _ _ this] at hi
lemma Face.of_map {f g:I → Tap P R K Λ} {l:List I}
  (h : ∀ i∈l,FacePair d (f i) (g i)):Face d (l.map f) (l.map g):=by
 induction l with
 | nil => exact .nil
 | cons i l ih =>
   exact .cons (h i (by simp)) (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))
lemma Face.self (h : ∀ a∈s,FacePair d a a):Face d s s:=by
 simpa using (Face.of_map (f:=id) (g:=id) h)
lemma Face.zero (h : ∀ r∈vars s,d r=0):Face d s s:=
 Face.self (fun a ha => ⟨rfl,0,High.vars_zero (fun _ hr => h _ ⟨a,ha,hr⟩)⟩)
end
section
open MvPolynomial hiding vars rename
open scoped Classical
variable {P Q K R S Λ Γ I J:Type} [Field K]
open Flat
abbrev Model (P S K:Type) [Field K]:=Bose P S K Unit
def fee (p:TF P K) (t:ℝ) (σ:S → Pair P):Model P S K → EReal:=
 val p t σ 1
lemma fee_eq (p:TF P K) (t:ℝ) (σ:S → Pair P) (m):
  fee p t σ m=(fac t σ m).price p:=by rw [fee,val,one_mul]
section Feed
variable (z:S → Signal R K Λ)
def feed:Signal S K Unit →+* Signal R K Λ:=
 RingHom.pi fun l => (aeval (fun i => z i l)).toRingHom.comp (Pi.evalRingHom _ ())
lemma feed_X (i):feed z (Signal.X i)=z i:=by
 ext l:1
 exact aeval_X ..
def run (m:Model P S K):Bose P R K Λ:=
 m.map fun a => (feed z a.1,a.2)
lemma run_append (m n:Model P S K):
  run z (m ++ n)=run z m ++ run z n:=List.map_append
lemma feed_rename (f:R → I) (a):
  Signal.rename f (feed z a)=feed (fun i => Signal.rename f (z i)) a:=by
 ext l:1
 exact DFunLike.congr_fun (comp_aeval (fun i => z i l) (MvPolynomial.rename f)) (a ())
lemma run_rename (f:R → I) (m:Model P S K):
  rename f (run z m)=run (fun i => Signal.rename f (z i)) m:=by
 simp [rename,run,Function.comp_def,feed_rename]
lemma run_X_map (m:Model P S K) (f:S → R):
  run (fun i => Signal.X (f i)) m=rename f (pull (fun _:Λ => ()) m):=by
 have e (a:Signal S K Unit):feed (fun i => Signal.X (f i)) a =
   Signal.rename f (Signal.pull (fun _:Λ => ()) a):=by
  ext l:1
  exact DFunLike.congr_fun (MvPolynomial.rename_eq_aeval f).symm (a ())
 simp [run,rename,pull,e,Function.comp_def]
lemma run_X (m:Model P S K):
  run (Λ:=Unit) Signal.X m=m:=by
 refine (run_X_map _ id).trans ?_
 have e (a:Signal S K Unit):Signal.rename id (Signal.pull (fun _:Unit => ()) a)=a:=by
  ext l:1; simp
 simp [rename,pull,Function.comp_def,e]
lemma pf_run (t:ℝ) (m:Model P S K):
  ∃ (I:Type) (L:Layout P I) (a:I → MvPolynomial S K),
   pf t m=Factor.of L (fun _ => a) ∧
   pf t (run z m)=Factor.of L (fun l i => aeval (fun j => z j l) (a i)):=by
 induction m with
 | nil =>
   simp only [run,List.map_nil,pf_nil,Factor.one_def]
   exact ⟨_,_,_,rfl,Factor.of_congr rfl (by simp)⟩
 | cons a m ih =>
   obtain ⟨I,L,b,h,g⟩:=ih
   rw [show run z (a::m)=(feed z a.1,a.2)::run z m from rfl,
     pf_cons,pf_cons,h,g,tap,tap,Factor.of_mul,Factor.of_mul]
   refine ⟨_,_,(fun i:ℕ×I => a.1 ()^i.1*b i.2),rfl,Factor.of_congr rfl ?_⟩
   intro l i
   rw [map_mul,map_pow]; rfl
end Feed
def wires [Fintype S] (σ:S → Pair P) (z:S → Signal R K Λ):Bose P R K Λ:=
 Finset.univ.toList.map fun i => (z i,σ i)
def forms (D:Set S):AddSubgroup (Signal S K Unit):=
 AddSubgroup.closure (Signal.X '' D)
lemma forms_X {D:Set S} {i} (h:i∈D):(Signal.X i:Signal S K Unit)∈forms D:=
 AddSubgroup.subset_closure ⟨i,h,rfl⟩
lemma forms_le {D:Set S} {G:AddSubgroup (Signal S K Unit)}
  (h : ∀ i∈D,Signal.X i∈G):forms D≤G:=
 (AddSubgroup.closure_le _).mpr (Set.image_subset_iff.mpr h)
lemma forms_mono {D D':Set S} (h:D⊆D'):
  forms (K:=K) D≤forms D':=forms_le fun _ hi => forms_X (h hi)
def Linear (m:Model P S K):Prop:=
 ∀ a∈m,a.1∈forms Set.univ
lemma feed_add (z w:S → Signal R K Λ) {a} (h:a∈forms Set.univ):
  feed (z+w) a=feed z a+feed w a:=by
 induction h using AddSubgroup.closure_induction with
 | mem a h => obtain ⟨_,_,rfl⟩:=h; simp [feed_X]
 | zero => simp
 | add _ _ _ _ i j => rw [map_add,map_add,map_add,i,j,add_add_add_comm]
 | neg _ _ i => simp [i,add_comm]
lemma High.feed {z w:S → Signal R K Λ} {a} (h:a∈forms Set.univ)
  {d x} (g : ∀ i,High d x (z i) (w i)):
  High d x (Bose.feed z a) (Bose.feed w a):=by
 induction h using AddSubgroup.closure_induction with
 | mem a h =>
   obtain ⟨i,_,rfl⟩:=h
   rw [feed_X,feed_X]; exact g i
 | zero => rw [map_zero,map_zero]; exact .zero
 | add _ _ _ _ i j => rw [map_add,map_add]; exact i.add j
 | neg _ _ i => rw [map_neg,map_neg]; exact i.neg
lemma Face.append {d} {a b c e:Bose P R K Λ}
  (h:Face d a b) (g:Face d c e):
  Face d (a++c) (b++e):=by
 induction h with
 | nil => exact g
 | cons f _ ih => exact .cons f ih
variable [Finite Λ] [Fintype S]
variable (p:TF P K) (t:ℝ) (ρ:R → Pair P) (A:Factor P K Λ)
variable (σ:S → Pair P) (z:S → Signal R K Λ) {s:Bose P R K Λ}
lemma pipe (m:Model P S K) (h : ∀ i,Has p t ρ A s (z i) (σ i)):
  val p t ρ A (run z m ++ s)≤val p t ρ A s+fee p t σ m:=by
 have e:val p t ρ A (wires σ z ++ s)=val p t ρ A s:=
  Has.append (by
   intro a ha
   obtain ⟨i,-,rfl⟩:=List.mem_map.mp ha
   exact h i)
 obtain ⟨I,L,a,f,g⟩:=pf_run z t m
 rw [←e,fee_eq,val,val,←Factor.price_mul_const,mul_assoc,
   fac_pf,fac_pf,fac_pf,pf_append,pf_append,f,g,wires,pf_all]
 cases pf t s using Factor.induction with | of J M b =>
 simp only [Factor.of_mul,pack_of,Factor.pull_of]
 refine le_of_plus0 (kernel p A (fun i j =>
  if (i.1,i.2.1)=((((i.2.2:S → ℕ),j.1.2),j.2),j.1.1) then 1 else 0) ?_ ?_ ?_)
 · exact Format.Sep.delta
    (G:=((((taps t σ).prod M).prod (rows t ρ)).prod L).fmt)
    _ _ (fun _ _ _ e => ⟨e.1.1,e.1.2.1⟩)
    (fun _ _ _ e => ⟨⟨⟨e.1.2.2,e.2.1.2⟩,e.2.2⟩,e.2.1.1⟩)
 · rintro ⟨i,k,d⟩ j
   split
   · rename_i h
     dsimp only at h
     obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
     have e:(rows t σ).score d = -(taps t σ).score d:=by
      rw [rows_score,Finsupp.sum_fintype _ _ (by simp),taps_score]
      simp [neg_div]
     rw [LogVal.map_one,←WithBot.coe_zero,WithBot.coe_le_coe]
     simp only [Layout.prod_score,e]
     exact le_of_eq (by ring)
   · simp
 · rintro l ⟨⟨k,j⟩,n⟩
   let F (d:S →₀ ℕ):=((((d:S → ℕ),j),n),k,d)
   refine ⟨(a k).support.image F, ?_,?_⟩
   · rintro ⟨i,k',d⟩ hi g
     split at g
     · rename_i h
       dsimp only at h
       obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
       exact Finset.mem_image_of_mem F (mem_support_iff.mpr (mul_ne_zero_iff.mp hi).2)
     · contradiction
   · rw [Finset.sum_image (by intro d _ d' _ e; exact congrArg (fun i => i.2.2) e)]
     simp only [aeval_def,eval₂_eq',Finset.sum_mul]; simp [F]
     apply Finset.sum_congr (s₁:=(a k).support) rfl; intro x _
     rw [mul_assoc,coeff_C_mul,mul_comm]
section
omit [Fintype S]
lemma left_val (s:Bose P R K Λ):
  val p t (Sum.elim ρ σ) A (rename Sum.inl s)=val p t ρ A s:=by
 rw [val,val,fac_rename_impl t ρ (Sum.inl_injective.injOn) (fun _ _ => rfl)]
lemma split_val (s:Bose P R K Λ) (m:Model P S K):
  val p t (Sum.elim ρ σ) A
    (rename Sum.inl s ++ run (fun i => Signal.X (.inr i)) m) =
   val p t ρ A s+fee p t σ m:=by
 rw [run_X_map,val,fac_append_impl,fac_rename_impl t ρ Sum.inl_injective.injOn
   (fun _ _ => rfl),fac_rename_impl t σ Sum.inr_injective.injOn (fun _ _ => rfl),
   fac_pull_impl,←mul_assoc,Factor.price_mul_const,val,fee_eq]
 exact Set.disjoint_left.mpr fun _ h g => by
  obtain ⟨_,_,rfl⟩:=vars_rename _ _ h
  obtain ⟨_,_,e⟩:=vars_rename _ _ g
  contradiction
end
lemma compare_model {m n:Model P S K}
  (hm:Linear m) (hn:Linear n)
  (hx : ∀ i,Has p t ρ A s (z i) (σ i))
  (hy : ∀ a∈m,Has p t ρ A s (feed z a.1) a.2):
  val p t ρ A (run z n ++ s)+fee p t σ m ≤
   val p t ρ A s+fee p t σ (n ++ m):=by
 let f:=Sum.elim ρ σ
 let V:=val p t f A
 let X:S → Signal (R⊕S) K Λ:=fun i => Signal.X (.inr i)
 let y:S → Signal (R⊕S) K Λ:=fun i => Signal.rename Sum.inl (z i)
 let d:=Sum.elim (fun _:R => (0:ℤ)) (fun _:S => -1)
 let s₀:=rename (S:=R⊕S) Sum.inl s
 let u:=wires σ z ++ run z m
 let s₁:=rename (S:=R⊕S) Sum.inl (u ++ s)
 calc
  _=V (run y n ++ s₀ ++ run X m):=by
   rw [← split_val]
   have e:rename Sum.inl (run z n ++ s)=run y n ++ s₀:=
    (List.map_append).trans (congrArg (· ++ s₀) (run_rename ..))
   rw [e]
  _≤V (run (y+X) n ++ s₀ ++ run X m):=by
   have hX i:High d (-1) (X i) (X i):=High.X (d:=d) (.inr i)
   have hi i:High d 0 ((y+X) i) (y i):=by
    have h:High d 0 (y i) (y i):=High.vars_zero (by
     intro r hr
     obtain ⟨_,_,rfl⟩:=Signal.vars_rename _ _ hr
     rfl)
    simpa using h.add ((hX i).drop (by decide))
   refine val_face p t f A (d:=d)
    ((Face.append (Face.of_map ?_) (Face.zero ?_)).append (Face.of_map ?_))
   · exact fun a ha => ⟨rfl,0,High.feed (hn a ha) hi⟩
   · intro r hr; obtain ⟨_,_,rfl⟩:=vars_rename _ _ hr; rfl
   · exact fun a ha => ⟨rfl,-1,High.feed (hm a ha) hX⟩
  _≤V (run (y+X) (n ++ m) ++ s₁):=by
   rw [run_append]
   refine Has.bound ?_
   intro a ha
   rcases List.mem_append.mp ha with h | h
   · rcases List.mem_append.mp h with h | h
     · exact Has.mem (by simp [h])
     · refine Has.mem (List.mem_append_right _ ?_)
       exact List.map_subset _ (List.subset_append_right _ _) h
   obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
   dsimp only
   rw [show feed X b.1=feed (y+X) b.1-feed y b.1 by
    rw [feed_add _ _ (hm _ hb),add_sub_cancel_left]]
   refine Has.sub (.mem ?_) (.mem (List.mem_append_right _ ?_))
   · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb))
   · exact List.mem_map.mpr
      ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb)),
       Prod.ext (feed_rename ..) rfl⟩
  _≤V s₁+fee p t σ (n ++ m):=by
   apply pipe
   intro i
   change Has _ _ _ _ _ (y i+X i) (f (.inr i))
   refine Has.add (.mem ?_) (Has.row (ρ:=f) (.inr i))
   exact List.mem_map.mpr ⟨(z i,σ i),
    List.mem_append_left _ (List.mem_append_left _
     (List.mem_map_of_mem (a:=i) (by simp))),rfl⟩
  _=_:=by
   congr 1
   refine (left_val p t ρ A σ (u ++ s)).trans (Has.append ?_)
   intro a ha
   rcases List.mem_append.mp ha with h|h
   · obtain ⟨_,_,rfl⟩:=List.mem_map.mp h; exact hx _
   · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h; exact hy b hb
end
section
open MvPolynomial hiding vars rename
open scoped Classical
variable {P Q K R S Λ Γ I J:Type} [Field K]
open Flat
variable (p:TF P K)
section Diagonal
variable (s:Finset P) (L:Layout P I)
lemma eval_point [Finite I] [DecidableEq I] (i:I):
  p.eval L (fun j => if j=i then 1 else 0) = ↑(L.score i):=by
 rw [←wbIncl.injective.eq_iff,←p.price_eq_eval,wbIncl_coe]
 have hf:(Format.tiny P Unit).Morph L.fmt (fun _ => i):=Format.morph_const _
 rw [←p.price_pad _ _ hf (fun _ _ _ => rfl) (by simp)]
 change p.price (Layout.tiny P Unit (L.score i)) _=_
 rw [p.price_tiny _ _ ()]
 simp
lemma price_geo (hs:s.Nonempty) (hL:L.fmt.On s) (f:ℕ → I)
  (hf : ∀ x∈s, ∀ i j,L.fmt.agrees x (f i) (f j) → i=j)
  {c:ℝ} (hc:c<0) (he : ∀ i,L.score (f i)=c*i):
  p.price L ((Set.range f).indicator (fun _ => 1)) =
   ↑(-p.width s*Real.log (1-Real.exp (c/p.width s))):=by
 let a:I → K:=(Set.range f).indicator (fun _ => 1)
 have hi:Function.Injective f:=fun i j e => hf _ hs.choose_spec _ _
  (by rw [e]; exact L.fmt.refl ..)
 have cut (d:Set I) [Finite d] (hd:L.fmt.Rect d):
   ∃ u:Finset ℕ,(∀ i,f i∈d → i∈u) ∧
   p.eval (L.sub hd) (fun i => a i) =
    lse (p.width s) (fun j:u => ↑(c*(j.val:ℝ))):=by
  let u:=((Set.toFinite d).preimage hi.injOn).toFinset
  have hu i:i∈u ↔ f i∈d:=by simp [u]
  let v (j:u):d:=⟨f j,(hu _).mp j.property⟩
  let b (j:u) (i:d):K:=if i=v j then 1 else 0
  have e:(fun i:d => a i)=fun i => ∑ j,b j i:=by
   funext i
   by_cases h:i.val∈Set.range f
   · rw [show a i=1 by exact Set.indicator_of_mem h _]
     obtain ⟨j,hj⟩:=h
     let k:u:=⟨j,(hu _).mpr (hj.symm ▸ i.property)⟩
     rw [show i=v k from Subtype.ext hj.symm,Finset.sum_eq_single k]
     · simp [b]
     · intro l _ g
       exact ite_eq_right (fun e => g (Subtype.ext (hi (congrArg Subtype.val e.symm))))
     · simp
   · rw [show a i=0 by exact Set.indicator_of_notMem h _]
     symm
     refine Finset.sum_eq_zero (fun j _ => ite_eq_right ?_)
     rintro rfl; exact h ⟨_,rfl⟩
  refine ⟨u,fun i => (hu i).mpr, ?_⟩
  rw [e,p.eval_sum (L:=L.sub hd) s hs (fun _ h _ _ => hL _ h _ _)]
  · simp [b,eval_point,v,he]
  · intro x hx i j g m n h h'
    simp [b] at h h'
    subst i; subst j
    exact Subtype.ext (hf _ hx _ _ g)
 rcases (p.width_nonneg s).eq_or_lt with hw|hw
 · rw [←hw,neg_zero,zero_mul]
   refine le_antisymm (TF.price_le fun d _ hd => ?_) ?_
   · obtain ⟨u,_,e⟩:=cut d hd
     change wbIncl (p.eval (L.sub hd) (fun i => a i))≤_
     rw [wbIncl_le_coe,e, ←hw,lse_zero_le]
     exact fun i => WithBot.coe_le_coe.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le (by positivity))
   · simpa [he,a] using p.entry_le_price L a (f 0)
 let w:=p.width s
 let r:=Real.exp (c/w)
 have hr:r<1:=Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hc hw)
 have hr0:0<r:=Real.exp_pos _
 have cap (u:Finset ℕ) (x:ℝ):
   lse w (fun j:u => ↑(c*(j.val:ℝ))) ≤ ↑x ↔
   ∑ j∈u,r^j≤Real.exp (w⁻¹*x):=by
  rw [← (wbExpScaled w hw).le_iff_le,wbExpScaled_lse, ← NNReal.coe_le_coe,
    finsum_eq_sum_of_fintype,NNReal.coe_sum]
  change ∑ j:u,Real.exp (w⁻¹*(c*(j.val:ℝ)))≤Real.exp (w⁻¹*x) ↔ _
  rw [←Finset.sum_attach u]
  refine iff_of_eq (congrArg (· ≤ _) ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [r]
  rw [←Real.exp_nat_mul]
  congr 1; ring
 have sum:=hasSum_geometric_of_lt_one hr0.le hr
 let y := -w*Real.log (1-r)
 have ey:Real.exp (w⁻¹*y)=(1-r)⁻¹:=by
  dsimp only [y]
  rw [neg_mul,mul_neg,inv_mul_cancel_left₀ hw.ne',Real.exp_neg,Real.exp_log (by linarith)]
 change p.price L a = ↑y
 refine le_antisymm (TF.price_le fun d _ hd => ?_) ?_
 · obtain ⟨u,_,e⟩:=cut d hd
   rw [wbIncl_le_coe,e,cap,ey]
   rw [←sum.tsum_eq]
   exact sum.summable.sum_le_tsum _ (fun _ _ => by positivity)
 by_contra! h
 obtain ⟨x,hx,hxy⟩:=EReal.exists_between_coe_real h
 have lt:Real.exp (w⁻¹*x)<(1-r)⁻¹:=by
  rw [←ey,Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hxy) (inv_pos.mpr hw)
 refine lt.not_ge (le_of_tendsto' sum fun u => ?_)
 have:=(L.fmt.finite_hull (u.finite_toSet.image f)).to_subtype
 obtain ⟨v,hv,e⟩:=cut _ (L.fmt.rect_hull (f '' (u:Set ℕ)))
 have g:=(p.eval_sub_le_price L a (L.fmt.rect_hull (f '' (u:Set ℕ)))).trans hx.le
 rw [wbIncl_le_coe,e,cap] at g
 refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)) g
 exact fun i hi => hv _ (L.fmt.subset_hull _ ⟨i,hi,rfl⟩)
end Diagonal
variable (t:ℝ)
def bundle (z:Signal R K Λ) (l:List (Pair P)):Bose P R K Λ:=
 l.map (fun b => (z,b))
def star (a:Pair P) (l:List (Pair P)):=
 fee p t (fun _ => a) (bundle (Signal.X ()) l)
lemma linear_bundle (l:List (Pair P)) (r:R):
  Linear (K:=K) (bundle (Signal.X r) l):=by
 intro a ha
 obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha
 exact forms_X (Set.mem_univ _)
lemma run_bundle (z:S → Signal R K Λ) (i) (l:List (Pair P)):
  run z (bundle (Signal.X i) l)=bundle (z i) l:=by
 simp [bundle,run,Function.comp_def,feed_X]
lemma fee_nil (ρ:R → Pair P):fee p t ρ []=0:=by
 rw [fee,val_nil,Factor.price_one]
 simp
lemma fee_nonneg (ρ:R → Pair P) (m):0≤fee p t ρ m:=by
 rw [←fee_nil p t ρ]
 exact val_mono p t ρ 1 (by simp)
lemma star_nil (a:Pair P):star p t a []=0:=fee_nil ..
lemma star_array (a:Pair P) (L:Layout P I) (N:I → ℕ) (l)
  (h:pf t (bundle (Signal.X ()) l) =
   Factor.of L (fun (_:Unit) i => (X ():MvPolynomial Unit K)^N i)):
  star p t a l =
   p.price (L.prod (rows t (fun _ => a)))
    (fun i => if Finsupp.single () (N i.1)=i.2 then 1 else 0):=by
 rw [star,fee_eq,fac_pf,h,pack_of,Factor.price_of]
 simp [finsum_eq_sum_of_fintype,X_pow_eq_monomial,coeff_monomial]
lemma star_all [Fintype I] (a:Pair P) (b:I → Pair P):
  star p t a (Finset.univ.toList.map b) =
   p.price ((taps t b).prod (rows t (fun _ => a)))
    (fun i => if Finsupp.single () (∑ j,i.1 j)=i.2 then 1 else 0):=by
 apply star_array
 rw [bundle,List.map_map,pf_all]
 refine Factor.of_congr rfl ?_
 simp [Finset.prod_pow_eq_pow_sum]
lemma star_single {a b:Pair P} (ht:0<t) (h:b.2<a.2):
  star p t a [b] = ↑(-p.dist b.1 a.1 *
   Real.log (1-Real.exp ((b.2-a.2)/(t*p.dist b.1 a.1)))):=by
 let f (n:ℕ):=(n,Finsupp.single () n)
 rw [star_array p t a (leg t b) id]
 · rw [show (fun i => if Finsupp.single () (id i.1)=i.2 then (1:K) else 0) =
      (Set.range f).indicator (fun _ => 1) by
     funext ⟨m,n⟩; simp [Set.indicator,f]]
   rw [price_geo p {b.1,a.1} (c:=(b.2-a.2)/t),p.width_pair,div_mul_eq_div_div]
   · simp
   · intro x hx i j
     constructor
     · rintro rfl; simp at hx
     · rintro _ rfl; simp at hx
   · intro x hx i j g
     simp at hx
     rcases hx with rfl | rfl
     · exact g.1 rfl
     · simpa [f] using g.2 () rfl
   · exact div_neg_of_neg_of_pos (by linarith) ht
   · intro i
     simp [leg,f]
     ring
 · simp [bundle,pf,tap]
lemma vars_bundle (l:List (Pair P)) (z:Signal R K Λ):
  vars (bundle z l)⊆z.vars:=by
 rintro _ ⟨a,ha,h⟩
 obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha
 exact h
variable [Finite Λ] (ρ:R → Pair P) (A:Factor P K Λ)
variable {s:Bose P R K Λ} {z:Signal R K Λ} {a:Pair P}
lemma star_cmp (ha:Has p t ρ A s z a) {l}
  (hl : ∀ b∈l,Has p t ρ A s z b) (k):
  val p t ρ A (bundle z k ++ s)+star p t a l ≤
   val p t ρ A s+star p t a (k ++ l):=by
 rw [← run_bundle (fun _ => z) () k,star,star,
   show bundle (Signal.X (K:=K) (Λ:=Unit) ()) (k ++ l)=_ from List.map_append]
 refine compare_model p t ρ A _ _ (linear_bundle _ _) (linear_bundle _ _) (fun _ => ha) ?_
 intro a g
 obtain ⟨b,hb,rfl⟩:=List.mem_map.mp g
 simpa [feed_X] using hl b hb
lemma star_indep {r} (hr:r∉vars s) (l:List (Pair P)):
  val p t ρ A (bundle (Signal.X r) l ++ s) =
   val p t ρ A s+star p t (ρ r) l:=by
 have e:fac (K:=K) t ρ (bundle (Signal.X r) l) =
   Factor.pull (fun _:Λ => ()) (fac t (fun _ => ρ r) (bundle (Signal.X ()) l)):=by
  rw [← run_bundle (fun _ => Signal.X r) () l,run_X_map,fac_rename_impl t (fun _ => ρ r),
    fac_pull_impl]
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ => rfl
 rw [val,val,fac_append_impl,mul_comm _ (fac _ _ s),←mul_assoc,e,Factor.price_mul_const,
   star,fee_eq]
 exact Set.disjoint_left.mpr fun _ g h => hr (((vars_bundle ..).trans
  (Signal.vars_X _) g:_=r) ▸ h)
omit [Finite Λ] in
lemma vars_bundles (d:List I) (r:I → R) (l:I → List (Pair P)):
  vars (d.flatMap (fun i => bundle (Signal.X (K:=K) (Λ:=Λ) (r i)) (l i))) ⊆
   r '' {i | i∈d}:=by
 rintro x ⟨a,ha,h⟩
 obtain ⟨i,hi,ha⟩:=List.mem_flatMap.mp ha
 have g:=Signal.vars_X _ (vars_bundle _ _ ⟨a,ha,h⟩)
 exact ⟨_,hi,g.symm⟩
lemma stars_indep (d:List I) (r:I → R) (hi:Function.Injective r)
  (hr : ∀ i,r i∉vars s) (hd:d.Nodup) (l:I → List (Pair P)):
  val p t ρ A (d.flatMap (fun i => bundle (Signal.X (r i)) (l i)) ++ s) =
   val p t ρ A s+(d.map fun i => star p t (ρ (r i)) (l i)).sum:=by
 induction d with
 | nil => simp
 | cons i d ih =>
   obtain ⟨g,hd⟩:=List.nodup_cons.mp hd
   rw [List.flatMap_cons,List.append_assoc,star_indep,ih hd,List.map_cons,
     List.sum_cons,add_assoc,add_comm _ (star ..)]
   rw [vars_append]
   rintro (h|h)
   · obtain ⟨_,h,e⟩:=vars_bundles _ _ _ h
     exact g (hi e ▸ h)
   · exact hr i h
lemma fee_wires [Fintype R] (σ:R → Pair P):
  fee p t ρ (wires σ Signal.X) =
   ∑ i,star p t (ρ i) [σ i]:=by
 have h:=stars_indep p t ρ (1:Factor P K Unit) (s:=[]) Finset.univ.toList
  id Function.injective_id (by simp) (Finset.nodup_toList _) (fun i => [σ i])
 change _=fee p t ρ []+_ at h
 rw [fee_nil,zero_add,Finset.sum_map_toList] at h
 have f {X:Type} (d:List R) (g:R → X):
   d.flatMap (fun i => [g i])=d.map g:=by induction d <;> simp_all
 simpa [fee,wires,bundle,f] using h
end
section
open MvPolynomial hiding vars rename
open scoped Classical
variable {P Q K R S Λ Γ I J:Type} [Field K]
open Flat
variable [NormedAddCommGroup P]
variable {a b c:Pair P}
def Down (d:Pair P):=d=0∨d.2<0
lemma Down.snd (h:Down a):a.2≤0:=by
 rcases h with rfl|h
 · simp
 · exact h.le
lemma Down.add (h:Down a) (g:Down b):Down (a+b):=by
 rcases h with rfl|h
 · simpa
 · exact .inr (add_neg_of_neg_of_nonpos h g.snd)
lemma Down.zero:Down (0:Pair P) := .inl rfl
def toll (t:ℝ) (d:Pair P):=
 -‖d.1‖ * Real.log (1-Real.exp (d.2/(t*‖d.1‖)))
lemma star_toll {p:TF P K} {t} (hp:p.Realizes) (ht:0<t) (h:Down (b-a)):
  star p t a [b] = ↑(toll t (b-a)):=by
 rcases h with h|h
 · obtain rfl:=sub_eq_zero.mp h
   rw [sub_self,star]
   refine (price_row_impl p t (fun _ => b) 1 (s:=[]) ()).trans ?_
   rw [val_nil,Factor.price_one]
   simp [toll]
 · rw [star_single p t ht (sub_neg.mp h),hp,dist_eq_norm]; rfl
variable {ρ:R → Pair P} {m n:Model P R K}
def Strict (ρ:R → Pair P) (m:Model P R K):=
 ∀ a∈m,a.1∈forms {i | Down (a.2-ρ i)}
def Full (ρ:R → Pair P) (m:Model P R K):=
 ∀ i,(Signal.X i,ρ i)∈m
def shift (a:Pair P):Model P R K → Model P R K:=move (· + a)
lemma shift_zero (m:Model P R K):shift 0 m=m:=by simp [shift,move]
lemma shift_append:shift a (m ++ n)=shift a m ++ shift a n:=List.map_append
lemma shift_shift:shift b (shift a m)=shift (a+b) m:=by
 simp [shift,move,Function.comp_def,add_assoc]
lemma Strict.linear (h:Strict ρ m):Linear m:=
 fun _ g => forms_mono (Set.subset_univ _) (h _ g)
lemma Strict.append (h:Strict ρ m) (g:Strict ρ n):Strict ρ (m ++ n):=
 fun _ ha => (List.mem_append.mp ha).elim (h _) (g _)
lemma Strict.shift (h:Strict ρ m) (d:Pair P):
  Strict (fun i => ρ i+d) (Bose.shift d m):=by
 intro a ha
 obtain ⟨a,hx,rfl⟩:=List.mem_map.mp ha
 simpa using h a hx
lemma Strict.down (h:Strict ρ m) (g:Down a):Strict ρ (Bose.shift a m):=by
 intro b hb
 obtain ⟨b,hx,rfl⟩:=List.mem_map.mp hb
 refine forms_mono ?_ (h b hx)
 exact fun _ hi => by simpa [add_sub_right_comm] using Down.add hi g
lemma Full.shift (h:Full ρ m) (d:Pair P):
  Full (fun i => ρ i+d) (Bose.shift d m):=
 fun i => List.mem_map.mpr ⟨_,h i,rfl⟩
lemma feed_id (a:Signal R K Unit):feed Signal.X a=a:=by
 have e:=run_X (P:=Unit) [(a,(),0)]
 simpa [run] using e
variable [Fintype R] {p:TF P K} {t:ℝ}
omit [NormedAddCommGroup P] in
lemma fee_pipe {σ:R → Pair P}
  (h : ∀ i,Has p t ρ 1 m (Signal.X i) (σ i)) (n):
  fee p t ρ (n ++ m)≤fee p t ρ m+fee p t σ n:=by
 simpa [run_X,fee] using pipe p t ρ 1 σ Signal.X n h
omit [NormedAddCommGroup P] in
lemma fee_subadd (n):fee p t ρ (n ++ m)≤fee p t ρ m+fee p t ρ n:=
 fee_pipe (fun i => Has.row i) n
lemma real_sum (s:Finset I) (f:I → ℝ):(↑(∑ i∈s,f i):EReal) = ∑ i∈s, ↑(f i):=by
 induction s using Finset.induction_on with
 | empty => simp
 | insert _ _ hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,EReal.coe_add,ih]
lemma fee_wires_toll (hp:p.Realizes) (ht:0<t) {σ:R → Pair P}
  (h : ∀ i,Down (σ i-ρ i)):
  fee p t ρ (wires σ Signal.X) = ↑(∑ i,toll t (σ i-ρ i)):=by
 rw [fee_wires,real_sum]
 exact Finset.sum_congr rfl fun i _ => star_toll hp ht (h i)
lemma fee_shift_bound (hp:p.Realizes) (ht:0<t) (h:Strict ρ m):
  ∃ C:ℝ, ∀ d,fee p t (ρ · + d) (shift d m) ≤ ↑C:=by
 induction m with
 | nil =>
   exact ⟨0,fun d => by simp [shift,move,fee_nil]⟩
 | cons a m ih =>
   obtain ⟨C,hC⟩:=ih (fun _ g => h _ (List.mem_cons_of_mem _ g))
   let σ i:=if Down (a.2-ρ i) then a.2 else ρ i
   refine ⟨C + ∑ i,toll t (σ i-ρ i),fun d => ?_⟩
   let w:Model P R K:=wires (σ · + d) Signal.X
   change fee p t (ρ · + d) ([(a.1,a.2+d)] ++ shift d m)≤_
   rw [EReal.coe_add]
   refine (fee_subadd _).trans (add_le_add (hC d) ?_)
   calc
    _≤fee p t (ρ · + d) w := ?_
    _=_ := ?_
   · refine Has.bound ?_
     intro b hb
     obtain rfl:=List.mem_singleton.mp hb
     refine forms_le (G:=Has.group p t (ρ · + d) 1 w (a.2+d)) ?_
      (h a (List.mem_cons_self ..))
     intro i hi
     exact Has.mem (List.mem_map.mpr ⟨i,by simp,by simp [σ,show Down _ from hi]⟩)
   · rw [fee_wires_toll hp ht]
     · simp
     · intro i; rw [add_sub_add_right_eq_sub]
       unfold σ
       split
       · assumption
       · rw [sub_self]; exact Down.zero
def num (p:TF P K) (t:ℝ) (ρ:R → Pair P) (m:Model P R K):ℝ:=
 (fee p t ρ m).toReal
lemma fee_num (hp:p.Realizes) (ht:0<t) (h:Strict ρ m):
  fee p t ρ m = ↑(num p t ρ m):=by
 obtain ⟨C,g⟩:=fee_shift_bound hp ht h
 have e:fee p t ρ m ≤ ↑C:=by simpa [shift_zero] using g 0
 exact (EReal.coe_toReal (ne_top_of_le_ne_top (by simp) e)
  (ne_bot_of_le_ne_bot (by simp) (fee_nonneg ..))).symm
lemma kill {r:ℝ → Prop} {C:ℝ} (hc : ∀ x,r x → x≤C)
  (h : ∀ x,r x → ∃ y,r y∧x+x≤y)
  {x} (hx:r x):x≤0:=by
 let M:=sSup {z | r z}
 have u z (g:r z):z≤M:=
  le_csSup (s:={z | r z}) ⟨C,fun z => hc z⟩ g
 have e:M≤M/2:=csSup_le ⟨x,hx⟩ (by
  intro z g
  obtain ⟨y,hy,ey⟩:=h z g
  linarith [u y hy])
 linarith [u x hx]
lemma num_mid (hp:p.Realizes) (ht:0<t) {σ τ:R → Pair P}
  {l:Model P R K}
  (hm:Strict ρ m) (hn:Strict σ n) (hl:Strict τ l)
  (hi:Zip3 (Tap.Interp (1/2)) m n l)
  (hr : ∀ i,Pair.Interp (1/2) (ρ i) (σ i) (τ i)):
  2*num p t τ l≤num p t ρ m+num p t σ n:=by
 have e:=val_interp t 1 hp (by constructor <;> norm_num) hi hr
 rw [←fee,←fee,←fee,fee_num hp ht hm,fee_num hp ht hn,fee_num hp ht hl,
   ←EReal.coe_mul,←EReal.coe_mul,←EReal.coe_add,EReal.coe_le_coe_iff] at e
 linarith
variable [NormedSpace ℝ P]
lemma twice (x:P) : ‖x+x‖ = 2 * ‖x‖ := by
 rw [←two_smul ℝ,norm_smul]; norm_num
lemma interp_add (u d:Pair P):
  Pair.Interp (1/2) u (u+(d+d)) (u+d):=by
 simp [Pair.Interp,Step,dist_eq_norm,twice]
 constructor <;> ring
omit [Fintype R] in
lemma shift_interp (m:Model P R K) (d:Pair P):
  Zip3 (Tap.Interp (1/2)) m (shift (d+d) m) (shift d m):=by
 induction m with
 | nil => exact .nil
 | cons _ _ ih => exact .cons ⟨rfl,rfl,interp_add ..⟩ ih
lemma num_shift_le (hp:p.Realizes) (ht:0<t) (h:Strict ρ m)
  (d:Pair P):
  num p t (ρ · + d) (shift d m)≤num p t ρ m:=by
 obtain ⟨C,hC⟩:=fee_shift_bound hp ht h
 let f d:=num p t (ρ · + d) (shift d m)
 let x:=num p t ρ m
 refine sub_nonpos.mp (kill (r:=fun z => ∃ b,z=f b-x)
  (C:=C-x) ?_ ?_ ⟨d,rfl⟩)
 · rintro _ ⟨b,rfl⟩
   have e:=hC b
   rw [fee_num hp ht (h.shift _),EReal.coe_le_coe_iff] at e
   gcongr
 · rintro _ ⟨b,rfl⟩
   refine ⟨_,⟨b+b,rfl⟩,?_⟩
   have e:2*f b≤x+f (b+b):=num_mid hp ht h (h.shift _) (h.shift _)
    (shift_interp ..) (fun _ => interp_add ..)
   linarith
lemma fee_shift (hp:p.Realizes) (ht:0<t) (h:Strict ρ m) (d:Pair P):
  fee p t (ρ · + d) (shift d m)=fee p t ρ m:=by
 rw [fee_num hp ht h,fee_num hp ht (h.shift _)]
 congr 1
 refine le_antisymm (num_shift_le hp ht h d) ?_
 simpa [shift_shift,shift_zero] using num_shift_le hp ht (h.shift d) (-d)
def extr (d:Pair P) (m:Model P R K):=shift d m ++ m
omit [Fintype R] [NormedSpace ℝ P] in
lemma Strict.extr (h:Strict ρ m) (ha:Down a):Strict ρ (Bose.extr a m):=
 (h.down ha).append h
variable (hp:p.Realizes) (ht:0<t) (h:Strict ρ m) (hf:Full ρ m)
include hp ht h hf
lemma fee_triangle (ha:Down a):
  fee p t ρ (extr (a+a) m)+fee p t ρ m ≤
   fee p t ρ (extr a m)+fee p t ρ (extr a m):=by
 have hi (b:Pair P):Linear (shift b m):=(h.shift b).linear
 have e:=compare_model p t ρ 1 (ρ · + a) Signal.X (s:=extr a m)
  (hi a) (hi (a+a))
  (fun i => Has.mem (List.mem_append_left _ (hf.shift a i)))
  (fun b hb => by rw [feed_id]; exact Has.mem (List.mem_append_left _ hb))
 rw [run_X,fee_shift hp ht h] at e
 have eq:=fee_shift hp ht (h.extr ha) a
 unfold extr at eq
 rw [shift_append,shift_shift] at eq
 rw [eq] at e
 refine (add_le_add (val_mono _ _ _ _ ?_) le_rfl).trans e
 intro x
 simp only [extr,List.mem_append]
 exact Or.imp id Or.inr
lemma extr_double (ha:Down a):
  num p t ρ (extr (a+a) m)+num p t ρ m =
   2*num p t ρ (extr a m):=by
 have e:=fee_triangle hp ht h hf ha
 rw [fee_num hp ht h,fee_num hp ht (h.extr ha),fee_num hp ht (h.extr (ha.add ha)),
  ← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at e
 have g:=num_mid hp ht (h.append h) (h.extr (ha.add ha)) (h.extr ha)
  ((shift_interp m a).append (.of_refl (fun _ _ => .refl ..))) (fun _ => .refl ..)
 have x:num p t ρ (m ++ m)=num p t ρ m:=
  congrArg EReal.toReal (val_congr p t ρ 1 (by simp))
 rw [x] at g
 linarith
lemma extr_bound (ha:Down a):
  |num p t ρ (extr a m)-num p t ρ m-Fintype.card R*toll t a| ≤ num p t ρ m:=by
 let w:Model P R K:=wires (ρ · + a) Signal.X
 have ew:fee p t ρ w = ↑(Fintype.card R*toll t a):=by
  simpa [w] using fee_wires_toll hp ht (ρ:=ρ) (σ:=(ρ · + a))
   (fun _ => by simpa)
 have g:fee p t ρ w≤fee p t ρ (extr a m):=by
  apply val_mono
  intro b hb
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
  exact List.mem_append_left _ (hf.shift a i)
 have e:fee p t ρ (extr a m) ≤
   fee p t ρ m+(fee p t ρ w+fee p t ρ m):=by
  refine (fee_subadd _).trans (add_le_add le_rfl ?_)
  have i:=fee_pipe (ρ:=ρ) (p:=p) (t:=t) (m:=w) (σ:=(ρ · + a))
   (fun j => Has.mem (List.mem_map.mpr ⟨j,by simp,rfl⟩)) (shift a m)
  rw [fee_shift hp ht h] at i
  exact (val_mono _ _ _ _ (List.subset_append_left _ _)).trans i
 rw [ew,fee_num hp ht (h.extr ha),EReal.coe_le_coe_iff] at g
 rw [ew,fee_num hp ht h,fee_num hp ht (h.extr ha),
  ← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at e
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma num_extr (ha:Down a):
  num p t ρ (extr a m)=num p t ρ m+Fintype.card R*toll t a:=by
 let f d:=num p t ρ (extr d m)-num p t ρ m-Fintype.card R*toll t d
 suffices |f a| ≤ 0 by
  have:=abs_nonpos_iff.mp this
  unfold f at this
  linarith
 refine kill (r:=fun z => ∃ d,Down d∧z = |f d|) (C:=num p t ρ m)
  ?_ ?_ ⟨a,ha,rfl⟩
 · rintro _ ⟨d,g,rfl⟩; exact extr_bound hp ht h hf g
 · rintro _ ⟨d,g,rfl⟩
   refine ⟨_,⟨d+d,g.add g,rfl⟩,?_⟩
   have e:f (d+d)=2*f d:=by
    have et:toll t (d+d)=2*toll t d:=by
     have j:(d.2+d.2)/(t*(2*‖d.1‖))=d.2/(t*‖d.1‖):=by
      rw [←two_mul,mul_left_comm t,mul_div_mul_left _ _ (by norm_num)]
     simp [toll,twice,j]
     ring
    unfold f
    rw [et]; linarith [extr_double hp ht h hf g]
   rw [e,abs_mul,abs_of_pos (by norm_num:(2:ℝ)>0),two_mul]
end
end Bose
section
open Flat
namespace Bose
variable {P Q K L R S Λ Γ:Type}
section
variable [Field K] (t:ℝ) (ρ:R → Pair P)
variable {s s':Bose P R K Λ}
@[simp] theorem fac_nil:
  fac t ρ ([]:Bose P R K Λ)=1:=by
 apply fac_nil_impl
lemma fac_pull (g:Γ → Λ) (s:Bose P R K Λ):
  fac t ρ (pull g s)=Factor.pull g (fac t ρ s):=by
 apply fac_pull_impl
lemma fac_rename {ρ':S → Pair P} {f:R → S}
  (hi:Set.InjOn f (vars s)) (hr : ∀ r∈vars s,ρ' (f r)=ρ r):
  fac t ρ' (rename f s)=fac t ρ s:=by
 apply fac_rename_impl <;> assumption
lemma fac_append (h:Disjoint (vars s) (vars s')):
  fac t ρ (s ++ s')=fac t ρ s*fac t ρ s':=by
 apply fac_append_impl; assumption
lemma fac_move (f:P → Q) (s:Bose P R K Λ):
  fac t (fun r => (ρ r).mapX f) (move (Pair.mapX f) s) =
   Factor.map f (fac t ρ s):=by
 apply fac_move_impl
lemma fac_on {U:Set P} (hr : ∀ r∈vars s,(ρ r).1∈U)
  (hs : ∀ a∈s,a.2.1∈U):(fac t ρ s).On U:=by
 apply fac_on_impl <;> assumption
lemma fac_interp [PseudoMetricSpace P] {u:ℝ}
  {ρ₁ ρ₂ ρ₃:R → Pair P} {a b c:Bose P R K Λ}
  (hs:Zip3 (Tap.Interp u) a b c)
  (hr : ∀ r∈vars a,Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)):
  Factor.Interp u (fac t ρ₁ a) (fac t ρ₂ b) (fac t ρ₃ c):=by
 apply fac_interp_impl <;> assumption
end
variable [Field K] [Finite Λ] (p:TF P K)
  (t:ℝ) (ρ:R → Pair P) (A:Factor P K Λ)
  {s s':Bose P R K Λ} {z w:Signal R K Λ}
lemma price_mono (h:s⊆s'):(A*fac t ρ s).price p≤(A*fac t ρ s').price p:=by
 apply price_mono_impl; assumption
lemma price_row (r):(A*fac t ρ ((Signal.X r,ρ r) :: s)).price p=(A*fac t ρ s).price p:=by
 apply price_row_impl
lemma price_held {a:Pair P} {v:Λ → K}
  (h:A.Holds a.1 v) (hz : ∀ l,p.logVal (v l) ≤ ↑(-a.2/t)):
  (A*fac t ρ ((Signal.C v,a) :: s)).price p=(A*fac t ρ s).price p:=by
 apply price_held_impl <;> assumption
lemma price_add {a} (h:(z,a)∈s) (g:(w,a)∈s):
  (A*fac t ρ ((z+w,a) :: s)).price p=(A*fac t ρ s).price p:=by
 apply price_add_impl <;> assumption
lemma price_mul {x:P} {a b:ℝ} (h:(z,x,a)∈s) (g:(w,x,b)∈s):
  (A*fac t ρ ((z*w,x,a+b) :: s)).price p=(A*fac t ρ s).price p:=by
 apply price_mul_impl <;> assumption
lemma price_neg {a} (h:(z,a)∈s):
  (A*fac t ρ ((-z,a) :: s)).price p=(A*fac t ρ s).price p:=by
 apply price_neg_impl; assumption
lemma price_lower {x:P} {a b:ℝ} (ht:0<t) (h:(z,x,a)∈s) (hb:b≤a):
  (A*fac t ρ ((z,x,b) :: s)).price p=(A*fac t ρ s).price p:=by
 apply price_lower_impl <;> assumption
theorem price_root {x : P} {a b : ℝ} {m : ℕ} (ht : 0 < t) (hm : 0 < m)
  (h:(z,x,a)∈s) (g:(z^m,x,m*b)∈s) (hab:a≤b):
  (A*fac t ρ ((z,x,b) :: s)).price p ≤
   (A*fac t ρ s).price p + ↑(((m:ℝ)-1)*(b-a)/t):=by
 apply price_root_impl <;> assumption
lemma le_of_const {a:Pair P} {v:K}
  (hb:(A*fac t ρ s).Bdd p) (h:(Signal.C (fun _ => v),a)∈s):
  p.logVal v ≤ ↑(-a.2/t):=by
 exact le_of_const_impl p t ρ A hb h
end Bose
end
namespace Copy
section
open Flat Bose
open scoped Classical
variable {P K Λ I:Type} [Field K] {p:TF P K}
def ends (s:Finset P) (D:ℕ):List (Pair P):=
 s.toList.map (fun y => (y,-(D:ℝ)⁻¹))
def rent (p:TF P K) (x:P) (s:Finset P) (D:ℕ):EReal:=
 star p 1 (x,0) (ends s D)
structure Nodes (p:TF P K) where
 z:ℕ → K
 hz (i):p.logVal (z i)≤0
 w {n:ℕ}:Fin n → Fin n → K
 hw {n} (i j:Fin n):p.logVal (w i j)≤0
 eval {n} (i j:Fin n):
  ∑ k:Fin n,z i^(k:ℕ)*w k j=if i=j then 1 else 0
 extr {n} (i j:Fin n):
  ∑ k:Fin n,w i k*z k^(j:ℕ)=if i=j then 1 else 0
lemma nodes (h:p.Large):Nonempty (Nodes p):=by
 obtain ⟨z,hz,sep⟩:=h
 let S:Subring K:={
    carrier:={x | p.logVal x≤0}
  , add_mem':=fun h g => (p.logVal.map_add_le_max ..).trans (max_le h g)
  , mul_mem':=fun h g => (p.logVal.map_mul ..).le.trans (add_nonpos h g)
  , zero_mem':=by simp
  , one_mem':=by simp
  , neg_mem':=by
     intro x h
     change p.logVal (-x)≤0
     rw [←neg_one_mul x,p.logVal.map_mul,log_neg_one,zero_add]; exact h }
 let v (i):S:=⟨z i,hz i⟩
 let M n:=Matrix.vandermonde (fun i:Fin n => v i)
 have unit (a:S) (ha:p.logVal a=0):IsUnit a:=by
  have ne:(a:K)≠0:=by intro e; simp [e] at ha
  have e:=p.logVal.map_mul a ((a:K)⁻¹)
  simp [ha,ne] at e
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,e.ge⟩,Subtype.ext (mul_inv_cancel₀ ne)⟩
 have det n:IsUnit (M n).det:=by
  unfold M; rw [Matrix.det_vandermonde]
  refine Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun i _ =>
   Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun j hj =>
    unit _ (sep _ _ (show i.val<j.val from (Finset.mem_Ioi.mp hj:i<j)).ne')
 refine ⟨⟨z,hz,fun {n} i j => (M n)⁻¹ i j,fun {n} i j => ((M n)⁻¹ i j).property,?_,?_⟩⟩
 · intro n i j
   have e:=congrArg (fun m => S.subtype (m i j)) ((M n).mul_nonsing_inv (det n))
   simp only [Matrix.mul_apply,Matrix.one_apply,map_sum,map_mul,M,Matrix.vandermonde_apply,
    map_pow,apply_ite S.subtype,map_one,map_zero] at e
   exact e
 · intro n i j
   have e:=congrArg (fun m => S.subtype (m i j)) ((M n).nonsing_inv_mul (det n))
   simp only [Matrix.mul_apply,Matrix.one_apply,map_sum,map_mul,M,Matrix.vandermonde_apply,
    map_pow,apply_ite S.subtype,map_one,map_zero] at e
   exact e
lemma star_ext (a:Pair P) {l m} (h : ∀ b,b∈l ↔ b∈m):
  star p 1 a l=star p 1 a m:=by
 apply val_congr
 simp [bundle,h]
namespace Newton
abbrev IX (s:Finset P):=(s → ℕ)×(Unit →₀ ℕ)
variable {s:Finset P}
def k (i:IX s):=i.2 ()
def d (i:IX s) := ∑ y,i.1 y
def L (x:P) (s:Finset P) (D:ℕ):Layout P (IX s) where
 fmt:=(Format.legs ((↑):s → P)).prod (Format.degrees (fun _ => x))
 score i := -(D:ℝ)⁻¹*k i
 sep:=Format.Local.asep (p:=x) (by intro i j g; simp [k,g.2 () rfl])
lemma price_star (x) (D:ℕ):
  rent p x s D=p.price (L x s D) (fun i => if d i=k i then 1 else 0):=by
 let b (y:s):=((y:P),-(D:ℝ)⁻¹)
 rw [rent,star_ext _ (m:=Finset.univ.toList.map b),star_all]
 · refine p.price_congr rfl ?_ ?_
   · intro i
     simp [Finsupp.ext_iff,d,k,Unique.forall_iff]
     rfl
   · intro i h
     simp only [ite_ne_right_iff] at h
     simp [L,k,←h.1,b,Finset.mul_sum]
 · rintro ⟨_,_⟩; simp [b,ends]
variable (n:Nodes p)
def b (i:IX s):=
 ∑ j:Fin (k i+1),n.w (Fin.last (k i)) j*n.z j^d i
lemma face (x:P) (D:ℕ):rent p x s D≤p.price (L x s D) (b n):=by
 let wt (i:IX s):ℤ:=k i-(d i:ℤ)
 have e (i:IX s) (h:d i≤k i):b n i=if d i=k i then 1 else 0:=by
  simpa [b,Fin.ext_iff,eq_comm] using n.extr (Fin.last (k i)) ⟨d i,by omega⟩
 rw [price_star,show (fun i => if d i=k i then 1 else 0) =
   {i | wt i=0}.indicator (b n) from ?_]
 · apply TF.price_face
   · simp only [wt,sub_eq_add_neg,d,Nat.cast_sum,←Finset.sum_neg_distrib]
     apply Format.ASep.add
     · apply Format.Local.asep (p:=x)
       intro i j g; simp [k,g.2 () rfl]
     · apply Format.ASep.sum; intro y _
       apply Format.Local.asep (p:=y.val)
       intro i j g
       have h:i.1 y=j.1 y:=g.1 y rfl
       simp only [h]
   · intro i
     dsimp [wt]
     contrapose!
     intro h
     rw [e i (by omega),ite_eq_right (by omega)]
 · funext i
   simp [wt,Set.indicator,sub_eq_zero,eq_comm (a:=k i)]
   split
   · rename_i h; rw [e i h.le,ite_eq_left h]
   · rfl
def diag (j:ℕ):IX s:=(fun _ => j,Finsupp.single () j)
lemma kd (j:ℕ):k (diag (s:=s) j)=j:=Finsupp.single_eq_same
def wt (r j:ℕ):=
 if h:j<r+1 then n.w (Fin.last r) ⟨j,h⟩ else 0
def ker (i j:IX s):=
 wt n (k j) (k i) * ∏ y,n.z (i.1 y)^j.1 y
lemma cost (x:P) (D:ℕ) (i j:IX s):
  p.logVal (ker n i j) ≤ ↑((L x s D).score i-(L x s D).score j):=by
 unfold ker wt; split
 · rename_i h
   have le:k i≤k j:=by omega
   refine le_trans (b:=0) ?_ (WithBot.coe_le_coe.mpr (sub_nonneg.mpr
    (mul_le_mul_of_nonpos_left (by exact_mod_cast le) (neg_nonpos.mpr (by positivity)))))
   rw [p.logVal.map_mul]
   refine add_nonpos (n.hw ..) ?_
   refine Finset.prod_induction _ (fun z => p.logVal z≤0)
    (by simpa only [p.logVal.map_mul] using fun _ _ => add_nonpos) (by simp) ?_
   intro y _
   rw [log_pow]
   exact nsmul_nonpos (n.hz ..) _
 · simp
lemma bound {x:P} (hx:x∈s) {D:ℕ} (hD:0<D):
  p.price (L x s D) (b n) ≤
   ↑(-p.width s*Real.log (1-Real.exp (-(D:ℝ)⁻¹/p.width s))):=by
 let a:IX s → K:=(Set.range diag).indicator (fun _ => 1)
 let f (j:IX s):Fin (k j+1) ↪ IX s:=
  ⟨fun r => diag r,fun r l e => Fin.ext (by simpa [kd] using congrArg k e)⟩
 have supp j:Function.support (fun i => a i*ker n i j)⊆Set.range (f j):=by
  simp only [a,ker,wt,Function.support_subset_iff,ne_eq,mul_eq_zero,not_or]
  rintro i ⟨h,g,_⟩
  obtain ⟨r,rfl⟩:=(Set.mem_of_indicator_ne_zero h)
  rw [kd] at g
  split at g
  · exact ⟨⟨r,by assumption⟩,rfl⟩
  · contradiction
 rw [←price_geo p s (L x s D) ⟨_,hx⟩ _ diag]
 · change _≤p.price _ a
   refine p.price_kernel₀ (ker n) ?_ (cost n x D) (fun j => (Set.finite_range _).subset (supp j)) ?_
   · unfold ker
     apply Format.Sep.mul
     · apply Format.Local.sep (p:=x)
       intro i j g; simp [k,g.1.2 () rfl,g.2.2 () rfl]
     · apply Format.Sep.prod; intro y _
       apply Format.Local.sep (p:=y.val)
       intro i j g
       simp only [show i.1.1 y=j.1.1 y from g.1.1 y rfl,
        show i.2.1 y=j.2.1 y from g.2.1 y rfl]
   · intro j
     rw [finsum_eq_sum_of_support_subset _ (s:=Finset.univ.map (f j)) (by simpa using supp j),
      Finset.sum_map]
     unfold b
     apply Finset.sum_congr rfl
     intro r _
     change _=a (diag r)*ker n (diag r) j
     rw [ker,kd,wt,dite_eq_left r.isLt,show a (diag r)=1 by simp [a],one_mul]
     rw [d,←Finset.prod_pow_eq_pow_sum]
     rfl
 · exact fun y hy i j g => g.1 ⟨_,hy⟩ rfl
 · simp; positivity
 · simp [L,kd]
 · intro y hy i j
   constructor
   · rintro z rfl; exact (hy z.property).elim
   · rintro _ rfl; exact (hy hx).elim
end Newton
lemma upper (hl:p.Large) {s:Finset P} {x:P} (hx:x∈s)
  {D:ℕ} (hD:0<D):
  rent p x s D ≤ ↑(p.width s*Real.log D+p.width s*Real.log (1+p.width s)):=by
 obtain ⟨n⟩:=nodes hl
 refine (Newton.face n x D).trans ((Newton.bound n hx hD).trans (EReal.coe_le_coe_iff.mpr ?_))
 have hw:=p.width_nonneg s
 generalize p.width s=w at *
 rcases hw.eq_or_lt with e|hw
 · simp [←e]
 rw [neg_div,Real.exp_neg,neg_mul,←mul_neg,←mul_add]
 refine mul_le_mul_of_nonneg_left ?_ hw.le
 rw [←Real.log_mul (by positivity) (by positivity),←Real.log_inv]
 have hd:(1:ℝ)≤D:=by exact_mod_cast hD
 have b:=Real.add_one_le_exp ((D:ℝ)⁻¹/w)
 have a:=(inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr b
 have c:(1+D*w)⁻¹≤1-(Real.exp ((D:ℝ)⁻¹/w))⁻¹:=by
  refine le_trans ?_ (sub_le_sub_left a 1)
  apply le_of_eq
  field_simp
  ring
 have g:=(inv_le_inv₀ (lt_of_lt_of_le (by positivity) c) (by positivity)).mpr c
 rw [inv_inv] at g
 exact Real.log_le_log (inv_pos.mpr (lt_of_lt_of_le (by positivity) c)) (g.trans (by linarith))
end
section
open Flat Bose
open scoped Classical
variable {P K Λ I:Type} [Field K] {p:TF P K}
open Factor
section
variable [Finite Λ] (n:Nodes p) {D:ℕ} (f:Λ → Fin D)
lemma decode_one (A:Factor P K Λ) (y:P):
  (A*record y f).price p ≤
   (A*Factor.of (leg 1 (y,-(D:ℝ)⁻¹)) (fun l k => n.z (f l)^k)).price p + ↑(1:ℝ):=by
 rw [record_def]
 refine Bose.kernel p A (fun i j => if h:i<D then n.w ⟨i,h⟩ j else 0) ?_ ?_ ?_
 · apply Format.Local.sep (p:=y)
   intro i j g; rw [Prod.ext (g.1 rfl) (g.2 rfl)]
 · intro i j; split
   · rename_i h
     refine le_trans (n.hw ..) (WithBot.coe_le_coe.mpr ?_)
     have d:(0:ℝ)<D:=by exact_mod_cast Nat.zero_lt_of_lt h
     have:=(inv_mul_lt_one₀ d).mpr (show (i:ℝ)<D by exact_mod_cast h)
     simp [leg]
     linarith
   · simp
 · intro l j
   refine ⟨Finset.range D, ?_, ?_⟩
   · intro i _ hi
     exact Finset.mem_range.mpr (by_contra fun g => hi (dite_eq_right g))
   · rw [←Fin.sum_univ_eq_sum_range]
     simp [n.eval]
lemma decode (A:Factor P K Λ) (ys:List P):
  (A*(ys.map (fun y => record y f)).prod).price p ≤
   val p 1 Empty.elim A (bundle (Signal.C fun l => n.z (f l))
    (ys.map fun y => (y,-(D:ℝ)⁻¹))) + ↑(ys.length:ℝ):=by
 induction ys generalizing A with
 | nil => simp [bundle,val_nil]
 | cons y ys ih =>
   rw [List.map_cons,List.prod_cons,←mul_assoc]
   refine (ih _).trans ?_
   simp only [val,bundle,List.map_cons,fac_const,List.length_cons,Nat.cast_add,Nat.cast_one]
   rw [add_comm _ (1:ℝ),EReal.coe_add,←add_assoc]
   apply add_le_add_left
   rw [mul_right_comm,mul_comm (Factor.of ..),←mul_assoc A]
   exact decode_one n f _ _
end
lemma compare [Finite Λ] [DecidableEq P] (hl:p.Large) (A:Factor P K Λ)
  {D:ℕ} (f:Λ → Fin D) {x} (hx:A.Holds x f)
  (s t:Finset P) (hs : ∀ y∈s,A.Holds y f):
  (A * ∏ y∈t,record y f).price p+rent p x s D ≤
   A.price p+rent p x (t∪s) D + ↑(t.card:ℝ):=by
 obtain ⟨n⟩:=nodes hl
 have d:=decode n f A t.toList
 rw [Finset.prod_map_toList,Finset.length_toList] at d
 refine (add_le_add_left d _).trans ?_
 rw [add_right_comm]; apply add_le_add_left
 let z:Signal Empty K Λ:=Signal.C fun l => n.z (f l)
 have own y (h:A.Holds y f):Has p 1 Empty.elim A [] z (y,0):=
  Has.held (fun _ _ g => by rw [h g]) (fun _ => by simpa using n.hz _)
 have avail : ∀ b∈ends s D,Has p 1 Empty.elim A [] z b:=by
  intro b hb
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hb
  exact Has.lower one_pos (own y (hs _ (by simpa using hy)))
   (neg_nonpos.mpr (by positivity))
 have c:=star_cmp p 1 Empty.elim A (own x hx) avail (ends t D)
 rw [List.append_nil,val_nil,star_ext _ (l:=_ ++ _) (m:=ends (t∪s) D)] at c
 · exact c
 · rintro ⟨_,_⟩
   simp [ends]; grind
lemma lower (hl:p.Large) {s:Finset P} {x:P} (hx:x∈s)
  {D:ℕ} (hD:0<D):
  ↑(p.width s*Real.log D-s.card)≤rent p x s D:=by
 have:NeZero D:=⟨hD.ne'⟩
 let f:=id (α:=Fin D)
 have c:=compare hl _ f (holds_record x f) ∅ s (by simp)
 have g:(∏ y∈s,(record y f:Factor P K _)).Holds x f:=
  (holds_record x f).dvd (Finset.dvd_prod_of_mem _ hx)
 rw [mul_comm,g.mul_record,price_diag p s ⟨_,hx⟩,price_record_id,rent] at c
 simp [ends,star_nil] at c
 rw [EReal.coe_sub,EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
  (.inl (EReal.coe_ne_top _))]
 simpa using c
lemma amplify (x y:EReal) (a C:ℝ) (h : ∀ n:ℕ,n•x≤n•y + ↑(n*a+C)):
  x≤y + ↑a:=by
 by_contra! g
 obtain ⟨r,hr,rx⟩:=EReal.exists_between_coe_real g
 obtain ⟨s,ys,sr⟩:=EReal.exists_between_coe_real hr
 obtain ⟨n,hn⟩:=exists_nat_gt (C/(r-s))
 have gap:=(div_lt_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp sr))).mp hn
 have b : ↑(n•r)≤(↑(n•s+C):EReal):=calc
  _≤n•x:=by rw [EReal.coe_nsmul]; exact nsmul_le_nsmul_right rx.le n
  _≤_:=h n
  _≤_:=by
   rw [EReal.coe_add,←add_assoc,EReal.coe_add,EReal.coe_nsmul,
    ←nsmul_eq_mul,EReal.coe_nsmul,←smul_add]
   exact add_le_add_left (nsmul_le_nsmul_right ys.le n) _
 simp only [EReal.coe_le_coe_iff,nsmul_eq_mul] at b
 linarith
def rep (n:ℕ):Factor P K Λ →* Factor P K (Fin n → Λ) where
 toFun A := ∏ i,Factor.pull (· i) A
 map_mul' _ _:=by rw [←Finset.prod_mul_distrib]; simp
 map_one':=by simp
lemma price_rep [Finite Λ] (n:ℕ) (A:Factor P K Λ):
  (rep n A).price p=n•A.price p:=by
 simpa [rep] using Factor.price_pi p (fun _:Fin n => A)
lemma record_rep (n:ℕ) (x:P) (f:Λ → I) {J:Type} (g:(Fin n → Λ) → J)
  (h : ∀ l m,g l=g m ↔ ∀ i,f (l i)=f (m i)):
  rep n (record x f:Factor P K Λ)=record x g:=by
 simp only [rep,MonoidHom.coe_mk,OneHom.coe_mk,pull_record]
 let R i:Factor P K _:=record x (fun l:Fin n → Λ => f (l i))
 have a:(∏ i,R i).Holds x g:=by
  intro l m g
  refine (h ..).mpr (fun i => ?_)
  have:(∏ i,R i).Holds x (fun l => f (l i)):=(holds_record ..).dvd
   (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact this g
 have b (s:Finset (Fin n)):record x g * ∏ i∈s,R i=record x g:=by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_left_comm,ih,mul_comm]
    exact Holds.mul_record (fun _ _ e => (h ..).mp (holds_record x g e) i)
 exact a.mul_record.symm.trans ((mul_comm ..).trans (b _))
lemma price_copy_impl [Finite Λ] [DecidableEq P] {A:Factor P K Λ} {f:Λ → I}
  (hl:p.Large) (s t:Finset P) (hs:s.Nonempty) (h : ∀ x∈s,A.Holds x f):
  (A * ∏ y∈t,record y f).price p≤A.price p +
   ↑((p.width (t∪s)-p.width s)*Real.log (Nat.card (Set.range f))):=by
 cases isEmpty_or_nonempty Λ
 · generalize A*_=B
   suffices B.price p=⊥ by rw [this]; exact bot_le
   cases B using Factor.induction
   rw [price_of,TF.price_eq_bot]
   let:=Fintype.ofFinite Λ
   ext; simp [finsum_eq_sum_of_fintype]
 obtain ⟨x,hx⟩:=hs
 apply amplify (C:=p.width (t∪s)*Real.log (1+p.width (t∪s))+s.card+t.card)
 intro n
 let D:=Nat.card (Fin n → Set.range f)
 have hD:0<D:=Nat.card_pos
 let g (l:Fin n → Λ):Fin D:=Finite.equivFin _ (fun i => Set.rangeFactorization f (l i))
 have r y:rep n (record y f:Factor P K Λ)=record y g:=by
  apply record_rep
  intro l m
  refine (Finite.equivFin (Fin n → Set.range f)).apply_eq_iff_eq.trans ?_
  simp [funext_iff,Subtype.ext_iff]
 have hh y (hy:y∈s):(rep n A).Holds y g:=by
  rw [←record_dvd_iff,←r]
  exact map_dvd _ (record_dvd_iff.mpr (h _ hy))
 rw [←price_rep,←price_rep,map_mul,map_prod]
 simp only [r]
 have c:=(add_le_add_right (lower hl hx hD) _).trans (compare hl _ g (hh _ hx) s t hh)
 have c:=c.trans (add_le_add_left (add_le_add_right
  (upper hl (Finset.mem_union_right t hx) hD) _) _)
 rw [←EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), add_assoc,←EReal.coe_add,sub_eq_add_neg,add_assoc,←EReal.coe_neg,←EReal.coe_add] at c

 refine c.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _)
 rw [show D=Nat.card (Set.range f)^n by simp [D,Nat.card_fun],
  Nat.cast_pow,Real.log_pow]
 exact le_of_eq (by ring)
lemma width_submod_impl [DecidableEq P] (p:TF P K) (hl:p.Large)
  (s t:Finset P) (hn:(s∩t).Nonempty):
  p.width (s∩t)+p.width (s∪t)≤p.width s+p.width t:=by
 have hs:=hn.mono Finset.inter_subset_left
 have c:=price_copy_impl hl _ (t \ s) hn (f:=id (α:=Bool))
  (A:=∏ x∈s,record x id)
  (fun x hx => (holds_record ..).dvd (Finset.dvd_prod_of_mem _ (Finset.mem_inter.mp hx).1))
 rw [←Finset.prod_union Finset.disjoint_sdiff,Finset.union_sdiff_self_eq_union,
  show t \ s∪(s∩t)=t by ext; simp; tauto,
  price_diag _ _ (hs.mono Finset.subset_union_left),price_diag _ _ hs,
  ←EReal.coe_add,EReal.coe_le_coe_iff] at c
 simp at c
 apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ)<2 by norm_num))
 linarith
end
end Copy
section
open Flat
open scoped RealInnerProductSpace
variable {E K R Λ:Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c:Clause E} {p:TF E K} {t:ℝ}
namespace Clause
lemma convex_above [CompleteSpace E] {a:Pair E}
  (h : ∀ q,a.eval q≤c.profile q):
  ∃ v:ℝ,a.2≤v∧(a.1,v)∈convexHull ℝ (c.set:Set (Pair E)):=by
 by_contra! hc
 have hd:Disjoint (convexHull ℝ (c.set:Set (Pair E))) ({a.1} ×ˢ Set.Ici a.2):=by
  rw [Set.disjoint_right]
  rintro ⟨x,y⟩ ⟨e,g⟩
  obtain rfl:=Set.mem_singleton_iff.mp e
  exact hc y g
 obtain ⟨f,x,y,left,mid,right⟩:=geometric_hahn_banach_compact_closed
  (convex_convexHull ..) (c.set.finite_toSet.isCompact_convexHull ℝ)
  ((convex_singleton _).prod (convex_Ici _))
  (isClosed_singleton.prod isClosed_Ici) hd
 let z:=(InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
 let t:=f (0,1)
 let g (u:ℝ) (b:Pair E):=⟪b.1,z⟫+b.2*u
 have e (b:Pair E):g t b=f b:=by
  unfold g z t
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  change f (b.1,0)+b.2•f (0,1)=_
  rw [←map_smul,←map_add]
  congr 1
  ext <;> simp
 have ht:t∈closure (Set.Ioi 0):=by
  rw [closure_Ioi,Set.mem_Ici]
  by_contra! h
  obtain ⟨v,ha,hv⟩ : ∃ v,a.2<v∧(y-⟪a.1,z⟫)/t<v:=by
   simpa [max_lt_iff] using exists_gt (max a.2 ((y-⟪a.1,z⟫)/t))
  have k:=right (a.1,v) ⟨rfl,ha.le⟩
  rw [←e] at k
  exact ((div_lt_iff_of_neg h).mp hv).not_ge (by simpa [g,sub_le_iff_le_add',add_comm] using k.le)
 have bound:g t a≤c.set.sup' c.nonempty (g t):=by
  refine closure_minimal (t:={u | g u a≤c.set.sup' c.nonempty (g u)}) ?_
   (isClosed_le (by unfold g; fun_prop)
    (by unfold g; fun_prop)) ht
  intro u hu
  obtain ⟨b,hb,hb'⟩:=(le_profile ..).mp (h (u⁻¹•z))
  have i (b:Pair E):g u b=b.eval (u⁻¹•z)*u:=by
   simp only [g,Pair.eval,real_inner_smul_right]
   have:u≠0:=ne_of_gt hu
   field_simp
  refine le_trans ?_ (Finset.le_sup' (g u) ((mem_set _ _).mpr hb))
  rw [i,i]
  exact mul_le_mul_of_nonneg_right hb' (le_of_lt hu)
 refine (mid.trans (right a ⟨rfl,Set.self_mem_Ici⟩)).not_ge ?_
 rw [←e]
 refine bound.trans (Finset.sup'_le _ _ fun b hb => ?_)
 rw [e]
 exact (left _ (subset_convexHull _ _ hb)).le
end Clause
lemma Pair.interp_combo (a b:Pair E) {u v:ℝ} (hu:0≤u) (hv:0≤v)
  (e:u+v=1):Pair.Interp v a b (u•a+v•b):=by
 obtain rfl:u=1-v:=by linarith
 constructor
 · simp [Step,dist_eq_norm]
   rw [show a.1-((1-v)•a.1+v•b.1)=v•(a.1-b.1) by module,
     show b.1-((1-v)•a.1+v•b.1) = -((1-v)•(a.1-b.1)) by module]
   simp [norm_smul,abs_of_nonneg hu,abs_of_nonneg hv]
 · simp
namespace Bose
lemma Has.hull [Finite Λ] [CompleteSpace E]
  {ρ:R → Pair E} {A:Factor E K Λ} {s} {z} {a}
  (hp:p.Realizes) (ht:0<t)
  (h : ∀ b∈c.pairs,Has p t ρ A s z b)
  (ha : ∀ q,a.eval q≤c.profile q):
  Has p t ρ A s z a:=by
 obtain ⟨v,g,hv⟩:=Clause.convex_above ha
 have hx:convexHull ℝ (c.set:Set (Pair E))⊆{b | Has p t ρ A s z b}:=
  convexHull_min (fun b hb => h _ ((Clause.mem_set _ _).mp hb))
   (by
    intro x hx y hy u v hu hv e
    exact Has.interp hp ⟨hv,by linarith⟩ (Pair.interp_combo _ _ hu hv e) hx hy)
 exact Has.lower ht (hx hv) g
end Bose
open Bose
def hinge (d:Pair E) (q:E):=max (d.eval q) 0
namespace Clause
def premium (p:TF E K) (t:ℝ) (c:Clause E):ℝ:=
 num p t (fun _ => c.head) (bundle (Signal.X ()) c.pairs)
def gap (c:Clause E) (q:E):=c.profile q-c.head.eval q
lemma gap_nonneg (q):0≤c.gap q:=sub_nonneg.mpr (c.head_le q)
@[simp] lemma single_gap (a:Pair E):(single a).gap=0:=by ext; simp [gap]
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma Proper.beats (g:c.Proper) {b} (hb:b∈c.pairs):c.head.Beats b:=by
 rcases (c.mem_pairs b).mp hb with rfl|h
 · exact .inr rfl
 · exact g _ h
section
omit [InnerProductSpace ℝ E]
lemma beats_down {a b:Pair E}:a.Beats b ↔ Down (b-a):=by
 simp [Pair.Beats,Down,sub_eq_zero,or_comm]
lemma Proper.strict (g:c.Proper):
  Strict (K:=K) (fun _ => c.head) (bundle (Signal.X ()) c.pairs):=by
 intro a ha
 obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
 exact forms_X (beats_down.mp (g.beats hb))
end
variable (hp:p.Realizes) (ht:0<t)
include hp ht
section
omit [InnerProductSpace ℝ E]
lemma Proper.star_pairs (g:c.Proper):
  star p t c.head c.pairs = ↑(premium p t c):=
 fee_num hp ht g.strict
lemma Proper.star_tail (g:c.Proper):
  star p t c.head c.tail = ↑(premium p t c):=
 (price_row_impl p t (fun _ => c.head) 1 _).symm.trans (g.star_pairs hp ht)
lemma premium_single (a:Pair E):premium p t (single a)=0:=by
 have h:=(proper_single a).star_tail hp ht
 rw [single_tail,star_nil] at h
 exact EReal.coe_eq_zero.mp h.symm
end
lemma premium_mono [CompleteSpace E] {b:Clause E}
  (gb:b.Proper) (gc:c.Proper) (e:b.head=c.head)
  (h : ∀ q,b.gap q≤c.gap q):
  premium p t b≤premium p t c:=by
 rw [← EReal.coe_le_coe_iff, ←gb.star_pairs hp ht, ←gc.star_pairs hp ht,e]
 refine Has.bound ?_
 intro a ha
 obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
 refine Has.hull (c:=c) hp ht (fun _ hy => Has.mem (List.mem_map_of_mem hy)) ?_
 intro q
 refine ((le_profile ..).mpr (⟨_,hx,le_rfl⟩)).trans ?_
 simpa [gap,e] using h q
lemma inflate (g:c.Proper) {d} (hd:Down d):
  ∃ b:Clause E,b.Proper∧b.head=c.head∧b.gap=c.gap+hinge d ∧
   premium p t b=premium p t c+toll t d:=by
 let b:Clause E:=⟨c.head,c.pairs.map (· + d) ++ c.pairs⟩
 have gb:b.Proper:=by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    rw [beats_down,add_sub_right_comm]
    exact (beats_down.mp (g.beats hy)).add hd
  · exact g.beats hx
 refine ⟨b,gb,rfl,?_,?_⟩
 · ext q
   suffices e:b.profile q=c.profile q+hinge d q by
    simp [gap,e,show b.head=c.head from rfl]
    ring
   apply le_antisymm
   · rw [profile_le]
     intro x hx
     have l:c.profile q≤c.profile q+hinge d q:=
      le_add_of_nonneg_right (le_max_right ..)
     rcases (mem_pairs ..).mp hx with rfl|hx
     · exact (c.head_le q).trans l
     rcases List.mem_append.mp hx with hx|hx
     · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
       rw [Pair.add_eval]
       exact add_le_add ((le_profile ..).mpr ⟨_,hy,le_rfl⟩) (le_max_left ..)
     · exact ((le_profile ..).mpr ⟨_,hx,le_rfl⟩).trans l
   · obtain ⟨x,hx,e⟩:=c.exists_profile q
     rw [e,hinge,add_max,add_zero,←Pair.add_eval,max_le_iff,le_profile,le_profile]
     exact ⟨⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx)),le_rfl⟩,
      ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ hx),le_rfl⟩⟩
 · let m:Model E Unit K:=bundle (Signal.X ()) c.pairs
   have eq:bundle (Signal.X ()) b.tail=extr d m:=by
    simp [extr,shift,move,bundle,b,m,Function.comp_def]
   have e:=gb.star_tail hp ht
   rw [Bose.star,eq,fee_num hp ht (g.strict.extr hd)] at e
   rw [← EReal.coe_eq_coe_iff.mp e]
   have hf:Full (fun _ => c.head) m:=fun _ => List.mem_map_of_mem (by simp)
   simpa [b,premium] using (num_extr hp ht g.strict hf hd)
end Clause
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
open Flat Bose MeasureTheory Filter
open scoped RealInnerProductSpace Topology
variable {E K:Type} [Field K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Pair.Beats.near {a b:Pair E} (h:b.Beats a):
  ∀ᶠ q in 𝓝 0,a.eval q≤b.eval q:=by
 rcases h with h | rfl
 · have hc:Continuous (fun q => a.eval q-b.eval q):=by unfold Pair.eval; fun_prop
   filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa [Pair.eval] using h
    : a.eval 0-b.eval 0<0))] with _ hq
   exact (sub_neg.mp hq).le
 exact Eventually.of_forall fun _ => le_rfl
namespace Clause
variable {c:Clause E}
lemma near_pairs {b:Pair E} (h : ∀ a∈c.pairs,b.Beats a):
  ∀ᶠ q in 𝓝 0,c.profile q≤b.eval q:=by
 simp_rw [profile_le]
 exact (eventually_all_finite (List.finite_toSet _)).mpr fun _ ha => (h _ ha).near
lemma Proper.near (g:c.Proper) : ∀ᶠ q in 𝓝 0,c.profile q=c.head.eval q:=by
 filter_upwards [near_pairs (fun _ => g.beats)] with q hq
 exact hq.antisymm (c.head_le q)
lemma Proper.gap_zero (g:c.Proper):c.gap 0=0:=
 sub_eq_zero.mpr g.near.self_of_nhds
lemma gap_cont:Continuous c.gap:=by unfold gap Pair.eval; exact c.continuous_profile.sub (by fun_prop)
lemma Proper.gap_bound (g:c.Proper) : ∃ C:ℝ, ∀ x,c.gap x≤C * ‖x‖ := by
 refine ⟨c.set.sup' c.nonempty (fun a => ‖a.1-c.head.1‖),fun x => ?_⟩
 obtain ⟨a,ha,e⟩:=c.exists_profile x
 have hb:a.2≤c.head.2:=(g.beats ha).elim (·.le) fun h => h ▸ le_rfl
 have hs:=Finset.le_sup' (fun a => ‖a.1-c.head.1‖) ((c.mem_set a).mpr ha)
 calc
  _≤⟪a.1-c.head.1,x⟫:=by rw [gap,e,inner_sub_left]; unfold Pair.eval; linarith
  _≤_:=(le_of_abs_le (abs_real_inner_le_norm ..)).trans
   (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
variable (p:TF E K) (t:ℝ)
private def D (f:E → ℝ) (u:ℝ):Prop:=
 ∃ b d:Clause E,b.Proper∧d.Proper∧b.head=d.head∧f=b.gap-d.gap ∧
  u=premium p t b-premium p t d
private def Price (c:Clause E) (f:E → ℝ) (u:ℝ):Prop:=
 f 0=0 ∧ ∃ a:ℝ, ∀ (r:ℝ) {g v},D p t g v →
  D p t (g+r•(f-a•c.gap)) (v+r*(u-a*premium p t c))
variable {p t}
private lemma D.neg {f u} (h:D p t f u):D p t (-f) (-u):=by
 obtain ⟨b,d,hb,hd,e,rfl,rfl⟩:=h
 exact ⟨d,b,hd,hb,e.symm,neg_sub ..,neg_sub ..⟩
private lemma Price.add {f g u v} (hf:Price p t c f u) (hg:Price p t c g v):
  Price p t c (f+g) (u+v):=by
 obtain ⟨hf,a,ha⟩:=hf
 obtain ⟨hg,b,hb⟩:=hg
 refine ⟨by simp [hf,hg],a+b,fun r _ _ h => ?_⟩
 convert hb r (ha r h) using 1
 · module
 · ring
private lemma Price.smul {f u} (s:ℝ) (hf:Price p t c f u):
  Price p t c (s•f) (s*u):=by
 obtain ⟨hf,a,ha⟩:=hf
 refine ⟨by simp [hf],s*a,fun r _ _ h => ?_⟩
 convert ha (r*s) h using 1
 · module
 · ring
variable (hp:p.Realizes) (ht:0<t)
include hp ht
private lemma D.sound [CompleteSpace E] {f u} (h:D p t f u) (hf:0≤f):0≤u:=by
 obtain ⟨b,d,hb,hd,e,rfl,rfl⟩:=h
 exact sub_nonneg.mpr (premium_mono hp ht hd hb e.symm (sub_nonneg.mp hf))
private lemma Price.sound [CompleteSpace E] (g:c.Proper)
  {f u} (h:Price p t c f u) (hf:0≤f):0≤u:=by
 obtain ⟨-,a,ha⟩:=h
 by_cases hn:a=0
 · have:D p t 0 0:=⟨c,c,g,g,rfl,by simp,by simp⟩
   exact D.sound hp ht (by simpa [hn] using ha 1 this) hf
 have hc:D p t c.gap (premium p t c):=
  ⟨c,single c.head,g,proper_single _,rfl,by simp,by rw [premium_single hp ht,sub_zero]⟩
 have h':D p t (a⁻¹•f) (a⁻¹*u):=by
  simpa [smul_sub,mul_sub,inv_smul_smul₀ hn,inv_mul_cancel_left₀ hn] using ha a⁻¹ hc
 by_contra! hu
 rcases lt_or_gt_of_ne (inv_ne_zero hn) with hneg|hpos
 · have:=h'.neg.sound hp ht
    (fun x => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (hf x)))
   exact (mul_pos_of_neg_of_neg hneg hu).not_ge (neg_nonneg.mp this)
 · exact (mul_neg_of_pos_of_neg hpos hu).not_ge (h'.sound hp ht (smul_nonneg hpos.le hf))
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Frequency.Moments
private lemma D.shift (a:E) {b:ℝ} (hb:0<b) {f u} (hf:D p t f u)
  {r:ℝ} (hr:0<r):
  D p t (f+r•h a b) (u+r * ∫ x,h a b x ∂nu t):=by
 let v:Pair E:=(r•a,-(r*b))
 have hv:v.2<0:=neg_neg_of_pos (mul_pos hr hb)
 have he:hinge v=r•h a b:=by
  ext1 x
  simp [hinge,h,v,Pair.eval,real_inner_smul_left,real_inner_comm a x,
   mul_max_of_nonneg _ _ hr.le,sub_eq_add_neg,mul_add]
 have htoll:toll t v=r * ∫ x,h a b x ∂nu t:=by
  calc
   _ = ∫ x,hinge v x ∂nu t:=(Frequency.hinge_formula_impl v hv ht).symm
   _=_:=by simp [he,integral_const_mul]
 obtain ⟨c,d,hc,hd,e,rfl,rfl⟩:=hf
 obtain ⟨c',hc',e',e1,e2⟩:=inflate hp ht hc (.inr hv)
 exact ⟨c',d,hc',hd,e'.trans e,by rw [e1,he]; abel,by rw [e2,htoll]; abel⟩
private lemma good (g:c.Proper):Good (nu t) (Price p t c) where
 sq:=Frequency.integrable_sq_nu_impl t
 zero:=⟨rfl,0,by simp⟩
 add:=Price.add
 smul:=Price.smul
 hinge a b hb:=by
  refine ⟨by simp [h,hb.le],0,fun r _ _ hf => ?_⟩
  rw [zero_smul,zero_mul,sub_zero,sub_zero]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simpa [add_comm,neg_smul] using
     (D.shift hp ht a hb hf.neg (neg_pos.mpr hr)).neg
  · simpa
  · exact D.shift hp ht a hb hf hr
 sound:=Price.sound hp ht g
 at_zero hf:=hf.1
lemma Proper.result (g:c.Proper):
  Integrable c.gap (nu t)∧premium p t c = ∫ x,c.gap x ∂nu t:=by
 have:SFinite (nu t:Measure E):=by
  change SFinite ((ENNReal.ofReal (2/t) •
   Measure.sum (Frequency.slice t):Measure E).restrict {0}ᶜ)
  infer_instance
 obtain ⟨C,hC⟩:=g.gap_bound
 rw [eq_comm]
 refine (good hp ht g).price ?_ ⟨g.gap_zero,1,by simp⟩ gap_cont ?_ gap_nonneg hC
 · rw [nu,Measure.restrict_restrict (measurableSet_singleton 0).compl,Set.inter_self]
 · exact g.near.mono fun _ h => sub_eq_zero.mpr h
lemma Proper.formula (g:c.Proper):
  star p t c.head c.tail = ↑(∫ x,c.gap x ∂nu t):=by
 rw [g.star_tail hp ht,(g.result hp ht).2]
omit hp ht in
lemma Proper.integrable_gap (g:c.Proper) (t:ℝ):Integrable c.gap (nu t):=by
 obtain ⟨C,hC⟩:=g.gap_bound
 refine Frequency.integrable_nu_of_impl t gap_cont.measurable
  (g.near.mono fun _ h => sub_eq_zero.mpr h) ⟨|C|,fun x => ?_⟩
 rw [abs_of_nonneg (gap_nonneg x)]
 calc
  _≤C * ‖x‖ := hC _
  _≤_:=by gcongr; exact le_abs_self _; simp
end Clause
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H.Copy
open Flat Frequency MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology
variable {E K:Type} [Field K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private lemma hsum D:(harmonic D:ℝ) = ∑ n∈Finset.range D,coeff 1 n:=by
 simp [harmonic,coeff]
def piece (D n:ℕ) (r:ℝ):=max (coeff 1 n*r-(D:ℝ)⁻¹) 0
lemma piece_le {r:ℝ} (hr:0≤r) (D n:ℕ):piece D n r≤coeff 1 n*r:=
 max_le (sub_le_self _ (by positivity)) (mul_nonneg (coeff_pos one_pos n).le hr)
lemma low {r:ℝ} (hr:0≤r) {D:ℕ} (hd:0<D) {N} (h:D≤N):
  Real.log D*r-1 ≤ ∑ n∈Finset.range N,piece D n r:=calc
 _ ≤ ↑(harmonic D)*r-1:=by
  gcongr
  exact (Real.log_le_log (by positivity) (by push_cast; linarith)).trans
   (log_add_one_le_harmonic D)
 _ = ∑ n∈Finset.range D,(coeff 1 n*r-(D:ℝ)⁻¹):=by
  simp [hsum,Finset.sum_mul,Finset.sum_sub_distrib,hd.ne']
 _ ≤ ∑ n∈Finset.range D,piece D n r:=Finset.sum_le_sum (fun _ _ => le_max_left ..)
 _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  (fun _ _ _ => le_max_right ..)
lemma high {r:ℝ} (hr:0≤r) {D:ℕ} (hd:0<D) (N:ℕ):
  ∑ n∈Finset.range N,piece D n r≤Real.log D*r+r^2:=by
 induction N with
 | zero =>
   have:=Real.log_nonneg (show (1:ℝ)≤D by exact_mod_cast hd)
   rw [Finset.range_zero,Finset.sum_empty]
   positivity
 | succ n ih =>
   by_cases g:coeff 1 n*r≤(D:ℝ)⁻¹
   · rwa [Finset.sum_range_succ,piece,max_eq_right (sub_nonpos.mpr g),add_zero]
   push Not at g
   unfold coeff at g
   field_simp at g
   have h:(harmonic (n+1):ℝ)≤Real.log D+r:=by
    have lr:=Real.log_le_sub_one_of_pos (show 0<(↑(n+1):ℝ)/D by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at lr
    have e:(↑(n+1):ℝ)/D≤r:=by field_simp; push_cast; linarith
    linarith [harmonic_le_one_add_log (n+1)]
   have f:=mul_le_mul_of_nonneg_right h hr
   rw [hsum,Finset.sum_mul,add_mul,←sq] at f
   exact le_trans (Finset.sum_le_sum (fun i _ => piece_le hr D i)) f
lemma packet_sum {F:E → ℝ} (cF:Continuous F) (nF : ∀ q,0≤F q)
  (hF : ∀ (c:ℝ) q,0≤c → F (c•q)=c*F q)
  {D:ℕ} (hd:0<D) {G:E → ℝ}
  (e : ∀ q,G q=max (F q-(D:ℝ)⁻¹) 0) (iG:Integrable G (nu 1)):
  (∫ q,G q ∂nu 1)-Real.log D*zed ℝ * (∫ q,F q ∂stdGaussian E) ∈
   Set.Icc (-2) (2 * ∫ q,F q^2 ∂packet):=by
 cases subsingleton_or_nontrivial E
 · have:F=0:=by
    ext q
    have t:=hF 0 q le_rfl
    rwa [Subsingleton.elim ((0:ℝ)•q) q,zero_mul] at t
   simp [nu_zero,this]
 have i2:Integrable (fun q => F q^2) packet:=by
  obtain ⟨C,h⟩:=bound_hom cF hF
  refine (packet_sq.const_mul (C^2)).mono' (by fun_prop) (Eventually.of_forall fun q => ?_)
  simpa [mul_pow] using sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (h q)) |>.mpr (h q)
 have iF:Integrable F packet:=by
  refine ((integrable_const (1:ℝ)).add i2).mono' cF.aestronglyMeasurable
   (Eventually.of_forall fun q => ?_)
  simp [abs_of_nonneg (nF q)]
  nlinarith [sq_nonneg (F q-1)]
 have ip n:Integrable (fun q => piece D n (F q)) packet:=
  ((iF.const_mul _).sub (integrable_const _)).sup (integrable_const _)
 have t:=(hasSum_nu one_pos iG (by rw [funext e]; fun_prop)).tendsto_sum_nat
 refine isClosed_Icc.mem_of_tendsto (t.sub_const _) ?_
 filter_upwards [eventually_ge_atTop D] with N hN
 have g n q:G (coeff 1 n•q)=piece D n (F q):=by
  rw [e,hF _ _ (coeff_pos one_pos n).le]; rfl
 simp only [div_one,g,←Finset.mul_sum,←integral_finsetSum _ (fun n _ => ip n)]
 have si:=integrable_finsetSum (Finset.range N) (fun n _ => ip n)
 have l:=integral_mono ((iF.const_mul _).sub (integrable_const (1:ℝ))) si
  (fun q => low (nF q) hd hN)
 have u:=integral_mono si ((iF.const_mul _).add i2)
  (fun q => high (nF q) hd N)
 rw [integral_sub' (iF.const_mul _) (integrable_const _)] at l
 rw [integral_add' (iF.const_mul _) i2] at u
 simp [integral_const_mul,packet_hom cF hF] at l u
 constructor <;> linarith
lemma viaLog {x y:ℝ} (A B:ℝ)
  (h : ∀ D:ℕ,0<D → Real.log D*(x-y)∈Set.Icc A B):x=y:=by
 have t:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 by_contra! ne
 rcases sub_ne_zero.mpr ne |>.lt_or_gt with g|g
 · obtain ⟨D,d,k⟩:=((eventually_gt_atTop (0:ℕ)).and
    (t.eventually (eventually_gt_atTop (A/(x-y))))).exists
   exact (h D d).1.not_gt ((div_lt_iff_of_neg g).mp k)
 · obtain ⟨D,d,k⟩:=((eventually_gt_atTop (0:ℕ)).and
    (t.eventually (eventually_gt_atTop (B/(x-y))))).exists
   exact (h D d).2.not_gt ((div_lt_iff₀ g).mp k)
lemma width_eq_impl (p:TF E K) (hp:p.Realizes) (hl:p.Large) (s:Finset E):
  p.width s=gwidth s:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · simp [gwidth]
 obtain ⟨x,hx⟩:=id hs
 let F q:=s.sup' hs (⟪·,q⟫)-⟪x,q⟫
 have nF q:0≤F q:=sub_nonneg.mpr (Finset.le_sup' (⟪·,q⟫) hx)
 have cF:Continuous F:=by unfold F; fun_prop
 have hF (a:ℝ) q (ha:0≤a):F (a•q)=a*F q:=by
  simp [F,inner_smul_right,mul_sub,Finset.mul₀_sup' ha]
 rw [show gwidth s=zed ℝ * ∫ q,F q ∂stdGaussian E by
  unfold F
  rw [gwidth_eq]
  rw [dite_eq_left hs,zed_real,integral_sub (int_support hs) (int_lin x),lin_mean,sub_zero]]
 apply viaLog (-2-p.width s*Real.log (1+p.width s))
  (2*(∫ q,F q^2 ∂packet)+s.card)
 intro D hd
 let c:Clause E:=⟨(x,0),ends s D⟩
 have hc:c.Proper:=by
  intro a ha
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha
  exact Or.inl (neg_lt_zero.mpr (by positivity))
 have e q:c.gap q=max (F q-(D:ℝ)⁻¹) 0:=by
  rw [Clause.gap]
  obtain ⟨y,hy,ey⟩:=Finset.exists_mem_eq_sup' hs (⟪·,q⟫)
  simp only [F,ey]
  apply le_antisymm
  · rw [sub_le_iff_le_add,Clause.profile_le]
    simp [c,Clause.pairs,ends,Pair.eval]
    intro a ha
    rw [←sub_le_iff_le_add,←sub_le_iff_le_add]
    exact le_max_of_le_left (by linarith [Finset.le_sup' (⟪·,q⟫) ha])
  · apply max_le
    · rw [le_sub_iff_add_le,Clause.le_profile]
      refine ⟨(y,-(D:ℝ)⁻¹),by simp [c,Clause.pairs,ends,hy],?_⟩
      simp [Pair.eval,c]
      linarith
    · exact c.gap_nonneg q
 obtain ⟨l,u⟩:=packet_sum cF nF hF hd e (hc.integrable_gap 1)
 have r:rent p x s D=_:=hc.formula hp one_pos
 have a:=upper hl hx hd
 have b:=lower hl hx hd
 rw [r,EReal.coe_le_coe_iff] at a b
 constructor <;> linarith
end CurveBSD.BSD.H.Copy
end
section
open Filter
namespace CurveBSD.BSD.H.Bose
open Flat MeasureTheory Filter
open scoped RealInnerProductSpace Topology Classical
variable {P Q K R S Λ Γ I J E:Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def shifts:List (Pair E) → List (Pair E)
 | [] => [0]
 | d::l => (shifts l).map (· + d) ++ shifts l
omit [InnerProductSpace ℝ E] in
lemma shifts_cons {d y:Pair E} {l}:
  y∈shifts (d::l) ↔ y∈shifts l ∨ ∃ x∈shifts l,y=x+d:=by
 rw [shifts,List.mem_append,List.mem_map,or_comm]
 simp only [eq_comm]
omit [InnerProductSpace ℝ E] in
lemma shifts_down (l:List (Pair E)) (hl : ∀ d∈l,Down d):
  ∀ y∈shifts l,Down y:=by
 induction l with
 | nil => simpa [shifts] using (Down.zero (P:=E))
 | cons d l ih =>
   simp only [List.forall_mem_cons] at hl
   intro y hy
   rcases shifts_cons.mp hy with hy|⟨x,hx,rfl⟩
   · exact ih hl.2 _ hy
   · exact (ih hl.2 _ hx).add hl.1
lemma active (l:List (Pair E)) (q:E):
  ∃ z∈shifts l,(∀ y∈shifts l,y.eval q≤z.eval q) ∧
   ∀ d∈l,(if 0<d.eval q then z-d else z+d)∈shifts l:=by
 induction l with
 | nil => exact ⟨0,by simp [shifts],by simp [shifts],by simp⟩
 | cons d l ih =>
   obtain ⟨z,hz,h,g⟩:=ih
   by_cases hd:0<d.eval q
   · refine ⟨z+d,shifts_cons.mpr (.inr ⟨z,hz,rfl⟩), ?_, ?_⟩
     · intro y hy
       rw [Pair.add_eval]
       rcases shifts_cons.mp hy with hy|⟨x,hx,rfl⟩
       · exact (h y hy).trans (le_add_of_nonneg_right hd.le)
       · rw [Pair.add_eval]; gcongr; exact h x hx
     · refine List.forall_mem_cons.mpr ⟨?_,fun e he => shifts_cons.mpr
        (.inr ⟨_,g e he,by split <;> abel⟩)⟩
       rw [ite_eq_left hd,add_sub_cancel_right]
       exact shifts_cons.mpr (.inl hz)
   · refine ⟨z,shifts_cons.mpr (.inl hz), ?_, ?_⟩
     · intro y hy
       rcases shifts_cons.mp hy with hy|⟨x,hx,rfl⟩
       · exact h y hy
       · rw [Pair.add_eval]; linarith [h x hx]
     · refine List.forall_mem_cons.mpr ⟨?_,fun e he => shifts_cons.mpr (.inl (g e he))⟩
       rw [ite_eq_right hd]
       exact shifts_cons.mpr (.inr ⟨_,hz,rfl⟩)
lemma guard_shift (s:Finset (Pair E)) (hs:s.Nonempty) (hi:Set.InjOn Prod.snd (s:Set (Pair E)))
  (l:List (Pair E))
  (hl : ∀ a∈s, ∀ b∈s,a.2<b.2 → a-b∈l)
  (q:E) (r:ℝ) (hr : ∀ a∈s,r≤a.eval q):
  ∃ x:Pair E,(∀ a∈s,x-a∈shifts l) ∧
   ∀ y∈shifts l,r+y.eval q≤x.eval q:=by
 obtain ⟨z,hz,h,g⟩:=active l q
 obtain ⟨a,ha,hm⟩:=Finset.exists_min_image s (fun a => toLex (a.eval q,a.2)) hs
 refine ⟨a+z,fun b hb => ?_,fun y hy => ?_⟩
 · specialize hm b hb
   simp only [Prod.Lex.toLex_le_toLex] at hm
   rcases lt_trichotomy a.2 b.2 with e|e|e
   · specialize g _ (hl a ha b hb e)
     rw [ite_eq_right (by rw [Pair.sub_eval]; grind)] at g
     rwa [show a+z-b=z+(a-b) by abel]
   · rw [hi ha hb e,add_sub_cancel_left]; exact hz
   · specialize g _ (hl b hb a ha e)
     rw [ite_eq_left (by rw [Pair.sub_eval]; grind)] at g
     rwa [show a+z-b=z-(b-a) by abel]
 · rw [Pair.add_eval]
   exact add_le_add (hr a ha) (h y hy)
omit [InnerProductSpace ℝ E] in
lemma zero_shift (l:List (Pair E)):(0:Pair E)∈shifts l:=by
 induction l with
 | nil => simp [shifts]
 | cons d l ih => exact shifts_cons.mpr (.inl ih)
structure Paths (J E:Type) where
 d:J → Finset (Pair E)
 sep (j):Set.InjOn Prod.snd (d j:Set (Pair E))
 weak:J → Pair E
 mem (j):weak j∈d j
 low (j) : ∀ a∈d j,a.Beats (weak j)
 best:J
 beats (j):(weak best).Beats (weak j)
namespace Paths
def head (D:Paths J E):=D.weak D.best
def Guard (D:Paths J E) (q:E) (r:ℝ):=
 ∃ j, ∀ a∈D.d j,r≤a.eval q
variable (D:Paths J E)
lemma zone [Finite J]:
  ∃ (l:List (Pair E)) (c:Clause E),
   (∀ x∈l,Down x)∧c.Proper∧c.head=D.head ∧
   (∀ x∈c.pairs, ∃ j, ∀ a∈D.d j,x-a∈shifts l) ∧
   ∀ q r,D.Guard q r → ∀ y∈shifts l,r+y.eval q≤c.profile q:=by
 let:=Fintype.ofFinite J
 let s:=Finset.univ.biUnion D.d
 let l:=(((s ×ˢ s).image (fun x => x.1-x.2)).filter Down).toList
 have hl (j) (a) (ha:a∈D.d j) (b) (hb:b∈D.d j) (e:a.2<b.2):a-b∈l:=by
  have sub:D.d j⊆s:=fun _ h => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩
  exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
   ⟨(a,b),Finset.mem_product.mpr ⟨sub ha,sub hb⟩,rfl⟩,
   Clause.beats_down.mp (.inl e)⟩)
 have dl : ∀ x∈l,Down x:=fun _ h => (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
 let T:={x | ∃ j, ∀ a∈D.d j,x-a∈shifts l}
 have tf:T.Finite:=by
  refine (Set.finite_iUnion (fun j => ((shifts l).finite_toSet.image
   (· + D.weak j)))).subset ?_
  rintro x ⟨j,h⟩
  exact Set.mem_iUnion.mpr ⟨j,_,h _ (D.mem _),sub_add_cancel _ _⟩
 have beats (x) (hx:x∈T):D.head.Beats x:=by
  obtain ⟨j,h⟩:=hx
  rw [Clause.beats_down, ← sub_add_sub_cancel x (D.weak j)]
  exact (shifts_down l dl _ (h _ (D.mem _))).add (Clause.beats_down.mp (D.beats j))
 have reach (q r) (hr:D.Guard q r):
   ∃ x∈T, ∀ y∈shifts l,r+y.eval q≤x.eval q:=by
  obtain ⟨j,h⟩:=hr
  obtain ⟨x,hx,h'⟩:=guard_shift _ ⟨_,D.mem _⟩ (D.sep j) l (hl j) q r h
  exact ⟨x,⟨j,hx⟩,h'⟩
 have here:D.head∈T:=by
  obtain ⟨x,hx,h⟩:=reach 0 D.head.2 ⟨D.best,fun a ha => by
   rw [Pair.eval_zero]; unfold head
   rcases D.low D.best a ha with g|g
   · exact g.le
   · rw [g]⟩
  specialize h _ (zero_shift l)
  rw [Pair.zero_eval,add_zero,Pair.eval_zero] at h
  rcases beats x hx with g|rfl
  · exact (g.not_ge h).elim
  exact hx
 refine ⟨l,⟨D.head,tf.toFinset.toList⟩,dl,?_,rfl,?_,fun q r hr y hy => ?_⟩
 · simpa [Clause.Proper] using beats
 · simp only [Clause.mem_pairs,Finset.mem_toList,Set.Finite.mem_toFinset]
   rintro x (rfl | h)
   · exact here
   exact h
 · obtain ⟨x,hx,h⟩:=reach q r hr
   exact (Clause.le_profile ..).mpr ⟨x,by simp [hx],h y hy⟩
end Paths
def expand (l:List (Pair E)) (m:Model E R K):Model E R K:=
 l.foldr extr m
variable {ρ:R → Pair E} {m:Model E R K} {p:TF E K} {t:ℝ}
omit [InnerProductSpace ℝ E] in
lemma expand_mem (l:List (Pair E)) (z:Signal R K Unit) (a:Pair E):
  (z,a)∈expand l m ↔ ∃ b,(z,b)∈m∧a-b∈shifts l:=by
 induction l generalizing a with
 | nil => simp [expand,shifts,sub_eq_zero]
 | cons d l ih =>
   change _∈shift d (expand l m) ++ expand l m ↔ _
   have es:(z,a)∈shift d (expand l m) ↔ (z,a-d)∈expand l m:=by
    simp [shift,move,←eq_sub_iff_add_eq]
   rw [List.mem_append,es,ih,ih]
   simp only [shifts_cons, ←sub_eq_iff_eq_add,sub_right_comm a _ d]
   grind
variable [Fintype R] (hp:p.Realizes) (ht:0<t)
include hp ht
lemma expand_fee {l} (hl : ∀ d∈l,Down d):
  ∃ C:ℝ, ∀ {m},Strict ρ m → Full ρ m →
   Strict ρ (expand l m)∧Full ρ (expand l m) ∧
    fee p t ρ (expand l m)=fee p t ρ m + ↑C:=by
 induction l with
 | nil => exact ⟨0,fun h g => ⟨h,g,by simp [expand]⟩⟩
 | cons d l ih =>
   obtain ⟨hd,hl⟩:=List.forall_mem_cons.mp hl
   obtain ⟨C,ih⟩:=ih hl
   refine ⟨C+Fintype.card R*toll t d,fun {m} hm fm => ?_⟩
   obtain ⟨h,f,e⟩:=ih hm fm
   refine ⟨h.extr hd,fun i => List.mem_append.mpr (.inr (f i)),?_⟩
   change fee _ _ _ (extr d (expand l m))=_
   rw [fee_num hp ht (h.extr hd),num_extr hp ht h f hd,EReal.coe_add,
    ←fee_num hp ht h,e,EReal.coe_add,add_assoc]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma zone_cmp [Finite J] (D:Paths J E) (hm:Strict ρ m) (fm:Full ρ m)
  {z} {a} (hn:Strict ρ ((z,a)::m)) (ha:D.head.Beats a)
  (hz : ∀ j,z∈AddSubgroup.closure {x | ∃ b∈D.d j,(x,b)∈m})
  {g} (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧D.Guard q (a.eval q-g q)):
  fee p t ρ ((z,a)::m)≤fee p t ρ m + ↑(∫ q,g q ∂nu t):=by
 obtain ⟨l,c,dl,pc,ec,ac,hc⟩:=D.zone
 let u:=(shifts l).map (a + ·)
 let b:=({c with tail:=u ++ c.tail}:Clause E)
 have pb:b.Proper:=by
  intro x hx
  change c.head.Beats x
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    rw [ec,Clause.beats_down,add_sub_right_comm]
    exact (Clause.beats_down.mp ha).add (shifts_down _ dl _ hy)
  exact pc _ hx
 have ig:(∫ q,b.gap q ∂nu t)≤(∫ q,c.gap q ∂nu t)+(∫ q,g q ∂nu t):=by
  rw [←integral_add (pc.integrable_gap _) hg]
  refine integral_mono_ae (pb.integrable_gap _) ((pc.integrable_gap _).add hg) ?_
  filter_upwards [hr] with q hq
  have e:b.profile q≤c.profile q+g q:=by
   refine (Clause.profile_le ..).mpr (fun x hx => ?_)
   by_cases h:x∈c.pairs
   · exact le_add_of_le_of_nonneg ((Clause.le_profile ..).mpr ⟨x,h,le_rfl⟩) hq.1
   have:x∈u:=by
    simp only [b,Clause.mem_pairs,List.mem_append] at h hx
    exact (hx.resolve_left (not_or.mp h).1).resolve_right (not_or.mp h).2
   obtain ⟨y,hy,rfl⟩:=List.mem_map.mp this
   rw [Pair.add_eval]; linarith [hc _ _ hq.2 y hy]
  dsimp only [Clause.gap,Pi.add_apply]
  rw [show b.head=c.head from rfl]
  linarith
 have hx (x) (hx:x∈c.pairs):Has p t ρ 1 (expand l m) z x:=by
  obtain ⟨j,h⟩:=ac x hx
  change z∈Has.group p t ρ 1 _ x
  refine ((AddSubgroup.closure_le _).mpr ?_) (hz j)
  rintro v ⟨d,hd,hvd⟩
  exact Has.mem ((expand_mem ..).mpr ⟨d,hvd,h _ hd⟩)
 obtain ⟨C,hC⟩:=expand_fee (ρ:=ρ) hp ht dl
 have f:=star_cmp p t ρ 1 (hx c.head (by simp))
  (fun x (h:x∈c.tail) => hx x (by simp [h])) u
 change fee p t ρ _+_≤fee p t ρ _+star p t b.head b.tail at f
 rw [pc.formula hp ht,pb.formula hp ht,(hC hm fm).2.2] at f
 apply (EReal.addLECancellable_coe C).add_le_add_iff_right.mp
 rw [←(hC hn (fun i => List.mem_cons_of_mem _ (fm i))).2.2]
 apply (EReal.addLECancellable_coe (∫ q,c.gap q ∂nu t)).add_le_add_iff_right.mp
 refine le_trans ?_ (le_trans f ?_)
 · refine add_le_add (val_mono _ _ _ _ ?_) le_rfl
   rintro ⟨v,x⟩ hv
   obtain ⟨d,hd,he⟩:=(expand_mem ..).mp hv
   apply List.mem_append.mpr
   rcases List.mem_cons.mp hd with hd|hd
   · cases hd
     exact .inl (List.mem_map.mpr ⟨x,List.mem_map.mpr ⟨_,he,add_sub_cancel ..⟩,rfl⟩)
   exact .inr ((expand_mem ..).mpr ⟨d,hd,he⟩)
 · refine (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ig)).trans ?_
   rw [EReal.coe_add]
   exact le_of_eq (by ac_rfl)
end CurveBSD.BSD.H.Bose
end
section
open Filter
namespace CurveBSD.BSD.H.Bose
open Flat MeasureTheory Filter
open scoped RealInnerProductSpace Topology Classical
variable {P Q K R S Λ Γ I J E:Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section Move
variable (p:TF P K) (t:ℝ) (f:Q → P)
lemma fee_move (σ:S → Pair Q) (m):
  fee p t (fun i => (σ i).mapX f) (move (Pair.mapX f) m) =
   fee (p.pull f) t σ m:=by
 rw [fee_eq,fee_eq]
 rw [fac_move_impl,Factor.price_map]
lemma star_move (a:Pair Q) (l):
  star p t (a.mapX f) (l.map (Pair.mapX f))=star (p.pull f) t a l:=by
 unfold star
 rw [←fee_move]
 simp [move,bundle,List.map_map,Function.comp_def]
lemma pull_realizes [PseudoMetricSpace P] [PseudoMetricSpace Q] {p:TF P K}
  (hp:p.Realizes) {f:Q → P} (hf:Isometry f):(p.pull f).Realizes:=by
 intro x y
 rw [TF.pull_dist,hp _ _,hf.dist_eq]
lemma compare_move [Finite Λ] [Fintype S]
  (ρ:R → Pair P) (A:Factor P K Λ) {s} (σ:S → Pair Q)
  {m} {z} {a} (h:Linear ((z,a)::m))
  (w:S → Signal R K Λ)
  (hx : ∀ i,Has p t ρ A s (w i) ((σ i).mapX f))
  (hy : ∀ b∈m,Has p t ρ A s (feed w b.1) (b.2.mapX f)):
  val p t ρ A ((feed w z,a.mapX f)::s)+fee (p.pull f) t σ m ≤
   val p t ρ A s+fee (p.pull f) t σ ((z,a)::m):=by
 rw [←fee_move,←fee_move]
 refine compare_model (n:=[(z,a.mapX f)]) p t ρ A _ w ?_ ?_ hx ?_
 · intro b hb
   obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
   exact h c (List.mem_cons_of_mem _ hc)
 · intro b hb
   obtain rfl:=List.mem_singleton.mp hb
   exact h (z,a) List.mem_cons_self
 · intro b hb
   obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
   exact hy c hc
end Move
variable [PseudoMetricSpace P] [Finite Λ]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {p:TF P K} {t:ℝ} {f:E → P} {ρ:R → Pair P} {A:Factor P K Λ} {s:Bose P R K Λ}
def Split (p:TF P K) (t:ℝ) (f:E → P) (ρ:R → Pair P) (A:Factor P K Λ)
  (s:Bose P R K Λ) (z:Signal R K Λ) (d:Finset (Pair E)):Prop:=
 ∃ w:d → Signal R K Λ,
  (∀ i,Has p t ρ A s (w i) (i.val.mapX f))∧(∑ i,w i)=z
lemma via_paths [Finite J] (hp:p.Realizes) (ht:0<t) (hf:Isometry f)
  (D:Paths J E) {z:Signal R K Λ}
  (hd : ∀ j,Split p t f ρ A s z (D.d j))
  {a} (ha:D.head.Beats a)
  {g} (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧D.Guard q (a.eval q-g q)):
  val p t ρ A ((z,a.mapX f)::s)≤val p t ρ A s + ↑(∫ q,g q ∂nu t):=by
 let:=Fintype.ofFinite J
 let S:=Σ j, ↥(D.d j)
 let σ:S → Pair E:=fun i => i.2
 let x (j:J):Signal S K Unit := ∑ i:D.d j,Signal.X ⟨j,i⟩
 let y (j:J):=x D.best-x j
 let m:=wires σ (K:=K) (Λ:=Unit) Signal.X ++
  Finset.univ.toList.map (fun j => (y j,D.weak j))
 have mem (b):b∈m ↔ (∃ i,b=(Signal.X i,σ i)) ∨ ∃ j,b=(y j,D.weak j):=by
  simp [m,wires,eq_comm]
 have fm:Full σ m:=fun i => (mem _).mpr (.inl ⟨i,rfl⟩)
 have xf (j b) (h:(D.weak j).Beats b):
   x j∈forms {i | Down (b-σ i)}:=by
  refine AddSubgroup.sum_mem _ (fun i _ => forms_X ?_)
  change Down (b-i.val)
  rw [← sub_add_sub_cancel b (D.weak j)]
  exact (Clause.beats_down.mp h).add (Clause.beats_down.mp (D.low j _ i.property))
 have hm:Strict σ m:=by
  intro b hb
  rcases (mem b).mp hb with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact forms_X (show Down (σ i-σ i) from .inl (sub_self _))
  · exact AddSubgroup.sub_mem _ (xf _ _ (D.beats j)) (xf _ _ (.inr rfl))
 have hn:Strict σ ((x D.best,a)::m):=by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact xf _ _ ha
  exact hm b hb
 have hz (j):x D.best∈AddSubgroup.closure {v | ∃ b∈D.d j,(v,b)∈m}:=by
  rw [show x D.best=y j+x j from (sub_add_cancel ..).symm]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_)
   (AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure ?_))
  · exact ⟨_,D.mem j,(mem _).mpr (.inr ⟨j,rfl⟩)⟩
  exact ⟨_,i.property,fm ⟨j,i⟩⟩
 choose u hu eu using hd
 let w:S → Signal R K Λ:=fun i => u i.1 i.2
 have hw (i):Has p t ρ A s (w i) ((σ i).mapX f):=hu i.1 i.2
 have eval (j):feed w (x j)=z:=by
  simp only [x,map_sum,feed_X]
  exact eu j
 have hy : ∀ b∈m,Has p t ρ A s (feed w b.1) (b.2.mapX f):=by
  intro b hb
  rcases (mem b).mp hb with ⟨i,rfl⟩|⟨j,rfl⟩
  · simpa only [feed_X] using hw i
  · simp only [y,map_sub,eval,sub_self]
    exact Has.zero
 have hp':=pull_realizes hp hf
 have h:=(compare_move p t f ρ A σ hn.linear w hw hy).trans
  (add_le_add le_rfl (zone_cmp hp' ht D hm fm hn ha hz hg hr))
 rw [eval,add_comm (fee ..), ←add_assoc,fee_num hp' ht hm] at h
 exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h
lemma near_small [Nontrivial E] (ht:0<t) {g:E → ℝ} (hg:Integrable g (nu t))
  {U V:E → Prop} (hu : ∀ᶠ q in 𝓝 0,U q) (hv : ∀ᵐ q ∂nu t,V q)
  {δ:ℝ} (hδ:0<δ):
  ∃ q,U q∧V q∧g q<δ:=by
 by_contra! h
 obtain ⟨r,hr,hu⟩:=Metric.eventually_nhds_iff.mp hu
 let c:=min δ (r^2)
 have hc:0<c:=by unfold c; positivity
 have hi:Integrable (fun _:E => c) (nu t):=by
  refine (hg.abs.add (Frequency.integrable_sq_nu_impl _)).mono'
   aestronglyMeasurable_const ?_
  filter_upwards [hv] with q hq
  simp only [Real.norm_eq_abs,abs_of_pos hc,Pi.add_apply]
  rcases lt_or_ge ‖q‖ r with e|e
  · specialize h q (hu (by simpa using e)) hq
    exact (min_le_left ..).trans (h.trans
     ((le_abs_self _).trans (le_add_of_nonneg_right (sq_nonneg _))))
  · exact (min_le_right ..).trans (le_add_of_nonneg_of_le (abs_nonneg _) (by gcongr))
 have:=(integrable_const_iff_isFiniteMeasure hc.ne').mp hi
 exact (measure_lt_top (nu t:Measure E) Set.univ).ne (Frequency.nu_infinite ht)
lemma via_net [Nontrivial E] (hp:p.Realizes) (ht:0<t) (hf:Isometry f)
  {z:Signal R K Λ} (hz:z≠0)
  (u:Finset (Pair E)) (hi:Set.InjOn Prod.snd (u:Set (Pair E)))
  {δ:ℝ} (hδ:0<δ) {a:Pair E}
  {g} (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q ∧ ∃ d⊆u,Split p t f ρ A s z d ∧
   ∀ b∈d,a.eval q-g q+δ≤b.eval q):
  val p t ρ A ((z,a.mapX f)::s)≤val p t ρ A s + ↑(∫ q,g q ∂nu t):=by
 let v:=u.powerset.filter (Split p t f ρ A s z)
 have mv (d):d∈v ↔ d⊆u∧Split p t f ρ A s z d:=by simp [v]
 have sub (j:v):=((mv _).mp j.property).1
 have spl (j:v):=((mv _).mp j.property).2
 have ne (j:v):j.val.Nonempty:=by
  rcases j with ⟨d,hd⟩
  by_contra h
  obtain rfl:=Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨w,-,ew⟩:=((mv _).mp hd).2
  exact hz (by rw [←ew]; simp)
 choose w mw lw using fun j => Finset.exists_min_image _ Prod.snd (ne j)
 have ex : ∃ j,a.2<(w j).2:=by
  have hu : ∀ᶠ q in 𝓝 0, ∀ j,Pair.eval (w j) q-a.eval q<(w j).2-a.2+δ/2:=by
   refine eventually_all.mpr (fun j => ?_)
   exact (((Pair.continuous_eval _).sub (Pair.continuous_eval _)).continuousAt).eventually
    (gt_mem_nhds (by simp; positivity))
  obtain ⟨q,hq,⟨-,d,hd,sd,h⟩,hq'⟩:=near_small ht hg hu hr (half_pos hδ)
  let j:v:=⟨d,(mv _).mpr ⟨hd,sd⟩⟩
  exact ⟨j,by linarith [hq j,h _ (mw j)]⟩
 obtain ⟨i,hwi⟩:=ex
 have:Nonempty (↥v):=⟨i⟩
 obtain ⟨k,hk⟩:=Finite.exists_max (fun j => (w j).2)
 have beat {b c:Pair E} (hb:b∈u) (hc:c∈u) (h:b.2≤c.2):
   c.Beats b:=h.lt_or_eq.imp_right (hi hb hc)
 have mem (j):=sub j (mw j)
 let D:Paths (↥v) E:=
  ⟨Subtype.val,fun j => hi.mono (sub j),w,mw,
   fun j _ hb => beat (mem j) (sub j hb) (lw j _ hb),
   k,fun j => beat (mem j) (mem k) (hk j)⟩
 refine via_paths hp ht hf D spl (.inl (hwi.trans_le (hk i))) hg ?_
 filter_upwards [hr] with q hq
 obtain ⟨hq,d,hd,sd,h⟩:=hq
 exact ⟨hq,⟨d,(mv _).mpr ⟨hd,sd⟩⟩,fun b hb =>
  (le_add_of_nonneg_right hδ.le).trans (h b hb)⟩
private lemma perturb {F:Type} (l:List (Pair F)) {δ:ℝ} (hδ:0<δ):
  ∃ u:Finset (Pair F),Set.InjOn Prod.snd (u:Set (Pair F)) ∧
   ∀ a∈l, ∃ c∈Set.Ioo (a.2-δ) a.2,(a.1,c)∈u:=by
 induction l with
 | nil => exact ⟨∅,by simp,by simp⟩
 | cons a l ih =>
   obtain ⟨u,hi,hu⟩:=ih
   obtain ⟨c,hc,hn⟩:=(Set.Ioo_infinite (sub_lt_self a.2 hδ)).exists_notMem_finset
    (u.image Prod.snd)
   refine ⟨insert (a.1,c) u, ?_,List.forall_mem_cons.mpr ⟨⟨c,hc,by simp⟩,?_⟩⟩
   · rw [Finset.coe_insert,Set.injOn_insert (fun h =>
      hn (Finset.mem_image.mpr ⟨_,h,rfl⟩))]
     exact ⟨hi,fun e => hn (Finset.mem_image.mpr e)⟩
   · intro b hb
     obtain ⟨d,hd,hm⟩:=hu b hb
     exact ⟨d,hd,by simp [hm]⟩
omit [PseudoMetricSpace P] in
private lemma lower_sc (L:ℝ → Layout P I) (a:I → K)
  (hf : ∀ x,(L x).fmt=(L 0).fmt)
  (hc : ∀ i,Continuous (fun x => (L x).score i))
  {b} (h : ∀ ε>0,p.price (L ε) a≤b):
  p.price (L 0) a≤b:=by
 refine TF.price_le (fun s _ hs => ?_)
 rw [← TF.price_eq_eval]
 by_contra! g
 obtain ⟨x,hx,hx'⟩:=EReal.exists_between_coe_real g
 obtain ⟨y,hy,hy'⟩:=EReal.exists_between_coe_real hx'
 have d:=EReal.coe_lt_coe_iff.mp hy
 have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i:s,(L 0).score i≤(L ε).score i+(y-x):=by
  refine eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr (fun i => ?_))
  exact ((hc i).add continuous_const).continuousAt.eventually
   (le_mem_nhds (by dsimp; linarith))
 obtain ⟨ε,he,hε⟩:=(this.and self_mem_nhdsWithin).exists
 refine hy'.not_ge ((TF.price_select (L:= (L ε).shift (y-x)) (a:=a) p Subtype.val
  ?_ (fun _ => rfl) (fun i _ => he i)).trans ?_)
 · change Format.Morph _ (L ε).fmt _
   rw [hf]; exact Format.morph_sub hs
 · rw [TF.price_shift]
   refine (add_le_add ((h ε hε).trans hx.le) le_rfl).trans ?_
   rw [← EReal.coe_add,add_sub_cancel]
omit [PseudoMetricSpace P] in
lemma val_lower {z:Signal R K Λ} {x:P} {c:ℝ} {b}
  (h : ∀ ε>0,val p t ρ A ((z,(x,c-ε))::s)≤b):
  val p t ρ A ((z,(x,c))::s)≤b:=by
 rw [← sub_zero c]
 simp only [val,fac_pf,pf_cons,tap] at h ⊢
 generalize pf t s=B at h ⊢
 cases A using Factor.induction with | of I L a =>
 cases B using Factor.induction with | of J M d =>
 simp only [Factor.of_mul,pack_of,Factor.price_of] at h ⊢
 refine lower_sc (fun ε => L.prod (((leg t (x,c-ε)).prod M).prod (rows t ρ))) _
  (fun _ => rfl) ?_ h
 intro i
 simp [leg]
 fun_prop
lemma via_menu [Nontrivial E] (hp:p.Realizes) (ht:0<t) (hf:Isometry f)
  {z:Signal R K Λ} {a:Pair E}
  (menu:List (Pair E))
  {g} (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧z∈AddSubgroup.closure
   {x | ∃ y∈menu,Has p t ρ A s x (y.mapX f)∧a.eval q-g q≤y.eval q}):
  val p t ρ A ((z,a.mapX f)::s)≤val p t ρ A s + ↑(∫ q,g q ∂nu t):=by
 refine val_lower (fun ε hε => ?_)
 by_cases hz:z=0
 · rw [hz,Has.eq Has.zero]
   exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (integral_nonneg_of_ae (hr.mono (fun _ h => h.1))))
 let b:Pair E:=(a.1,a.2-ε)
 obtain ⟨u,hi,hu⟩:=perturb menu (half_pos hε)
 refine via_net (a:=b) hp ht hf hz u hi (half_pos hε) hg ?_
 filter_upwards [hr] with q hq
 let d:=u.filter (fun x => b.eval q-g q+ε/2≤x.eval q)
 refine ⟨hq.1,d,Finset.filter_subset .., ?_,fun _ h => (Finset.mem_filter.mp h).2⟩
 refine AddSubgroup.closure_induction (p:=fun z _ => Split p t f ρ A s z d)
  ?_ ?_ ?_ ?_ hq.2
 · rintro x ⟨y,hy,hm,he⟩
   obtain ⟨c,⟨hc,hc'⟩,h⟩:=hu y hy
   let j:d:=⟨(y.1,c),Finset.mem_filter.mpr ⟨h,by
    dsimp [Pair.eval,b] at he ⊢
    linarith⟩⟩
   refine ⟨fun i => if i=j then x else 0,fun i => ?_,by simp⟩
   dsimp only
   split
   · next h =>
      subst i
      exact Has.lower ht hm hc'.le
   · exact Has.zero
 · exact ⟨fun _ => 0,fun _ => Has.zero,by simp⟩
 · rintro x y _ _ ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
   exact ⟨fun i => u i+v i,fun i => Has.add (hu i) (hv i),
    by rw [Finset.sum_add_distrib,eu,ev]⟩
 · rintro x _ ⟨u,hu,eu⟩
   exact ⟨fun i => -u i,fun i => Has.neg (hu i),by rw [Finset.sum_neg_distrib,eu]⟩
lemma price_read_impl [Nontrivial E] (hp:p.Realizes) (ht:0<t) (hf:Isometry f)
  (A:Factor P K Λ) (ρ:R → Pair P)
  {z:Signal R K Λ} {a:Pair E} {g:E → ℝ}
  (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧z∈span s f q (a.eval q-g q)):
  val p t ρ A ((z,a.mapX f)::s)≤val p t ρ A s + ↑(∫ q,g q ∂nu t):=by
 refine via_menu hp ht hf (s.map fun x => x.2.mapX (Function.invFun f)) hg ?_
 filter_upwards [hr] with q hq
 refine ⟨hq.1,AddSubgroup.closure_mono ?_ hq.2⟩
 rintro x ⟨y,hm,he⟩
 exact ⟨y,List.mem_map.mpr ⟨_,hm,Prod.ext
  (Function.leftInverse_invFun hf.injective _) rfl⟩,Has.mem hm,he⟩
end CurveBSD.BSD.H.Bose
end
namespace CurveBSD.BSD.Flat.TF
open H
variable {P K:Type} [Field K]
lemma width_submod [DecidableEq P] (p:TF P K) (hl:p.Large)
  (s t:Finset P) (hn:(s∩t).Nonempty):
  p.width (s∩t)+p.width (s∪t)≤p.width s+p.width t:=by
 exact Copy.width_submod_impl p hl s t hn
lemma width_eq {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (p:TF E K) (hp:p.Realizes) (hl:p.Large) (s:Finset E):
  p.width s=gwidth s:=by
 exact Copy.width_eq_impl p hp hl s
end Flat.TF
section
open H Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
namespace H
lemma gwidth_three [DecidableEq E] (x y z:E):
  gwidth {x,y,z}=(dist x y+dist x z+dist y z)/2:=by
 have neg:gwidth {-x,-y,-z}=gwidth {x,y,z}:=by
  simpa using gwidth_image {x,y,z} (LinearIsometryEquiv.neg ℝ (E:=E)).toLinearIsometry
 have h:gwidth {x,y,z}+gwidth {-x,-y,-z}+gwidth {x+y+z} =
   gwidth {x,y}+gwidth {x,z}+gwidth {y,z}:=by
  have i (x:E):Integrable (fun q => ⟪x,q⟫) (stdGaussian E):=
   (innerSL ℝ x).integrable_comp IsGaussian.integrable_id
  simp [gwidth_eq]
  simp only [←mul_add]
  congr 1
  erw [←integral_add ((i x).sup ((i y).sup (i z)))
   ((i x).neg.sup ((i y).neg.sup (i z).neg)),
   ←integral_add (((i x).sup ((i y).sup (i z))).add
    ((i x).neg.sup ((i y).neg.sup (i z).neg))) (i _),
   ←integral_add ((i x).sup (i y)) ((i x).sup (i z)),
   ←integral_add (((i x).sup (i y)).add ((i x).sup (i z))) ((i y).sup (i z))]
  congr 1
  funext
  simp [inner_add_left]
  grind
 have single:gwidth {x+y+z}=0:=by simpa using gwidth_pair (x+y+z) (x+y+z)
 rw [neg,single,gwidth_pair,gwidth_pair,gwidth_pair] at h
 linarith
end H
variable {P K:Type} [Field K]
lemma Flat.TF.width_image_eq [PseudoMetricSpace P] [DecidableEq P]
  {p:TF P K} (hp:p.Realizes) (hl:p.Large)
  {f:E → P} (hf:Isometry f) (s:Finset E):
  p.width (s.image f)=gwidth s:=by
 rw [←p.pull_width]
 apply TF.width_eq
 · intro x y; rw [TF.pull_dist,hp,hf.dist_eq]
 · exact hl
namespace H.Factor
variable {Λ I:Type} [Finite Λ]
  {A:Factor P K Λ} {p:TF P K} {f:Λ → I}
lemma price_copy [DecidableEq P] (hl:p.Large)
  (s t:Finset P) (hs:s.Nonempty)
  (h : ∀ x∈s,A.Holds x f):
  (A * ∏ y∈t,record y f).price p≤A.price p +
   ↑((p.width (t∪s)-p.width s)*Real.log (Nat.card (Set.range f))):=by
 exact Copy.price_copy_impl hl s t hs h
lemma price_copy_one [DecidableEq P] (hl:p.Large)
  (s:Finset P) (hs:s.Nonempty)
  (h : ∀ x∈s,A.Holds x f) (y:P):
  (A*record y f).price p≤A.price p +
   ↑((p.width (insert y s)-p.width s)*Real.log (Nat.card (Set.range f))):=by
 simpa using price_copy hl s {y} hs h
variable [PseudoMetricSpace P]
lemma Holds.price_copy {x:P} (h:A.Holds x f)
  (hp:p.Realizes) (hl:p.Large) (y:P):
  (A*record y f).price p≤A.price p +
   ↑(dist x y*Real.log (Nat.card (Set.range f))):=by
 classical
 have:=price_copy_one hl {x} (by simp) (A:=A) (f:=f) (by simpa) y
 simpa [p.width_pair,hp y x,dist_comm y x] using this
lemma price_move (hp:p.Realizes) (hl:p.Large)
  (A:Factor P K Λ) (f:Λ → I) (x y:P):
  (A*record y f).price p≤(A*record x f).price p +
   (↑(dist x y*Real.log (Nat.card (Set.range f))):EReal):=by
 refine (le_price_record p _ x f).trans ?_
 rw [mul_right_comm]
 exact ((holds_record x f).dvd (dvd_mul_left _ _)).price_copy hp hl y
lemma price_triangle (hp:p.Realizes) (hl:p.Large)
  {g:E → P} (hg:Isometry g) {x y:E}
  (hx:A.Holds (g x) f) (hy:A.Holds (g y) f) (z:E):
  (A*record (g z) f).price p≤A.price p +
   ↑(((dist x z+dist y z-dist x y)/2)*Real.log (Nat.card (Set.range f))):=by
 classical
 have:=price_copy_one hl (Finset.image g {x,y}) (by simp) (A:=A) (f:=f)
  (by simp [hx,hy]) (g z)
 rw [←Finset.image_insert,p.width_image_eq hp hl hg,p.width_image_eq hp hl hg,
  gwidth_three,gwidth_pair,dist_comm z x,dist_comm z y] at this
 convert this using 4
 ring
end H.Factor
end
end CurveBSD.BSD
end
