import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D062
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D061
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D063
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open ANG NumberField
structure Flyer (z:Scenery) where
 x:z.Pad→ℝ
 y:ℝ
 s:Stamp
 A:z.Cols
namespace Scenery
variable (z:Scenery)
abbrev n:=z.dial.n
abbrev N:=z.dial.N
def fold:=(z.N:ℝ)⁻¹^10
def trim:=(z.N:ℝ)⁻¹^100
def tix:=((z.n:ℝ)+1)⁻¹^2
theorem tix_pos:0<z.tix:=by unfold tix;positivity
def raw (x:ℝ):=z.n*(x-2*z.fold)
abbrev Item:=z.theater.Item
abbrev SKU:=ANG.SKU z.K z.Lane
def stripe (A:z.Cols) (d:𝓞 z.K) (b:Band) (m:ℕ)
  (σ:Gal(z.K/ℚ)) (i:z.L):Stripe z.K z.Lane where
 form:={
  toFun:=fun l=>Usher.form A d σ (z.read l) i
  map_zero':=by simp
  map_add':=by intros;simp }
 emb:=σ.toAlgHom.toRingHom
 band:=b
 m:=m
end Scenery
namespace Flyer
variable {z:Scenery} (f:Flyer z)
def span:z.Path→ℝ:=z.format f.x f.y
def widths:z.Lane→ℝ:=z.spread (fun p _=>z.raw (f.span p))
@[simp] theorem widths_walk (p i):
  f.widths (z.walk p i)=z.raw (f.span p):=
 z.spread_walk ..
def sku (d:𝓞 z.K):z.SKU where
 width:=f.widths
 stripes:={c | ∃σ i,z.stripe f.A d f.s.toBand (f.s.m z.n) σ i=c}
theorem sku_band (d:𝓞 z.K):
  ∀c∈(f.sku d).stripes,c.band.b≤2*c.band.a:=by
 rintro _ ⟨σ,i,rfl⟩
 exact f.s.b_le
structure Print (sku:z.SKU) (ε:ℝ):Prop where
 width (a):sku.width a≤ f.widths a+ ε
 tag: ∃(d:𝓞 z.K) (b:Band),Usher.Coherent f.A d∧
  Real.log b.a≤Real.log f.s.a+ ε∧
  Real.log f.s.b≤Real.log b.b+ ε∧
  ∀σ i,z.stripe f.A d b (f.s.m z.n) σ i∈ sku.stripes
theorem print_sku {d} (hd:Usher.Coherent f.A d):
  f.Print (f.sku d) 0 where
 width _:=by rw [add_zero];exact le_rfl
 tag:=⟨d,f.s.toBand,hd,(add_zero _).ge,(add_zero _).ge,fun σ i=>⟨σ,i,rfl⟩⟩
end Flyer
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq→E90,AlmostLE→L90,Much→M90
open OAI.NumberTheory.RankCircuits.Growth (Grow)
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K α β γ:Type} [Field K] {P:Market S K}
variable {X Y:Type}
def labels (P:Market S K) (L:Layout S X) (f:α→X):Ledger P α:=
 post P L (fun x a=>if f a=x then 1 else 0)
@[simp] lemma pre_labels (h:β→α) (L:Layout S X) (f):
  pre h (labels P L f)=labels P L (f∘h):=
 pre_post ..
lemma labels_add (L:Layout S X) (f:α→X) (M:Layout S Y) (g:α→Y):
  labels P L f+labels P M g=labels P (L.prod M) (fun a=>(f a,g a)):=by
 unfold labels
 rw [post_add]
 congr 1
 ext ⟨x,y⟩ a
 by_cases h:f a=x<;> simp [h]
lemma labels_sum {I:Type} [Fintype I] {X:I→Type}
   (L:∀ i,Layout S (X i)) (f:∀ i,α→X i):
   ∑i,labels P (L i) (f i)=labels P (Layout.pi L) (fun a i=>f i a):=by
 unfold labels
 rw [post_sum]
 congr 1
 ext x a
 rw [Finset.prod_apply]
 split
 · subst x
   simp
 · rename_i h
   obtain ⟨i,hi⟩:=Function.ne_iff.mp h
   exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
lemma labels_zero:labels P (.subsingle S Unit) (fun _:α=>())=0:=by
 simp [labels]
 exact post_zero
variable [Nonempty α]
lemma labels_le [Finite X] [Finite Y] {L:Layout S X} {M:Layout S Y}
   {f:α→X} {g:α→Y}
   (h:∀ s a b,L.rel s (f a) (f b)→M.rel s (g a) (g b)):
   labels P M g≤labels P L f:=by
 let:=Fintype.ofFinite X
 have:Nonempty Y:=⟨g (Classical.arbitrary _)⟩
 obtain ⟨k,hk,hfg⟩:=QPrice.local_extend (fun _=>True) f g fun _ _ _ _ _=>h _ _ _
 apply post_push k hk
 intro y
 ext a
 rw [Finset.sum_apply,Finset.sum_eq_single (f a)]
 · rw [hfg _ trivial];simp [apply_ite (fun t:α→K=>t a)]
 · intro x _ h
   split
   · exact ite_eq_right (Ne.symm h)
   · rfl
 · simp
lemma labels_eq [Finite X] [Finite Y] {L:Layout S X} {M:Layout S Y}
  {f:α→X} {g:α→Y}
  (h:∀ s a b,L.rel s (f a) (f b)↔M.rel s (g a) (g b)):
  labels P L f=labels P M g:=
 le_antisymm (labels_le fun _ _ _=>(h ..).mpr) (labels_le fun _ _ _=>(h ..).mp)
lemma stock_labels [Finite X] (L:Layout S X) (f:α→X):
  Stock (labels P L f) where
 pos:=by rw [←labels_zero];exact labels_le (fun _ _ _ _=>trivial)
 clone:=by rw [labels_add];exact labels_le fun _ _ _ h=>⟨h,h⟩
variable [Finite α]
lemma cost_labels_nonneg [Finite X] (L:Layout S X) {f:α→X}
  (hf:Function.Injective f):0≤cost (labels P L f):=by
 let:=Fintype.ofFinite α
 rw [labels,cost_post]
 apply (embedBot_le (x:=0)).mpr
 obtain ⟨a⟩:Nonempty α:=inferInstance
 refine le_trans ?_ (P.q.entry_le_val L _ (f a))
 simp [hf.eq_iff]
lemma cost_labels_uniform [Finite X] {s:Finset S} (hs:s.Nonempty)
  {L:Layout S X} {f:α→X}
  (h:∀ i a b,L.rel i (f a) (f b)↔(i∈ s→a=b)):
  cost (labels P L f)=↑(P.q.width s*Real.log (Nat.card α)):=by
 let:=Fintype.ofFinite α
 rw [labels,cost_post,Nat.card_eq_fintype_card]
 simpa only [show OAI.NumberTheory.ExtendedRiemannHypothesis.View.push f (fun _=>(1:K))=
    fun x=>∑ a,if f a=x then 1 else 0 from funext fun x=>OAI.NumberTheory.ExtendedRiemannHypothesis.View.push_apply ..,
  embedBot_coe] using congrArg embedBot (P.q.val_uniform hs f h)
def stamp (P:Market S K) (s:S) (f:α→X):Ledger P α:=
 labels P (.atom s _) (Set.rangeFactorization f)
lemma stock_stamp (s:S) (f:α→X):Stock (stamp P s f):=stock_labels ..
lemma stamp_eq [Finite X] (s:S) (f:α→X):
  stamp P s f=labels P (.atom s X) f:=by
 exact labels_eq (by simp [Subtype.ext_iff])
lemma stamp_mono (s:S) {f:α→X} {g:α→Y}
  (h:∀ a b,g a=g b→f a=f b):
  stamp P s f≤ stamp P s g:=
 labels_le fun _ a b hab e=>Subtype.ext (h a b (congrArg Subtype.val (hab e)))
lemma stamp_congr (s:S) {f:α→X} {g:α→Y}
  (h:∀ a b,f a=f b↔g a=g b):
  stamp P s f=stamp P s g:=
 le_antisymm (stamp_mono _ fun _ _=>(h ..).mpr) (stamp_mono _ fun _ _=>(h ..).mp)
omit [Nonempty α] in
@[simp] lemma pre_stamp [Finite β] [Nonempty β] (h:β→α) (s:S) (f:α→X):
  pre h (stamp P s f)=stamp P s (f∘h):=by
 rw [stamp,pre_labels]
 exact labels_eq (by simp [Subtype.ext_iff])
lemma stamp_sum {I:Type} [Fintype I] {X:I→Type} (s:S) (f:∀ i,α→X i):
  ∑i,stamp P s (f i)=stamp P s (fun a i=>f i a):=by
 unfold stamp
 rw [labels_sum]
 apply labels_eq
 intro t _ _
 by_cases h:t=s<;> simp [h,Subtype.ext_iff,funext_iff]
lemma repeatBy_stamp (I:Type) [Fintype I] (s:S) (f:α→X):
  repeatBy I (stamp P s f)=stamp P s (fun a i=>f (a i)):=by
 simp [repeatBy_apply,stamp_sum,Function.comp_def]
lemma cost_stamps {I:Type} [Fintype I] [Nonempty I] (f:I→S):
  cost (∑i,stamp P (f i) (@id α))=
   ↑(P.q.width (Finset.univ.image f)*Real.log (Nat.card α)):=by
 simp_rw [stamp_eq]
 rw [labels_sum]
 exact cost_labels_uniform (Finset.univ_nonempty.image _) (by simp [eq_comm])
lemma cost_stamp (s:S):
  cost (stamp P s (@id α))=↑(P.q.width {s}*Real.log (Nat.card α)):=by
 simpa using cost_stamps (α:=α) (P:=P) (fun _:Unit=>s)
lemma stamp_copy (s t:S) (f:α→X):
   stamp P s f+stamp P t f≤
    stamp P s f+coin (P.q.dist s t*Real.log (Nat.card (Set.range f))):=by
 rw [←post_eq_coin _ (P.q.val_wire s t (Set.range f)),stamp,stamp,labels_add,
   labels,labels,post_add]
 refine post_pull (fun p=>(p.1,p.1,p.2))
   (fun _ _ _ h=>⟨h.1,h⟩)
   (fun _ _ h=>congrArg Prod.snd h) ?_
 rintro ⟨x,y⟩
 ext a
 by_cases e:Set.rangeFactorization f a=x
 · by_cases h:x=y<;> simp [wire,e,h]
 · simp [e]
lemma stamp_move (s t:S) (f:α→X):
  stamp P t f≤ stamp P s f+coin (P.q.dist s t*Real.log (Nat.card (Set.range f))):=
 (le_add_of_nonneg_left (stock_stamp (P:=P) s f).pos).trans (stamp_copy (P:=P) s t f)
end RankCircuits.Aero
namespace RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
open Chip
open Polynomial
namespace Device
variable [CommRing A] [Algebra K A]
abbrev outputLeg (r:Pair S):Device S ℕ:=
 atom r.site (fun e:ℕ=>-(r.score*e)) id
abbrev row (r:Pair S) (D:Device S A[X]):Device S A:=
 D.join (outputLeg r) fun p n=>p.coeff n
abbrev inject (D:Device S A):Device S A[X]:=
 D.map C
abbrev rowRead (R:Reader S K A) (r:Pair S):Reader S K A[X]:=
 R.join (outputLeg r) fun l e=>l.comp ((lcoeff A e).restrictScalars K)
lemma bill_row (R:Reader S K A) (r) (D:Device S A[X]):
  bill P R (D.row r)=bill P (rowRead R r) D:=by
 let e:R.X×(D.X× ℕ)≃(R.X× ℕ)×D.X:=
  (Equiv.prodCongr (.refl _) (.prodComm ..)).trans (Equiv.prodAssoc ..).symm
 unfold bill
 refine price_eq P e (fun _ _ _ h=>⟨⟨h.1,h.2.2⟩,h.2.1⟩) (fun _=>rfl) ?_
 rintro ⟨i,x,n⟩
 exact (add_assoc ..).symm.trans (add_right_comm ..)
variable {P}
lemma Le.row {D E:Device S A[X]} (h:Le P D E) (r):
  Le P (D.row r) (E.row r):=by
 refine ⟨fun R=>?_⟩
 rw [bill_row,bill_row]
 exact h.test _
lemma Same.row {D E:Device S A[X]} (h:Same P D E) (r):
  Same P (D.row r) (E.row r):=
 (h.le.row r).antisymm (h.ge.row r)
lemma row_inject (D:Device S A[X]) (B:Device S A) (r):
  Same P ((B.inject.prod D).row r) (B.prod (D.row r)):=
 same_equiv (.prodAssoc ..) (fun _ _ _ h=>⟨h.1.1,h.1.2,h.2⟩)
  (fun _=>Polynomial.coeff_C_mul ..) (fun _=>add_assoc ..)
lemma row_bonus (D:Device S A[X]) (b:ℝ) (r):
  Same P ((D.bonus b).row r) ((D.row r).bonus b):=
 same_equiv (.refl _) (fun _ _ _ h=>h) (fun _=>rfl) (fun _=>add_right_comm ..)
lemma row_tap (r:Pair S) (D:Device S A[X]):
   Same P ((D.prod (tap r.site r.score Polynomial.X)).row r) (D.row r):=by
 refine Le.antisymm ?_ (((stock_tap ..).fst D).row _)
 refine le_mul
   (fun p=>(p.1.1,p.2-p.1.2))
   (fun p=>if p.1.2≤ p.2 then 1 else 0)
   (fun i _ _ h=>⟨h.1.1,fun e=>congrArg₂ _ (h.2 e) (h.1.2 e)⟩)
   (Layout.At.pure (s:=r.site) ?_) ?_ ?_
 · intro p q h
   simp [h.1.2 rfl,h.2 rfl]
 · rintro ⟨⟨x,n⟩,e⟩
   simp [Polynomial.coeff_mul_X_pow']
 · rintro ⟨⟨x,n⟩,e⟩
   by_cases h:n≤e
   · simp [h,Nat.cast_sub h]
     linarith
   · simp [h]
lemma row_slide (r:Pair S) (z:A) (D:Device S A[X]):
   Le P ((D.map (taylorAlgHom z)).row r)
    ((D.row r).prod (tap r.site r.score z)):=by
 let F (x:D.X) (e:ℕ):=Finset.range ((hasseDeriv e (D.val x)).natDegree+1)
 refine le_sum ((Set.finite_singleton _).subset (Layout.supp_atom r.site ℕ))
   (fun p=>((p.1.1,p.2+p.1.2),p.2)) (fun p=>(p.2+p.1.2).choose p.1.2)
   (fun i _ _ h=>⟨⟨h.1.1,fun e=>congrArg₂ _ (h.2 e) (h.1.2 e)⟩,h.2⟩)
   (Layout.At.pure (s:=r.site) ?_) (fun x=>F x.1 x.2)
   ?_ ?_ ?_
 · intro p q h;simp [h.1.2 rfl,h.2 rfl]
 · rintro ⟨x,e⟩ j hj
   simp [F] at hj
   rw [←smul_eq_zero]
   simp [Algebra.smul_def,←mul_assoc,←hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt hj]
 · rintro ⟨x,e⟩
   simp [taylor_coeff,eval_eq_sum_range,F,Algebra.smul_def,hasseDeriv_coeff,mul_assoc]
 · rintro ⟨⟨x,e⟩,j⟩ _ _
   have:Real.log (v ((j+e).choose e))≤0:=
    Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _))
   simp
   linarith
lemma le_deg (D E:Device S A) (e:D.X≃E.X)
   (hl:D.loc.Local E.loc e) (hw:∀ x,D.w x=E.w (e x))
   (d:D.X→ℝ) (hd:D.loc.IsScore d)
   (target:∀ x,d x≠0→D.val x=0)
   (source:∀ x,d x<0→E.val (e x)=0)
   (same:∀ x,d x=0→D.val x=E.val (e x)):
   Le P D E:=by
 let E' :Device S A:={ D with val:=fun x=>E.val (e x) }
 refine Le.trans (E:=E') ?_ (same_equiv (D:=E') e hl (fun _=>rfl) hw).le
 refine ⟨fun R=>?_⟩
 unfold bill price
 apply P.sector_le_deg_zero (hd.pull (R.loc.local_snd D.loc))
 · intro p h
   exact (congrArg (R.val p.1) (source p.2 h)).trans (map_zero _)
 · intro p h
   exact congrArg (R.val p.1) (same p.2 h)
 · intro p h
   by_contra hn
   exact h ((congrArg (R.val p.1) (target p.2 hn)).trans (map_zero _))
end Device
end RankCircuits.Bose
namespace RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
namespace Barrier
def length (t:ℝ):=√(t^2+1)
def fee (t:ℝ):=(1+t/length t)/2
variable {t d:ℝ}
lemma shorter (t:ℝ):|t|<length t:=by
 apply Real.lt_sqrt_of_sq_lt
 rw [sq_abs]
 exact lt_add_one _
lemma floor_one (t:ℝ):1≤length t:=by
 exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith only [sq_nonneg t])
lemma fee_pos:0< fee t:=by
 have hp:=zero_lt_one.trans_le (floor_one t)
 apply div_pos _ (by norm_num)
 have e:-1< t/length t:=(lt_div_iff₀ hp).mpr (by linarith only [neg_le_abs t,shorter t])
 linarith only [e]
lemma cheap (ht:0< t):fee (-t)≤1/t:=by
 have e:length (-t)=length t:=by simp [length]
 have hp:=zero_lt_one.trans_le (floor_one t)
 have sq:length t^2=t^2+1:=Real.sq_sqrt (by positivity)
 have small:length t-t≤1:=by nlinarith only [sq,hp,ht]
 have eq:fee (-t)=(length t-t)/(length t*2):=by
  rw [fee,e];field_simp<;>ring
 rw [eq,div_le_div_iff₀ (by positivity) ht]
 linarith only [mul_le_mul_of_nonneg_right small ht.le,le_abs_self t,shorter t,hp]
private lemma length_dist (hd:0≤d):|length (t+d)-length t|≤d:=by
 have a:length t^2=t^2+1:=Real.sq_sqrt (by positivity)
 have b:length (t+d)^2=(t+d)^2+1:=Real.sq_sqrt (by positivity)
 have u:=mul_le_mul_of_nonneg_right ((le_abs_self t).trans (shorter t).le) hd
 have v:=mul_le_mul_of_nonneg_right ((neg_le_abs (t+d)).trans (shorter (t+d)).le) hd
 rw [abs_le]
 constructor<;>nlinarith only [a,b,hd,u,v,floor_one t,floor_one (t+d)]
lemma lipschitz (hd:0≤d):fee (t+d)≤ fee t+d:=by
 have e:=length_dist (t:=t) hd
 unfold fee
 have p:=zero_lt_one.trans_le (floor_one t)
 have q:=zero_lt_one.trans_le (floor_one (t+d))
 have h:|t/length t|≤1:=by
  rw [abs_div,abs_of_pos p,div_le_one p]
  exact (shorter t).le
 have k:(t/length t)*(length t-length (t+d))≤d:=by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm]
  exact (mul_le_mul h e (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
 rw [mul_sub,div_mul_cancel₀ _ p.ne'] at k
 have w:(t+d)/length (t+d)≤ t/length t+2*d:=by
  rw [div_le_iff₀ q]
  linarith only [k,le_mul_of_one_le_right hd (floor_one (t+d))]
 linarith only [w]
lemma both (t:ℝ) (hd:0≤d):fee (t+d)+fee (-t+d)≤1+2*d:=by
 have e:fee t+fee (-t)=1:=by
  unfold fee length
  rw [neg_sq];ring
 nlinarith [lipschitz (t:=t) hd,lipschitz (t:=-t) hd]
lemma flank (l:Line) (t:ℝ):
  flankFee (l.tilt T t).f (l.tilt T t).v=fee t:=by
 rw [flankFee,WithLp.prod_norm_eq_of_L2]
 change (1+t/ √(‖t‖^2+‖(1:ℝ)‖^2))/2=fee t
 simp [fee,length]
lemma buy [Angular P] [Finite β] (T:Tripods S)
  (x:Desk P α) (l:Line) (t:ℝ) (f:α→β):
  ∃y,Debit x y id (fee t*log (Nat.card β))∧Barrier T y l t f:=by
 obtain ⟨y,k,b⟩:=Debit.flank x _ _ (l.tilt T t).ne f
 rw [flank] at k
 have:=x.nonempty
 refine ⟨y,k.mono (mul_le_mul_of_nonneg_left ?_ fee_pos.le),b⟩
 exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
  (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective))
end Barrier
end RankCircuits.Sharp
namespace RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Config
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {P:Market S.Site L}
def notes (P:Market S.Site L):Config S K α →+Ledger P α where
 toFun x:=(x.records.map fun r=>stamp P r.site (Quotient.mk r.eqv)).sum
 map_zero':=by simp
 map_add':=by simp
@[simp] lemma notes_sensor (z:Sensor K α):notes P (sensor z)=0:=by
 change (Multiset.map (fun r=>stamp P r.site (Quotient.mk r.eqv)) (sensor z).records).sum=0
 simp
variable [Finite α] [Nonempty α] {x:Config S K α}
@[simp] lemma notes_record (p:S.Site) {B:Type} (f:α→B):
  notes (K:=K) P (record p f)=stamp P p f:=by
 change (Multiset.map (fun r=>stamp P r.site (Quotient.mk r.eqv)) (record (K:=K) p f).records).sum=stamp P p f
 simp
 exact stamp_congr _ (by simp [Quotient.eq])
@[simp] lemma notes_pull [Finite β] [Nonempty β] (g:β→α) (x:Config S K α):
  notes P (pull g x)=pre g (notes P x):=by
 induction x using Config.induction_on
 all_goals simp [*,Config.mask]
def concurs (x:Config S K α) (p:S.Site) (a b:α):=
 ∀r∈x.records,r.site=p→ r.eqv.r a b
lemma notes_labels (P:Market S.Site L) (x:Config S K α):
  ∃X:Type,Finite X∧∃(M:Layout S.Site X) (f:α→X),
   notes P x=labels P M f∧∀s a b,M.rel s (f a) (f b)↔concurs x s a b:=by
 induction x using Config.induction_on with
 | zero=>
  exact ⟨_,inferInstance,_,_,(map_zero _).trans labels_zero.symm,by simp [concurs]⟩
 | record p f=>
  rw [notes_record]
  exact ⟨Set.range f,inferInstance,_,_,rfl,by simp [concurs,eq_comm,Subtype.ext_iff]⟩
 | mask=>
  exact ⟨_,inferInstance,_,_,(notes_sensor _).trans labels_zero.symm,by simp [concurs,Config.mask]⟩
 | add x y hx hy=>
  obtain ⟨X,_,M,f,e,h⟩:=hx
  obtain ⟨Y,_,N,g,e',h'⟩:=hy
  exact ⟨X×Y,inferInstance,_,_,by rw [map_add,e,e',labels_add],
   by simp [h,h',concurs,or_imp,forall_and]⟩
lemma stock_notes (x:Config S K α):Stock (notes P x):=by
 obtain ⟨X,_,M,f,e,-⟩:=notes_labels P x
 rw [e]
 exact stock_labels ..
lemma held {B:Type} {p:S.Site} {f:α→B} (h:x.Holds p f):
  stamp P p f≤notes P x:=by
 obtain ⟨X,_,M,g,e,hg⟩:=notes_labels P x
 rw [e]
 exact labels_le (fun s a b he hs=>Subtype.ext (h ((hg _ _ _).mp (hs ▸ he))))
lemma cost_notes (hx:x.Sep):0≤cost (notes P x):=by
 obtain ⟨X,_,M,f,e,h⟩:=notes_labels P x
 rw [e]
 exact cost_labels_nonneg M (fun _ _ he=>hx fun r hr=>
  (h _ _ _).mp (by rw [he];exact M.refl ..) r hr rfl)
end RankCircuits.Aero
namespace RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
open Chip
open Polynomial
namespace Device
variable [CommRing A] [Algebra K A]
abbrev modelDevice (A:Type) [CommRing A] (r:Pair S) (F:Finset (Pair S)):
  Device S A:=
 (bundle F Polynomial.X).row r
omit [Algebra K A] in
lemma model_val (r:Pair S) (F:Finset (Pair S)) (d:F→ℕ) (e:ℕ):
  (modelDevice A r F).val (d,e)=if ∑p,d p=e then 1 else 0:=by
 simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow,eq_comm]
end Device
open Device
def model (r:Pair S) (F:Finset (Pair S)):EReal:=
 (modelDevice K r F).price P
variable [CommRing A] [Algebra K A]
lemma model_scalar (r:Pair S) (F:Finset (Pair S)):
  Scalar P (modelDevice A r F) (model P r F):=by
 refine (scalar_map P (modelDevice K r F)).same
  (same_equiv (.refl _) (fun _ _ _ h=>h) ?_ (fun _=>rfl))
 rintro ⟨d,e⟩
 simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]
lemma model_mono (r:Pair S) {F G:Finset (Pair S)} (h:F⊆ G):
  model P r F≤ model P r G:=
 ((bundle_mono h).row r).price
lemma model_fit (r:Pair S) {F G:Finset (Pair S)}
  (h:∀ p∈ F,∃q∈ G,Pair.Fits p q):
  model P r F≤ model P r G:=
 ((bundle_fit h).row r).price
lemma model_insert (r:Pair S) (F:Finset (Pair S)):
  model P r (insert r F)=model P r F:=by
 rw [←Finset.union_singleton]
 unfold model
 refine Same.price (Same.trans ?_ (row_tap r (bundle F Polynomial.X)))
 exact ((bundle_union ..).trans ((Same.refl _).prod (bundle_singleton ..))).row _
abbrev modelLayout {I:Type} (row:S) (site:I→S):
  Layout S ((I→ℕ)× ℕ):=
 (Layout.pi fun i=>.atom (site i) ℕ).prod (.atom row ℕ)
lemma model_index {I:Type} [Fintype I] (r:Pair S) (F:Finset (Pair S)) (p:I→Pair S)
  (h:∀ q,q∈ F↔ ∃i,p i=q):
  model P r F=P.sector (modelLayout r.site (fun i=>(p i).site))
   (fun (d,e)=>∑ i,(p i).score*d i-r.score*e)
   (fun (d,e)=>if ∑i,d i=e then 1 else 0):=by
 unfold model
 rw [show modelDevice K r F=row r (bundle F Polynomial.X) from rfl]
 rw [((bundle_index P F (Polynomial.X:K[X]) p h).row r).price]
 unfold price
 refine P.sector_equiv (.refl _) (fun _ _ _ h=>h) ?_ (fun _=>rfl)
 rintro ⟨d,e⟩
 simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow,eq_comm]
end RankCircuits.Bose
namespace RankCircuits.Sharp
open Real
abbrev Pad (r:ℝ):=Set.Icc (-⌊r⌋) ⌊r⌋
namespace Pad
variable {r s g:ℝ} {K:Type} [Field K]
def of (z:ℤ) (h:|(z:ℝ)|≤r):Pad r:=
 ⟨z,by
   rw [←Int.cast_abs] at h
   exact abs_le.mp (Int.le_floor.mpr h)⟩
lemma bound (x:Pad r):|(x.1:ℝ)|≤r:=by
 rw [←Int.cast_abs]
 exact Int.le_floor.mp (abs_le.mpr x.property)
lemma ne (hr:0≤r):Nonempty (Pad r):=
 ⟨of 0 (by simpa using hr)⟩
def read (K:Type) [Field K] (x:Pad r):K:=x.1
lemma inj [CharZero K]:Function.Injective (read (r:=r) K):=
 fun _ _ e=>Subtype.ext (Int.cast_injective e)
def sub (x:Pad r) (y:Pad s):Pad (r+s):=
 of (x.1-y.1) (by
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (bound x) (bound y)))
lemma read_sub (x:Pad r) (y:Pad s):
  read K (sub x y)=read K x-read K y:=
 Int.cast_sub ..
lemma integer {α:Type} (f:α→Pad (exp g)):
  Integer g (read K∘f):=
 fun a=>⟨_,rfl,bound (f a)⟩
def price (r:ℝ):=log (Nat.card (Pad r))
lemma price_eq (h:0≤r):price r=log (2*(⌊r⌋:ℝ)+1):=by
 unfold price Pad
 rw [←Finset.coe_Icc,Finset.coe_sort_coe,Nat.card_eq_finsetCard]
 congr 1
 have:=Int.floor_nonneg.mpr h
 have e:=Int.card_Icc_of_le (-⌊r⌋) ⌊r⌋ (by omega)
 rw [←Int.cast_natCast,e]
 push_cast
 ring
lemma nonneg (h:0≤r):0≤ price r:=by
 have:=Int.floor_nonneg.mpr h
 rw [price_eq h]
 exact log_nonneg (le_add_of_nonneg_left (by positivity))
lemma upper (h:1≤ g):price (exp g)≤ g+2:=by
 rw [price_eq (exp_pos _).le]
 have e:2*(⌊exp g⌋:ℝ)+1≤3*exp g:=by
  linarith only [Int.floor_le (exp g),add_one_le_exp g,h]
 have a:=Int.floor_nonneg.mpr (exp_pos g).le
 apply (log_le_log (by positivity) e).trans
 rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
 linarith only [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3)]
lemma grow (hr:1≤r) (hs:1≤ s):
  price (r+s)≤ price s+4*r/s:=by
 have p:=zero_lt_one.trans_le hs
 have q:0≤r+s:=by linarith only [hr,hs]
 have a:=Int.floor_nonneg.mpr q
 have b:0≤(⌊s⌋:ℝ):=by exact_mod_cast (Int.floor_nonneg.mpr p.le)
 have den:s≤2*(⌊s⌋:ℝ)+1:=by linarith only [b,Int.lt_floor_add_one s]
 rw [price_eq q,price_eq p.le,add_comm (log _),←sub_le_iff_le_add,
  ←log_div (by positivity) (by positivity)]
 refine (log_le_sub_one_of_pos (by positivity)).trans ?_
 apply le_trans _ (div_le_div_of_nonneg_left (by linarith only [hr]:0≤4*r) p den)
 rw [sub_le_iff_le_add,div_le_iff₀ (p.trans_le den),add_mul,div_mul_cancel₀ _ (p.trans_le den).ne']
 linarith only [hr,Int.floor_le (r+s),Int.lt_floor_add_one s]
open Barrier
lemma compact_cost (hg:1≤ g):
  fee (-exp (32*g))*price (exp g)≤exp (-g):=by
 refine (mul_le_mul (cheap (exp_pos _)) (upper hg) (nonneg (exp_pos _).le)
  (by positivity)).trans ?_
 rw [one_div,inv_mul_eq_div,div_le_iff₀ (exp_pos _),←exp_add]
 linarith only [hg,add_one_le_exp (-g+32*g)]
lemma split_cost (hg:1≤ g) (t:ℝ):
  -price (exp (8*g))+
   fee (t+exp (-32*g))*price (exp (8*g))+
   fee (-t+exp (-32*g))*price (exp g+exp (8*g))≤exp (-g):=by
 let d:=exp (-32*g)
 have g8:1≤8*g:=by linarith only [hg]
 have extra:=grow (r:=exp g) (s:=exp (8*g))
  (one_le_exp_iff.mpr (zero_le_one.trans hg)) (one_le_exp_iff.mpr (zero_le_one.trans g8))
 have miss:2*d*price (exp (8*g))≤exp (-g)/2:=by
  have b:4*(8*g+2)≤exp (-g+32*g):=by
   have a:2≤exp 1:=by linarith only [add_one_le_exp 1]
   have e:31*g≤exp (31*g-1):=by linarith only [add_one_le_exp (31*g-1)]
   rw [show-g+32*g=1+(31*g-1) by ring,exp_add]
   exact le_trans (by linarith only [hg]:4*(8*g+2)≤2*(31*g))
    (mul_le_mul a e (by linarith only [hg]) (exp_pos _).le)
  rw [exp_add] at b
  dsimp [d]
  rw [neg_mul,exp_neg,←div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  linarith only [b,upper g8]
 have sum:=both t (d:=d) (exp_pos _).le
 have le:fee (-t+d)≤2:=by
  have half:d≤0.5:=by
   dsimp [d]
   rw [neg_mul,exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
   linarith only [hg,add_one_le_exp (32*g)]
  linarith only [half,sum,fee_pos (t:=t+d)]
 have low:2*(4*exp g/exp (8*g))≤exp (-g)/2:=by
  have b:16≤exp (6*g):=by
   calc
    (16:ℝ)=2^4:=by norm_num
    _≤(exp 1)^4:=pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 1]) _
    _=exp ((4:ℕ)*1):=(exp_nat_mul _ _).symm
    _≤_:=exp_le_exp.mpr (by push_cast;linarith only [hg])
  rw [←mul_div_assoc,div_le_iff₀ (exp_pos _),div_mul_eq_mul_div,←exp_add,
   show-g+8*g=6*g+g by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_right b (exp_pos g).le]
 unfold d at*
 have q:=fee_pos (t:=-t+exp (-32*g))
 have p:=nonneg (exp_pos (8*g)).le
 linear_combination fee (-t+exp (-32*g))*extra+price (exp (8*g))*sum+
  (4*exp g/exp (8*g))*le+miss+low
end Pad
lemma Integer.pad {K α:Type} [Field K] {x:α→K} {g:ℝ} (h:Integer g x):
  ∃f:α→Pad (exp g),x=Pad.read K∘f:=by
 choose z e b using h
 exact ⟨fun a=>Pad.of (z a) (b a),funext e⟩
end RankCircuits.Sharp
section
open scoped Classical
namespace EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
structure Gas (S σ:Type) where
 row:Pair S
 facets:σ→Finset (Pair S)
 core:S
namespace Gas
variable (g:Gas S σ)
abbrev Fac:=(s:σ)→ g.facets s→ℕ
abbrev Index (I:Type):=(σ→₀ ℕ)×g.Fac×I
def flow (a:g.Fac):σ→₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun s=>∑ i,a s i)
variable (K)
abbrev out:Reader S K (MvPolynomial σ K):=
 atom g.row.site (linear (fun _=>-g.row.score)) (fun e=>lcoeff K e)
abbrev facet:Device S (MvPolynomial σ K):=
 pi fun s=>bundle (g.facets s) (X s)
variable {K}
abbrev scene (p:I→MvPolynomial σ K) (b:I→ℝ):Device S K:=
 read (g.out K) ((g.facet K).prod (atom g.core b p))
variable (K)
abbrev steam (a:I→σ→₀ ℕ) (b:I→ℝ):Device S K:=
 g.scene (fun i=>monomial (a i) 1) b
variable {K}
lemma flow_at (a:g.Fac) (s:σ):g.flow a s=∑ i,a s i:=rfl
lemma facet_val (a:g.Fac):
  (g.facet K).val a=monomial (g.flow a) 1:=by
 rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
 exact Finset.prod_congr rfl (fun s _=>bundle_val_pow ..)
lemma scene_val (p:I→MvPolynomial σ K) (b:I→ℝ) (x:g.Index I):
  (g.scene p b).val x=
   (monomial (g.flow x.2.1) 1*p x.2.2).coeff x.1:=by
 rw [←facet_val];rfl
lemma steam_val (a:I→σ→₀ ℕ) (b:I→ℝ) (x:g.Index I):
  (g.steam K a b).val x=
   if g.flow x.2.1+a x.2.2=x.1 then 1 else 0:=by
 unfold steam
 rw [scene_val,MvPolynomial.monomial_mul_monomial,one_mul,coeff_monomial]
variable (K)
lemma flow_score (w:Weight σ):
  (g.facet K).loc.IsScore (fun x=>-(w (g.flow x):ℝ)):=by
 have expand (x:g.Fac):
   -(w (g.flow x):ℝ)=∑ s,∑i,-(w (Finsupp.single s (x s i)):ℝ):=by
  have eq:g.flow x=∑ s,∑i,Finsupp.single s (x s i):=by
   ext s
   rw [flow_at,Finsupp.finsetSum_apply,Finset.sum_eq_single s]
   · simp [Finsupp.finsetSum_apply]
   · intro t _ ne;simp [Finsupp.finsetSum_apply,ne]
   · simp
  simp [eq]
 simp_rw [expand]
 have slot (s:σ):
   (bundle (g.facets s) (X s:MvPolynomial σ K)).loc.IsScore
     (fun y=>∑ i,-(w (Finsupp.single s (y i)):ℝ)):=
  Layout.IsScore.pi (fun i:g.facets s=>
   Layout.isScore_atom i.val.site (fun n=>-(w (Finsupp.single s n):ℝ)))
 exact Layout.IsScore.pi slot
variable {K}
theorem lead (P:Price W v)
   (a:I→σ→₀ ℕ) (p:I→MvPolynomial σ K) (b:I→ℝ)
   (w:Weight σ) (h:∀ i,Lead w (p i) (a i)):
   (g.steam K a b).price P≤(g.scene p b).price P:=by
 let d (x:g.Index I):=(w x.1:ℝ)+(-(w (g.flow x.2.1):ℝ)+-(w (a x.2.2):ℝ))
 have score:(g.scene p b).loc.IsScore d:=
   (Layout.isScore_atom g.row.site (fun x=>(w x:ℝ))).prod
    ((g.flow_score K w).prod (Layout.isScore_atom g.core (fun i=>-(w (a i):ℝ))))
 have eq (x:g.Index I):
    d x=w x.1-(w (g.flow x.2.1+a x.2.2):ℝ):=by
   dsimp [d]
   rw [map_add,Int.cast_add];ring
 have leader (x:g.Index I):=(Lead.mon w (g.flow x.2.1)).mul (h x.2.2)
 unfold Device.price
 refine P.sector_le_deg_zero score _ ?_ ?_ ?_
 · intro x low
   rw [scene_val]
   rw [eq,sub_neg,Int.cast_lt] at low
   exact (leader x).vanish _ (ne_of_apply_ne w low.ne) low.le
 · intro x zero
   rw [eq,sub_eq_zero,Int.cast_inj] at zero
   rw [steam_val,scene_val,(leader x).coeff_match zero.le,coeff_monomial]
 · intro x nz
   rw [steam_val] at nz
   have eqx:=of_not_not (fun h=>nz (ite_eq_right h))
   rw [eq,eqx,sub_self]
end Gas
end EllipticRank.Apex
end
namespace RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
open Chip
open Polynomial
namespace Device
variable [CommRing A] [Algebra K A]
variable (r:Pair S) (F G:Finset (Pair S))
abbrev mask (r:Pair S) (F G:Finset (Pair S)) (z:A):=
 ((bundle F Polynomial.X).prod (bundle G (C z+Polynomial.X))).row r
lemma mask_zero:
  Same P (mask r F G (0:A)) (modelDevice A r (F∪G)):=by
 unfold mask
 rw [map_zero,zero_add]
 exact ((bundle_union ..).row _).symm
lemma bundle_inject (z:A):
  Same P (bundle F (C z)) ((bundle F z).inject):=
 (bundle_map ..).symm
lemma row_inject_right (D:Device S A[X]) (B:Device S A):
  Same P ((D.prod B.inject).row r) ((D.row r).prod B):=
 ((prod_comm ..).row r).trans ((row_inject ..).trans (prod_comm ..))
lemma mask_add_right (z w:A):
  Le P (mask r F G (z+w)) ((mask r F G z).prod (bundle G w)):=by
 unfold mask
 rw [map_add,add_right_comm (C z) (C w)]
 apply Le.trans _ (row_inject_right ..).le
 apply Le.row
 apply Le.trans _ (prod_assoc ..).ge
 exact ((bundle_add ..).trans ((bundle_inject ..).le.prod_right _)).prod_right _
lemma row_slide' (D:Device S A[X]) (z:A):
  Le P (D.row r)
   (((D.map (taylorAlgHom (-z))).row r).prod (tap r.site r.score z)):=by
 refine Le.trans ?_ (row_slide r z (D.map (taylorAlgHom (-z))))
 apply Le.row
 refine le_of id (fun _ _ _ h=>h) ?_ (fun _=>le_rfl)
 simp [taylor_taylor]
lemma mask_add_left (z w:A):
  Le P (mask r F G (w+z)) ((bundle (insert r F) w).prod (mask r F G z)):=by
 let y:A[X]:=Polynomial.X
 have h:Le P
   (((bundle F y).prod (bundle G (C (w+z)+y))).map (taylorAlgHom (-w)))
   ((bundle F w).inject.prod ((bundle F y).prod (bundle G (C z+y)))):=by
  let φ:=(taylorAlgHom (-w)).restrictScalars K
  have h₁:φ y=C (-w)+y:=by simp [φ,y,add_comm]
  have h₂:φ (C (w+z)+y)=C z+y:=by simp [φ,y];abel
  refine (map_prod_device _ _ φ).le.trans ?_
  refine ((bundle_map ..).le.prod (bundle_map ..).le).trans ?_
  rw [h₁,h₂,map_neg]
  refine ((bundle_add ..).prod_left _).trans ?_
  refine (prod_assoc ..).le.trans ?_
  exact ((bundle_neg ..).trans (bundle_inject ..)).le.prod_left _
 refine (row_slide' P r _ w).trans ?_
 refine (((h.row r).trans (row_inject ..).le).prod_left _).trans ?_
 refine (prod_comm ..).le.trans ((prod_assoc ..).ge.trans ?_)
 exact ((stock_bundle ..).sup (tap_le_bundle (by simp))
  (bundle_mono (Finset.subset_insert ..))).prod_left _
lemma mask_le_left (x:A):
  Le P (mask r F G x)
   ((bundle (insert r F) x).prod (modelDevice A r (F∪G))):=
 (by simpa only [add_zero] using
  (mask_add_left P r F G 0 x).trans ((mask_zero ..).le.prod_right _))
omit [Algebra K A] in
lemma mask_val (x:A) (f:F→ℕ) (g:G→ℕ) (e:ℕ):
  (mask r F G x).val ((f,g),e)=
   (Polynomial.X^(∑p,f p)*(C x+Polynomial.X)^(∑p,g p)).coeff e:=by
 simp [Finset.prod_pow_eq_pow_sum]
lemma mask_low (x:A):
   Le P ((bundle G x).prod (modelDevice A r F)) (mask r F G x):=by
 refine le_deg _ _
   ((Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (.prodComm ..) (.refl _)))
   (fun _ _ _ h=>⟨⟨h.2.1,h.1⟩,h.2.2⟩) ?_
   (fun p=>p.2.2-(↑(∑q,p.2.1 q):ℝ))
   ?_ ?_ ?_ ?_
 · intro p;exact (add_assoc ..).symm.trans (congrArg (·+_) (add_comm ..))
 · refine Layout.IsScore.sub (Layout.At.isScore (s:=r.site) ?_) ?_
   · exact fun _ _ h=>congrArg _ (h.2.2 rfl)
   · simp_rw [Nat.cast_sum]
     exact Layout.IsScore.sum fun p _=>
      Layout.At.isScore (s:=p.val.site) (fun _ _ h=>congrArg _ (h.2.1 p rfl))
 · rintro ⟨g,f,e⟩ h
   have ne:e≠ ∑q,f q:=by
     exact fun he=>h (by rw [he,sub_self])
   simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]
   intro eq;exact (ne eq).elim
 · rintro ⟨g,f,e⟩ h
   have lt:e< ∑q,f q:=Nat.cast_lt.mp (sub_neg.mp h)
   simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul']
   intro ge;exact (lt.not_ge ge).elim
 · rintro ⟨g,f,e⟩ h
   have he:e=∑ q,f q:=Nat.cast_inj.mp (sub_eq_zero.mp h)
   subst e
   simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul',coeff_X_pow]
   rw [←constantCoeff_apply,map_pow];simp
lemma mask_high (x:A):
   Le P (modelDevice A r (F∪G)) (mask r F G x):=by
 refine (mask_zero ..).ge.trans ?_
 have criterion:=le_deg (P:=P) (mask r F G 0) (mask r F G x)
 dsimp only at criterion
 refine criterion (.refl _) (fun _ _ _ h=>h) (fun _=>rfl)
   (fun p=>((↑(∑q,p.1.1 q):ℝ)+↑(∑q,p.1.2 q))-p.2)
   ?_ ?_ ?_ ?_
 · simp_rw [Nat.cast_sum]
   exact Layout.IsScore.sub (.add
    (.sum (fun p _=>Layout.At.isScore (s:=p.val.site)
     (fun _ _ h=>congrArg _ (h.1.1 p rfl))))
    (.sum (fun p _=>Layout.At.isScore (s:=p.val.site)
     (fun _ _ h=>congrArg _ (h.1.2 p rfl)))))
    (Layout.At.isScore (s:=r.site) (fun _ _ h=>congrArg _ (h.2 rfl)))
 · rintro ⟨⟨f,g⟩,e⟩ h
   simp only [id_eq,Finset.prod_pow_eq_pow_sum]
   rw [map_zero,zero_add,←pow_add,coeff_X_pow,ite_eq_right]
   intro eq;exact h (by rw [eq,Nat.cast_add,sub_self])
 · rintro ⟨⟨f,g⟩,e⟩ h
   have h' : ∑i,f i+∑ i,g i<e:=by exact_mod_cast sub_neg.mp h
   simp only [Equiv.refl_apply,id_eq,Finset.prod_pow_eq_pow_sum]
   rw [coeff_X_pow_mul',ite_eq_left (by omega),add_comm (C x),
    coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
 · rintro ⟨⟨f,g⟩,e⟩ h
   have h' : ∑i,f i+∑ i,g i=e:=by exact_mod_cast sub_eq_zero.mp h
   subst e
   simp only [Equiv.refl_apply,id_eq,Finset.prod_pow_eq_pow_sum]
   rw [coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_right ..),ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    (add_comm) (C x),coeff_X_add_C_pow]
   simp
lemma universal (R:Reader S K A) (z:A):
  bill P R (bundle G z)+model P r F≤
   bill P R (bundle (insert r F) z)+model P r (F∪G):=by
 have h:=((mask_low P r F G z).trans (mask_le_left ..)).test R
 rwa [(model_scalar ..).right,(model_scalar ..).right] at h
lemma mask_bill_ge (R:Reader S K A) (z:A):
  bill P R (pure 1)+model P r (F∪G)≤bill P R (mask r F G z):=by
 rw [←(model_scalar ..).bill]
 exact (mask_high ..).test _
lemma mask_bill_free (R:Reader S K A) (x y:A):
  bill P R (mask r F G (x+y))≤
   bill P R ((bundle (insert r F) x).prod (bundle G y))+model P r (F∪G):=by
 rw [←(model_scalar ..).right]
 refine ((mask_add_left ..).trans (Le.trans ?_ (prod_assoc ..).ge)).test R
 apply Le.prod_right
 simpa only [zero_add] using (mask_add_right P r F G 0 y).trans
  ((prod_comm ..).le.trans ((mask_zero ..).le.prod_right _))
lemma row_bundle_fold (D:Device S A[X]):
  Same P (((bundle (insert r F) Polynomial.X).prod D).row r)
   (((bundle F Polynomial.X).prod D).row r):=by
 rw [←Finset.union_singleton]
 let Y:A[X]:=Polynomial.X
 refine (((bundle_union P F _ Y).trans
  ((Same.refl _).prod (bundle_singleton ..))).prod (.refl D)).row r |>.trans ?_
 refine (Same.row ?_ _).trans (row_tap ..)
 exact (prod_assoc ..).trans (((Same.refl _).prod (prod_comm ..)).trans (prod_assoc ..).symm)
lemma mask_bill_le (R:Reader S K A) (z:A) (s:Pair S) (H:Finset (Pair S))
  (h:∀ p∈ insert s H,∃q∈ insert r F,Pair.Fits p q):
  bill P R (mask r F G z)+model P s H≤
   bill P R (bundle (insert s H) z)+model P r F+model P s (H∪G):=by
 let Y:A[X]:=Polynomial.X
 let R':=rowRead R r
 have u:=universal P s H G (extend R' (bundle (insert r F) Y)) (C z+Y)
 rw [←bill_prod,←bill_prod] at u
 unfold R' at u
 rw [←bill_row,←bill_row,(row_bundle_fold ..).test] at u
 refine u.trans (add_le_add ?_ le_rfl)
 rw [←(model_scalar ..).left]
 refine (Le.trans ?_ ((row_bundle_fold P r F _).trans
  (row_inject_right ..)).le).test R
 apply Le.row
 rw [add_comm (C z)]
 refine ((bundle_add ..).prod_right _).trans ((prod_assoc ..).ge.trans ?_)
 exact ((stock_bundle ..).sup (.refl _) (bundle_fit h)).prod (bundle_inject ..).le
end Device
end RankCircuits.Bose
namespace RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
namespace Step
variable (K T) [Angular P] {g:ℝ}
lemma compact (hg:1≤ g) (x:Desk P α) (l:Line) (f:α→Pad (exp g)):
  ∃y,Step K T x y id (exp (-g))∧Barrier T y l (-exp (32*g)) f:=by
 obtain ⟨y,k,b⟩:=Barrier.buy T x l (-exp (32*g)) f
 exact ⟨y,(k.mono (Pad.compact_cost hg)).vertical,b⟩
lemma split [Grading P] (hg:1≤ g) (x:Desk P α) (l:Line)
  (f:α→Pad (exp g)) (t:ℝ):
  ∃y:Desk P (Pad (exp (8*g))× α),
   Step K T x y Prod.snd (exp (-g))∧
   Barrier T y l (t+exp (-32*g)) Prod.fst∧
   Barrier T y (-l) (-t+exp (-32*g)) (fun a=>Pad.sub (f a.2) a.1):=by
 have:=Pad.ne (exp_pos (8*g)).le
 obtain ⟨p,k⟩:=Debit.fresh x (Pad (exp (8*g)))
 obtain ⟨q,m,a'⟩:=Barrier.buy T p l (t+exp (-32*g)) Prod.fst
 obtain ⟨y,n,b⟩:=Barrier.buy T q (-l) (-t+exp (-32*g)) (fun j=>Pad.sub (f j.2) j.1)
 have a:Barrier T y l (t+exp (-32*g)) Prod.fst:=a'.carry (n.carry.comp Prod.fst)
 refine ⟨y,(((k.post m).post n).mono (Pad.split_cost hg t)).step ?_,a,b⟩
 intro v s h frozen
 have z:s.u.Frozen h (Pad.read K∘Prod.fst∘s.sym):=by
  refine s.u.frozen_split h _ _ (by nlinarith [exp_pos (-32*g)]) (a.slope s _) (b.slope s (Pad.read K)) ?_
  convert frozen.comp (Pad.read K∘f) using 1
  ext
  simp [Pad.read_sub]
 exact fun _ _ e=>Prod.ext (Pad.inj (z e)) (frozen e)
private lemma tame (L:Finset Line) {a:ℝ} (ha:0<a) (x:Desk P α):
  ∃y,Step K T x y id a∧∀l∈L,∃t,Barrier T y l t id:=by
 have:=x.finite
 induction L using Finset.induction generalizing a with
 | empty=>exact ⟨x,Step.refl.mono ha.le,by simp⟩
 | @insert l L _ ih=>
  obtain ⟨z,k,h⟩:=ih (half_pos ha)
  obtain ⟨t,tp,large⟩:∃ t:ℝ,0< t∧log (Nat.card α)≤ t*(a/2):=
    ⟨max 1 (log (Nat.card α)/(a/2)),zero_lt_one.trans_le (le_max_left _ _),
      (div_le_iff₀ (half_pos ha)).mp (le_max_right _ _)⟩
  obtain ⟨y,n,b⟩:=Barrier.buy T z l (-t) id
  have pay:Barrier.fee (-t)*log (Nat.card α)≤a/2:=by
    apply (mul_le_mul_of_nonneg_left large Barrier.fee_pos.le).trans
    rw [←mul_assoc]
    apply mul_le_of_le_one_left (half_pos ha).le
    exact (mul_le_mul_of_nonneg_right (Barrier.cheap tp) tp.le).trans_eq
      (one_div_mul_cancel tp.ne')
  refine ⟨y,(k.trans n.vertical).mono (by nlinarith),?_⟩
  intro l' hl
  rcases Finset.mem_insert.mp hl with rfl|hl
  · exact ⟨_,b⟩
  · obtain ⟨t',b'⟩:=h _ hl
    exact ⟨_,b'.carry n.carry⟩
lemma ground (x:Desk P α) {a:ℝ} (ha:0<a):
  ∃y,Step K T x y id a∧∀v (s:Station K T y v),s.Safe s.sym:=by
 let:=Fintype.ofFinite Line
 have:=x.finite
 obtain ⟨y,k,h⟩:=tame K T Finset.univ ha x
 refine ⟨y,k,?_⟩
 intro v s f i hi l
 obtain ⟨t,b⟩:=h l (Finset.mem_univ _)
 simpa only [mul_zero] using! b.mark s f hi
end Step
end RankCircuits.Sharp
section
open scoped Classical
namespace EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
namespace Gas
variable (g:Gas S σ)
abbrev component (K:Type) [Field K] (s:σ) (c:ℝ):Device S K:=
 Device.row g.row ((bundle (g.facets s) Polynomial.X).prod
  (tap g.core c Polynomial.X))
variable (P:Price W v)
omit [Fintype σ] in
lemma component_price (s:σ) (c:ℝ):
  (g.component K s c).price P=
   model P g.row (insert ⟨g.core,c⟩ (g.facets s)):=by
 rw [←Finset.union_singleton]
 symm
 unfold model
 exact Same.price (((bundle_union ..).trans ((Same.refl _).prod (bundle_singleton ..))).row _)
omit [Fintype σ] in
lemma component_val (s:σ) (c:ℝ) (n:g.facets s→ℕ) (a b:ℕ):
  (g.component K s c).val ((n,a),b)=if (∑i,n i)+a=b then 1 else 0:=by
 simp [Finset.prod_pow_eq_pow_sum,←pow_add,Polynomial.coeff_X_pow,eq_comm]
def parts:g.Index (σ→₀ ℕ)≃((s:σ)→((g.facets s→ℕ)× ℕ)× ℕ) where
 toFun x s:=((x.2.1 s,x.2.2 s),x.1 s)
 invFun y:=
  (Finsupp.equivFunOnFinite.symm (fun s=>(y s).2),
   fun s=>(y s).1.1,Finsupp.equivFunOnFinite.symm (fun s=>(y s).1.2))
 left_inv _:=by ext<;>rfl
 right_inv _:=rfl
theorem clean (c:σ→ℝ):
   (g.steam K id (linear c)).price P=
     ∑s,model P g.row (insert ⟨g.core,c s⟩ (g.facets s)):=by
 have pi:(Device.pi fun s=>g.component K s (c s)).price P=
     ∑s,(g.component K s (c s)).price P:=
   P.sector_tpi (fun s=>(g.component K s (c s)).isScore) _
 simp_rw [←component_price]
 rw [←pi]
 refine price_eq P g.parts ?_ ?_ ?_
 · exact fun _ _ _ h s=>⟨⟨h.2.1 s,
     fun e=>DFunLike.congr_fun (h.2.2 e) s⟩,
     fun e=>DFunLike.congr_fun (h.1 e) s⟩
 · intro x
   rw [steam_val,id_eq,pi_val]
   split
   · rename_i h
     symm
     exact Finset.prod_eq_one fun s _=>
      (component_val ..).trans (ite_eq_left (DFunLike.congr_fun h s))
   · rename_i h
     obtain ⟨s,ne⟩:∃ s,(g.flow x.2.1+x.2.2) s≠x.1 s:=by
      by_contra! e;exact h (Finsupp.ext e)
     symm
     exact Finset.prod_eq_zero (Finset.mem_univ s) ((component_val ..).trans (ite_eq_right ne))
 · intro x
   have hp (u:g.Index (σ→₀ ℕ)) (s:σ):g.parts u s=((u.2.1 s,u.2.2 s),u.1 s):=rfl
   simp [steam,scene,out,facet,linear,component,hp,Finset.sum_add_distrib]
   ring
end Gas
end EllipticRank.Apex
end
namespace RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K A α:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
 (p:Price W v)
def sectorMarket:Market S K where
 v:=v
 na:=true
 k:=1
 q:=QPrice.ofUnitPrice p
 worth:=Device.price p
 prod:=Device.price_prod p
 bonus:=Device.price_bonus p
 iso:=Device.price_eq p
 base L f:=by
  simpa using! p.sector_const_eq L 0 f
 kernel:=by
  intro A X Y _ _ _ _ L M f g G hp hc he R
  unfold Device.price
  refine p.sector_le_of_pull_contract L
    (fun a=>(a.1.1,a.2)) (fun a=>G (a.2,a.1.2)) (read R (baseDev L f)).isScore
    (fun _ _ _ h=>⟨h.1.1,h.2⟩) (hp.pull (fun _ _ _ h=>⟨h.2,h.1.2⟩)) ?_ ?_
  · simp [he,mul_comm]
  · rintro ⟨⟨r,y⟩,x⟩ _ _
    exact add_le_of_nonpos_right (Real.log_nonpos (v.nonneg _) (hc x y))
lemma sector_width {s:Finset S} (hs:s.Nonempty):
  (sectorMarket p).q.width s=W s:=
 QPrice.ofPrice_width (v:=v) p zero_le_one (by simp) hs
variable {p}
lemma via [AddCommMonoid A] [Module K A] {D E:Device S A}
  (h:Device.Le p D E):
  mint (sectorMarket p) D≤ mint (sectorMarket p) E:=
 asset_le fun R=>by rw [run_mint,run_mint];exact h.test R
lemma same [AddCommMonoid A] [Module K A] {D E:Device S A}
  (h:Device.Same p D E):
  mint (sectorMarket p) D=mint (sectorMarket p) E:=
 le_antisymm (via h.le) (via h.ge)
section
variable [CommSemiring A] [Algebra K A]
lemma via_fee {D E:Device S A} {c:ℝ}
  (h:∀ R,bill p R D≤bill p R E+c):
  mint (sectorMarket p) D≤ mint (sectorMarket p) E+coin c:=
 asset_le fun R=>by rw [run_coin,run_mint,run_mint];exact h R
lemma via_stock {D:Device S A} (h:Device.Stock p D):
  Stock (mint (sectorMarket p) D) where
 pos:=via h.base
 clone:=by rw [←mint_prod];exact via h.clone
end
variable (p)
variable [CommRing A] [Algebra K A]
open Chip
def port (u:Pair S) (z:A):=mint (sectorMarket p) (tap u.site u.score z)
lemma stock_port (u:Pair S) (z:A):Stock (port p u z):=
 via_stock (stock_tap ..)
lemma port_fit {u v' :Pair S} (h:u.Fits v') (z:A):
  port p u z≤ port p v' z:=by
 unfold port
 rw [h.1]
 exact via (tap_weaken p _ h.2 _)
@[simp] lemma port_neg (u:Pair S) (z:A):port p u (-z)=port p u z:=
 same (tap_neg ..)
lemma issue_port {B:Type} [CommRing B] [Algebra K B]
  (g:A→ₐ[K] B) (u:Pair S) (z:A):
  issue g (port p u z)=port p u (g z):=by
 unfold port
 rw [issue_mint]
 exact same (tap_map ..)
def bank (F:Finset (Pair S)) (z:A):=
 mint (sectorMarket p) (bundle F z)
lemma bank_sum (F:Finset (Pair S)) (z:A):
  bank p F z=∑ u:F,port p u z:=
 mint_pi ..
lemma stock_bank (F:Finset (Pair S)) (z:A):Stock (bank p F z):=
 via_stock (stock_bundle ..)
@[simp] lemma bank_empty (z:A):bank p ∅ z=0:=
 same (bundle_empty ..)
@[simp] lemma bank_singleton (u:Pair S) (z:A):bank p {u} z=port p u z:=
 same (bundle_singleton ..)
variable {p} {F G:Finset (Pair S)} {u:Pair S} {z:A}
lemma port_le_bank (h:u∈ F):port p u z≤bank p F z:=
 via (tap_le_bundle h)
lemma Stock.bank_le {x:Asset (sectorMarket p) A}
  (hs:Stock x) (h:∀ u∈ F,port p u z≤x):
  bank p F z≤x:=by
 rw [bank_sum]
 exact hs.gather (fun u _=>h u u.property)
lemma bank_increment {a b:ℝ}
  (ha:model p u F=a) (hb:model p u (F∪G)=b) (z:A):
  bank p G z≤bank p (insert u F) z+coin (b-a):=by
 refine via_fee (fun R=>?_)
 rw [EReal.coe_sub,sub_eq_add_neg,←add_assoc,←EReal.coe_neg]
 have h:=universal p u F G R z
 rw [ha,hb] at h
 simpa only [add_assoc,←EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero] using add_le_add_left h ((-a:ℝ):EReal)
lemma stamp_port [Finite α] {u:Pair S} {z:α→K}
   (hb:∀ a,z a≠0→u.score+Real.log (v (z a))≤0):
   port p u z≤ stamp (sectorMarket p) u.site z:=by
 let:=Fintype.ofFinite (Set.range z)
 refine via (here_le_sum (here_tap ..) ?_ (Y:=Set.range z) (fun _ a=>a)
   (fun n a=>a.val^n) (fun _=>Finset.univ) ?_ ?_)
 · exact ⟨fun _ _ _=>.rfl⟩
 · intro n;ext;simp [Finset.sum_apply]
 · rintro (_|n) ⟨_,a,rfl⟩ _ hn
   · simp
   rw [map_pow,Real.log_pow,mul_comm]
   change _*_+_≤0
   rw [←add_mul]
   exact mul_nonpos_of_nonpos_of_nonneg (hb a (fun e=>hn (by simp [e]))) (Nat.cast_nonneg (n+1))
end RankCircuits.Aero
namespace RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B C K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
open Chip
open Device
open Polynomial
lemma price_one:(Device.pure (1:K)).price P=0:=by
 unfold Device.price
 change P.sector (.subsingle S Unit) (fun _=>0) (fun _=>1)=0
 rw [Price.sector_const_eq,P.val_one]
 simp
lemma model_empty (r:Pair S):model P r ∅=0:=by
 rw [←price_one P]
 refine Same.price (((bundle_empty P (X:K[X])).row r).trans ?_)
 refine Le.antisymm ?_ ?_
 · refine here_le_mul ?_ (here_pure r.site _) (fun _=>())
     (fun p=>(1:K[X]).coeff p.2) ?_ ?_
   · exact ⟨fun _ _ _=>⟨fun h e=>Prod.ext rfl (h.2 e),
      fun h=>⟨trivial,fun e=>congrArg Prod.snd (h e)⟩⟩⟩
   · simp
   · rintro ⟨_,n⟩
     cases n<;> simp [coeff_one]
 · exact le_of (fun _=>((),0)) (Layout.local_const _ _ _) (by simp) (by simp)
lemma model_nonneg (r:Pair S) (F:Finset (Pair S)):0≤ model P r F:=by
 rw [←model_empty P r]
 exact model_mono P r (Finset.empty_subset _)
def hingeCost (d c:ℝ):=d*-Real.log (1-Real.exp (-c/d))
lemma model_wire (r p:Pair S) (h:p.score<r.score∨p=r):
   model P r {p}=hingeCost (P.d p.site r.site) (r.score-p.score):=by
 rcases h with h|rfl
 · let T:=(tap p.site p.score (X:K[X])).row r
   refine ((bundle_singleton P (X:K[X]) p).row r).price.trans ?_
   change T.price P=_
   refine Eq.trans ?_ (P.sector_wire_geometric p.site r.site (sub_pos.mpr h))
   have e:T.val=wire ℕ K:=by funext ⟨d,e⟩;simp [T,wire,coeff_X_pow,eq_comm]
   unfold price
   rw [e]
   have hw:T.loc.IsScore (fun u=>-(r.score-p.score)*u.1):=
    Layout.At.isScore (s:=p.site) (fun _ _ h=>by rw [h.1 rfl])
   refine P.sector_score_congr T.isScore hw ?_
   rintro ⟨d,e⟩ hne
   have de:d=e:=by simpa [wire] using hne
   simp [T,de];ring
 · rw [←Finset.insert_empty,model_insert,model_empty,P.d_self]
   simp [hingeCost]
private lemma model_reader (r:Pair S) (H F:Finset (Pair S)):
  bill P (extend (rowRead (flat LinearMap.id) r) (bundle H (X:K[X]))) (bundle F X)=
   model P r (H∪F):=by
 rw [←bill_prod,←(bundle_union ..).test,←bill_row,bill_flat]
 rfl
lemma model_increment (r q:Pair S) (F G H:Finset (Pair S)):
  model P r (H∪G)+model P q F≤
   model P r (H∪insert q F)+model P q (F∪G):=by
 rw [←model_reader,←model_reader P r]
 exact universal ..
lemma model_subadd (r:Pair S) (F G:Finset (Pair S)):
  model P r (F∪G)≤ model P r F+model P r G:=by
 simpa [model_empty,model_insert] using model_increment P r r ∅ G F
lemma model_via (r q:Pair S) (H:Finset (Pair S)) (hq:q∈H) (G):
  model P r (H∪G)≤ model P r H+model P q G:=by
 simpa [model_empty,hq] using model_increment P r q ∅ G H
lemma model_attach_many (r:Pair S) (H:Finset (Pair S))
  {I:Type} (s:Finset I) (p q:I→Pair S)
  (hq:∀ i∈ s,q i∈ insert r H):
  model P r (H∪s.image p)≤ model P r H+∑ i∈ s,model P (q i) {p i}:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>
  have qi:q i∈ insert r (H∪s.image p):=by
    simpa [Finset.insert_union] using
     (Finset.mem_union_left (s.image p) (hq i (by simp)))
  have via:=model_via P r (q i) _ qi {p i}
  rw [Finset.insert_union,model_insert,model_insert] at via
  rw [Finset.union_assoc,Finset.union_singleton] at via
  rw [Finset.image_insert,Finset.sum_insert hi,
    (add_comm) (model P (q i) _),←add_assoc]
  exact via.trans (add_le_add (ih fun _ h=>hq _ (by simp [h])) le_rfl)
lemma ereal_coe_sum {I:Type*} (s:Finset I) (f:I→ℝ):
  (↑(∑i∈ s,f i):EReal)=∑ i∈ s,(f i:EReal):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi,EReal.coe_add,ih]
lemma model_bound (r:Pair S) (F:Finset (Pair S))
  (h:∀ p∈ F,p.score<r.score∨p=r):
  model P r F≤(↑(∑p∈ F,hingeCost (P.d p.site r.site) (r.score-p.score)):EReal):=by
 have hm:=model_attach_many P r ∅ F id (fun _=>r) (by simp)
 rw [Finset.empty_union,Finset.image_id,model_empty,zero_add] at hm
 rw [ereal_coe_sum]
 exact hm.trans (Finset.sum_le_sum fun p hp=>(model_wire P r p (h p hp)).le)
lemma model_real (r:Pair S) (F:Finset (Pair S))
  (h:∀ p∈ F,p.score<r.score∨p=r):
  ((model P r F).toReal:EReal)=model P r F:=
 EReal.coe_toReal ((model_bound P _ _ h).trans_lt (EReal.coe_lt_top _)).ne
  (ne_bot_of_le_ne_bot (by simp:(0:EReal)≠ ⊥) (model_nonneg ..))
def adjust (b:ℝ) (p:Pair S):Pair S:=⟨p.site,p.score+b⟩
lemma model_adjust (r:Pair S) (F:Finset (Pair S)) (b:ℝ):
  model P (adjust b r) (F.image (adjust b))=model P r F:=by
 let D (a:ℝ):=(Device.pi fun p:F=>
   tap p.val.site (p.val.score+a) (X:K[X])).row (adjust a r)
 have h:Same P (modelDevice K (adjust b r) (F.image (adjust b))) (D b):=by
  apply Same.row
  exact bundle_index P _ _ (fun p:F=>adjust b p.val) (fun q=>by simp)
 unfold model
 rw [h.price]
 let M:=modelDevice K r F
 refine P.sector_score_congr (T:=M.val) (D b).isScore M.isScore ?_
 rintro ⟨f,e⟩ hn
 have fe:∑ p,f p=e:=by
  change (modelDevice K r F).val (f,e)≠0 at hn
  rw [model_val] at hn
  split at hn<;> simp_all
 change (∑p:F,(p.val.score+b)*f p)+-((r.score+b)*e)=
  (∑p:F,p.val.score*f p)+-(r.score*e)
 simp_rw [add_mul]
 rw [Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,fe]
 ring
end RankCircuits.Bose
namespace RankCircuits.Sharp
structure Cabins (Ω α:Type) where
 seat:(α× ℕ) ↪ Ω
namespace Cabins
variable {Ω α β γ:Type}
def room (r:Cabins Ω α) (a:α):Set Ω:=
 Set.range (fun n=>r.seat (a,n))
def Restrict (r:Cabins Ω α) (s:Cabins Ω β) (f:β→α):=
 ∀b,s.room b⊆r.room (f b)
lemma refl (r:Cabins Ω α):r.Restrict r id:=
 fun _=>Set.Subset.rfl
lemma Restrict.trans {r:Cabins Ω α} {s:Cabins Ω β} {t:Cabins Ω γ}
  {f:β→α} {g:γ→β}
  (h:r.Restrict s f) (k:s.Restrict t g):
  r.Restrict t (f∘g):=
 fun c=>(k c).trans (h _)
variable (r:Cabins Ω α)
lemma extend [Nonempty β] (f:α→β):
  ∃g:Ω→β,∀a i,i∈r.room a→ g i=f a:=by
 refine ⟨Function.extend r.seat (f∘Prod.fst) (fun _=>Classical.ofNonempty),?_⟩
 rintro a _ ⟨n,rfl⟩
 exact r.seat.injective.extend_apply ..
lemma thin [Finite β] (g:Ω→β):
   ∃s,r.Restrict s id∧∃f:α→β,∀a i,i∈ s.room a→ g i=f a:=by
 have sub (a:α):∃ b,∃e:ℕ ↪ ℕ,∀n,g (r.seat (a,e n))=b:=by
   let p n:=g (r.seat (a,n))
   obtain ⟨b,h⟩:=Finite.exists_infinite_fiber p
   let e:=Infinite.natEmbedding (p ⁻¹' {b})
   exact ⟨b,e.trans (Function.Embedding.subtype _),fun n=>(e n).property⟩
 choose f e he using sub
 let k:(α× ℕ) ↪ (α× ℕ):=⟨fun i=>(i.1,e i.1 i.2),by
   rintro ⟨a,n⟩ ⟨b,m⟩ h
   obtain ⟨rfl,h⟩:=Prod.mk.inj h
   exact Prod.ext rfl ((e a).injective h)⟩
 refine ⟨⟨k.trans r.seat⟩,?_,f,?_⟩
 · rintro a _ ⟨n,rfl⟩;exact ⟨e a n,rfl⟩
 · rintro a _ ⟨n,rfl⟩;exact he a n
lemma divide (β:Type) [Finite β]:
  ∃s:Cabins Ω (β× α),r.Restrict s Prod.snd:=by
 obtain ⟨f,hf⟩:=Countable.exists_injective_nat (β× ℕ)
 let k:((β× α)× ℕ) ↪ (α× ℕ):=⟨fun i=>(i.1.2,f (i.1.1,i.2)),by
  intro i j h
  obtain ⟨e,h⟩:=Prod.mk.inj h
  obtain ⟨d,c⟩:=Prod.mk.inj (hf h)
  exact Prod.ext (Prod.ext d e) c⟩
 refine ⟨⟨k.trans r.seat⟩,?_⟩
 rintro x _ ⟨n,rfl⟩;exact ⟨f (x.1,n),rfl⟩
end Cabins
end RankCircuits.Sharp
end OAI.NumberTheory
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
open SQ Eng Param Collision ScaleSeq Pas Prism
private def Pace (ε:(NSA.fixed ℝ)):Prop:=
 0< ε∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ε) (1))∧deskScale.Mod ε⁻¹
private lemma Pace.eps {ε:NSA.fixed ℝ} (p:Pace ε):Eps ε:=
 ⟨p.1,Much.grow p.2.1,p.2.2.mono (QS_strictMono.monotone (by decide:30000≤1000000))⟩
end OAI.NumberTheory.RankCircuits.Assembly
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq→E90,AlmostLE→L90,Much→M90
open OAI.NumberTheory.RankCircuits.Growth (Grow)
noncomputable section
namespace OAI.NumberTheory
open RankCircuits.Assembly renaming deskScale→ds
open RankCircuits.ScaleSeq in
private lemma up90:Monotone QS:=QS_strictMono.monotone
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq Param SQ Filter St
abbrev Gear.east {r} (G:Gear r) (v):=
 x r G.m v
namespace Cab
variable {ε:Hy ℝ}
def land (F:Cab z) (w) (p:Param):=(F.ret (std p)).K w
abbrev head (F:Cab z) (p:Param):=F.land z.torque.len p
structure Hoard (F:Cab z) (G:Gear z.rankR) (v:ℝ) (ε:Hy ℝ):Prop where
 pace:Pace ε
 rich (w):VF.Regular w→
  (L90 ((z.main.G.res ε)⁻¹) (sectionCost z w (F.land w (y v))) (z.main.G.ofReal z.rankR))
 keep (w):VF.Regular w→∀B,Obj.Flag.box B (20*ds.v)→
  (L90 ((z.main.G.res ε)⁻¹) (z.main.G.ofReal (Swept.opt G)) (sectionCost z w B+z.main.G.ofReal G.m/2*B.nd (F.land w (G.east v))^2))
 global:
  (E90 ((z.main.G.res ε)⁻¹) (z.main.G.ofReal (Swept.opt G)) (z.main.G.ofReal z.rankR+z.main.G.ofReal G.m/2*
   (F.head (y v)).nd (F.head (G.east v))^2))
variable (F:Cab z)
lemma land_box (w) (p:Param):(F.land w p).box amplitude:=
 (F.dawn_ret (ns_std p)).boxK _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
lemma land_lamp {s} (hs:s.Good gS) (p:Param):
  gS.Tiny ((F.land s.mu p).nd (F.lamp s (std p))).val:=by
 have a:gS.Mod amplitude:=Scale.Mod.mono
  (show (QS 1100).Mod (Q 1100) from (QS_cmp 1100).2)
  (up90 (by decide:1100≤1000000))
 have u:Regular s.mu:=by
  have l:gS.Mod s.ell:=by
   refine ⟨0,?_⟩
   simpa only [abs_of_pos s.ell_pos,abs_one,pow_zero,one_mul] using s.ell_lt.le
  refine ⟨s.mu_pos,hs.1.2.2.mul l,?_⟩
  rw [Slot.mu,mul_inv_rev]
  exact hs.2.2.mul hs.2.1
 have k:(E90 (z.main.G.res gS.v) ((F.land s.mu p).nd₁ (F.lamp s (std p))) (0)):=by
  rw [Flag.nd₁_eq]
  rw [show (z.main.V s.mu).volumeUnit=z.main.G.res s.mu from
   Dawn.slot_unit z hs]
  exact (F.dawn_ret (ns_std p)).criticalD (good_pin hs) u.wide
 apply (((F.land_box _ _).fits a).tiny_nd_iff ((F.lamp_box s (ns_std p)).fits a)).mpr
 unfold E90 at k
 rw [sub_zero] at k
 have d:Grow (z.main.G.res gS.v).val gS.v 1:=
  (edge_v (gS_G z)).1.weaken.trans ⟨1,by rw [pow_one,abs_one,mul_one];exact le_max_right _ _⟩
 intro h
 apply k
 have m:=Grow.change h d
 rw [←Scale.R.val_one (G:=z.main.G)] at m
 exact m
end Cab
omit [PlaceAPI]
private lemma grow90 {G g:Scale} (h:g≤G) {x:G.R} (m:g.Mod x.val):
  Grow (G.res g.v) x 1:=by
 obtain ⟨n,l⟩:=Scale.mod_iff.mp m
 have r:G.Mod g.v:=h
 have k:=(Scale.res_le_iff x.mod.abs (r.pow n)).mpr (AlmostLE.of_le l)
 rw [Scale.res_abs x.mod,Scale.res_val,Scale.res_pow r] at k
 refine ⟨n,?_⟩
 rw [abs_one,mul_one]
 exact k.trans (pow_le_pow_left₀ (edge_pos h).le
  ((le_abs_self _).trans (le_max_right _ _)) _)
lemma nd_stable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y X' Y' :V.Flag}
  (h:g≤G) (x:X.Fits g) (y:Y.Fits g)
  (n:g.Tiny (X.nd X').val) (m:g.Tiny (Y.nd Y').val):
  (E90 (G.res g.v) (X.nd Y^2) (X'.nd Y'^2)):=by
 have i:g.Tiny (X.nd Y-X'.nd Y').val:=by
  rw [Scale.R.val_sub]
  apply Grow.trans_much _ (n.add m)
  apply Grow.of_abs_le
  have e:=Scale.R.val_le.mpr (X.abs_nd_sub_pair X' Y Y')
  rw [Scale.R.val_abs,Scale.R.val_sub,Scale.R.val_add] at e
  exact e.trans (le_abs_self _)
 have a:AlmostEq (G.res g.v) (X.nd Y) (X'.nd Y'):=by
  intro k
  have q:Grow (G.res g.v).val (1:G.R).val (X.nd Y-X'.nd Y').val:=k
  rw [Scale.R.val_one] at q
  exact i (q.change (edge_res h (show g≤ g from le_rfl)))
 exact a.pow (grow90 h (x.nd y)) 2
lemma slow_pace:∀ᶠ ε in Slow,Pace ε:=by
 have q:⊥<ds:=lt_of_le_of_lt bot_le (QS_strictMono (by decide:1<30000))
 filter_upwards [slow_lt ds q,slow_pos,slow_tiny] with ε p a b
 refine ⟨a,b,Grow.trans (Grow.of_abs_le ?_) (Scale.le_def.mp (le_refl ds))⟩
 by_contra! l
 exact p ((Grow.of_abs_le l.le).trans (show Grow ε⁻¹ ε⁻¹ 1 from
  ⟨1,by rw [pow_one,abs_one,mul_one];exact le_max_right _ _⟩))
end RankCircuits.Assembly
namespace RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:Hy ℝ} (R:Compass F ξ ε)
open Square.Prism
namespace Compass
variable (P Q:Phrase) (χ:Color)
def song (κ:Aperture) (s:Slot):=
 (adjoin
  (κ.φ z.main s ((F.twist χ s).move (R.spin P s (iid lane))))
  P.amp (Skylight.pennon z.main κ)).scale ε R.zoom.2.1
def shaft (κ:Aperture):=
 (hum P Q (Skylight.pennon z.main κ)).scale ε R.zoom.2.1
lemma legal_song:Legal (R.song P χ):=by
 refine legal_fun fun I _ u=>plot_fun fun J r _ h=>?_
 have a:=u.reindex r
 have v:=(Aperture.legal_chamber z.main).map a
 have x:=z.main.legal_X.map h
 have b:=((R.legal_spin P).map h).app (legal_auto (iid lane) J)
 have c:=(((Iso.legal_move.map x).app x).app ((F.legal_twist χ).map h)).app b
 have e:=(((Aperture.legal_φ z.main).map a).app h).app c
 have d:=(Skylight.legal_pennon (z:=z.main)).map a
 have l:=(((Flag.legal_scale.map v).app d).app (legal_auto (std P.amp) J)).app
  (plot_proof fun _=>z.main.G.mod_std P.amp)
 exact (((Flag.legal_scale.map v).app (((Flag.legal_add.map v).app e).app l)).app
  (legal_auto ε J)).app (plot_proof fun _=>R.zoom.2.1)
lemma legal_shaft:Legal (R.shaft P Q):=by
 refine legal_fun fun I _ a=>?_
 have v:=(Aperture.legal_chamber z.main).map a
 have d:=(Skylight.legal_pennon (z:=z.main)).map a
 exact (((Flag.legal_scale.map v).app (((legal_hum P Q).map v).app d)).app
  (legal_auto ε I)).app (plot_proof fun _=>R.zoom.2.1)
def reel (p:HPrime):Reel z.main p where
 A w s _:=R.song P χ (aperture p w s) s
 B w s t:=R.song Q χ (aperture p w s) t
 P w s _:=R.shaft P Q (aperture p w s)
 legalA:=legal_fun fun _ _ u=>plot_fun fun _ r _ a=>plot_fun fun _ q _ _=>
  (((R.legal_song P χ).map ((((legal_aperture.app (legal_auto p)).map (u.reindex r)).app a).reindex q)).app (a.reindex q))
 legalB:=legal_fun fun _ _ u=>plot_fun fun _ r _ a=>plot_fun fun _ q _ b=>
  (((R.legal_song Q χ).map ((((legal_aperture.app (legal_auto p)).map (u.reindex r)).app a).reindex q)).app b)
 legalP:=legal_fun fun _ _ u=>plot_fun fun _ r _ a=>plot_fun fun _ q _ _=>
  (R.legal_shaft P Q).map ((((legal_aperture.app (legal_auto p)).map (u.reindex r)).app a).reindex q)
lemma suffix {κ:Aperture} (ok:κ.OK z.main):
  Suffix (QS 30000) κ (R.shaft P Q κ):=by
 have p:0≤ std (amount P Q):=std_le.mpr (amount_nn P Q)
 rw [shaft,hum,stack _ p R.zoom.1.le]
 have u:(QS 30000).Mod ε:=(Much.grow R.tangent.2.1).weaken
 exact Skylight.suffix ok (mul_nonneg R.zoom.1.le p)
  (u.mul ((QS 30000).mod_std _)) (R.zoom.2.1.mul (z.main.G.mod_std _))
end Compass
end RankCircuits.Collision
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
section
open ScaleSeq Param Filter
def wing:Dial:=⟨QN 60000,(Q_large _).2,by
 rw [testable_iff_card,hcard_hFin]
 exact Grow.base_of_le (le_of_not_ge fun k=>Q_below 60000 (Grow.base_of_le k))⟩
abbrev feather:=(Q 60000)⁻¹
variable (q:Strip) {ε:Hy ℝ}
section
omit [PlaceAPI]
lemma wing_n:(wing.n:Hy ℝ)=Q 60000:=rfl
lemma wing_nonempty:Nonempty wing.Arc:=by
 have p:0<(wing.n:Hy ℝ):=Q_pos 60000
 open NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog in
  obtain ⟨j,a,h⟩:=exists_rep_hy wing.n
  apply (tr_nonempty _ _ (rep_hfin h)).mpr
  filter_upwards [(plt (pz j) (phnat (α:=ℝ) h)).mp p] with i v
  exact ⟨⟨0,by exact_mod_cast v⟩⟩
lemma Pace.site (p:Pace ε):(q.slot ε).Good ds:=
 q.slot_good p.1 (Much.grow p.2.1).weaken p.2.2
lemma Pace.rib (p:Pace ε) (a:wing.Arc):Treble feather ((q.slot ε).sector a):=by
 have h:=p.site q
 have l:ds≤QS 80000:=up90 (by decide)
 have m:(QS 80000).Mod (Q 60000):=Scale.Mod.mono
   (show (QS 60000).Mod (Q 60000) from (QS_cmp _).2) (up90 (by decide))
 refine ⟨Slot.sector_good _ ⟨⟨h.1.1.mono l,h.1.2.1.mono l,h.1.2.2.mono l⟩,
   h.2.1.mono l,h.2.2.mono l⟩ m a,⟨?_,?_⟩,?_⟩
 · have t:=((q.slot ε).sector a).lt.le.trans ((q.slot ε).sector_posn a).2
   rw [q.slot_b] at t
   exact Grow.trans (Grow.of_abs_le (by rw [abs_of_pos (Slot.a_pos _)];exact t.trans (le_abs_self _))) (grow_std _)
 · have t:=((q.slot ε).sector_posn a).1
   rw [q.slot_a] at t
   have u:=(grow_std q.s⁻¹).mul (Grow.refl (std q.s))
   rw [std_inv,inv_mul_cancel₀ (std_lt.mpr q.s_pos).ne',one_mul] at u
   exact u.trans (Grow.of_abs_le (by rw [abs_of_pos (std_lt.mpr q.s_pos)];exact t.trans (le_abs_self _)))
 · rw [Slot.sector_ell,q.slot_ell,wing_n,div_eq_mul_inv]
   have u:=(grow_std q.ℓ).mul (Grow.refl feather)
   rw [one_mul] at u
   exact u
lemma Strip.arc_freq (a:wing.Arc):
  ((q.slot ε).sector a).a=(q.arc wing a).a:=by
 rw [Slot.a,q.sector_I]
variable {p p' :Param}
lemma Strip.near_slant {w} (h:(M90 2 (w) 1)) (p) (a):
  Near (q.slant wing p w a) p:=by
 simpa [Strip.slant] using HParam.shear_near (near_std p) (q.bias_zero wing h a)
open NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
private lemma shear90 (r u v:Hy ℝ) (p q:Param):
  HParam.dsq r (HParam.shear (std p) u) (HParam.shear (std q) v)=
  HParam.dsq r (HParam.shear (std p) (u-v)) (std q):=by
 obtain ⟨j,a,b,h,k⟩:=pair_rep_hy u v
 obtain ⟨w,c,l⟩:=(rep_std j ℝ).exists_rep r
 have P:=rep_std w.stage p
 have Q:=rep_std w.stage q
 have x:=h.reidx w
 have y:=k.reidx w
 have i:=rep_map₂ (fun t z=>Param.dsq t.1 t.2 z)
  (rep_map₂ Prod.mk l (rep_map₂ Param.shear P x)) (rep_map₂ Param.shear Q y)
 have d:=rep_map₂ (fun t z=>Param.dsq t.1 t.2 z)
  (rep_map₂ Prod.mk l (rep_map₂ Param.shear P (ps x y))) Q
 apply (i.eq_iff d).mpr
 apply Eventually.of_forall
 intro n
 dsimp
 rw [←dsq_shear _ _ _ (-b (w n)),shear_shear,shear_shear,add_neg_cancel,shear_zero]
 rfl
lemma Strip.slant_reduce (r:Hy ℝ) (p p') (w w') (a):
  HParam.dsq r (q.slant wing p w a) (q.slant wing p' w' a)=
  HParam.dsq r (q.slant wing p (w-w') a) (std p'):=by
 unfold Strip.slant
 rw [show q.bias wing (w-w') a=q.bias wing w a-q.bias wing w' a from sub_div ..]
 exact shear90 ..
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
lemma Strip.curve_zero (r p p'):
  q.curve wing r 0 p p'=std (dsq r p p'):=by
 unfold Strip.curve
 have h (a):HParam.dsq (std r) (q.slant wing p 0 a) (std p')=std (dsq r p p'):=by
  rw [Strip.slant,Strip.bias,zero_div]
  have t:HParam.shear (std p) 0=std p:=(Pin27.mapStd₂ Param.shear p 0).trans (congrArg std (shear_zero p))
  rw [t,HParam.dsq,show hpair (std r) (std p)=std (r,p) from Pin27.mapStd₂ Prod.mk r p]
  exact Pin27.mapStd₂ (fun (s:ℝ×Param) y=>dsq s.1 s.2 y) (r,p) p'
 simp_rw [h]
 exact hexpect_const ..
open NSA.Pin35 Real
namespace Strip
variable (D:Dial)
private lemma legal90 {I:NSA.Obj.{0}} {j:Stage} {X:Sample→Type} (a:Rep j I X)
  (f:I→fixed ℝ) (g:∀ i,X i→ℝ)
  (h:∀ (k:I) (r:Reidx j) (x:∀ i,X (r i)),Rep r.stage k x→
   Rep r.stage (f k) (fun i=>g (r i) (x i))):Legal f:=by
 obtain ⟨e,b⟩:=(rep_arr a (rep_std j ℝ)).exists_represented g
 have w:f=(fun k=>e k):=by
  funext k
  obtain ⟨r,x,d⟩:=a.exists_rep k
  exact Rep.unique (h k r x d) (rep_ieval (a.reidx r) (rep_std _ ℝ) (b.reidx r) d)
 rw [w];exact legal_ieval_const _
private lemma legalBias90 (z):Legal (q.bias D z):=by
 obtain ⟨j,N,Z,h,k⟩:=pair_rep_hy D.n z
 refine legal90 (rep_hfin h) _
  (fun i a=>Z i/√(exp ((a.val:ℝ)*(q.ℓ/N i)+q.x))) ?_
 intro a r x hx
 have y:=pd (rep_std r.stage q.ℓ) (phnat (α:=ℝ) (h.reidx r))
 have b:=rep_map exp (pa (pm (phnat (α:=ℝ) (rep_hval (h.reidx r) hx)) y) (rep_std r.stage q.x))
 rw [bias,arc,Mesh.arc,fence.a (q.mesh D).short.1]
 apply pd (k.reidx r)
 exact rep_read _ (fun _:(_:PUnit.{1})× ℝ=>ℝ) (fun ρ=>√ρ.2) _
  (fixed ℝ) _ _ (models_push _ (fun _=>ℝ) (fixed ℝ) _ _ _ _ models_empty b)
private lemma legalCurve90 (r:ℝ) (z) (p s:Param):
  Legal (fun a=>HParam.dsq (std r) (q.slant D p z a) (std s)):=by
 refine legal_fun fun W a h=>?_
 exact plot_map₂ (fun (x:ℝ×Param) y=>dsq x.1 x.2 y)
  (plot_map₂ Prod.mk (legal_auto (std r) W)
   (plot_map₂ Param.shear (legal_auto (std p) W) ((legalBias90 q D z).map h)))
  (legal_auto (std s) W)
end Strip
open NSA.Pin35
private lemma scope90 (s:Slot):Legal s.scopeBand:=by
 refine legal_fun fun J w h=>?_
 unfold Slot.scopeBand
 apply plot_dite
 · exact legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) (Lift.plot_map Band.b h)
    (Lift.plot_map₂ (fun x y:ℝ=>x*y) (legal_auto (2:Hy ℝ) J) (Lift.plot_map Band.a h)))
 · apply plot_fun
   intro V t p _
   unfold Slot.mk Slot.mkCore
   refine plot_read _ _ _ ?_
   apply plot_assumeProof
   exact plot_push _ _ (plot_push _ _ (legal_auto Prog.empty V) (h.reindex t)) (legal_auto s.t V)
 · exact plot_fun fun K _ _ _=>legal_auto s K
private lemma hv90 (n:Hy ℕ):Legal (fun i:HFin n=>(hval i:Hy ℝ)):=
 legal_fun fun _ _ h=>Lift.plot_map (fun a:ℕ=>(a:ℝ)) (NSA.P743Read.indexLeg.map h)
private lemma sector90 (s:Slot) (n:Hy ℕ):Legal (fun i:HFin n=>s.sector i):=
 legal_fun fun J _ h=>(scope90 s).map (Lift.plot_map₂ logBand
  (Lift.plot_map₂ (fun x y:ℝ=>x+y) (legal_auto (hlog s.a) J)
   (Lift.plot_map₂ (fun x y:ℝ=>x*y) ((hv90 n).map h) (legal_auto (s.threadWidth n) J)))
  (legal_auto (s.threadWidth n) J))
end
namespace Cab
structure Flight (F:Cab z) (ε:Hy ℝ):Prop where
 pace:Pace ε
 tone:F.Tone feather ε
lemma Lit.flight [SQ.Passage] [SQ.PassagePlus] {F:Cab z} (r:F.Lit):
  ∀ᶠ ε in Slow,F.Flight ε:=
 (slow_pace.and (r.tone (K36.inv (Q_large 60000).2))).mono (fun _ h=>⟨h.1,h.2⟩)
lemma orbit_slant (F:Cab z) (p:Param) (hp:p.θ=0) (w) (a:wing.Arc):
  F.orbit ((q.slot ε).sector a) (q.slant wing p w a)=
   F.move ((q.slot ε).sector a) w (std p):=by
 rw [Strip.slant,F.orbit_shear,show HParam.θ (std p)=0 from (Pin27.mapStd Param.θ p).trans (congrArg std hp),
  zero_mul,add_zero,Strip.bias,←q.arc_freq (ε:=ε),div_mul_cancel₀]
 have h:=((q.slot ε).sector a).a_pos
 intro k
 have u:=(trop_hsqrt ((q.slot ε).sector a).a).2
 rw [k,zero_pow (by decide:2≠0),max_eq_left h.le] at u
 exact h.ne u
variable {F:Cab z}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1800000 in
lemma Flight.pair (f:F.Flight ε) (p p' :Param) (hp:p.θ=0) (hp' :p'.θ=0)
   {w w'} (h:(M90 2 (w) 1)) (h' :(M90 2 (w') 1)):
   (E90 ((z.main.G.res ε)⁻¹) ((F.move (q.slot ε) w (std p)).nd (F.move (q.slot ε) w' (std p'))^2) (z.main.G.res (q.curve wing z.rankR (w-w') p p'))):=by
 let A:=fun s=>F.move s w (std p)
 let B:=fun s=>F.move s w' (std p')
 let d:=fun s=>(A s).nd (B s)^2
 let k:=fun a=>HParam.dsq (std z.rankR) (q.slant wing p (w-w') a) (std p')
 have km (a):z.main.G.Mod (k a):=by
   have t:HasSt (k a) (dsq z.rankR p p'):=
     HParam.dsq_near (.of_std _) (q.near_slant (by
       rw [sub_eq_add_neg]
       exact h.add ((Grow.of_abs_le (abs_neg _).le).trans_much h')) p a) (near_std _)
   exact t.bdd.weaken
 have:Nonempty (HFin wing.n):=wing_nonempty
 have pool:(E90 (z.main.G.res gS.v) (d (q.slot ε)) (ravg (fun a:HFin wing.n=>d ((q.slot ε).sector a)))):=
   (F.project_move (ns_std p) w).squared (F.project_move (ns_std p') w')
     (Slot.good37 (f.pace.site q) (up90 (by decide:30000≤1000000)))
     (show gS.Mod (Q 60000) from Scale.Mod.mono (QS_cmp 60000).2 (up90 (by decide:60000≤1000000)))
 change (E90 (_) (d (q.slot ε)) (z.main.G.res (hexpect wing.law k)))
 have em:gS.Mod ε⁻¹:=f.pace.2.2.mono (up90 (by decide:30000≤1000000))
 have im:=em.mono (gS_G z)
 have eq:=Scale.res_inv (B35.unif f.pace.2.1.grow z.main.G) (C38.nz im f.pace.1)
 have j:=D37.grow (gS_G z) (B35.resMod (gS_G z) em)
 rw [eq] at j
 refine AlmostEq.trans (fun k=>pool (Grow.change k j):
   E90 ((z.main.G.res ε)⁻¹) (d (q.slot ε)) (ravg (fun a:HFin wing.n=>d ((q.slot ε).sector a)))) ?_
 have kl:Legal k:=Strip.legalCurve90 q wing z.rankR (w-w') p p'
 unfold hexpect
 rw [←reval_res _ kl km]
 change (E90 (_) (_) (ravg (fun a:HFin wing.n=>z.main.G.res (k a))))
 refine means_close ?_ (Scale.legal_res_of_mod kl km) ?_
 · refine legal_fun fun _ _ h=>?_
   have k:=(sector90 (q.slot ε) wing.n).map h
   exact (Scale.legal_pow 2).map (((Flag.legal_nd.map (z.main.legal_X.map k)).app
     ((F.project_move (ns_std p) w).legal.map k)).app ((F.project_move (ns_std p') w').legal.map k))
 intro a
 have t:(E90 (ε⁻¹) ((d ((q.slot ε).sector a)).val) (k a)):=by
   have u:=f.tone.orbit (f.pace.rib q a) _ _
     ⟨p,q.near_slant h p a⟩ ⟨p',q.near_slant h' p' a⟩
   rw [orbit_slant q F p hp,orbit_slant q F p' hp',q.slant_reduce] at u
   exact u
 rw [←eq]
 exact ((Foam.Matches.of_val _ _).iff_aeq (Foam.Matches.of_res _ _ (km a)) (Foam.Matches.of_res _ _ im)).mpr t
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem Flight.swept (f:F.Flight ε) (G:Gear z.rankR):
   Swept q wing G (z.main.G.res ε) ε
    (fun v=>(F.lamp (q.slot ε) (std (G.east v))).unitPt)
    (fun v=>(F.lamp (q.slot ε) (std (y v))).unitPt)
    (F.move (q.slot ε) ε (std (G.east 0))).unitPt:=by
 have live:z.main.Live (q.slot ε):=z.main.live
   (Slot.later35 (f.pace.site q).1 (up90 (by decide:30000≤200000000)))
 have zero:M90 2 (0:Hy ℝ) 1:=fun e=>one_ne_zero (Grow.eq_zero e)
 have m:=B35.unif f.pace.2.1.grow z.main.G
 have i:z.main.G.Mod ε⁻¹:=f.pace.2.2.mono ((up90
   (by decide:30000≤1000000)).trans (gS_G z))
 have a:=C38.ip m i f.pace.1
 rw [Scale.res_inv m (C38.nz i f.pace.1)] at a
 have b:=inv_pos.mp a
 refine ⟨z.rankR_pos,b,((Foam.Matches.of_res _ _ m).iff_much (Foam.Matches.one _) (Foam.Matches.ofNat _ 2)
   (fun e=>e (Grow.refl _))).mpr f.pace.2.1,?_,?_,?_,?_⟩
 · have n:0<(z.main.G.res ε).val:=by simpa only [Scale.R.val_zero] using Scale.R.val_lt.mpr b
   rw [HasSt,EmbedStd.one,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,div_sub_one n.ne',div_eq_mul_inv,←Scale.R.val_inv]
   exact fun e=>Scale.Tiny.mul_mod (Scale.res_approx m) ((z.main.G.res ε)⁻¹).mod (Grow.weaken e)
 · intro v
   have t:=Flight.pair q f (G.east 0) (G.east v) rfl rfl f.tone.tiny zero
   rw [F.move_zero live,sub_zero] at t
   exact t
 · intro v
   have t:=Flight.pair q f (G.east 0) (y v) rfl rfl f.tone.tiny zero
   rw [F.move_zero live,sub_zero] at t
   exact t
 · intro v
   rw [Arena.Pt.d_comm]
   have t:=Flight.pair q f (G.east v) (y v) rfl rfl zero zero
   rw [F.move_zero live,F.move_zero live,sub_zero,q.curve_zero,Scale.res_std] at t
   exact t
end Cab
end
section
open ScaleSeq Param SQ Filter St
section
variable {G:Scale}
variable {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {W:Curve C H t} {V:C.Obj} {U:HPrime→H.Obj}
variable {I:NSA.Obj.{3}}
set_option maxHeartbeats 580000 in
private lemma rent90 [C.Compact] (a:W.Bundle V U) (b:G.R) (p:0≤b)
  {x:I→V.Flag} (h:Richly x):Penalty (fun j=> -(a.dg (x j))*b):=by
 have m:Petit (fun _:I=>U):=⟨legal_fun fun _ _ _=>a.legal_hot.plot,Knotted.const _⟩
 have w:Reward (fun j=>a.dg (x j)):=Curve.Bundle.reward_dg
  (A:=fun _:I=>V) (x:=fun _=>a) (k:=fun _=>t.fast)
  ⟨legalK _,Knotted.const _⟩ m ⟨legalK _,Knotted.const _⟩ h ⟨legalK _,Knotted.const _⟩
 exact w.penalty_neg.mul_right (.const _) (fun _=>p)
set_option maxHeartbeats 580000 in
private lemma dist90 [C.Wealth] {x y:I→V.Flag} (h:Richly x) (l:Petit y):
  Penalty (fun j=>(x j).nd (y j)^2):=by
 have a:Petit (fun _:I=>V.unitView):=⟨legalK _,Knotted.const _⟩
 have b:Richly (fun j=>(x j).unitPt):=Arena.Obj.rich_project
  (v:=fun _:I=>V.unitView) (x:=x) (m:=fun j=>(x j).fits_same) a h
 have r:Richly y:=Flag.rich_petit (v:=fun _:I=>V) ⟨legalK _,Knotted.const _⟩ l
 have c:Richly (fun j=>(y j).unitPt):=Arena.Obj.rich_project
  (v:=fun _:I=>V.unitView) (x:=y) (m:=fun j=>(y j).fits_same) a r
 exact (Arena.Pt.twoway_d_sq b c).penalty
end
namespace Cab
variable {ε:Hy ℝ}
variable {s:Slot} {F:Cab z} (G:Gear z.rankR) (v:ℝ)
variable [Passage] [PassagePlus]
omit [PlaceAPI] [Passage] [PassagePlus] in
lemma half_pos:0<(z.main.G.ofReal G.m/2):=div_pos ((cast_lt ..).mpr (one_pos.trans_le G.hm)) (by norm_num)
section
omit [PlaceAPI] [Passage] [PassagePlus]
private lemma cap90:ds.Mod (20*ds.v):=Scale.Mod.mul (Scale.mod_iff.mpr ⟨5,by
 rw [abs_of_pos (by norm_num:(0:fixed ℝ)<20)]
 exact (show (20:fixed ℝ)≤2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) ds.two_le _)⟩) (B35.selfMod _)
private lemma low90:amplitude≤ds.v:=by
 by_contra! l
 exact Q_gap (by decide:1100<30000) (Grow.change (QS_cmp 30000).2 (Grow.base_of_le
  ((abs_of_pos ds.v_pos).le.trans (l.le.trans (le_abs_self _)))))
private lemma amp90:amplitude≤20*ds.v:=low90.trans (le_mul_of_one_le_left ds.v_pos.le (by norm_num))
end
lemma Lit.margin_st (r:F.Lit) (h:Needle s)
  {A:(z.main.X s).Flag} (a:A.box (20*ds.v)):
  (L90 2 ((z.main.G.ofReal (Swept.opt G))) (z.torque.energy s A+(z.main.G.ofReal G.m/2)*A.nd (F.lamp s (std (G.east v)))^2)):=by
 have gs:=Slot.good37 h.good (show QS 100000≤z.main.u from
  up90 (by decide:100000≤200000000))
 have live:=z.main.live gs.1
 have unit:=z.main.volumeUnit_X (s:=s) gs
 have cal:=CalSlot.needle (z:=z) h
 rw [unit] at cal
 obtain ⟨Z,b,c,d⟩:=cal.prune (k:=amplitude) (Q_pos _) amp90 cap90 a
 change (L90 (ds.v) ((z.torque.energy s Z).val) ((z.torque.energy s A).val)) at c
 have e:=(r.rig h).moreau 0 (one_pos.trans_le G.hm) v
 rw [F.halo_zero live,sky,F.orbit_zero live (by
  exact (Pin27.mapStd Param.θ (G.east v)).trans (congrArg std (show (G.east v).θ=0 from rfl))),unit] at e
 specialize e Z (b.mono ((Q_strictMono.monotone (by decide:1100≤30000)).trans
  (le_mul_of_one_le_left (Q_pos _).le (by norm_num))))
 rw [cast_div,cast_ofNat] at e
 have l:L90 2 (z.torque.energy s Z) (z.torque.energy s A):=
  ((Foam.Matches.of_val _ _).iff_ale (Foam.Matches.of_val _ _) (Foam.Matches.ofNat _ 2)).mpr
    (fun k=>c (Grow.weaken k))
 refine AlmostLE.trans e (AlmostLE.add l (AlmostLE.of_le ?_))
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Z.nd_nonneg _)
  (d (F.lamp s (std (G.east v))) (F.lamp_box _ (ns_std _))) _) (half_pos G).le
set_option maxHeartbeats 460000 in
private lemma Lit.slack90 (r:F.Lit) (h:Needle s) (grid:Quoin z.main.G (20*ds.v)):
  ∀ᶠ ε in Slow,∀Z:(z.main.X s).Flag,Z.On grid.mesh→
   L90 (z.main.G.res ε⁻¹) (z.main.G.ofReal (Swept.opt G))
    (z.torque.energy s Z+z.main.G.ofReal G.m/2*Z.nd (F.lamp s (std (G.east v)))^2):=by
 have dg:ds<z.main.G:=(show ds<gS from QS_strictMono (by decide:30000<1000000)).trans_le (gS_G z)
 let D:=z.torque.body s 0
 let L:=F.lamp s (std (G.east v))
 have m:=B35.nonneg ((Slot.mu35 h.good.1).mono
  ((up90 (by decide:100000≤1000000)).trans (gS_G z))) s.mu_pos.le
 have d:=((Curve.Bundle.legal_dg.app (legal_all (z.main.X s))).app D.legal_hot).app (legal_all D)
 have hi:=uniform_max_slack (G:=z.main.G) (bot_le.trans_lt dg)
  (Flag.stocked_on (fun _:fixed Unit=>z.main.X s) (fun _=>grid.mesh) (legalK _) (legalK _))
  (fun _ Z=>z.main.G.ofReal (Swept.opt G)-(z.torque.energy s Z.val+z.main.G.ofReal G.m/2*Z.val.nd L^2))
  (by
   simp only [Setup.energy,div_eq_mul_inv]
   refine legal_fun fun _ _ _=>plot_fun fun I _ _ u=>?_
   have f:=plot_val u
   exact (Scale.legal_sub.map (legal_auto _ I)).app
     ((Scale.legal_add.map ((Scale.legal_mul.map (Scale.legal_neg.map ((d.map f).app (legal_all _).plot))).app (legal_auto _ I))).app
      ((Scale.legal_mul.map (legal_auto _ I)).app ((Scale.legal_pow 2).map
       (((Flag.legal_nd.map (legal_auto _ I)).app f).app (legal_auto L I))))))
  (by
   intro I w hw _ x
   simp only [Setup.energy,div_eq_mul_inv]
   exact (Global.const _).reward.sub_penalty ((rent90 D _ (inv_nonneg.mpr m) x.subtype_val).add
     ((dist90 x.subtype_val (show Petit (fun _:I=>L) from ⟨legalK _,Knotted.const _⟩)).mul_left
      (.const _) (fun _=>by simpa only [div_eq_mul_inv] using (half_pos G).le))))
  (fun _ Z=>by
   have k:=Lit.margin_st G v r h (grid.box Z.prop)
   change M90 _ (max (_-0) 0) 1
   rw [sub_zero]
   exact k)
 filter_upwards [hi] with ε k Z b
 specialize k (std ()) ⟨Z,b⟩
 change M90 _ (max (_-0) 0) 1 at k
 rw [sub_zero] at k
 exact k
set_option maxHeartbeats 520000 in
set_option synthInstance.maxSize 2048 in
lemma Lit.margin (r:F.Lit) (h:Needle s):
  ∀ᶠ ε in Slow,∀A:(z.main.X s).Flag,A.box (20*ds.v)→
   (L90 ((z.main.G.res ε)⁻¹) ((z.main.G.ofReal (Swept.opt G))) (z.torque.energy s A+(z.main.G.ofReal G.m/2)*A.nd (F.lamp s (std (G.east v)))^2)):=by
 have dg:ds<z.main.G:=(show ds<gS from QS_strictMono (by decide:30000<1000000)).trans_le (gS_G z)
 have cm:=cap90
 let grid:Quoin z.main.G (20*ds.v):=(Quoin.nonempty (mul_nonneg (by norm_num) ds.v_pos.le) (cm.mono dg.le)).some
 let L:=F.lamp s (std (G.east v))
 have m:=B35.nonneg ((Slot.mu35 h.good.1).mono
  ((up90 (by decide:100000≤1000000)).trans (gS_G z))) s.mu_pos.le
 filter_upwards [slow_pace,r.slack90 G v h grid] with ε p hi A a
 obtain ⟨Z,b,n,d⟩:=grid.snap (z.torque.body s 0) a
 have eq:=Scale.res_inv (B35.unif (Much.grow p.2.1) z.main.G) (C38.nz (p.2.2.mono dg.le) p.1)
 have e:=hi Z b
 rw [eq] at e
 refine AlmostLE.trans e (AlmostLE.add (AlmostLE.of_le (div_le_div_of_nonneg_right (neg_le_neg d) m)) ?_)
 apply AlmostLE.mul_left_nonneg _ (half_pos G).le (Grow.weaken ((HasSt.ofReal z.main.G G.m).div (HasSt.ofNat 2) (by norm_num)).bdd)
 have fit:L.Fits ds:=(F.lamp_box _ (ns_std _)).fits (N36.mq (by decide:1100≤30000))
 have k:ds.Tiny (Z.nd A).val:=by
  have p0:0≤z.main.G.v⁻¹:=(inv_pos.mpr z.main.G.v_pos).le
  have u:=B35.down z.main.G.mod_one p0 (inv_le_one_of_one_le₀ (one_le_two.trans z.main.G.two_le))
  have l:=Scale.R.val_le.mpr (nudged_nd n p0 u)
  have g:=Scale.R.val_le.mpr (Z.nd_nonneg A)
  rw [Scale.R.val_zero] at g
  refine Grow.trans_much (K36.rise g l) ?_
  have q:ds.Tiny z.main.G.v⁻¹:=B35.bigInv dg.not_ge
  have r:=q.sub (Scale.Tiny.mono (Scale.res_approx u) dg.le)
  rw [sub_sub_cancel] at r
  exact r
 have t:=nd_stable dg.le ((grid.box b).fits cm) fit k (Y':=L) (by
  rw [Flag.nd_self,Scale.R.val_zero];exact fun h=>one_ne_zero (Grow.eq_zero h))
 have j:=D37.grow dg.le (B35.resMod dg.le p.2.2)
 rw [eq] at j
 exact fun k=>AlmostEq.le t (Grow.change k j)
end Cab
end
section
open ScaleSeq Param SQ Filter St
namespace Cab
variable {ε:Hy ℝ}
variable (F:Cab z)
lemma cap_y {w} (hw:Wide w) (v):Capped (sectionCost z w (F.land w (y v))) z.rankR:=by
 have t:=(F.ticket_ret (y v)).label hw
 have c:((y v).panel (Dot z.E)).charge=z.rankR:=by
  change (Panel.diag 0 v (fun _=>0)).charge=_
  rw [Panel.charge_const]
  simp [Archive.rankR,Dot]
 rw [c] at t
 exact t
set_option maxHeartbeats 600000 in
set_option synthInstance.maxSize 2048 in
lemma rich (v):
  ∀ᶠ ε in Slow,∀w,VF.Regular w→
   (L90 ((z.main.G.res ε)⁻¹) (sectionCost z w (F.land w (y v))) (z.main.G.ofReal z.rankR)):=by
 let cut:Hy ℝ→(Hy ℝ):=fun w=>min (Q 1000001) (max (Q 1000001)⁻¹ w)
 have u:=show QS 1000001≤z.main.G from (up90 (by decide:1000001≤1100000)).trans (brisk_G z)
 have q:=Q_pos 1000001
 have m:=N36.mq (le_refl 1000001)
 have d (w):0<cut w:=lt_min q ((inv_pos.mpr q).trans_le (le_max_left _ _))
 have big:1≤Q 1000001:=by simpa only [abs_one,abs_of_pos q] using (Much.abs_lt (Q_large 1000001).2).le
 have a (w):0<(Q 1000001)⁻¹∧(Q 1000001)⁻¹≤cut w:=⟨inv_pos.mpr q,le_min
  ((inv_le_one_of_one_le₀ big).trans big) (le_max_left _ _)⟩
 have c (w):=B35.down m (d w).le (show cut w≤Q 1000001 from min_le_left ..)
 have i (w):(QS 1000001).Mod (cut w)⁻¹:=B35.down m (inv_pos.mpr (d w)).le
  (by simpa only [inv_inv] using (inv_le_inv₀ (d w) (a w).1).mpr (a w).2)
 have b (w):Wide (cut w):=by
  refine ⟨?_,(c w).mono (up90 (by decide:1000001≤30000000))⟩
  have r:=(Grow.change ((i w).mul m) (QS_cmp 1000001).1).trans_much (Q_gap (by decide:1000001<10000000))
  rw [wickRatio,inv_mul_le_iff₀ (Q_pos _)]
  apply le_trans _ (mul_comm _ _).le
  apply (inv_mul_le_iff₀ (d w)).mp
  exact (le_abs_self _).trans (r.abs_lt.le.trans (abs_of_pos (Q_pos _)).le)
 have l:Legal cut:=legal_fun fun I _ t=>Lift.plot_map₂ min (legal_auto _ I)
  (Lift.plot_map₂ max (legal_auto _ I) t)
 have e:Legal (fun w=>(z.main.G.res (cut w))⁻¹):=by
  simp_rw [fun w=>(Scale.res_inv ((c w).mono u) (C38.nz ((i w).mono u) (d w))).symm]
  exact Scale.legal_res_of_mod (legal_fun fun _ _ t=>Lift.plot_map Inv.inv (l.map t)) (fun w=>(i w).mono u)
 have k:Legal (fun w=>sectionCost z (cut w) (F.land (cut w) (y v))-z.main.G.ofReal z.rankR):=by
  simp only [sectionCost,div_eq_mul_inv]
  refine legal_fun fun I _ t=>?_
  have p:=l.map t
  have g:=(((Curve.Bundle.legal_dg (W:=z.main.curve)).map (z.main.legal_V.map p)).app
   (z.main.legal_Vy.map p)).app (z.main.legal_sec.map p)
  have f:=(Output.legal_K.map (legal_auto (F.ret (std (y v))) I)).app p
  exact (Scale.legal_sub.map ((Scale.legal_mul.map (Scale.legal_neg.map ((g.app f).app
   (legal_all _).plot))).app (e.map t))).app (legal_auto _ I)
 have u:=uniform_slack_all (G:=z.main.G) (bot_le.trans_lt (gS_brisk.trans_le (brisk_G z))) k (fun w=>by
  change M90 2 (max (_-0) 0) 1
  rw [sub_zero];exact F.cap_y (b w) v)
 filter_upwards [u,slow_pace] with ε t p w hw
 have e:cut w=w:=by
  have j {x} (p:gS.Mod x):x≤Q 1000001:=by
   have y:=(Grow.change p (QS_cmp 1000000).1).trans_much (Q_gap (by decide:1000000<1000001))
   exact (le_abs_self _).trans (y.abs_lt.le.trans (abs_of_pos q).le)
  exact (congrArg (min _) (max_eq_right ((inv_le_comm₀ q hw.1).mpr (j hw.2.2)))).trans (min_eq_right (j hw.2.1))
 specialize t w
 have i:=p.2.2.mono ((up90 (by decide:30000≤1000000)).trans (gS_G z))
 rw [e,Scale.res_inv (B35.unif (Much.grow p.2.1) _) (C38.nz i p.1)] at t
 change M90 _ (max (_-0) 0) 1 at t
 rw [sub_zero] at t
 exact t
lemma global_st (p q:Param) (h:p.θ=q.θ):
  HasSt ((F.head p).nd (F.head q)^2) (dsq z.rankR p q):=by
 let s:=z.torque.B
 have hs:s.Good gS:=(torquePost z).B_good
 have t:=F.sky_diag hs p q h
 rw [F.sky_eq,F.sky_eq,h,Arena.Obj.Iso.d] at t
 rw [←sq_ρ z.rankR_pos]
 change HasSt ((F.lamp s (std p)).nd (F.lamp s (std q))) _ at t
 have m:gS.Mod amplitude:=N36.mq (by decide:1100≤1000000)
 have u:=nd_stable (gS_G z) ((F.land_box _ _).fits m) ((F.land_box _ _).fits m)
  (F.land_lamp hs p) (F.land_lamp hs q)
 change (E90 (z.main.G.res gS.v) ((F.head p).nd (F.head q)^2) (_)) at u
 exact (t.pow 2).of_approx (fun e=>u (Grow.weaken e))
lemma global_rate (G:Gear z.rankR) (v):
  ∀ᶠ ε in Slow,(E90 ((z.main.G.res ε)⁻¹) (z.main.G.ofReal (Swept.opt G)) (z.main.G.ofReal z.rankR+z.main.G.ofReal G.m/2*(F.head (y v)).nd (F.head (G.east v))^2)):=by
 let d:=(F.head (G.east v)).nd (F.head (y v))^2
 let b:=dsq z.rankR (G.east v) (y v)
 have t:(E90 2 (d) (z.main.G.ofReal b)):=F.global_st _ _ rfl
 have w:(M90 2 ((d-z.main.G.ofReal b).val) 1):=t
 filter_upwards [slow_pace,slow_tiny' w] with ε p n
 rw [Swept.opt,←dsq_xy z.rankR_pos G.m v,cast_add,cast_mul,cast_div,cast_ofNat,
  Flag.nd_comm]
 have i:=p.2.2.mono ((up90 (by decide:30000≤1000000)).trans (gS_G z))
 have u:E90 ((z.main.G.res ε)⁻¹) (z.main.G.ofReal b) d:=by
  apply AlmostEq.symm
  rw [←Scale.res_inv (B35.unif (Much.grow p.2.1) _) (C38.nz i p.1)]
  exact ((Foam.Matches.of_val _ _).iff_much (Foam.Matches.one _) (Foam.Matches.of_res _ _ i)
   (fun h=>h (Grow.refl _))).mpr n
 exact AlmostEq.add (AlmostEq.refl _) (AlmostEq.mul_left u
  (Grow.weaken ((HasSt.ofReal z.main.G G.m).div (HasSt.ofNat 2) (by norm_num)).bdd))
end Cab
end
end RankCircuits.Assembly
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
section
open Param St Tally Ballet
omit [PlaceAPI]
def Still (p:Param):Prop:=p.θ=0∧p.v≤ p.h
lemma still_y:Still (y 0):=⟨rfl,le_rfl⟩
lemma still_east {r} (hr:0<r) (G:Gear r):Still (G.east 0):=
 ⟨rfl,div_nonneg hr.le ((by norm_num:(0:ℝ)≤1).trans G.hm)⟩
lemma still_shear (r:ℝ) {p p'} (h:Still p) (h' :Still p') (k):
  dsq r (p.shear k) p'-dsq r p p'≤2*k^2:=by
 rw [dsq_theta _ p p' (h.1.trans h'.1.symm),dsq]
 simp only [Param.row,shear,h.1,h'.1,zero_add]
 have e:=Real.exp_le_one_iff.mpr
  (show (p.v-p.h+p'.v-p'.h)/2≤0 by linarith [h.2,h'.2])
 linear_combination (SPD.dsq_hv_le p.h p.v p'.h p'.v k 0)+(2*k^2)*e
namespace Strip
variable (q:Strip) (d:Recipe) (ε:Hy ℝ)
def vaneFactor (a):=std (Real.sqrt q.s)/hsqrt (q.arc wing a).a
lemma vane_bound (a):0≤q.vaneFactor a∧q.vaneFactor a≤1:=by
 have v:0≤q.vaneFactor a:=div_nonneg (std_le.mpr (Real.sqrt_nonneg _)) (trop_hsqrt _).1
 have t:(q.vaneFactor a)^2≤_:=(q.bias_sq wing (std (Real.sqrt q.s)) a).2
 rw [←std_pow,Real.sq_sqrt q.s_pos.le,div_self (std_strictMono q.s_pos).ne'] at t
 exact ⟨v,by nlinarith⟩
lemma tempo_bias (u a):
  q.bias wing ((tempo d ε)*u) a=ε*(q.vaneFactor a*((std (q.δ d))*u)):=by
 unfold bias vaneFactor tempo
 rw [δ,std_div,std_mul,std_one]
 have n:0< std (Real.sqrt q.s):=std_strictMono (Real.sqrt_pos.mpr q.s_pos)
 simp only [div_eq_mul_inv,mul_inv]
 field_simp
 <;>ring
open ShelfModel Lift Transfer Filter
private lemma lv90:Legal (fun a=>2*q.vaneFactor a^2):=by
 have k:Legal q.vaneFactor:=q.legalBias90 wing _
 simp_rw [sq]
 exact legalR₂ (·*·) (legalK _) (legalR₂ (·*·) k k)
set_option maxHeartbeats 600000 in
private lemma three90 {A B C E:Type} {j:Stage} {x:Hy A} {y:Hy B} {z:Hy C}
  {a b c} (f:A→B→C→E) (i:Rep j x a) (l:Rep j y b) (k:Rep j z c):
  Rep j (hmap₂ (fun w d=>f w.1 w.2 d) (hpair x y) z) (fun t=>f (a t) (b t) (c t)):=by
 rw [hmap₂,hpair]
 exact Pin27.mapRep₂ (fun w d=>f w.1 w.2 d) (Pin27.mapRep₂ Prod.mk i l) k
private lemma rep90 {j:Stage} {u:Hy ℝ} {U:Sample→ℝ} (h:Rep j u U) (r:ℝ) (p s:Param):
  Rep j (HParam.dsq (std r) (HParam.shear (std p) u) (std s)) (fun i=>dsq r (p.shear (U i)) s):=
 three90 dsq (rep_std j r) (Pin27.mapRep₂ Param.shear (rep_std j p) h) (rep_std j s)
def thrust:=hexpect wing.law (fun a=>2*q.vaneFactor a^2)
lemma thrust_bounds:0≤q.thrust∧q.thrust≤2:=by
 unfold thrust
 constructor
 · rw [←hexpect_const wing.law 0]
   exact heval_mono (HDist.measure wing.law) (legalK _) q.lv90 (fun a=>by positivity)
 · conv_rhs=>rw [←hexpect_const wing.law 2]
   exact heval_mono (HDist.measure wing.law) q.lv90 (legalK _) (fun a=>by nlinarith [q.vane_bound a])
variable {ε}
lemma curve_vane (r) {p p'} (h:Still p) (h' :Still p') (u):
  q.curve wing r ((tempo d ε)*u) p p'-std (dsq r p p')≤q.thrust*(ε*((std (q.δ d))*u))^2:=by
 let w:=ε*(std (q.δ d)*u)
 have l:=q.legalCurve90 wing r (tempo d ε*u) p p'
 have a:=heval_sub (HDist.measure wing.law) l (legalK (std (dsq r p p')))
 have b:=heval_mul (HDist.measure wing.law) (w^2) q.lv90
 have c:heval (HDist.measure wing.law) (fun _=>std (dsq r p p'))=std (dsq r p p'):=hexpect_const ..
 rw [c] at a
 unfold curve thrust hexpect
 rw [←a,mul_comm _ (w^2),←b]
 refine heval_mono _ (legalR₂ (·-·) l (legalK _)) (legalR₂ (·*·) (legalK _) q.lv90) ?_
 intro i
 rw [slant,tempo_bias,mul_left_comm ε]
 obtain ⟨j,f,k⟩:=exists_rep_hy (q.vaneFactor i*w)
 apply le_trans _ (show 2*(q.vaneFactor i*w)^2=w^2*(2*q.vaneFactor i^2) by ring).le
 apply (ple (ps (rep90 k r p p') (rep_std j _)) (pm (rep_std j (2:ℝ)) (pnp 2 k))).mpr
 exact Eventually.of_forall fun i=>still_shear r h h' (f i)
lemma curve_gentle (r) (u):
   q.thrust*(ε*((std (q.δ d))*u))^2-4*|ε*((std (q.δ d))*u)|^3≤
    q.curve wing r ((tempo d ε)*u) (y 0) (y 0):=by
 let w:=ε*(std (q.δ d)*u)
 have l:=q.legalCurve90 wing r (tempo d ε*u) (y 0) (y 0)
 have g:Legal (fun i=>w^2*(2*q.vaneFactor i^2)):=legalR₂ (·*·) (legalK _) q.lv90
 have a:=heval_sub (HDist.measure wing.law) g (legalK (4*|w|^3))
 have c:heval (HDist.measure wing.law) (fun _=>4*|w|^3)=4*|w|^3:=hexpect_const ..
 rw [c,heval_mul _ _ q.lv90] at a
 unfold curve thrust hexpect
 rw [mul_comm _ (w^2),←a]
 refine heval_mono _ (legalR₂ (·-·) g (legalK _)) l ?_
 intro i
 rw [slant,tempo_bias,mul_left_comm ε]
 obtain ⟨j,f,k⟩:=exists_rep_hy (q.vaneFactor i*w)
 apply le_trans _ (show 2*(q.vaneFactor i*w)^2-4*|q.vaneFactor i*w|^3≤_ from ?_)
 · rw [mul_pow (q.vaneFactor i),abs_mul (q.vaneFactor i),abs_of_nonneg (q.vane_bound i).1]
   have h:=pow_le_pow_left₀ (mul_nonneg (q.vane_bound i).1 (abs_nonneg w)) (mul_le_of_le_one_left (abs_nonneg w) (q.vane_bound i).2) 3
   linarith
 · apply (ple (ps (pm (rep_std j (2:ℝ)) (pnp 2 k)) (pm (rep_std j (4:ℝ)) (pnp 3 (pmax k (pn k))))) (rep90 k r (y 0) (y 0))).mpr
   exact Eventually.of_forall fun i=>(shear_origin r (f i)).1.trans_eq (dsq_comm r _ _)
lemma curve_paced (r) (pos:0< ε) {p p'} (h:Still p) (h' :Still p') (u):
  (q.curve wing r ((tempo d ε)*u) p p'-std (dsq r p p'))/ ε^2≤2*((std (q.δ d))*u)^2:=by
 apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
 refine (q.curve_vane d r h h' u).trans ?_
 linear_combination (ε*((std (q.δ d))*u))^2*q.thrust_bounds.2
lemma curve_gentle_eq (r) (h:Pace ε) {u} (m:Grow 2 (u) 1):
   E90 2 (q.curve wing r ((tempo d ε)*u) (y 0) (y 0)/ ε^2) (q.thrust*((std (q.δ d))*u)^2):=by
 have hi:=q.curve_vane d (ε:=ε) r still_y still_y u
 rw [dsq_self,std_zero,sub_zero] at hi
 have lo:=q.curve_gentle d (ε:=ε) r u
 let b:=std (q.δ d)*u
 have a:Grow 2 b 1:=by simpa only [one_mul] using (grow_std (q.δ d)).mul m
 have k:Grow 2 (4*|b|^3) 1:=by
   have l:Grow 2 |b| 1:=(Grow.of_abs_le (abs_abs _).le).trans a
   simpa only [one_pow,one_mul] using (HasSt.ofNat 4).bdd.mul (l.pow 3)
 apply Grow.trans_much (Grow.of_abs_le _) (Much.mul_bounded h.2.1 k)
 rw [abs_mul,abs_of_pos h.1] at lo
 rw [abs_of_nonneg (mul_nonneg h.1.le (by positivity)),abs_le]
 constructor
 · rw [le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_pos h.1)]
   dsimp [b];linarith
 · rw [sub_le_iff_le_add,div_le_iff₀ (sq_pos_of_pos h.1)]
   dsimp [b];nlinarith only [hi,mul_nonneg (pow_pos h.1 3).le (pow_nonneg (abs_nonneg (std (q.δ d)*u)) 3)]
end Strip
end
section
open ScaleSeq St SQ
variable {ε:Hy ℝ} (p:Pace ε) (q:Strip)
def overhead (z:Archive):=sts z.torque.K+1
lemma over_bounds (z:Archive):1≤overhead z∧z.torque.K≤ std (overhead z):=by
 have h:=z.torque.K_bounds
 have t:HasSt z.torque.K (sts z.torque.K):=has_sts h.2
 constructor
 · have h₁:=(HasSt.one.le t).mpr (AlmostLE.of_le h.1)
   unfold overhead
   linarith
 · apply le_of_not_gt
   intro e
   exact (t.lt (HasSt.of_std (overhead z))).mp (by unfold overhead;linarith)
    (AlmostLE.of_le e.le)
include p
lemma tax_cell (z:Archive):z.torque.tax (q.slot ε)≤ std (overhead z*q.blemish)*ε^2:=by
 rw [Fixture.tax,q.slot_self p.1,std_mul,mul_comm (ε^2),←mul_assoc]
 have h:(0:Hy ℝ)< std q.blemish:=std_strictMono q.blemish_pos
 gcongr;exact (over_bounds z).2
lemma token_ineq (z:Archive):
  z.torque.tax (q.slot ε)≤ std (overhead z*(q.blemish/q.vol))*((q.slot ε).mu*ε):=by
 rw [q.slot_mu p.1]
 refine (tax_cell p q z).trans_eq ?_
 have h:std q.vol≠0:=(show 0<std q.vol from std_strictMono q.vol_pos).ne'
 rw [std_mul,std_mul,std_div]
 field_simp
omit [PlaceAPI] in
lemma denomination:
  0<z.main.G.res (q.slot ε).mu∧0<z.main.G.res ε∧
  Grow (z.main.G.res ds.v) (z.main.G.res (q.slot ε).mu) 1∧Grow (z.main.G.res ds.v) 1 (z.main.G.res (q.slot ε).mu)∧
  Grow (z.main.G.res ds.v) (z.main.G.res ε) 1∧Grow (z.main.G.res ds.v) 1 (z.main.G.res ε):=by
 have e:ds≤z.main.G:=(up90 (by decide:30000≤1000000)).trans (gS_G z)
 have a {x} (h:0<x) (m:ds.Mod x) (i:ds.Mod x⁻¹):
   0<z.main.G.res x∧Grow (z.main.G.res ds.v) (z.main.G.res x) 1∧Grow (z.main.G.res ds.v) 1 (z.main.G.res x):=by
  have r:=Scale.res_inv (m.mono e) (C38.nz (i.mono e) h)
  have t:=C38.ip (m.mono e) (i.mono e) h
  have w:=D37.grow e (B35.resMod e i)
  rw [r] at t w
  exact ⟨inv_pos.mp t,D37.grow e (B35.resMod e m),by simpa only [inv_mul_cancel₀ (inv_pos.mp t).ne',one_mul] using w.mul (Grow.refl (z.main.G.res x))⟩
 have b:=p.site q
 have u:=a (q.slot ε).mu_pos (Slot.mu35 b.1) (by rw [Slot.mu,mul_inv];exact b.2.1.mul b.2.2)
 have v:=a p.1 (Grow.weaken (Much.grow p.2.1)) p.2.2
 exact ⟨u.1,v.1,u.2.1,u.2.2,v.2⟩
lemma token:
  z.main.G.res (z.torque.tax (q.slot ε))≤z.main.G.ofReal (overhead z*(q.blemish/q.vol))*((z.main.G.res (q.slot ε).mu)*(z.main.G.res ε)):=by
 have a:=(Slot.mu35 (p.site q).1).mono ((up90 (by decide:30000≤1000000)).trans (gS_G z))
 have b:=B35.unif (Much.grow p.2.1) z.main.G
 have c:=z.main.G.mod_std (overhead z*(q.blemish/q.vol))
 rw [←Scale.res_mul a b,←Scale.res_std,←Scale.res_mul c (a.mul b)]
 have r:=token_ineq p q z
 have k:=c.mul (a.mul b)
 exact B35.res (B35.down k (mul_nonneg (zero_le_one.trans z.torque.K_bounds.1) (q.slot ε).self_pos.le) r) k r
lemma cash_tax {x:z.main.G.R} {w:ℝ} (hw:0≤w)
  (h:(L90 (z.main.G.res ds.v) (x) (z.main.G.ofReal w*z.main.G.res (z.torque.tax (q.slot ε))))):
  Capped (x/(z.main.G.res (q.slot ε).mu)/(z.main.G.res ε)) (w*(overhead z*(q.blemish/q.vol))):=by
 let u:=overhead z*(q.blemish/q.vol)
 have t:(L90 (z.main.G.res ds.v) (x) (z.main.G.ofReal w*(z.main.G.ofReal u*((z.main.G.res (q.slot ε).mu)*(z.main.G.res ε))))):=
  AlmostLE.trans h (AlmostLE.of_le (mul_le_mul_of_nonneg_left (token (z:=z) p q)
   (by simpa only [cast_zero] using (cast_le z.main.G ..).mpr hw)))
 rw [←mul_assoc,←cast_mul] at t
 have m:=denomination (z:=z) p q
 have n:=(mul_pos m.1 m.2.1).ne'
 have k:=AlmostLE.mul_right_nonneg t (inv_nonneg.mpr (mul_pos m.1 m.2.1).le)
  (Grow.inv_bounded (by simpa only [one_mul] using m.2.2.2.1.mul m.2.2.2.2.2))
 rw [mul_inv_cancel_right₀ n,←div_eq_mul_inv,←div_div] at k
 change (L90 2 (x/(z.main.G.res (q.slot ε).mu)/(z.main.G.res ε)) (z.main.G.ofReal (w*u)))
 exact fun e=>k (Grow.weaken e)
end
section
open ScaleSeq St SQ
variable {ε:Hy ℝ} (p:Pace ε) (q:Strip)
namespace Cab
variable {F:Cab z} {G:Gear z.rankR}
include p in
omit [PlaceAPI] in
private lemma ep90 {g:Scale} (d:ds≤g) (e:g≤z.main.G):
  Grow (z.main.G.res g.v) (z.main.G.res ε)⁻¹ 1:=by
 have m:=p.2.2.mono d
 have j:=D37.grow e (B35.resMod e m)
 rwa [Scale.res_inv (B35.unif (Much.grow p.2.1) z.main.G) (C38.nz (m.mono e) p.1)] at j
include p in
lemma nd_land (b:Param) (A:(z.main.X (q.slot ε)).Flag) (a:A.box (20*ds.v)):
  E90 ((z.main.G.res ε)⁻¹) (A.nd (F.land (q.slot ε).mu b)^2) (A.nd (F.lamp (q.slot ε) (std b))^2):=by
 have d:ds≤gS:=up90 (by decide:30000≤1000000)
 have y:=F.land_lamp (Slot.good37 (p.site q) d) b
 have u:=nd_stable (X:=A) (gS_G z) (a.fits (cap90.mono d)) ((F.land_box _ _).fits (N36.mq (by decide:1100≤1000000)))
  (by rw [Flag.nd_self,Scale.R.val_zero];exact fun h=>one_ne_zero (Grow.eq_zero h)) y
 exact fun k=>u (Grow.change k (ep90 p d (gS_G z)))
lemma Flight.sled (f:F.Flight ε):
   Swept q wing G (z.main.G.res ε) ε (fun v=>(F.lamp (q.slot ε) (std (G.east v))).unitPt)
    (fun v=>(F.land (q.slot ε).mu (Param.y v)).unitPt) ((F.move (q.slot ε) ε (std (G.east 0)))).unitPt:=by
 have k:=f.swept q G
 refine { k with yt:=fun v=>AlmostEq.trans ?_ (k.yt v), xy:=fun v=>AlmostEq.trans ?_ (k.xy v) }
 · exact nd_land f.pace q _ _ ((F.move_box (q.slot ε) ε (ns_std _)).mono amp90)
 · rw [Arena.Pt.d_comm,Arena.Pt.d_comm _ (F.lamp (q.slot ε) (std (G.east v))).unitPt]
   exact nd_land f.pace q _ _ ((F.lamp_box (q.slot ε) (ns_std _)).mono amp90)
include p in
omit [PlaceAPI] in
lemma section_seg (A B:(z.main.X (q.slot ε)).Flag) (a:A.box (20*ds.v)) (b:B.box (20*ds.v))
   (t:z.main.G.R) (lo:0≤ t) (hi:t≤1):
   L90 ((z.main.G.res ε)⁻¹) ((sectionCost z (q.slot ε).mu) (A.seg B t.val)) ((1-t)*(sectionCost z (q.slot ε).mu) A+t*(sectionCost z (q.slot ε).mu) B):=by
 have d:ds≤z.main.h:=up90 (by decide:30000≤400000000)
 have m:=cap90.mono d
 have i:=(z.main.sec (q.slot ε).mu).dg_seg (a.fits m) (b.fits m)
   (u:=t.val) (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr lo) (by simpa only [Scale.R.val_one] using Scale.R.val_le.mpr hi)
 rw [Scale.res_val] at i
 unfold sectionCost
 rw [←mul_div_assoc,←mul_div_assoc,←add_div,mul_neg,mul_neg,←neg_add]
 rw [div_eq_mul_inv,div_eq_mul_inv]
 apply AlmostLE.mul_right_nonneg
 · intro k
   rw [neg_sub_neg] at k
   exact i (Grow.change k (ep90 p d z.main.on_G.2.1.le))
 · exact (inv_pos.mpr (denomination (z:=z) p q).1).le
 · rw [q.slot_mu p.1,Scale.res_mul (B35.unif (Much.grow p.2.1) _) (z.main.G.mod_std _),Scale.res_std,mul_inv]
   simpa only [one_mul] using (Grow.base_of_le (le_refl |(z.main.G.res ε)⁻¹|)).mul
    (Grow.weaken ((HasSt.ofReal z.main.G q.vol).inv q.vol_pos.ne').bdd)
lemma sled (f:F.Flight ε) (h:F.Hoard G G.v ε) (h₀:F.Hoard G 0 ε)
   (B:(z.main.X (q.slot ε)).Flag) (b:B.box (20*ds.v)):
   Capped ((((sectionCost z (q.slot ε).mu) (F.land (q.slot ε).mu (Param.y 0))+(z.main.G.ofReal G.m/2)*(F.land (q.slot ε).mu (Param.y 0)).nd (F.lamp (q.slot ε) (std (G.east 0)))^2)-
    ((sectionCost z (q.slot ε).mu) B+(z.main.G.ofReal G.m/2)*B.nd ((F.move (q.slot ε) ε (std (G.east 0))))^2))/(z.main.G.res ε)^2) (-(G.g*(q.hor/q.vol))):=by
 have u:=Slot.good37 (h.pace.site q) (show ds≤gS from up90 (by decide:30000≤1000000))
 have w:Regular (q.slot ε).mu:=⟨(q.slot ε).mu_pos,Slot.mu35 u.1,by rw [Slot.mu,mul_inv];exact u.2.1.mul u.2.2⟩
 refine Capped.refineScale (s:=(z.main.G.res ε)⁻¹) (pow_pos (denomination (z:=z) h.pace q).2.1 2)
   (by rw [←inv_pow];simpa only [one_pow] using (Grow.base_of_le (le_refl |(z.main.G.res ε)⁻¹|)).pow 2)
   ((f.sled q (G:=G)).net B.unitPt ((sectionCost z (q.slot ε).mu) B) ?_)
   (by rw [sub_eq_add_neg,sub_eq_add_neg];exact AlmostLE.add (AlmostLE.add (h₀.rich _ w) (.refl _)) (.refl _))
 rintro t ⟨lo,hi⟩
 have a:(F.land (q.slot ε).mu (Param.y G.v)).box (20*ds.v):=(F.land_box ..).mono amp90
 have c:=a.seg b t.val
 refine AlmostLE.trans (h.keep _ w _ c) (AlmostLE.add
   (AlmostLE.trans (section_seg h.pace q _ _ a b t lo hi)
    (AlmostLE.add (AlmostLE.mul_left_nonneg (h.rich _ w) (sub_nonneg.mpr hi) ?_) (.refl _))) ?_)
 · exact Grow.weaken (K36.rise (sub_nonneg.mpr hi) (sub_le_self _ lo))
 rw [show (F.land (q.slot ε).mu (Param.y G.v)).unitPt.seg B.unitPt t=((F.land (q.slot ε).mu (Param.y G.v)).seg B t.val).unitPt from
   by rw [Flag.unitPt_seg _ _ t.mod,Scale.res_val]]
 exact AlmostEq.le (AlmostEq.mul_left (nd_land h.pace q _ _ c)
   (Grow.weaken ((HasSt.ofReal z.main.G G.m).div (HasSt.ofNat 2) (by norm_num)).bdd))
end Cab
end
section
open ScaleSeq Param SQ Filter St
namespace Cab
variable {ε:Hy ℝ}
variable {F:Cab z}
set_option maxHeartbeats 900000 in
theorem Lit.hoard [Soundness] [PassagePlus] [Tight]
  (r:F.Lit) (G:Gear z.rankR) (v):
  ∀ᶠ ε in Slow,F.Hoard G v ε:=by
 obtain ⟨s,h⟩:=needle_exists
 have low:=Lit.margin G v r h
 have high:=F.rich v
 have rate:=F.global_rate G v
 filter_upwards [slow_pace,low,high,rate] with ε p floor rich tag
 refine ⟨p,rich,?_,tag⟩
 intro w hw B box
 have c:0≤ std (G.m/2):=std_le.mpr (by linarith [G.hm])
 have df:ds≤z.torque.f:=up90 (by decide:30000≤500001)
 obtain ⟨A,a,e⟩:=(F.dawn_ret (ns_std (G.east v))).moreau (s:=s)
  (Slot.good37 h.good (up90 (by decide:100000≤500001))) hw c (z.torque.f.mod_std _)
  (mul_nonneg (by norm_num) ds.v_pos.le) (cap90.mono df) box
 rw [Scale.res_std,cast_div,cast_ofNat] at e
 apply AlmostLE.trans (floor A a)
 have t:M90 (ds.v) (3*(20*ds.v)*z.torque.tax s/s.mu) 1:=by
  rw [Fixture.tax]
  intro l
  apply h.tiny
  have v:=l.mul (Grow.refl s.mu)
  rw [one_mul,div_mul_cancel₀ _ s.mu_pos.ne',←mul_assoc _ _ s.self] at v
  have m:ds.Mod 3:=Grow.weaken (HasSt.ofNat 3).bdd
  have b:ds.Mod (3*(20*ds.v)*z.torque.K):=(m.mul cap90).mul (Grow.weaken z.torque.K_bounds.2)
  have c:=Grow.mul b (Grow.refl s.self)
  rw [one_mul] at c
  exact Grow.trans v c
 have u (x y:z.main.G.R) (a:Hy ℝ) (n:M90 (ds.v) (a) 1)
   (b:L90 (z.main.G.res z.torque.f.v) (x) (y+z.main.G.res a)):
   L90 ((z.main.G.res ε)⁻¹) (x) (y):=by
  have g:=(torquePost z).fG
  have l:E90 ((z.main.G.res ε)⁻¹) (z.main.G.res a) 0:=by
   apply ((Foam.Matches.of_res _ a ((Scale.Mod.mono (Much.grow n) (df.trans g)))).iff_aeq (.zero _)
    ((Foam.Matches.of_res _ ε (B35.unif (Much.grow p.2.1) _)).inv (p.2.2.mono (df.trans g)))).mpr
   change M90 _ (a-0) 1
   rw [sub_zero];exact fun r=>n (Grow.change r p.2.2)
  refine AlmostLE.trans (fun r=>b (Grow.change r (ep90 p df g))) ?_
  simpa only [add_zero] using AlmostLE.add (AlmostLE.refl y) (AlmostEq.le l)
 exact u _ _ _ t e
variable {G:Gear z.rankR} {v:ℝ}
theorem Hoard.sectionFloor (h:F.Hoard G v ε):
  SectionFloor z ds ε (std G.m) (F.ret (std (G.east v))) (F.head (y v)):=by
 intro w hw B box
 let d:=(F.head (y v)).nd (F.head (G.east v))
 let e:=B.nd (F.land w (G.east v))
 have t:L90 ((z.main.G.res ε)⁻¹) (z.torque.height (F.head (y v))+z.main.G.ofReal G.m/2*d^2) (
    sectionCost z w B+z.main.G.ofReal G.m/2*e^2):=
  AlmostLE.trans (AlmostLE.trans (AlmostLE.add (h.rich _ (torquePost z).len) (AlmostLE.refl _)) (AlmostEq.le (AlmostEq.symm h.global)))
   (h.keep w hw B box)
 unfold Eng.prox
 rw [mul_div_right_comm,mul_div_right_comm]
 have dg:ds≤z.main.G:=(up90 (by decide:30000≤1000000)).trans (gS_G z)
 have k:=(Foam.Matches.ofReal z.main.G G.m).div (.ofNat _ 2)
  (Grow.inv_bounded (Grow.of_abs_le (by norm_num)))
 have r (x y:z.main.G.R):=(Foam.Matches.of_val _ x).add (k.mul ((Foam.Matches.of_val _ y).pow 2))
 have m:=((r _ d).iff_ale (r _ e) ((Foam.Matches.of_res _ ε (B35.unif (Much.grow h.pace.2.1) _)).inv (h.pace.2.2.mono dg))).mp t
 apply AlmostLE.of_le
 rw [add_comm _ (ε^3),←sub_le_iff_le_add]
 by_contra! l
 apply m
 refine ⟨3,?_⟩
 rw [abs_one]
 calc
  1=(ε⁻¹)^3*ε^3:=by rw [←mul_pow,inv_mul_cancel₀ h.pace.1.ne',one_pow]
  _≤_:=mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr h.pace.1).le ((le_abs_self _).trans (le_max_right _ _)) _)
   (l.le.trans ((le_max_left _ _).trans (le_abs_self _))) (pow_pos h.pace.1 _).le (by positivity)
end Cab
end
end RankCircuits.Assembly
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
section
namespace Layout
open ScaleSeq St SQ Eng
variable {I E:Type} (L:Layout I E) {ε:Hy ℝ}
variable (z) (p:Pace ε)
include p
lemma dot_cap (K:ℝ) (fee:1000*overhead z≤K) (j:L.d.Reg) (i):
  Capped (1000*((L.board z j ε)).blemish z.torque ε i)
   (L.d.pulse j*(K*(L.slot i).blemish)):=by
 apply AlmostLE.of_le
 change _≤ std (_*_)
 rw [Board.blemish,board_p,board_s,std_mul,mul_div_assoc,mul_left_comm]
 apply mul_le_mul_of_nonneg_left _ (std_le.mpr (L.d.pulse_range _).1.le)
 have e:=(div_le_iff₀ (sq_pos_of_pos p.1)).mpr (tax_cell p (L.slot i) z)
 apply (mul_le_mul_of_nonneg_left e (by norm_num)).trans
 apply (show (1000:Hy ℝ)*std (overhead z*(L.slot i).blemish)=std (1000*overhead z*(L.slot i).blemish) by simp only [std_mul,std_ofNat,mul_assoc]).le.trans
 exact std_le.mpr (mul_le_mul_of_nonneg_right fee (L.slot i).blemish_pos.le)
variable [Fintype I]
lemma dot_bill (K:ℝ) (fee:1000*overhead z≤K) (j:L.d.Reg):
  Capped (1000*((L.board z j ε)).j z.torque ε)
   (L.d.pulse j*(K*L.blemish)):=by
 rw [Board.j,blemish,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Capped.sum _ fun i _=>dot_cap z L p K fee j i
omit [PlaceAPI]
omit p in
private lemma hyper_sum {J:Type} (s:Finset J) (f:J→ℝ):
  std (∑i∈ s,f i)=∑ i∈ s,std (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw [Finset.sum_empty,Finset.sum_empty];rfl
 | insert i s h ih=>rw [Finset.sum_insert h,Finset.sum_insert h,std_add,ih]
lemma board_h (j:L.d.Run):
  ((L.board z j ε)).h ε=std (L.d.load j*L.moment (-1/2)):=by
 rw [Board.h,moment,Finset.mul_sum,hyper_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [board_p,board_s,Strip.slot_nu _ p.1,Strip.moment_minus,Recipe.pulse]
 have pos:=p.1
 simp only [std_mul,std_div,std_one,std_ofNat]
 field_simp
 ring
lemma board_v (j:L.d.Run):
  ((L.board z j ε)).v ε=std (L.d.load j*L.moment (1/2)):=by
 rw [Board.v,moment,Finset.mul_sum,hyper_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [board_p,board_s,Strip.slot_mu _ p.1,Strip.moment_plus,Recipe.pulse]
 have pos:=p.1
 simp only [std_mul,std_div,std_one,std_ofNat]
 field_simp
 ring
lemma echo_bill (K:ℝ) (big:3200≤K) (j:L.d.Run):
  Capped ((1+100*(4*L.blur z))*((L.board z j ε)).h ε*((L.board z j ε)).v ε)
   (L.d.load j^2*(L.cover+K*L.error z.E.θ)):=by
 apply AlmostLE.of_le
 change _≤ std (_*_)
 rw [board_h z L p,board_v z L p,blur]
 generalize z.E.θ=θ
 rw [show (1:Hy ℝ)=std (1:ℝ) from rfl,show (100:Hy ℝ)=std (100:ℝ) from (std_ofNat _).symm,
  show (4:Hy ℝ)=std (4:ℝ) from (std_ofNat _).symm,←std_mul,←std_mul,←std_add,←std_mul,←std_mul,std_le]
 have t:=L.error_nonneg θ
 unfold error cover at*
 linear_combination (L.d.load j^2)*(mul_le_mul_of_nonneg_right big t)
end Layout
end
section
open ScaleSeq Param Filter Ballet St
namespace Cab
variable {F:Cab z} {ε:Hy ℝ} (f:F.Flight ε)
variable (q:Strip) (d:Recipe)
abbrev lead (F:Cab z) (q:Strip) (d:Recipe) (ε:Hy ℝ) (p:Param) (u):=
 (F.stage ε (std p) (q.slot ε)).run (iconst _ (tempo d ε*u))
namespace Flight
omit [PlaceAPI] in
private lemma adjust {G:Scale} (gg:ds≤G) (h:Pace ε) (x:G.R) {k}
  (e:E90 ((G.res ε)⁻¹) (x^2) (G.res k)) (m:G.Mod k):
  E90 (ε⁻¹) ((G.res ε⁻¹*x).val^2) (k/ ε^2):=by
 have v (x:G.R):(x^2).val=x.val^2:=by rw [sq,sq];rfl
 rw [←v]
 rw [mul_pow,div_eq_mul_inv,mul_comm k,←inv_pow]
 have a:=h.2.2.mono gg
 have b:=B35.unif (Much.grow h.2.1) G
 have c:=Scale.res_inv b (C38.nz a h.1)
 have l:=Grow.base_of_le (le_refl |(G.res ε)⁻¹|)
 have u:=AlmostEq.mul_left e (show Grow ((G.res ε)⁻¹) (G.res ε⁻¹^2) 1 by rw [c];simpa only [one_pow] using l.pow 2)
 exact ((Foam.Matches.of_val _ _).iff_aeq (((Foam.Matches.of_res _ _ a).pow 2).mul (.of_res _ _ m))
  ((Foam.Matches.of_res _ _ b).inv a)).mp u
variable {p p' :Param} {u v:Hy ℝ}
omit [PlaceAPI] in
private lemma diff90 (a:Grow 2 u 1) (b:Grow 2 v 1):Grow 2 (u-v) 1:=by
 rw [sub_eq_add_neg]
 exact a.add ((Grow.of_abs_le (abs_neg _).le).trans b)
include f
lemma tempo_tiny (mu:Grow 2 (u) 1):M90 2 ((tempo d ε)*u) 1:=by
 unfold tempo
 rw [div_eq_mul_inv,←std_inv]
 exact Much.mul_bounded (Much.mul_bounded f.pace.2.1 (grow_std _)) mu
lemma lead_curve (hp:p.θ=0) (hp' :p'.θ=0) (mu:Grow 2 (u) 1) (mv:Grow 2 (v) 1):
  E90 (ε⁻¹) ((((F.lead q d ε) p u).nd ((F.lead q d ε) p' v)).val^2) (
    q.curve wing z.rankR ((tempo d ε)*(u-v)) p p'/ ε^2):=by
 have t:=Flight.pair q f p p' hp hp' (tempo_tiny f d mu) (tempo_tiny f d mv)
 rw [←mul_sub] at t
 have m:=q.curve_st wing (tempo_tiny f d (u:=u-v) (diff90 mu mv)) z.rankR p p'
 rw [lead,lead,F.run_scalar f.pace.eps,F.run_scalar f.pace.eps]
 rw [Flag.nd_def,Flag.unitPt_scale,Flag.unitPt_scale,Arena.Pt.d_smul,
  max_eq_left (C38.ip (B35.unif (Much.grow f.pace.2.1) _)
   (f.pace.2.2.mono ((up90 (by decide:30000≤1000000)).trans (gS_G z))) f.pace.1).le]
 exact adjust ((up90 (by decide:30000≤1000000)).trans (gS_G z)) f.pace _ t (B35.unif m.bdd _)
lemma lead_gentle (mu:Grow 2 (u) 1) (mv:Grow 2 (v) 1):
  E90 2 ((((F.lead q d ε) (y 0) u).nd ((F.lead q d ε) (y 0) v)).val^2) (
   q.thrust*(std (q.δ d)*(u-v))^2):=
 AlmostEq.trans (fun l=>lead_curve f q d (p:=y 0) (p':=y 0) rfl rfl mu mv (Grow.weaken l))
  (q.curve_gentle_eq d z.rankR f.pace (diff90 mu mv))
lemma lead_same (hp:Still p) (mu:Grow 2 (u) 1) (mv:Grow 2 (v) 1):
  L90 2 ((((F.lead q d ε) p u).nd ((F.lead q d ε) p v)).val^2) (2*(std (q.δ d)*(u-v))^2):=by
 have h:=q.curve_paced d z.rankR f.tone.pos hp hp (u-v)
 rw [dsq_self,std_zero,sub_zero] at h
 exact AlmostLE.trans (fun l=>AlmostEq.le (lead_curve f q d hp.1 hp.1 mu mv) (Grow.weaken l)) (AlmostLE.of_le h)
lemma lead_increment (hp:Still p) (hp' :Still p') (mu:Grow 2 (u) 1):
  Capped (((F.lead q d ε) p u).nd ((F.lead q d ε) p' (u+1))^2-((F.lead q d ε) p u).nd ((F.lead q d ε) p' u)^2)
   (2*(q.δ d)^2):=by
 have t:=lead_curve f q d hp.1 hp'.1 mu (mu.add (Grow.refl 1))
 have k:=lead_curve f q d hp.1 hp'.1 mu mu
 rw [sub_self,mul_zero,q.curve_zero] at k
 have e:=q.curve_paced d z.rankR f.tone.pos hp hp' (u-(u+1))
 rw [show 2*(std (q.δ d)*(u-(u+1)))^2=std (2*(q.δ d)^2) by rw [std_mul,std_ofNat,std_pow];ring] at e
 unfold Capped
 rw [sub_div] at e
 change L90 2 (_) (z.main.G.ofReal (2*(q.δ d)^2))
 apply ((Foam.Matches.sub ((Foam.Matches.of_val _ _).pow 2) ((Foam.Matches.of_val _ _).pow 2)).iff_ale (.ofReal _ _) (.ofNat _ 2)).mpr
 exact AlmostLE.trans (fun l=>AlmostEq.le (AlmostEq.sub t k) (Grow.weaken l)) (AlmostLE.of_le e)
omit [PlaceAPI] f in
private lemma root_le {x y:Hy ℝ} (h:L90 2 (x^2) (y^2)) (p:0≤y):
   L90 2 (x) (y):=by
 by_cases g:x≤y
 · exact AlmostLE.of_le g
 intro l
 apply h
 have a:=(l.pow 2)
 rw [one_pow,max_eq_left (sub_nonneg.mpr (le_of_not_ge g))] at a
 exact a.trans (K36.rise (sq_nonneg _) (le_max_of_le_left (by nlinarith [le_of_not_ge g])))
lemma lead_lip (hp:Still p) (mu:Grow 2 (u) 1) (mv:Grow 2 (v) 1)
  {K:ℝ} (hk:2≤K):
  L90 2 (((F.lead q d ε) p u).nd ((F.lead q d ε) p v)) (z.main.G.ofReal (K*(q.δ d))*z.main.G.res |u-v|):=by
 have h:L90 2 ((((F.lead q d ε) p u).nd ((F.lead q d ε) p v)).val) (std (K*(q.δ d))*|u-v|):=by
  refine root_le (AlmostLE.trans (lead_same f q d hp mu mv) (AlmostLE.of_le ?_)) ?_
  · rw [std_mul,mul_pow _ |u-v|,sq_abs,mul_pow (std K),mul_assoc,←mul_pow]
    have b:2≤ std K:=std_le.mpr hk
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · exact mul_nonneg (std_le.mpr (mul_nonneg (by linarith) (q.δ_pos d).le)) (abs_nonneg _)
 exact ((Foam.Matches.of_val _ _).iff_ale ((Foam.Matches.ofReal _ _).mul
  (.of_res _ _ (B35.unif (diff90 mu mv) _).abs)) (.ofNat _ 2)).mpr h
lemma lead_line:
  ∃A:ℝ,0≤A∧A≤2∧∀u v,Grow 2 (u) 1→Grow 2 (v) 1→
    E90 2 (((F.lead q d ε) (y 0) u).nd ((F.lead q d ε) (y 0) v)) (z.main.G.ofReal (A*(q.δ d))*z.main.G.res |u-v|):=by
 let A:=Real.sqrt (sts q.thrust)
 have b:=q.thrust_bounds
 have t:HasSt q.thrust (sts q.thrust):=has_sts
  ((Grow.of_abs_le (y:=2) (by rw [abs_of_nonneg b.1,abs_of_pos (by norm_num:(0:fixed ℝ)<2)];exact b.2)).trans
    (HasSt.ofNat 2).bdd)
 have i:0≤ sts q.thrust∧sts q.thrust≤2:=
  ⟨(HasSt.zero.le t).mpr (AlmostLE.of_le b.1),
    (t.le (HasSt.ofNat 2)).mpr (AlmostLE.of_le b.2)⟩
 have c:0≤A:=Real.sqrt_nonneg _
 have e:A^2=sts q.thrust:=Real.sq_sqrt i.1
 refine ⟨A,c,by nlinarith,?_⟩
 intro u v mu mv
 have w:E90 2 (q.thrust) (std (A^2)):=by rw [e];exact t
 have j:E90 2 ((((F.lead q d ε) (y 0) u).nd ((F.lead q d ε) (y 0) v)).val^2) ((std (A*(q.δ d))*|u-v|)^2):=by
  rw [show (std (A*(q.δ d))*|u-v|)^2=std (A^2)*(std (q.δ d)*(u-v))^2 by
    rw [std_mul,std_pow,mul_pow,sq_abs];ring]
  have l:Grow 2 (std (q.δ d)*(u-v)) 1:=by simpa only [one_mul] using (grow_std (q.δ d)).mul (diff90 mu mv)
  exact AlmostEq.trans (lead_gentle f q d mu mv) (AlmostEq.mul_right w (by simpa only [one_pow] using l.pow 2))
 apply ((Foam.Matches.of_val _ _).iff_aeq ((Foam.Matches.ofReal _ _).mul
  (.of_res _ _ (B35.unif (diff90 mu mv) _).abs)) (.ofNat _ 2)).mpr
 exact AlmostLE.antisymm (root_le (AlmostEq.le j) (mul_nonneg (std_le.mpr (mul_nonneg c (q.δ_pos d).le)) (abs_nonneg _)))
  (root_le (AlmostEq.le (AlmostEq.symm j)) (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (Flag.nd_nonneg ((F.lead q d ε) (y 0) u) ((F.lead q d ε) (y 0) v))))
end Flight
end Cab
end
section
open ScaleSeq Param SQ Eng Filter St
variable {s:Slot}
section
omit [PlaceAPI]
lemma fair_site {I} {Q:Board z.main I} {ε} (p:Pace ε) (f:Q.Fair ε)
  (i:I):(Q.s i).Good ds:=by
 have u:=(f.thickness i).2
 have k:=u.mul (Grow.refl (ε⁻¹*(Q.s i).t⁻¹))
 rw [show ε*(ε⁻¹*(Q.s i).t⁻¹)=(Q.s i).t⁻¹ by rw [←mul_assoc,mul_inv_cancel₀ p.1.ne',one_mul],
  show (Q.s i).t*(ε⁻¹*(Q.s i).t⁻¹)=ε⁻¹ by rw [mul_left_comm,mul_inv_cancel₀ (Q.s i).t_pos.ne',mul_one]] at k
 exact ⟨⟨Grow.weaken (f.freq i).1,Grow.weaken (Grow.inv_bounded (f.freq i).2),
  Grow.weaken ((f.thickness i).1.trans (Much.grow p.2.1))⟩,(Grow.weaken k).trans p.2.2,Grow.weaken (Grow.inv_bounded (f.broad i))⟩
set_option maxHeartbeats 700000 in
lemma clear_site (h:s.Good ds):ds.Tiny (HitSide.lo.error boot s):=by
 unfold HitSide.error
 change ds.Tiny (boot.ell/s.ell+_+_+_/boot.ell)
 have w:ds.Tiny strap:=B35.bigInv (fun k=>Q_gap (by decide:30000<50000) (Grow.change k (QS_cmp _).1))
 have r (n:ℕ):ds.Tiny (strap^(n+1)):=by rw [pow_succ'];exact w.mul_mod (w.mod.pow n)
 have a:=s.a_pos
 have z:0< strap:=inv_pos.mpr (Q_pos _)
 have i:0<hitRatio boot s:=div_pos a boot.a_pos
 have e:(hsqrt (hsqrt (hitRatio boot s)))^4=hitRatio boot s:=by
   rw [show 4=2*2 by decide,pow_mul,(trop_hsqrt _).2,max_eq_left (trop_hsqrt _).1,(trop_hsqrt _).2,max_eq_left i.le]
 rw [boot_spec.2.1,boot_spec.2.2]
 refine Scale.Tiny.add (Scale.Tiny.add (Scale.Tiny.add ?_ ?_) ?_) ?_
 · rw [div_eq_mul_inv];exact w.mul_mod h.2.2
 · rw [div_eq_mul_inv];exact (r 9).mul_mod h.2.1
 · rw [hitRatio,boot_spec.1,show s.t/(s.a/strap^16*strap^10)=strap^6*(s.t*s.a⁻¹) by field_simp]
   exact (r 5).mul_mod (h.1.2.2.mul h.1.2.1)
 · intro k
   have l:=Grow.pow k 4
   rw [one_pow,div_pow,inv_pow,e,hitRatio,boot_spec.1,show (s.a/strap^16)⁻¹/strap^4=strap^12*s.a⁻¹ by field_simp] at l
   exact (r 11).mul_mod h.1.2.1 l
lemma cross_site (h:s.Good ds):z.main.PoolCross boot s:=
 z.main.poolCross_of z.effective (Slot.good37 boot_good (up90 (by decide:50000≤200000000)))
  (Slot.good37 h (up90 (by decide:30000≤200000000))) (fun l=>clear_site h (Grow.weaken l)) (fun p e=>(z.main_primes p).mpr (by
  have m:=(B35.twoMod (QS 50000)).mul ((h.1.1.mono (up90 (by decide:30000≤50000))).mul boot_good.1.2.1)
  rw [←div_eq_mul_inv] at m
  exact e.num.2.trans ((le_abs_self _).trans ((Grow.change m (QS_cmp _).1).trans_much
   (Q_gap (by decide:50000<100000000))).abs_lt.le |>.trans (abs_of_pos (Q_pos _)).le)))
end
lemma y_energy [Passage] {o:Output z} (d:Dawn o) (h:s.Good ds):
  ds.Mod (z.torque.energy s (o.Y s)).val:=by
 have cut (t):ds.Mod ((z.torque.body s 0).d ((o.Y s).cut t)).val:=by
  have i:=d.base_mod (up90 (by decide:4400≤30000)) (up90 (by decide:30000≤30000000)) h t
  have e:=d.post_budget_eq (torquePost z) (Slot.good37 h (up90 (by decide:30000≤500001))) t
  rw [(torquePost z).base] at e
  exact B35.approx (Scale.Tiny.mono e (up90 (by decide:30000≤500001))) i
 have l:Legal (fun U=>(z.torque.body s 0).d U):=by
  refine legal_fun fun I _ u=>?_
  have a:=((Curve.Bundle.legal_d.app (legal_all (z.main.X s))).app (z.torque.body s 0).legal_hot).app (legal_all (z.torque.body s 0))
  exact ((a.map u).app (legal_auto z.torque.roof.fast I))
 have c:ds.Mod ((z.torque.body s 0).dg (o.Y s)).val:=
  ((d.boxY _).fits (N36.mq (by decide:1100≤30000))).mod_lift _ cut l
 unfold Setup.energy
 have g:ds≤z.main.G:=(up90 (by decide:30000≤1000000)).trans (gS_G z)
 have t:=((Foam.Matches.of_val _ ((z.torque.body s 0).dg (o.Y s))).neg).div
  (.of_res _ _ ((Slot.mu35 h.1).mono g)) ((Slot.miMu37 h).mono g)
 exact B35.approx (Scale.Tiny.mono t g) (by rw [div_eq_mul_inv];exact c.neg.mul (Slot.miMu37 h))
lemma global_cost {o:Output z} (d:Dawn o):
  ds.Mod (z.torque.height (o.K z.torque.len)).val:=by
 have l:=z.torque.height_nonneg (o.K z.torque.len)
 have g:ds≤z.main.G:=(up90 (by decide:30000≤1000000)).trans (gS_G z)
 exact B35.down (B35.resMod g (N36.mq (by decide:4300≤30000)))
  (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr l) (Scale.R.val_le.mpr (d.post_height (torquePost z)))
namespace Cab
variable [Soundness] {I:Type}
abbrev lamps (F:Cab z) (q:Param) (Q:Board z.main I):Q.Flags:=
 fun i=>F.lamp (Q.s i) (std q)
lemma alignment (F:Cab z) (q) {Q:Board z.main I} (h:∀ i,(Q.s i).Good ds):
  Q.Alignment z.torque ds boot (F.head q) (F.lamp boot (std q)) (F.lamps q Q):=by
 have b:=low90
 have d:=F.dawn_ret (ns_std q)
 unfold head land lamps lamp
 refine ⟨(d.boxK _).mono b,(d.boxY _).mono b,fun _=>(d.boxY _).mono b,
  d.portrait (Slot.good37 boot_good (up90 (by decide:50000≤500001))),fun i=>d.portrait (Slot.good37 (h i) (up90 (by decide:30000≤500001))),
  global_cost d,fun i=>y_energy d (h i),?_⟩
 intro i
 have e:=d.joint_nd₁ (Slot.good37 boot_good (up90 (by decide:50000≤1000000))) (Slot.good37 (h i) (up90 (by decide:30000≤1000000))) (cross_site (h i))
 have t:=((Foam.Matches.of_val _ _).iff_aeq (.zero _) (.of_res _ _ (gS_G z))).mp e
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at t
 rw [sub_zero] at t
 exact Scale.Tiny.mono t (up90 (by decide:30000≤1000000))
set_option maxHeartbeats 1050000 in
theorem Hoard.valid {F:Cab z} {G:Gear z.rankR} {v:ℝ} {ε b}
  (h:F.Hoard G v ε)
  {Q:Board z.main I} (fair:Q.Fair ε)
  (slow:0<b∧M90 2 1 (b)∧M90 2 (b*ε) 1):
  Q.Valid z.torque ds ε (std G.m) b boot
    (F.head (G.east v)) (F.head (y v))
    (F.lamp boot (std (G.east v))) (F.lamp boot (std (y v)))
    (F.lamps (G.east v) Q) (F.lamps (y v) Q) where
 weather:=⟨⟨bot_le.trans_lt (QS_strictMono (by decide:1<30000)),QS_strictMono (by decide:30000<500000)⟩,h.pace,by
  have t:1≤ std G.m:=std_le.mpr G.hm
  have e:=one_pos.trans_le t
  exact ⟨e,(HasSt.of_std G.m).bdd,Grow.of_abs_le (by rw [abs_one,abs_of_pos e];exact t)⟩,slow⟩
 anchor:=by
  refine ⟨Slot.good37 boot_good (up90 (by decide:50000≤500000)),⟨boot_small.1,?_⟩,boot_small.2.2,?_⟩
  · rw [boot_spec.2.1]
    exact K36.inv (show M90 ds.v 1 (ScaleSeq.Q 50000) from
     fun e=>Q_gap (by decide:30000<50000) (Grow.change e (QS_cmp 30000).1))
  · unfold Fixture.tax
    rw [div_eq_mul_inv,mul_comm z.torque.K]
    exact (boot_small.2.1.mul_mod (Grow.weaken z.torque.K_bounds.2)).mul_mod boot_small.2.2.mod
 fair:=fair
 clear i:=clear_site (fair_site h.pace fair i)
 cross i:=cross_site (fair_site h.pace fair i)
 first:=F.alignment _ (fair_site h.pace fair)
 second:=F.alignment _ (fair_site h.pace fair)
 prox:=h.sectionFloor.prox
end Cab
end
section
open ScaleSeq St SQ
variable {ε:Hy ℝ} (p:Pace ε) (q:Strip)
namespace Strip
section
omit [PlaceAPI]
def grip (ε:Hy ℝ):=ε*std q.store/12
include p
lemma grip_bounds:0<q.grip ε∧M90 2 (q.grip ε) 1:=by
 unfold grip
 rw [mul_div_assoc,←std_ofNat,←std_div]
 exact ⟨mul_pos p.1 (std_strictMono (div_pos q.store_pos (by norm_num))),Much.mul_bounded p.2.1 (grow_std _)⟩
lemma grip_pos:0<q.grip ε:=(q.grip_bounds p).1
lemma grip_mod:ds.Mod (q.grip ε):=Grow.weaken (Much.grow (q.grip_bounds p).2)
lemma grip_ratio:
  z.main.G.res (q.grip ε)/(z.main.G.res ε)=z.main.G.ofReal (q.store/12):=by
 rw [grip,mul_div_assoc,←std_ofNat,←std_div,Scale.res_mul (B35.unif (Much.grow p.2.1) _) (z.main.G.mod_std _),
  Scale.res_std,mul_div_cancel_left₀ _ (denomination (z:=z) p q).2.1.ne']
lemma grip_store:Capped (z.main.G.res (q.grip ε)/(z.main.G.res ε)) q.store:=by
 rw [q.grip_ratio p]
 exact (Capped.refl _).mono (by linarith [q.store_pos])
variable (d:Recipe)
def waste:=q.blemish/q.vol+Real.sqrt d.η/Real.sqrt q.s
omit p in
lemma waste_pos:0<q.waste d:=add_pos_of_pos_of_nonneg (div_pos q.blemish_pos q.vol_pos) (by positivity)
lemma charge_grip {P x:z.main.G.R} {C:ℝ} (c:0≤C)
   (b:Capped (P/(z.main.G.res (q.slot ε).mu)/(z.main.G.res ε)) (C*q.waste d))
   (h:L90 (z.main.G.res ds.v) (x) (z.main.G.res (q.grip ε)*P)):
   Capped (x/(z.main.G.res (q.slot ε).mu)/(z.main.G.res ε)^2) (C*q.loss d):=by
 have m:=denomination (z:=z) p q
 apply (b.scale (b:=q.store/12) (by nlinarith [q.store_pos])).settle
 · change L90 (_) (_) (z.main.G.ofReal (q.store/12)*_)
   rw [←q.grip_ratio p]
   have a:=AlmostLE.mul_right_nonneg h (div_nonneg (inv_nonneg.mpr m.1.le) (sq_nonneg (z.main.G.res ε)))
    (by rw [div_eq_mul_inv,←inv_pow];simpa only [one_pow,one_mul] using
     (Grow.inv_bounded m.2.2.2.1).mul ((Grow.inv_bounded m.2.2.2.2.2).pow 2))
   rw [show z.main.G.res (q.grip ε)/(z.main.G.res ε)*(P/(z.main.G.res (q.slot ε).mu)/(z.main.G.res ε))=
    z.main.G.res (q.grip ε)*P*(((z.main.G.res (q.slot ε).mu))⁻¹/(z.main.G.res ε)^2) by ring,
    show x/(z.main.G.res (q.slot ε).mu)/(z.main.G.res ε)^2=x*(((z.main.G.res (q.slot ε).mu))⁻¹/(z.main.G.res ε)^2) by ring]
   exact fun e=>a (Grow.weaken e)
 · rw [mul_left_comm]
   exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (div_le_self q.store_pos.le (by norm_num)) (q.waste_pos d).le).trans (q.loss_floor d)) c
end
variable (d:Recipe)
include p
lemma waste_tax:
  Capped ((2*z.main.G.res (z.torque.tax (q.slot ε)))/(z.main.G.res (q.slot ε).mu)/(z.main.G.res ε))
   (2*overhead z*q.waste d):=by
 apply (cash_tax p q (w:=2) (by norm_num) (by rw [cast_ofNat];exact AlmostLE.refl _)).mono
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (mul_nonneg zero_le_two (zero_le_one.trans (over_bounds z).1))
end Strip
end
section
open ScaleSeq St SQ Collision Ballet
variable {ε:Hy ℝ} (p:Pace ε) (d:Recipe) (q:Strip)
variable {G:Gear z.rankR}
section
omit [PlaceAPI]
variable {H:Scale} {κC:HX.Sig H} {C:HX H κC} {V:C.Obj}
lemma scale_cancel (X:V.Flag) {a b:Hy ℝ} {ma:H.Mod a} {mb:H.Mod b}
  (ap:0<a) (bp:0<b) (k:b*a=1):
  (X.scale a ma).scale b mb=X:=by
 apply HX.Obj.Flag.ext;intro t
 rw [Flag.cut_scale bp,Flag.cut_scale ap,div_div,k,div_one]
end
def rating (G:Gear z.rankR) {w:Slot} (X A:(z.main.X w).Flag):=
 z.torque.energy w A+z.main.G.ofReal G.m/2*A.nd X^2
def tally (G:Gear z.rankR) (ε:Hy ℝ) {w:Slot} (X Y A B:(z.main.X w).Flag):=
 (rating G X A-rating G Y B)/z.main.G.res ε^2
lemma rating_eq (G:Gear z.rankR) {w:Slot} (X A:(z.main.X w).Flag):
  (rating G X A).val=Eng.price z.torque (std G.m) w X A:=by
 unfold rating Eng.price
 rw [mul_div_right_comm]
 simp only [sq]
 rfl
include p
lemma tally_res (G:Gear z.rankR) {w:Slot} (X Y A B:(z.main.X w).Flag):
  z.main.G.res
   ((Eng.price z.torque (std G.m) w X A-Eng.price z.torque (std G.m) w Y B)/ε^2)=
   tally G ε X Y A B:=by
 have a:=B35.unif (Much.grow p.2.1) z.main.G
 have b:=p.2.2.mono ((up90 (by decide:30000≤1000000)).trans (gS_G z))
 rw [←rating_eq G,←rating_eq G,
  Scale.res_div ((rating G X A).mod.sub (rating G Y B).mod)
   (a.pow 2) (C38.nz (by rw [←inv_pow];exact b.pow 2) (pow_pos p.1 2)),
  Scale.res_pow a,
  Scale.res_sub (rating G X A).mod (rating G Y B).mod,Scale.res_val,Scale.res_val]
 rfl
lemma unit_cost (G:Gear z.rankR) (X A:(z.main.X (q.slot ε)).Flag) {m:z.main.G.Mod ε⁻¹}:
  Ballet.cost (z.torque.body (q.slot ε) 0) ε G.m (A.scale ε⁻¹ m) (X.scale ε⁻¹ m)=
   rating G X A/(z.main.G.res ε)^2:=by
 have e:=B35.unif (Much.grow p.2.1) z.main.G
 have pos:=C38.ip e m p.1
 rw [Ballet.cost,Ballet.fee,Curve.Bundle.height,Curve.Bundle.dg_scale,
  Flag.nd_def,Flag.unitPt_scale,Flag.unitPt_scale,Arena.Pt.d_smul,max_eq_left pos.le,
  Scale.res_inv e (C38.nz m p.1),
  z.main.volumeUnit_X (Slot.good37 (p.site q) (up90 (by decide:30000≤200000000))),cast_div,cast_ofNat,rating,Setup.energy,
  ←Flag.nd_def]
 ring
omit [PlaceAPI]
lemma close_scale {H:Scale} {κC:HX.Sig H} {C:HX H κC} {V:C.Obj} (g:ds≤H)
   {X Y:V.Flag} (m:H.Mod ε⁻¹):
   M90 2 ((X.scale ε⁻¹ m).nd (Y.scale ε⁻¹ m)) 1↔M90 2 ((X.nd Y).val) (ε):=by
 rw [Flag.nd_def,Flag.unitPt_scale,Flag.unitPt_scale,Arena.Pt.d_smul,
   max_eq_left (C38.ip (B35.unif (Much.grow p.2.1) H) m p.1).le,←Flag.nd_def,
   ((Foam.Matches.of_res H _ m).mul (.of_val _ _)).iff_much (.one _) (.ofNat _ 2) (fun k=>k (Grow.refl _))]
 constructor<;> intro h u<;>apply h
 · simpa only [mul_one,inv_mul_cancel₀ p.1.ne'] using (Grow.refl ε⁻¹).mul u
 · simpa only [mul_one,←mul_assoc,mul_inv_cancel₀ p.1.ne',one_mul] using (Grow.refl ε).mul u
end
section
open ScaleSeq St SQ
variable {ε:Hy ℝ} (p:Pace ε) (q:Strip)
open Collision Ballet
namespace Cab
variable (F:Cab z) (χ:Window.Color)
include p
lemma twist_pole:
  L90 (z.main.G.res ds.v) ((z.torque.body (q.slot ε) 0).pole (z.torque.body (q.slot ε) 0) (F.twist χ (q.slot ε)).hom+(z.torque.body (q.slot ε) 0).pole (z.torque.body (q.slot ε) 0) (F.twist χ (q.slot ε)).symm.hom) (12*((z.main.G.res (z.torque.tax (q.slot ε))))):=by
 rw [show (F.twist χ (q.slot ε)).symm=(F.twist χ (q.slot ε)) from inv_eq_of_mul_eq_one_right (F.twist_sq χ _)]
 have t:z.main.tax (q.slot ε)≤z.torque.tax (q.slot ε):=by
  rw [z.torque.tax_add];exact le_add_of_nonneg_right (mul_nonneg z.torque.extra_bounds.1 (q.slot ε).self_pos.le)
 have h:L90 (z.main.u.v) (((z.torque.body (q.slot ε) 0).pole (z.torque.body (q.slot ε) 0) (F.twist χ (q.slot ε)).hom).val) (6*z.torque.tax (q.slot ε)):=
  AlmostLE.trans (F.twist_bill z.torque (Slot.good37 (p.site q) (up90 (by decide:30000≤200000000))).1 χ).2
   (AlmostLE.of_le (mul_le_mul_of_nonneg_left t (by norm_num)))
 have u:=AlmostLE.add h h
 rw [←add_mul,show (6:Hy ℝ)+6=12 by norm_num] at u
 have dg:ds≤z.main.G:=(up90 (by decide:30000≤1000000)).trans (gS_G z)
 have k:=(z.main.G.mod_std (overhead z*(q.blemish/q.vol))).mul (((Slot.mu35 (p.site q).1).mono dg).mul (B35.unif (Much.grow p.2.1) z.main.G))
 have m:=B35.down k (mul_nonneg (zero_le_one.trans z.torque.K_bounds.1) (q.slot ε).self_pos.le) (token_ineq p q z)
 apply ((Foam.Matches.add (.of_val _ _) (.of_val _ _)).iff_ale
  ((Foam.Matches.ofNat _ 12).mul (.of_res _ _ m)) (.of_res _ _ dg)).mpr
 exact fun l=>u (Grow.change l (Scale.le_def.mp (show ds≤z.main.u from up90 (by decide:30000≤200000000))))
variable {R T X:(z.main.X (q.slot ε)).Flag} {w:ℝ}
lemma twist_penalty (r:R.Fits ds) (h:T.Nudged R (std w)) (hw:0<w):
  Capped ((Ballet.fee (z.torque.body (q.slot ε) 0) ε ((F.twist χ (q.slot ε))•T)-Ballet.fee (z.torque.body (q.slot ε) 0) ε ((F.twist χ (q.slot ε))•R))-
    (Ballet.fee (z.torque.body (q.slot ε) 0) ε T-Ballet.fee (z.torque.body (q.slot ε) 0) ε R))
   (w*12*(overhead z*(q.blemish/q.vol))):=by
 have ws:=std_strictMono hw
 have wi:0<z.main.G.ofReal w:=(cast_lt ..).mpr hw
 have b:=(z.torque.body (q.slot ε) 0).dg_relative (z.torque.body (q.slot ε) 0) (r.up (up90 (by decide:30000≤400000000))) h (F.twist χ (q.slot ε)) ws (z.main.h.mod_std _)
 rw [Scale.res_std] at b
 have unit:=z.main.volumeUnit_X (s:=(q.slot ε)) (Slot.good37 (p.site q) (up90 (by decide:30000≤200000000)))
 simp only [Ballet.fee,Curve.Bundle.height,unit,←sub_div,Flag.smul_eq]
 apply cash_tax p q (mul_pos hw (by norm_num)).le
 rw [cast_mul,cast_ofNat,mul_assoc]
 apply AlmostLE.trans _ (AlmostLE.mul_left_nonneg (twist_pole p q F χ) wi.le (Grow.weaken (HasSt.ofReal z.main.G w).bdd))
 have ne (x y:z.main.G.R):-x- -y=-(x-y):=by ring
 rw [ne,ne,ne]
 apply AlmostLE.trans (AlmostLE.of_le (neg_le_abs _))
 have dg:ds≤z.main.h:=up90 (by decide:30000≤400000000)
 have e:=z.main.on_G.2.1.le
 exact fun l=>b (Grow.change l (D37.grow e (B35.resMod e (show z.main.h.Mod ds.v from dg))))
omit p in
lemma twist_stable (r:R.Fits ds) (x:X.Fits ds)
  (inv:ds.Tiny (((F.twist χ (q.slot ε))•X).nd X).val):
  E90 (z.main.G.res ds.v) (((F.twist χ (q.slot ε))•R).nd X^2) (R.nd X^2):=by
 have r' :((F.twist χ (q.slot ε))•R).Fits ds:=r.map (F.twist χ (q.slot ε)).cutMap
 have x' :((F.twist χ (q.slot ε))•X).Fits ds:=x.map (F.twist χ (q.slot ε)).cutMap
 rw [show R.nd X=((F.twist χ (q.slot ε))•R).nd ((F.twist χ (q.slot ε))•X) from ((F.twist χ (q.slot ε)).nd_move ..).symm]
 exact AlmostEq.symm (nd_stable ((up90 (by decide:30000≤1000000)).trans (gS_G z)) r' x'
  (by rw [Flag.nd_self,Scale.R.val_zero];exact fun h=>one_ne_zero (Grow.eq_zero h)) inv)
set_option maxHeartbeats 900000 in
lemma twist_cost (r:R.Fits ds) (h:T.Nudged R (std w)) (hw:0<w)
  (x:X.Fits ds) (inv:ds.Tiny (((F.twist χ (q.slot ε))•X).nd X).val)
  (m:ℝ):
  Capped ((cost (z.torque.body (q.slot ε) 0) ε m ((F.twist χ (q.slot ε))•T) X-cost (z.torque.body (q.slot ε) 0) ε m ((F.twist χ (q.slot ε))•R) X)-
    (cost (z.torque.body (q.slot ε) 0) ε m T X-cost (z.torque.body (q.slot ε) 0) ε m R X))
   (w*12*(overhead z*(q.blemish/q.vol))):=by
 have t:=h.fits r (ds.mod_std _)
 have k:Grow (z.main.G.res ds.v) (z.main.G.ofReal (m/2)) 1:=Grow.weaken (HasSt.ofReal z.main.G _).bdd
 have a:=AlmostEq.mul_left (twist_stable q F χ r x inv) k
 have b:=AlmostEq.mul_left (twist_stable q F χ t x inv) k
 apply (twist_penalty p q F χ r h hw).down
 unfold cost
 rw [add_sub_add_comm,add_sub_add_comm (Ballet.fee _ ε T),add_sub_add_comm]
 have u:=AlmostEq.sub (AlmostEq.sub b a) (AlmostEq.refl (z.main.G.ofReal (m/2)*T.nd X^2-z.main.G.ofReal (m/2)*R.nd X^2))
 rw [sub_self] at u
 intro l
 refine AlmostLE.trans (AlmostLE.add (AlmostLE.refl _) (AlmostEq.le u)) ?_ (Grow.weaken l)
 exact AlmostLE.of_le (add_zero _).le
end Cab
end
end RankCircuits.Assembly
end OAI.NumberTheory
end
end
