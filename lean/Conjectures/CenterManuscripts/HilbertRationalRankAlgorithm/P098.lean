import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P097
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] {S:FinSum D} {s:S.menu} {X:(S.slot s).obj.Cut}
lemma Valid.paid_mask_le {B:S.tape.Hist}
    (h:S.Valid B) (hx:S.Mask s X) :
    S.paid S.view B s X ≤
      (B.map λm=>m.cost*s.val.rate*gap X (S.view s m.X)).sum:=by
  induction B with
  | nil=>simp
  | cons m B ih =>
    rw [S.paid_cons,add_comm,List.map_cons,List.sum_cons]
    exact add_le_add
      (h.tail.current.bite_le s h.fine.head.good hx.split hx.cal
        (λu=>(hx.inf (S.mask_guard s h.fine.head u)).cal)) (ih h.tail)
variable [FlagTheory.{1}] {p:Nat.Primes} (R:S.Dose p)
omit [TapeTheory] [FlagTheory] in
private lemma pair_gap {Y:Type*} [Flags Y] [CutTheory Y] [ScoreTheory Y]
  {g:Levels} {x:Y} (h:g.Supports x) (k:g.hi=0) (a:Obj Y) :
  -pair x (ind a) = ∑ i,g.jump i*gap a (cut x (g i.succ)):=by
 rw [h.pair_ind_eq]
 simp only [gap,mul_sub,Finset.sum_sub_distrib, <- Finset.sum_mul,g.sum_jump,k,inf_comm a]
 ring
lemma Dose.paid_bound (hx:S.Mask s X) :
  S.paid S.view R.hist s X <= s.val.rate *
   ∑ v,v.weight * -pair (push (S.realize s) (R.Q v)) (indic X):=by
 refine (R.valid.paid_mask_le hx).trans_eq ?_
 rw [Dose.hist,S.charges_eq,Levels.sum_rounds,Finset.mul_sum]
 refine Finset.sum_congr rfl λv _ => ?_
 have p:=(S.embed_realize s).toPush
 rw [indic,pair_gap ((R.supports v).push p) R.hi,Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl λi _ => ?_
 rw [p.cut_push]
 exact show (v.weight*R.g.jump i)*_*_=_ from by
  rw [mul_comm _ s.val.rate,mul_assoc,mul_assoc]
  rfl
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square NumberField Module
open OAI.NumberTheory.RankCircuits.Flow (Deck)
variable {L:Type} {k:Kit K}
abbrev Rod (K:Type) [Field K] [NumberField K] (L:Type):=L->𝓞 K
def Fits (k:Kit K) (w:ℝ) (a:Rod K L):Prop :=
 ∀ i, |(k.coord L a i:ℝ)| <= exp w
def Bounds (k:Kit K) (u v:ℝ) (a:Rod K L×Rod K L):Prop :=
 Fits k u a.1/\Fits k v a.2
variable {u v d:ℝ}
variable [Fintype L] [Grading P]
lemma zJ3 {f:α->Rod K L} (h:qdc k u f) (hu:0<=u) (x:Desk P α) :
  x.H f<=((((finrank ℚ K:ℝ))*Nat.card L))*(u+2):=by
 have hs:Tin.Small (k.coord L).toAddMonoidHom (exp u) (Deck.mk x.ctx 0 f):=by
  intro a m
  obtain ⟨_,rfl⟩:=m
  apply h
 have t:=hs.ent_le hu (k.coord L).injective
 rw [Deck.ent_mk] at t
 apply t.trans_eq
 simp [Arch,Embeddings.card,mul_comm]
end RankCircuits.Frost
namespace RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
open scoped Proof
omit t in
private lemma separation (S:Square D) {v u:AllVPlace D.K} (h:v≠u) (d:ℝ) :
   ∃ f:D.R,f.Good D.n/\f.Scalar ∧
    S.spot v.2 d*S.lowAct v.1 d f=S.spot v.2 d ∧
    S.spot u.2 d*S.lowAct u.1 d f=0:=by
 obtain ⟨p,v⟩:=v
 obtain ⟨q,u⟩:=u
 dsimp only
 by_cases e:p=q
 · subst q
   exact ⟨_,D.spotGood v d,D.spotScalar v d,S.spot_sq v d,
    S.spot_zero u (D.spotGood v d) (D.spotElse v d (by rintro rfl;exact h rfl))⟩
 · obtain ⟨f,hf,hsc,hv,hu⟩:=S.low_separate e d d
   exact ⟨f,hf,hsc,by rw [hv,mul_one],by rw [hu,mul_zero]⟩
variable [t.HasCharts] [t.Register] [t.Low] (B:t.Hist)
def obs (v:AllVPlace D.K):S.Observe where
 obj:=(t.base v).window (t.lat B v)
 e:=t.probe v (t.lat B v)
 pre:=t.probe_prefix v (t.lat B v)
 mod:=by
  intro f hf hsc a b hb
  rw [Obj.Hom.gc]
  intro x hx
  rw [mem_probe_ker] at hx
  rw [Obj.Hom.mem_comap,mem_probe_ker,t.put_send _ hf hb]
  exact t.zwK v hf hsc B hx
lemma qZN {v u} (h:v≠u) :
   (t.obs B v).Separates (t.obs B u):=by
 obtain ⟨d,hv,hu⟩:=(((t.base v).ev_down_le (t.lat B v)).and
   ((t.base u).ev_down_le (t.lat B u))).exists
 obtain ⟨f,hf,hsc,k,l⟩:=separation S h d
 refine Square.Observe.separates_scalar _ _ hf hsc (λa b hb => ?_) (λa b hb => ?_)
 · change (t.probe ..).comp _=t.probe ..
   apply Stage.Obj.Hom.ext;intro x
   rw [Obj.Hom.comp_apply,← t.trim_probe v hv,← t.trim_probe v hv,probe_base,probe_base]
   simp only [Obj.Hom.comp_apply]
   congr 1
   rw [win_eq_win,← Obj.Hom.comp_apply (S.low ..),S.low_send _ _ hf hb,Obj.Hom.comp_apply,
    <- Obj.Hom.mul_apply,k]
 · change (t.probe ..).comp _=0
   apply Stage.Obj.Hom.ext;intro x
   rw [Obj.Hom.comp_apply,← t.trim_probe u hu,probe_base]
   simp only [Obj.Hom.comp_apply,Obj.Hom.zero_apply]
   rw [← map_zero (Lat.trim (le_refl (t.base u)) hu)]
   congr 1
   rw [← Obj.Hom.mem_ker,win_ker,Obj.Hom.mem_ker,← Obj.Hom.comp_apply (S.low ..),
    S.low_send _ _ hf hb,Obj.Hom.comp_apply,← Obj.Hom.mul_apply,l,Obj.Hom.zero_apply]
lemma qZO (s w) :
    Square.Observe.tests (t.obs B) ⊥ s w=t.tests B w s:=by
  classical
  unfold tests
  induction s using Finset.induction_on with
  | empty=>rw [Square.Observe.tests_empty,Finset.inf_empty];rfl
  | insert _ _ _ ih =>
    rw [Square.Observe.tests_insert,Pi.inf_apply,ih,Finset.inf_insert]
    rfl
lemma qJg (v L) {X} (hX:t.Small X) :
  (⨆ w,(t.probe v L w).map (t.sat X w))=(t.red v X).cut (t.base v) L:=by
 obtain ⟨d,hd,h⟩:=((eventually_ge_atTop 0).and ((t.base v).ev_down_le L)).exists
 have k:(Lat.trim le_rfl h).map ((t.red v X).cut (t.base v) ((t.base v).down d)) =
   (t.red v X).cut (t.base v) L :=
  (t.red v X).rigid.cut_right _
 rw [← k,t.qry v hX.adm hd,t.read_sat _ _ hX,Low.digit,
  Obj.Hom.map_iSup,Obj.Hom.map_iSup]
 refine iSup_congr λw => ?_
 rw [← t.trim_probe v h,probe_base,Obj.Hom.comp_map,Obj.Hom.comp_map]
lemma qRd {X} (hX:t.Small X) (v) :
  len ((t.obs B v).image (t.sat X))=v.2.weight*t.loss B v X:=by
 change len (⨆ w,(t.probe v (t.lat B v) w).map (t.sat X w))=_
 rw [t.qJg v _ hX,loss,Sub.idx_of_le _ (t.lat_nonpos _ _)]
 exact (mul_div_cancel₀ _ v.2.weight_pos.ne').symm
lemma sec_growth' {X} (hX:t.Small X) :
   Tendsto (λw=>len (t.sec B X w) - w*len X) atTop (𝓝 (t.deg B X)):=by
 obtain ⟨s,hs⟩:=qAR (t.lat_eventually B)
 have k:=Square.Observe.tendsto_tests (t.obs B) (t.module_sat X) s
   (λ _ _ _ _=>t.qZN B) ⊥
 simp only [qZO,Pi.bot_apply,gap_eq,inf_bot_eq,Obj.Cut.len_bot,sub_zero,t.qRd B hX] at k
 rw [deg,finsum_eq_sum_of_support_subset _ (s:=s)]
 · refine ((t.tendsto_defect hX).neg.sub k).congr λw => ?_
   rw [sec,t.zAQ hs,inf_comm]
   unfold defect deficit
   ring
 · intro v hv
   by_contra h
   apply hv
   change v.2.weight*t.loss B v X=0
   rw [loss,hs v h,Sub.idx_self,mul_zero]
end RFS.Tape
namespace RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square NumberField Module
variable {L:Type}
open Sharp
def qwi (s:Stamp) (n:ℕ) (c g w diff:ℝ) :=
 s.m n*s.mu *
  (w+s.m n*(diff+c*log (2/s.ell))+c*g^6/s.ell)
def bill (s:Stamp) (n:ℕ) (g colors:ℝ) :=
 s.m n*s.ell+colors*s.m n*exp (-g)
structure Swatch (k:Kit K) (w:ℝ) (s:Stamp) (n:ℕ) (σ:(Gal(K/ℚ)))
  (b:Batch P K):Prop where
 mem (a i j):Tin.In w (k.b.repr (b.signal a i) j)
 tag (i):b.desk.Tagged (entry n s σ) (λa=>b.signal a i)
lemma zlm (k:Kit K) {w:ℝ} (hw:10<=w) :
  HR.rad K<=exp (k.surcharge+w):=by
 apply (HR.rad_bound k.b k.nonneg (λi σ=>k.arch_bound σ i)).trans
 rw [Kit.surcharge,add_assoc,add_comm _ (1+w),exp_add,exp_add _ k.cost,
  exp_log (Nat.cast_pos.mpr Module.finrank_pos),mul_assoc]
 exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1+w)]) (by positivity)
variable {c:ℝ} (pack:Packets P c) (k:Kit K) (s:Stamp) {n:ℕ}
variable {w g:ℝ}
include pack
lemma qXy (hn:0<s.m n) (hw:10<=w) (hg:1<=g) (σ:(Gal(K/ℚ))) :
  ∃ b:Batch P K,Swatch k w s n σ b ∧
   ((finrank ℚ K:ℝ))*w - bill s n g ((finrank ℚ K:ℝ))<=b.e ∧
   b.h<=qwi s n c g (k.surcharge+w) (discFactor (s.m n)*(rdLog K/2)):=by
 classical
 let e:=k.b.equivFun.toAddEquiv
 let cube:=Finset.univ.map (⟨Tin.embed e w,Tin.injective ..⟩ :
  (Arch K->Tin.X w) ↪ 𝓞 K)
 have good (a) (h:a∈cube):Tin.Box e w a:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h;exact Tin.box_embed e w i
 obtain ⟨b,color,mem,en,ht⟩:=pack.branch σ.toAlgHom.toRingHom _ s.b_le _ hn
  _ (zlm k hw) cube Finset.univ_nonempty.map
  (λa h=>k.size_fwd (λi=>(good a h i).abs.le)) _ hg
 refine ⟨b,⟨λa i=>good _ (mem a i),color⟩, ?_,ht⟩
 simp only [cube,Finset.card_map,Finset.card_univ,Fintype.card_fun,
  Arch,Embeddings.card,Tin.X] at en
 rw [Fintype.card_fin,Nat.cast_pow,log_pow] at en
 rw [bill, <- sub_sub]
 apply le_trans _ en
 gcongr
 exact Tin.log_side_lo w
lemma qeR (hn:0<s.m n) (hw:0<=w) (hg:1<=g) :
  ∃ b:Batch P K,(∀ σ,Swatch k w s n σ b) ∧
   ((finrank ℚ K:ℝ))*(w - bill s n g 1)<=b.e ∧
   b.h<=((finrank ℚ K:ℝ))*qwi s n c g w 0:=by
 let cube:=Finset.univ.map (⟨Tin.put,Tin.inj_put w⟩:Tin.X w ↪ ℤ)
 have good (a) (h:a∈cube):Tin.In w a:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h;exact Tin.in_put i
 obtain ⟨b,color,mem,en,ht⟩:=pack.allColors _ s.b_le _ hn k.b _ hw
  cube Finset.univ_nonempty.map (λa h=>(good a h).abs.le) _ hg
 refine ⟨b,λ _=>⟨λa i j=>good _ (mem a i j),color _⟩, ?_,
  by rw [qwi,zero_add, <- mul_assoc];exact ht⟩
 simp only [cube,Finset.card_map,Finset.card_univ,Tin.X,Fintype.card_fin] at en
 rw [bill,one_mul,← sub_sub]
 apply le_trans _ en
 gcongr
 exact Tin.log_side_lo w
omit pack
variable {k s} [PrismAPI] [IsGalois ℚ K]
lemma Swatch.copy {a b:Batch P K} {σ:(Gal(K/ℚ))} (h:Swatch k w s n σ a)
  (e:a.Copy b):Swatch k w s n σ b where
 mem x i j:=by
  obtain ⟨_,_,l⟩:=e.support x i
  rw [l]
  apply h.mem
 tag i:=by
  obtain ⟨j,l⟩:=e.carries i
  exact (hue P n s σ).carry (h.tag j) l
variable [Grading P] (L) [Fintype L] [Nonempty L]
omit [PrismAPI] [IsGalois ℚ K] in
lemma align {T:Type} [Fintype T] (a:T->Batch P K) :
  ∃ (I:Type) (_:Fintype I) (_:Nonempty I) (b:T->Batch.On P K (I×L)),
   ∀ t,(a t).Copy (b t).batch:=by
 classical
 let d (t:T):=Equiv.piSplitAt t (λt=>(a t).I)
 exact ⟨(∀ t,(a t).I),inferInstance,inferInstance,λt=>(a t).spread
  ((Equiv.prodCongr (d t) (Equiv.refl L)).trans (Equiv.prodAssoc ..)),
  λ _=>Batch.copy_spread ..⟩
omit [PrismAPI] [IsGalois ℚ K] [Grading P] in
lemma qhI {I:Type} [Fintype I] [Nonempty I] (b:Batch.On P K (I×L))
  (x:ℝ):x/Nat.card I=Nat.card L*(x/b.batch.N):=by
 change x/_=_*(x/Fintype.card (I×L))
 simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Nat.cast_mul]
 have:(0:ℝ)<Fintype.card L:=by positivity
 field_simp
variable (k s)
include pack
end RankCircuits.Frost
namespace RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
open scoped Proof
def Near (A B:t.Hist) (r:ℝ):Prop :=
 ∃ C,(∀ v,t.lat C v<=t.lat A v)/\(∀ v,t.lat C v<=t.lat B v) ∧
  (t.deg A ⊤ - t.deg C ⊤)+(t.deg B ⊤ - t.deg C ⊤)<=r
lemma near_self (A):t.Near A A 0 :=
 ⟨A,λ _=>le_rfl,λ _=>le_rfl,by simp⟩
variable {t}
lemma Near.mono {A B r} (h:t.Near A B r) {s} (le:r <= s):t.Near A B s:=by
 obtain ⟨C,a,b,k⟩:=h
 exact ⟨C,a,b,k.trans le⟩
variable (t) [t.HasCharts] [t.Register] [t.Low]
lemma zoG (X v):t.red v X<=t.red v ⊤ := by
 by_cases h:t.Adm X
 · exact t.red_mono' v h t.cheap_top'.adm le_top
 · rw [red,ite_eq_right h]
   exact bot_le
lemma sol_growth' (B):Tendsto (λw=>len (t.sol B w) - w) atTop (𝓝 (t.deg B ⊤)):=by
 simpa only [len_top,sec_top,mul_one] using t.sec_growth' B t.cheap_top'.small
lemma qvg {A B} (h:∀ v,t.lat A v<=t.lat B v) (w) :
  dist (t.sol A w) (t.sol B w)<=t.deg B ⊤ - t.deg A ⊤ := by
 apply ge_of_tendsto ((t.sol_growth' B).sub (t.sol_growth' A))
 filter_upwards [eventually_ge_atTop w] with s hs
 rw [← t.prefixClosed_sol' A hs, <- t.prefixClosed_sol' B hs,
  sub_sub_sub_cancel_right,← dist_rank_of_le (t.zAH h s)]
 exact Obj.Hom.dist_comap_le ..
variable {t}
lemma Near.sol {A B r} (h:t.Near A B r) (w) :
  dist (t.sol A w) (t.sol B w)<=r:=by
 obtain ⟨C,a,b,k⟩:=h
 exact (dist_triangle_left _ _ (t.sol C w)).trans
  ((add_le_add (t.qvg a w) (t.qvg b w)).trans k)
lemma Near.deg {A B r} (h:t.Near A B r) (X) :
  |t.deg A X - t.deg B X| <= r:=by
 obtain ⟨C,a,b,k⟩:=h
 have d:=add_le_add (t.deg_diff_mono a (t.zoG X)) (t.deg_diff_mono b (t.zoG X))
 exact abs_le.mpr (by constructor <;> linarith [t.deg_mono a X,t.deg_mono b X])
variable (t)
lemma deg_cons_top' {m:Move D.K t.Cut} (h:t.Adm m.X) (B) :
  t.deg (m :: B) ⊤ = t.deg B ⊤ - m.cost*(1 - len m.X):=by
 rw [t.deg_cons_rank (t.zoG ..),rank_red _ t.cheap_top'.adm,rank_red _ h,len_top]
lemma qMy {A B} (h:∀ v,t.lat A v<=t.lat B v)
  (m:Move D.K t.Cut) {X Y} (hX:t.Adm X) (hY:t.Adm Y) (le:X<=Y) (v) :
  t.lat ({m with X} :: A) v<=t.lat ({m with X:=Y} :: B) v:=by
 classical
 simp only [lat_cons]
 split
 · exact Sub.move_mono (t.red_mono' v hX hY le) _ (h v)
 · exact h v
variable {t}
lemma Near.cons {A B r} (h:t.Near A B r)
  (m:Move D.K t.Cut) {X Y} (hX:t.Adm X) (hY:t.Adm Y) :
  t.Near ({m with X} :: A) ({m with X:=Y} :: B) (m.cost*dist X Y+r):=by
 obtain ⟨C,a,b,k⟩:=h
 obtain ⟨x,hx,lx,-⟩:=t.read_seq hX
 obtain ⟨y,hy,ly,-⟩:=t.read_seq hY
 have had:t.Adm (X⊓Y) :=
  t.isClosed_adm.mem_of_tendsto ((continuous_inf.tendsto (X,Y)).comp (lx.prodMk_nhds ly))
   (Eventually.of_forall λn=>(t.small_inf' (hx n) (hy n)).adm)
 refine ⟨_,t.qMy a m had hX inf_le_left,t.qMy b m had hY inf_le_right,?_⟩
 rw [t.deg_cons_top' hX,t.deg_cons_top' had,t.deg_cons_top' hY,
  dist_eq_d1,d1,gap_eq,gap_eq,inf_comm Y X]
 unfold Move.cost
 dsimp only
 linarith
variable (t)
lemma qYM {B:t.Hist} (hB:B.On t.Adm) {δ} {f:t.Cut->t.Cut}
    (h:B.On (λX=>t.Adm (f X)/\dist (f X) X<δ)) :
    t.Near (B.instCut f) B (B.cost*δ):=by
  induction B with
  | nil=>simpa using t.near_self []
  | cons m B ih =>
    rw [History.instCut_cons,History.cost_cons,add_mul]
    exact ((ih hB.tail h.tail).cons m h.head.1 hB.head).mono
      (add_le_add (mul_le_mul_of_nonneg_left h.head.2.le m.cost_nonneg) le_rfl)
namespace Proof
scoped instance trend:t.Trend where
 sec_growth:=t.sec_growth'
 close_history {B} hB {ε} hε:=by
  have h:0<B.cost+1:=add_pos_of_nonneg_of_pos B.cost_nonneg zero_lt_one
  refine ⟨ε/(B.cost+1),div_pos hε h,λ _ hf => ?_⟩
  have k:B.cost*(ε/(B.cost+1))<ε:=by
   rw [← mul_div_assoc,div_lt_iff₀ h]
   linarith
  have n:=t.qYM hB hf
  exact ⟨λw=>(n.sol w).trans_lt k,λX=>(n.deg X).trans_lt k⟩
end Proof
end RFS.Tape
namespace RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square NumberField Module
variable {L:Type}
open Sharp
structure Wheel (P:Setup K S) (L:Type) where
 I:Type
 [finite:Fintype I]
 [nonempty:Nonempty I]
 α:Type
 x:Desk P α
 rods:α->I->Rod K L×Rod K L
 pads:α->I->(Gal(K/ℚ))->Rod K L
 inj:∀ a b,rods a=rods b->pads a=pads b->a=b
instance rinst70cd532d:rankInstanceType (@Wheel.finite) := @Wheel.finite
instance rinstc626d8fc:rankInstanceType (@Wheel.nonempty) := @Wheel.nonempty
def qwj (k:Kit K) (s:Stamp) (n:ℕ) (c g w:ℝ) :=
 qwi s n c g (k.surcharge+w) (discFactor (s.m n)*(rdLog K/2))
structure Wheel.Ready (r:Wheel P L) (k:Kit K) (s:Stamp) (n:ℕ)
  (c g u v w:ℝ):Prop where
 tag (i σ j):r.x.Tagged (entry n s σ) (λa=>r.pads a i σ j)
 pad (a i σ):Tin.Box (k.coord L) w (r.pads a i σ)
 bound (a i):Bounds k u v (r.rods a i)
 ent:((((finrank ℚ K:ℝ))*Nat.card L))*(u+v+(((finrank ℚ K:ℝ))*w - bill s n g ((finrank ℚ K:ℝ))))<=r.x.e/Nat.card r.I
 ht:r.x.ht/Nat.card r.I<=((((finrank ℚ K:ℝ))*Nat.card L))*qwj k s n c g w
variable [Grading P] (k:Kit K) {I:Type} [Fintype I] [Nonempty I]
 [Fintype L] [Nonempty L]
lemma zq6 (w:ℝ) :
  ∃ (α:Type) (x:Desk P α) (f:α->I->Rod K L),
   Function.Injective f/\(∀ a i,Fits k w (f a i)) ∧
   ((((finrank ℚ K:ℝ))*Nat.card L))*w<=x.e/Nat.card I/\x.ht<=0:=by
 obtain ⟨x,e,h⟩:=Grading.fresh (P:=P) (I->L×Arch K->Tin.X w)
 refine ⟨_,x,λa i=>Tin.embed (k.coord L) w (a i),
  λ _ _ eq=>funext λi=>Tin.injective _ _ (congrFun eq i),
  λa i j=>(Tin.box_embed _ w (a i) j).abs.le,?_,h.le⟩
 rw [e,Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,
  log_pow,log_pow,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Nat.card_pos).ne']
 simp only [Tin.X,Fintype.card_prod,Fintype.card_fin,Arch,Nat.card_eq_fintype_card,Embeddings.card,
  Nat.cast_mul]
 rw [mul_comm ((finrank ℚ K:ℝ))]
 exact mul_le_mul_of_nonneg_left (Tin.log_side_lo w) (by positivity)
end RankCircuits.Frost
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank
namespace Geo
open scoped Classical
open FW Housing
variable {p:Stage}
variable {v q r:Momentum p.e.d}
set_option maxRecDepth 4096 in
private lemma relax {c} (h:CellCone p.e c v p.e.guard):CellCone p.e c v :=
 ⟨h.r0,λi=>(h.tags i).trans (by
  apply mul_le_mul_of_nonneg_left _ h.r0
  (gcongr <;> linarith [p.valid.guard_pos,p.valid.eps_pos])),h.ball⟩
set_option maxRecDepth 4096 in
lemma zbq {f g:Step p} (ne:f.i≠g.i) (touch:f.t=g.s)
   {y w:Flash p} (same:w.1=y.1)
   (hy:y.Valid f) (hw:w.Valid g) {x z}
   (hx:qcx y.1 f.s x) (hz:qcx w.1 g.t z)
   (u:Celluloid p) (hu:On f.t u) (k:Phase p) {a:ℝ} (ha : |a| <= 1)
   (left:CellCone p.e ((p.stock.place x).withH a) v p.e.guard)
   (first:BrickCone p.e (flashBrick y) q)
   (second:BrickCone p.e (flashBrick w) r)
   (right:CellCone p.e ((p.stock.place z).withH a) (v+q+r) p.e.guard)
   (one:(v+q+r) none=1) :
   ∃ m,qcx y.1 f.t m/\m.node.tape=u/\m.node.phase=k ∧
     CellCone p.e ((p.stock.place m).withH a) (v+q):=by
 let cell (t:Slot p):=(p.stock.place t).withH a
 have ab:=Hue.inj.ne ne
 have yf:(flashBrick y).shift (flashBrick w).active=0:=by
   rw [hy.shift,hw.active,Hue.stripe,ite_eq_right ab.symm]
 have wf:(flashBrick w).shift (flashBrick y).active=0:=by
   rw [hw.shift,hy.active,Hue.stripe,ite_eq_right ab]
 have span (i):(cell z).tag i - (cell x).tag i =
     (flashBrick w).shift i+(flashBrick y).shift i:=by
   simp only [cell,Cell.withH_tag,hx.1.tag,hz.1.tag,hx.2,hz.2,hy.shift,hw.shift]
   split
   · subst i;simp
   rw [g.paint,←touch,f.paint,Pi.add_apply,Pi.add_apply]
   abel
 have gx:=p.fits.good p.valid ha x
 have gz:=p.fits.good p.valid ha z
 have bridge:Housing.Bridge p.e (cell x) (cell z) v q r (v+q+r) :=
   ⟨gx.tag_bdd,relax left,relax right,rfl,one⟩
 have sq:=first.ride p.valid y.good
 have sr:=second.ride p.valid w.good
 obtain ⟨p₁,p₂⟩:=pin_two p.valid bridge sq sr
   ⟨y.good.far_step p.valid,by rw [span,wf,zero_add],wf⟩
   ⟨w.good.far_step p.valid,by rw [span,yf,add_zero],yf⟩
 obtain ⟨vert,grid,hg⟩:=hw.back hz second p₂ right one
 let m:=stageSlot w.1 (Node.run g.s ⟨u,touch ▸ hu⟩ k grid)
 have mg:qcx w.1 g.s m:=⟨rfl,rfl⟩
 have mf:qcx y.1 f.t m:=by rw [←same,touch];exact mg
 refine ⟨m,mf,rfl,rfl,vert.le,λi => ?_,hg⟩
 rw [sub_zero,one_mul]
 by_cases e:i=(flashBrick y).active
 · rw [←e] at wf
   rw [← sub_eq_zero.mp ((hw.qIN mg hz a i).trans wf)]
   exact (sr.transferTag p.valid p₂.1 (by rw [one,sub_self,abs_zero];exact p.valid.eps_pos.le)
     right (.inr rfl) wf (gz.tag_bdd _)).le
 · rw [hy.active] at e
   have other:(flashBrick y).shift i=0:=by rw [hy.shift,Hue.stripe,ite_eq_right e]
   rw [sub_eq_zero.mp ((hy.qIN hx mf a i).trans other)]
   exact (sq.transferTag p.valid p₁.1 (sq.end_height₂ sr p.valid p₁.1 p₂.1 one)
     left (.inl rfl) other (gx.tag_bdd _)).le
end Geo
namespace Geo
open scoped Classical
open FW Housing
variable {p:Stage}
namespace Node
def change (x:Node p) (u:Celluloid p):Node p :=
 if h:On x.s u then run x.s ⟨u,h⟩ x.phase x.grid else x
@[simp] theorem s_change (x:Node p) (u):(x.change u).s=x.s:=by
 unfold change;split <;> rfl
@[simp] theorem ze7 (x:Node p) (u):(x.change u).phase=x.phase:=by
 unfold change;split <;> rfl
set_option maxRecDepth 4096 in
lemma tape_change (x:Node p) {u} (h:On x.s u):(x.change u).tape=u:=by
 rw [change,dite_eq_left h]
set_option maxRecDepth 4096 in
lemma change_back (x:Node p) (u):(x.change u).change x.tape=x:=by
 conv_lhs=>arg 1;unfold change
 split <;> rw [change,dite_eq_left x.on]
end Node
namespace Slot
def change (x:Slot p) (u:Celluloid p):Slot p :=
 Sum.elim Sum.inl (λv=>stageSlot v.1 (v.2.change u)) x
@[simp] theorem qjq (x:Slot p) (u):(x.change u).booth=x.booth:=by
  cases x with
  | inl=>rfl
  | inr v =>
    change (stageSlot v.1 (v.2.change u)).booth=_
    unfold Node.change
    split <;> rfl
@[simp] theorem s_change (x:Slot p) (u):(x.change u).node.s=x.node.s:=by
 cases x;exact rfl
 exact Node.s_change ..
@[simp] theorem ze5 (x:Slot p) (u):(x.change u).ph=x.ph:=by
 cases x;exact rfl
 exact Node.ze7 ..
@[simp] theorem qIo (x:Slot p) (u):(x.change u).house=x.house:=by
 cases x <;> rfl
@[simp] theorem zp8 (b:Batch p) s (x:Slot p) (u) :
    qcx b s (x.change u)↔qcx b s x:=by
  simp only [qcx,s_change]
  cases x with
  | inl=>rfl
  | inr v =>
    rcases v with ⟨_,_⟩
    simp [change,Batch.Owns,stageSlot,node]
set_option maxRecDepth 4096 in
lemma tape_change (x:Slot p) (hx:x.house=false) {u} (h:On x.node.s u) :
  (x.change u).tape=u:=by
 cases x
 · contradiction
 · exact Node.tape_change _ h
set_option maxRecDepth 4096 in
lemma change_back (x:Slot p) (u):(x.change u).change x.tape=x:=by
  cases x with
  | inl=>rfl
  | inr v=>exact congrArg (stageSlot v.1) (Node.change_back v.2 u)
end Slot
def band (i w k:ℕ):=i<=k/\k-i<w
set_option maxRecDepth 4096 in
lemma band_zero {w k}:band 0 w k↔k<w:=by simp [band]
def ribbon (s:Board p) (a:Block) (i w:ℕ):Scope p :=
 λx=>Seat (scene s) x/\band i w (a.read x.tape)
set_option maxRecDepth 4096 in
lemma zqA (f:Step p) s w :
  ribbon s f.a 0 w=Seat (f.clip s w):=by
 funext x
 simp [ribbon,band_zero,Seat,scene,and_assoc,Step.clip,Slot.tape]
def qa2 (s:Board p) (a:Block) (i w:ℕ) :=
 ∃ n pool,Cylinder s a n pool/\i+w<=n
namespace Band
variable {s:Board p} {a:Block} {i j w:ℕ} {x:Slot p}
def key (a:Block) (i j:ℕ) (x:Slot p):=j+(a.read x.tape - i)
def go (a:Block) (i j:ℕ) (x:Slot p) :=
 x.change (a.put (key a i j x) x.tape)
set_option maxRecDepth 4096 in
lemma goes (h:qa2 s a j w) (hx:ribbon s a i w x) :
   (go a i j x).tape=a.put (key a i j x) x.tape ∧
   a.read (go a i j x).tape=key a i j x:=by
 obtain ⟨n,pool,c,le⟩:=h
 have lt:key a i j x<n:=lt_of_lt_of_le (Nat.add_lt_add_left hx.2.2 _) le
 unfold go
 rw [x.tape_change hx.1.1]
 · exact ⟨rfl,a.read_put (lt.trans_le c.bound) _⟩
 · have e:x.node.s=s:=hx.1.2
   rw [e]
   exact c.put c (e ▸ x.node.on) lt
set_option maxRecDepth 4096 in
lemma maps (h:qa2 s a j w) (hx:ribbon s a i w x) :
  ribbon s a j w (go a i j x):=by
 refine ⟨by simpa [go,Seat,scene] using hx.1,?_⟩
 rw [(goes h hx).2]
 simpa [key,band] using hx.2.2
set_option maxRecDepth 4096 in
lemma back (h:qa2 s a j w) (hx:ribbon s a i w x) :
  go a j i (go a i j x)=x:=by
 have key':key a j i (go a i j x)=a.read x.tape:=by
  rw [key,(goes h hx).2,key,Nat.add_sub_cancel_left,Nat.add_sub_of_le hx.2.1]
 rw [go,key',(goes h hx).1,Block.put_put,Block.put_read]
 exact x.change_back _
end Band
variable {s:Board p} {a:Block} {i j w:ℕ}
def qAm (h:qa2 s a i w) (e:qa2 s a j w):Switch p where
  toFun:=Band.go a i j
  invFun:=Band.go a j i
  source:={x | ribbon s a i w x}
  target:={x | ribbon s a j w x}
  map_source' _ hx:=Band.maps e hx
  map_target' _ hx:=Band.maps h hx
  left_inv' _ hx:=Band.back e hx
  right_inv' _ hx:=Band.back h hx
  booth _:=Slot.qjq ..
set_option maxRecDepth 4096 in
lemma qgX {k:ℕ} (h:band (i*w) w k):k/w=i:=by
 obtain ⟨e,l⟩:=h
 have pos:0<w:=Nat.zero_le _ |>.trans_lt l
 conv_lhs=>rw [← Nat.add_sub_of_le e,mul_comm i,add_comm (w*i),Nat.add_mul_div_left _ _ pos]
 rw [mul_comm w,Nat.div_eq_of_lt l,zero_add]
set_option maxRecDepth 4096 in
lemma qgU (m:ℕ) (i:Fin m):i.val*w+w <= m*w:=by
 rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ i.isLt
end Geo
namespace Geo
open scoped Classical
open FW Housing
variable {p:Stage}
def Node.set (x:Node p) (k:Phase p):Node p :=
 Node.run x.s x.lane k x.grid
def Slot.set:Slot p->Phase p->Slot p
  | .inl (f,⟨x,i⟩),k=>hub f ⟨x.set k,i⟩
  | .inr (b,x),k=>stageSlot b (x.set k)
namespace Slot
@[simp] theorem qY9 (x:Slot p) (k):(x.set k).node=x.node.set k:=by cases x <;> rfl
@[simp] theorem ze6 (x:Slot p) (k):(x.set k).ph=k:=by cases x <;> rfl
@[simp] theorem zGc (x:Slot p) (k):(x.set k).tape=x.tape:=by cases x <;> rfl
@[simp] theorem qjr (x:Slot p) (k):(x.set k).booth=x.booth:=by cases x <;> rfl
@[simp] theorem qIp (x:Slot p) (k):(x.set k).house=x.house:=by cases x <;> rfl
@[simp] theorem zw7 (x:Slot p):x.set x.ph=x:=by cases x <;> rfl
@[simp] theorem set_set (x:Slot p) (k t):(x.set k).set t=x.set t:=by cases x <;> rfl
@[simp] theorem zbs (b:Batch p) (x:Slot p) (k):b.Owns (x.set k)↔b.Owns x:=by
  cases x with
  | inl=>exact iff_of_false (by intro h;cases h) (by intro h;cases h)
  | inr v =>
    rcases v with ⟨c,w⟩
    change (stageSlot c (w.set k)=stageSlot b (w.set k))↔stageSlot c w=stageSlot b w
    simp [stageSlot]
end Slot
set_option maxRecDepth 4096 in
lemma zp9 (b:Batch p) (s) (x:Slot p) (k) :
  qcx b s (x.set k)↔qcx b s x:=by
 simp only [qcx,Slot.zbs,Slot.qY9]
 rfl
def Slot.roll (x:Slot p) (a:ℤ):=x.set (spin a x.ph)
@[simp] theorem Slot.zLb (x:Slot p) (a):(x.roll a).roll (-a)=x:=by simp [roll]
@[simp] theorem Slot.unroll' (x:Slot p) (a):(x.roll (-a)).roll a=x:=by simp [roll]
set_option maxRecDepth 4096 in
lemma Slot.zra (x:Slot p) (a b):x.roll (a+b)=(Slot.roll x b).roll a:=by
 simp [roll,spin_add]
set_option maxRecDepth 4096 in
lemma zrn (p:Stage) (a):Function.Surjective (λx:Slot p=>x.roll a) :=
 λx=>⟨_,x.unroll' a⟩
def rotor (p:Stage) (a:ℤ):ChipScalar p :=
 λz x=>if z=x.roll a then twist a x.ph else 0
namespace rotor
variable (p:Stage) (a b:ℤ)
set_option maxRecDepth 4096 in
lemma hit (x):rotor p a (x.roll a) x=twist a x.ph:=ite_eq_left rfl
set_option maxRecDepth 4096 in
lemma qHY (x):rotor p a (x.roll a) x≠0:=by rw [hit];simp
set_option maxRecDepth 4096 in
lemma edge {z x}:rotor p a z x≠0↔z=x.roll a:=by simp [rotor]
set_option maxRecDepth 4096 in
lemma scalar:Scalar p.stock (rotor p a) where
 trit z x:=by unfold rotor;split <;> simp
 row {z x x'} h h':=by
  rw [edge] at h h'
  rw [←Slot.zLb x a,←Slot.zLb x' a, <-h, <-h']
 col h h':=by rw [edge] at h h';exact h.trans h'.symm
 color h:=by
  rw [edge] at h
  rw [h]
  exact color_of (Slot.qjr ..)
set_option maxRecDepth 4096 in
lemma zero:rotor p 0=p.stock.identity:=by
 funext z x
 simp [rotor,Stock.identity,Slot.roll]
set_option maxRecDepth 4096 in
lemma period:rotor p (2*p.half*a)=p.stock.identity:=by
 funext z x
 simp [rotor,Stock.identity,Slot.roll,spin_period]
set_option maxRecDepth 4096 in
lemma half:rotor p p.half = -p.stock.identity:=by
 funext z x
 simp [rotor,Stock.identity,Slot.roll,spin_half]
 split <;> simp
set_option maxRecDepth 4096 in
lemma add:rotor p (a+b)=p.stock.mul (rotor p a) (rotor p b):=by
 funext z x
 rw [(scalar p b).mul_right (qHY p b x),hit]
 simp [rotor,Slot.zra,twist_add,(show (Slot.roll x b).ph=_ from Slot.ze6 ..),ite_mul]
end rotor
namespace Recipe
variable (r:Recipe p) (f:Step p) (a:ℤ) {x z:Slot p} {y:Flash p}
set_option maxRecDepth 4096 in
private lemma zrd :
   Path f (x.roll a) y z↔Path f x y z:=by
 unfold Slot.roll
 constructor
 · rintro ⟨h,i,j,k⟩
   exact ⟨h,(zp9 ..).mp i,j,by simpa using k⟩
 · rintro ⟨h,i,j,k⟩
   exact ⟨h,(zp9 ..).mpr i,j,by simpa using k⟩
set_option maxRecDepth 4096 in
private lemma zrj :
   Path f x y (z.roll a)↔Path f x y z:=by
 unfold Slot.roll
 constructor
 · rintro ⟨h,i,j,k⟩
   exact ⟨h,i,(zp9 ..).mp j,by simpa using k⟩
 · rintro ⟨h,i,j,k⟩
   exact ⟨h,i,(zp9 ..).mpr j,by simpa using k⟩
def offset:Recipe p:=λv i j=>(r v i j).map (a + ·)
set_option maxRecDepth 4096 in
lemma pre :
    p.stock.pre (r.table f) (rotor p a)=(r.offset a).table f:=by
  funext z x v
  rw [(rotor.scalar p a).pre_apply (rotor.qHY p a x),rotor.hit]
  cases v with
  | inl=>simp
  | inr y =>
    simp only [inr,zrd]
    split
    · simp [jump,offset,Slot.roll,spin_turn]
    · simp
set_option maxRecDepth 4096 in
lemma post :
    p.stock.post (rotor p a) (r.table f)=(r.offset a).table f:=by
  funext z x v
  obtain ⟨w,rfl⟩:=zrn p a z
  rw [(rotor.scalar p a).post_apply (rotor.qHY p a w),rotor.hit]
  cases v with
  | inl=>simp
  | inr y =>
    simp only [inr,zrj]
    split
    · simp [jump,offset,Slot.roll,turn_spin]
    · simp
set_option maxRecDepth 4096 in
lemma lock :
  p.stock.pre (r.table f) (rotor p a)=p.stock.post (rotor p a) (r.table f):=by
 rw [pre,post]
def filter (P:Flash p->Prop):Recipe p :=
 λv i j=>if P v then r v i j else none
set_option maxRecDepth 4096 in
lemma zFT (P:Flash p->Prop) :
  (r.filter P).table f z x (.inr y)=if P y then r.table f z x (.inr y) else 0:=by
 by_cases h:P y <;> simp [inr,jump,filter,h]
set_option maxRecDepth 4096 in
lemma plus {P Q R:Flash p->Prop}
    (e:∀ v,R v↔P v\/Q v) (disj:∀ v,P v -> ¬ Q v) :
    (r.filter R).table f=(r.filter P).table f+(r.filter Q).table f:=by
  funext z x v
  cases v with
  | inl=>simp
  | inr y =>
    by_cases h:P y
    · simp [zFT,e,h,disj y h]
    · simp [zFT,e,h]
set_option maxRecDepth 4096 in
lemma full:r.filter (λ _=>True)=r:=by funext v i j;simp [filter]
set_option maxRecDepth 4096 in
lemma empty:(r.filter (λ _=>False)).table f=0:=by
 funext z x v
 cases v <;> simp [zFT]
def slice:=r.filter (λv=>v.step=f)
def tint (k:Step p->ℤ):Recipe p:=λv=>r.offset (k v.step) v
set_option maxRecDepth 4096 in
lemma zzN (k:Step p->ℤ) :
  (r.tint k).slice f=(r.slice f).offset (k f):=by
 funext v i j
 by_cases h:v.step=f <;> simp [slice,filter,tint,offset,h]
end Recipe
def Rotates (P:Scope p):=∀ (x:Slot p) a,P x->P (x.roll a)
set_option maxRecDepth 4096 in
lemma Rotates.sends {P:Scope p} (h:Rotates P) (a:ℤ) (z x:Slot p)
  (e:rotor p a z x≠0) (hx:P x):P z :=
 (rotor.edge .. |>.mp e) ▸ h x a hx
set_option maxRecDepth 4096 in
lemma rotates {X:Mask p} (h:∀ (x:Node p) k,X x->X (x.set k)) :
  Rotates (Seat X):=by
 rintro x a ⟨s,hx⟩
 simp [Seat,Slot.roll,s,h _ _ hx]
namespace Step
variable (f:Step p)
set_option maxRecDepth 4096 in
lemma zrK:Rotates (Seat f.input):=rotates λ _ _ h=>h
set_option maxRecDepth 4096 in
lemma zrL:Rotates (Seat f.output):=rotates λ _ _ h=>h
set_option maxRecDepth 4096 in
lemma zrJ:Rotates (Seat f.head):=rotates λ _ _ h=>h
end Step
set_option maxRecDepth 4096 in
lemma qcx.apart {b:Batch p} {s:Board p} {x z:Slot p}
    (hx:qcx b s x) (hz:qcx b s z) (ht:x.tape=z.tape)
    (hp:x.ph=z.ph) (ne:x≠z) :
    (p.stock.place x).box.Apart (p.stock.place z).box:=by
  rw [hx.1.booth,hz.1.booth]
  have nn:x.node≠z.node:=λe=>ne (by
    calc
      _=_:=hx.1
      _=stageSlot b z.node:=by rw [e]
      _=_:=Eq.symm hz.1)
  have ss:=hx.2.trans hz.2.symm
  unfold Slot.tape Slot.ph at *
  generalize x.node=u,z.node=v at *
  obtain ⟨sx,⟨tx,_⟩,px,gx⟩:=u
  obtain ⟨sz,⟨tz,_⟩,pz,gz⟩:=v
  change sx=sz at ss
  change tx=tz at ht
  change px=pz at hp
  subst sz tz pz
  apply Shape.booth_apart
  intro e;change gx=gz at e;subst gz;exact nn rfl
namespace Recipe
variable {r t:Recipe p} {f g f' g':Step p} {x m z:Slot p} {y w:Flash p}
structure Cross (f g:Step p) (x:Slot p) (y w:Flash p) (z:Slot p):Prop where
 yv:y.Valid f
 wv:w.Valid g
 same:w.1=y.1
 src:qcx y.1 f.s x
 dst:qcx w.1 g.t z
 link:f.a.Link g.a x.tape z.tape
set_option maxRecDepth 4096 in
lemma paths (touch:f.t=g.s) (co:f.a.Compat g.a) :
   Path f x y m/\Path g m w z ↔
    Cross f g x y w z/\qcx y.1 f.t m/\m.tape=f.a.mix x.tape z.tape:=by
 constructor
 · rintro ⟨a,b⟩
   have pair:=co.bridge.mp ⟨a.wipe,b.wipe⟩
   exact ⟨⟨a.valid,b.valid,b.src.1.unique a.dst.1,a.src,b.dst,pair.1⟩,a.dst,pair.2⟩
 · rintro ⟨c,hm,eq⟩
   have pair:=co.bridge.mpr ⟨c.link,eq⟩
   exact ⟨⟨c.yv,c.src,hm,pair.1⟩,c.wv,by rw [c.same,←touch];exact hm,c.dst,pair.2⟩
set_option maxRecDepth 4096 in
lemma Path.first (a:Path f x y m) (b:Path g m w z) (co:f.a.Compat g.a) (r:Recipe p) :
  r.table f m x (.inr y)=turn (r.jump f x y z) x.ph m.ph:=by
 rw [a.table,jump,co.read b.wipe];rfl
set_option maxRecDepth 4096 in
lemma Path.second (a:Path f x y m) (b:Path g m w z) (co:f.a.Compat g.a) (t:Recipe p) :
  t.table g z m (.inr w)=turn (t.jump g x w z) m.ph z.ph:=by
 rw [b.table,jump,←co.symm.read a.wipe];rfl
def tally (r t:Recipe p) (f g:Step p) (x:Slot p) (y w:Flash p) (z:Slot p) :=
 if Cross f g x y w z then turn (glue (r.jump f x y z) (t.jump g x w z)) x.ph z.ph else 0
set_option maxRecDepth 4096 in
lemma zMw (d:Diamond f g f' g') :
   Vote p.e p.stock (t.table g') (r.table f) z x (.inr w) (.inr y)
    (tally r t f g' x y w z):=by
 have co:f.a.Compat g'.a:=Step.same_a d.gid ▸ d.compat
 constructor
 · intro m hg hf
   have a:=path hf
   have b:=path hg
   have cross:=((paths d.west co).mp ⟨a,b⟩).1
   rw [a.first b co] at hf ⊢
   rw [a.second b co,turn_glue hf,tally,ite_eq_left cross]
 · intro m n ne hg hf hg' hf'
   have e:=(paths d.west co).mp ⟨path hf,path hg⟩
   have e':=(paths d.west co).mp ⟨path hf',path hg'⟩
   rw [(path hf).first (path hg) co] at hf
   rw [(path hf').first (path hg') co] at hf'
   exact e.2.1.apart e'.2.1 (e.2.2.trans e'.2.2.symm) (turn_single hf hf') ne
 · intro hc h hh v q s ax ay aw az one
   rw [tally] at hc
   split at hc
   case isFalse=>exact (hc rfl).elim
   rename_i c
   obtain ⟨k,hf,hg⟩:=turn_both hc
   have on:On f.t (f.a.mix x.tape z.tape) :=
    d.on_mix (c.src.2 ▸ x.node.on) (c.dst.2 ▸ z.node.on)
   obtain ⟨m,rm,tm,pm,pass⟩ :=
    zbq (FW.Compat.ne co) d.west c.same c.yv c.wv c.src c.dst _ on k hh ax ay aw az one
   obtain ⟨a,b⟩:=(paths d.west co).mpr ⟨c,rm,tm⟩
   refine ⟨m,?_,?_,pass⟩
   · rw [a.second b co,show m.ph=k from pm];exact hg
   · rw [a.first b co,show m.ph=k from pm];exact hf
set_option maxRecDepth 4096 in
lemma Cross.flip (c:Cross f g' x y w z) (d:Diamond f g f' g') :
  Cross g f' x w y z:=by
 refine ⟨Eq.trans c.wv d.gid,Eq.trans c.yv d.fid.symm,c.same.symm, ?_, ?_, ?_⟩
 · rw [←d.src,c.same];exact c.src
 · rw [←d.dst,←c.same];exact c.dst
 · rw [Step.same_a d.fid, <-d.compat.link, <-Step.same_a d.gid];exact c.link
set_option maxRecDepth 4096 in
lemma zF3 (d:Diamond f g f' g') :
  tally r t f g' x y w z=tally t r g f' x w y z:=by
 unfold tally
 rw [show Cross f g' x y w z↔Cross g f' x w y z from
  ⟨λc=>c.flip d,λc=>c.flip d.flip⟩]
 rw [glue_comm]
 simp only [jump,Step.same_a d.fid,Step.same_a d.gid]
set_option maxRecDepth 4096 in
private lemma zMs {u v:Label p}
  (h:∀ m,t.table g z m v≠0 -> r.table f m x u≠0->False) :
  Vote p.e p.stock (t.table g) (r.table f) z x v u 0 where
 agrees m a b:=(h m a b).elim
 apart m _ _ a b:=(h m a b).elim
 cover ne:=(ne rfl).elim
set_option maxRecDepth 4096 in
lemma square (r t:Recipe p) (d:Diamond f g f' g') :
  Square p.e p.stock (t.table g') (r.table f) (r.table f') (t.table g):=by
 rintro z x (w|w) (y|y)
 · exact ⟨0,zMs (by simp),zMs (by simp)⟩
 · exact ⟨0,zMs (by simp),zMs (by simp)⟩
 · exact ⟨0,zMs (by simp),zMs (by simp)⟩
 exact ⟨_,zMw d,by rw [zF3 d];exact zMw d.flip⟩
end Recipe
set_option maxRecDepth 4096 in
lemma Switch.natural (S T:Switch p) (g:Gates p)
   (src:∀ z x v,g z x v≠0->(S.src x↔T.src z))
   (dst:∀ z x v,g z x v≠0->(S.dst x↔T.dst z))
   (along:∀ z x v,S.src x->T.src z -> g (T.toFun z) (S.toFun x) v=g z x v) :
   p.stock.pre g S.op=p.stock.post T.op g:=by
 funext z x v
 rw [S.pre,T.post]
 split_ifs with hx hz hz
 · have e:=along _ x v hx (T.map_target' hz)
   rwa [T.right_inv' hz] at e
 · by_contra h
   exact hz ((dst _ _ _ h).mp (S.map_source' hx))
 · symm
   by_contra h
   exact hx ((src _ _ _ h).mpr (T.map_target' hz))
 · rfl
namespace Recipe
open Band
variable {f:Step p} {a:Block} {i j w:ℕ} {x z:Slot p} {y:Flash p}
set_option maxRecDepth 4096 in
private lemma advance (co:a.Compat f.a)
  (e:qa2 f.s a j w) (d:qa2 f.t a j w)
  (hx:ribbon f.s a i w x) (hz:ribbon f.t a i w z) (k:Path f x y z) :
  Path f (go a i j x) y (go a i j z) where
 valid:=k.valid
 src:=(Slot.zp8 ..).mpr k.src
 dst:=(Slot.zp8 ..).mpr k.dst
 wipe:=by
  have eq:key a i j x=key a i j z:=by rw [key,key,co.read k.wipe]
  rw [(goes e hx).1,(goes d hz).1,eq]
  unfold Block.wipe
  rw [co.symm.swap,co.symm.swap]
  exact congrArg _ k.wipe
set_option maxRecDepth 4096 in
private lemma share (co:a.Compat f.a)
  (r:Recipe p) (i w) {v} (h:r.table f z x v≠0) :
  ribbon f.s a i w x↔ribbon f.t a i w z:=by
 obtain ⟨_,rfl,k,-⟩:=edge h
 simp [ribbon,Seat,scene,k.src.1.false,k.dst.1.false,k.src.2,k.dst.2,co.read k.wipe]
set_option maxRecDepth 4096 in
lemma zdh (co:a.Compat f.a)
    (h:qa2 f.s a i w) (e:qa2 f.s a j w)
    (g:qa2 f.t a i w) (d:qa2 f.t a j w)
    (r:Recipe p) :
    p.stock.pre (r.table f) (qAm h e).op =
      p.stock.post (qAm g d).op (r.table f):=by
  apply Switch.natural _ _ _ (λ _ _ _=>share co r i w) (λ _ _ _=>share co r j w)
  rintro z x (_ | y) hx hz
  · rfl
  change ribbon f.s a i w x at hx
  change ribbon f.t a i w z at hz
  have eq:Path f (go a i j x) y (go a i j z)↔Path f x y z:=by
    refine ⟨λk => ?_,advance co e d hx hz⟩
    have b:=advance co h g (maps e hx) (maps d hz) k
    rwa [back e hx,back d hz] at b
  change r.table f (go a i j z) (go a i j x) (.inr y)=_
  simp only [inr,eq,jump,(goes e hx).1,(goes d hz).1,co.symm.apart]
  simp [go]
end Recipe
open Rise
namespace Step
variable (f:Step p)
def zFY:=f.r.I - f.r.good
def tail:=ribbon f.s f.a f.r.good f.zFY
set_option maxRecDepth 4096 in
lemma qY8 (x:Slot p) (hx:Seat (scene f.s) x) (h:¬ f.tail x):Seat f.head x:=by
 have lt:f.a.read x.tape<f.r.I :=
  f.source.lt ((show x.node.s=f.s from hx.2) ▸ x.node.on)
 refine ⟨hx.1,hx.2,show f.a.read x.tape<f.r.good from ?_⟩
 by_contra! ge
 exact h ⟨hx,ge,by unfold zFY;omega⟩
variable {j:Hue} (ne:f.i≠j)
include ne in
set_option maxRecDepth 4096 in
lemma zyP (k:ℕ) {u w:ℕ} (fit:u+w<=f.r.I) :
  qa2 (f.s.push j k) f.a u w:=by
 unfold a
 rw [←push_block f.s k ne]
 refine ⟨_,_,expose0 ((push_pending k ne).mpr f.active),?_⟩
 rw [f.s.push_off j k f.i ne]
 exact fit
def toss (ne:f.i≠j) (i:Fin p.pack) (k:ℕ):Switch p :=
 qAm (f.zyP ne k (u:=f.r.good) (w:=f.zFY) (by
  unfold zFY;have:=f.r.good_fit;omega))
  (f.zyP ne k ((qgU _ i).trans f.r.pack))
set_option maxRecDepth 4096 in
lemma zJj (i):(f.toss ne i 0).src=f.tail:=by
 change ribbon (f.s.push j 0) f.a f.r.good f.zFY=_
 rw [Board.push_zero];rfl
set_option maxRecDepth 4096 in
lemma zJh (i) (x) (h:(f.toss ne i 0).dst x):Seat (scene f.s) x:=by
 simpa only [Board.push_zero] using h.1
set_option maxRecDepth 4096 in
lemma zJk (i i') (x) (h:(f.toss ne i 0).dst x) (g:(f.toss ne i' 0).dst x) :
 i=i':=Fin.ext ((qgX h.2).symm.trans (qgX g.2))
set_option maxRecDepth 4096 in
private lemma parallel' {g:Step p} {a:Block} {u v w:ℕ} {s t:Board p}
  (co:a.Compat g.a) (es:g.s=s) (et:g.t=t)
  (h₁:qa2 s a u w) (h₂:qa2 s a v w)
  (h₃:qa2 t a u w) (h₄:qa2 t a v w)
  (r:Recipe p) :
  p.stock.pre (r.table g) (qAm h₁ h₂).op =
   p.stock.post (qAm h₃ h₄).op (r.table g):=by
 subst s t
 exact Recipe.zdh co ..
set_option maxRecDepth 4096 in
lemma zJi (i k) (g:Step p) (es:g.s=f.s.push j k) (ej:g.i=j)
  (r:Recipe p) :
  p.stock.pre (r.table g) (f.toss ne i k).op =
   p.stock.post (f.toss ne i (k+1)).op (r.table g):=by
 subst j
 have co:f.a.Compat g.a:=by
  have e:block g.s f.i=f.a:=(congrArg (block · f.i) es).trans (push_block f.s k ne)
  rw [←e]
  exact compat (es ▸ (push_pending k ne).mpr f.active) g.active ne
 have et:g.t=f.s.push g.i (k+1):=by rw [t,es,Board.push_add]
 unfold toss
 apply parallel' co es et
end Step
end Geo
namespace Geo
open scoped Classical
open FW Housing
variable {p:Stage}
def Step.zh0 (f:Step p) (x:Node p):=f.r.boosted (f.pass x.tape) (x.loc 1)
def Step.posZ (f:Step p) (x:Node p):=f.r.boosted (f.pass x.tape) (x.loc f.r.h)
def zh2 (y:Flash p):=y.step.ysignal y.tile y.qF7
set_option maxRecDepth 4096 in
lemma Step.zh1 (f:Step p) (x i) : |f.zh0 x i| <= 5 :=
 f.r.boosted_bound _ i ((x.loc_bound _ zero_lt_one).trans (by norm_num))
set_option maxRecDepth 4096 in
lemma Step.zh4 (f:Step p) (x i) : |f.posZ x i| <= 5 :=
 f.r.boosted_bound _ i ((x.loc_bound _ f.r.h_pos).trans (by linarith [f.r.h_rule.2]))
set_option maxRecDepth 4096 in
lemma zh3 (y:Flash p) (i) : |zh2 y i| <= 1:=y.step.ysignal_bound ..
variable {q r:Momentum p.e.d} {a:ℝ}
set_option maxRecDepth 4096 in
lemma qcx.strip {b:Batch p} {s:Board p} {x:Slot p}
  (hx:qcx b s x) (ha : |a| <= 1)
  (hq:CellCone p.e ((p.stock.place x).withH a) q)
  (ht : |q none - 1| <= p.e.eps) (i) {u w} (hw:s.total b.j=u*w) :
  |q (ball p i) - (s.level b.j+u*x.node.loc w i)| <= s.width b.j/2+1/p.e.M^2:=by
 obtain ⟨own,rfl⟩:=hx
 have g:=zEF (p.fits.good p.valid ha x) hq ht i
 rw [own.booth] at g
 change |q (ball p i) - (x.node.s.level b.j+u*Apex.knot w (x.node.grid i))| <= _
 rw [←knot_mul,←hw];exact g
set_option maxRecDepth 4096 in
lemma Recipe.Path.speed {f:Step p} {x z:Slot p} {y:Flash p} (h:Path f x y z)
   (e:y.step=f) (ha : |a| <= 1)
   (hx:CellCone p.e ((p.stock.place x).withH a) q)
   (hy:BrickCone p.e (flashBrick y) r)
   (hz:CellCone p.e ((p.stock.place z).withH a) (q+r))
   (one:(q+r) none=1) (i) :
   |f.zh0 x.node i - (f.posZ z.node i+zh2 y i)| <= p.e.s^2:=by
 let j:=y.1.j
 have pin:=pin_step p.valid (p.fits.good p.valid ha x) y.good hx hy hz one
   (h.valid.qIN h.src h.dst a _)
 have ex:=h.src.strip ha hx ((hy.ride p.valid y.good).end_height p.valid pin.1 one)
   i (mul_one _).symm
 have ez:=h.dst.strip ha hz (by rw [one,sub_self,abs_zero];exact p.valid.eps_pos.le)
   i ((f.total_h _).trans (mul_comm ..))
 rw [Pi.add_apply,f.level_hop] at ez
 have ey : |r (ball p i) - (f.hop j - f.s.total j*zh2 y i)| <= f.grain j/2+1/p.e.M^2:=by
   rw [←e]
   exact zEE y.good hy pin i
 have gap:f.s.width j/2+f.t.width j/2+f.grain j/2+3*(1/p.e.M^2) ≤
    f.s.total j*p.e.s^2  := by
   have fw (s:Board p):s.width j <= s.total j*p.e.s^3:=by
    rw [s.width_eq]
    rw [←mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (s.totalPos j).le
    have u:1/(s.gridN:ℝ)<=p.e.s^450:=by
     simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.s_rule.1 450)) (atlas s).fine
    exact u.trans (pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide))
   have t:f.t.total j<=f.s.total j:=by
    rw [f.total_h]
    exact mul_le_of_le_one_left (f.s.totalPos j).le f.r.h_rule.2
   have k:f.grain j<=f.s.total j*p.e.s^3:=by
    rw [f.grain_eq,←mul_one_div]
    have u:1/(p.grits:ℝ)<=p.e.s^100:=by
     simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.s_rule.1 100)) p.grits_rule.1
    exact mul_le_mul (mul_le_of_le_one_right (f.s.totalPos j).le f.r.span1)
     (u.trans (pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide)))
     (one_div_pos.mpr p.grits_pos).le (f.s.totalPos j).le
   have d:=(one_div_le_one_div_of_le p.scalePos (le_self_pow₀ p.zt0 (by decide:2≠0))).trans (f.grainLo j)
   have a:=mul_le_mul_of_nonneg_left (p.sPay (by norm_num:(5:ℝ)<=2^40) (by decide:2<3)) (f.s.totalPos j).le
   have b:=mul_le_mul_of_nonneg_right t (Layer.manyPow p 3)
   linarith only [a,b,d,fw f.s,fw f.t,k,(f.grainPos j)]
 unfold Step.zh0 Step.posZ Rise.boosted
 rw [show f.pass x.node.tape=f.pass z.node.tape from h.pass]
 rw [abs_le] at ex ey ez ⊢
 have pos:0<f.s.total j:=f.s.totalPos j
 constructor <;> apply (mul_le_mul_iff_right₀ pos).mp <;> linarith only [ex,ey,ez,gap]
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain Tally
abbrev divisor:=pool*dry
lemma m9 (G:Scale) [Deep G] {i:ℕ} (b:i<=510000000) :
  G.res ((Q i)⁻¹)=(G.res (Q i))⁻¹ :=
 Scale.res_inv (qDeep G b) (λe=>e (Grow.notSmall (qOne _)))
lemma zkJ (G:Scale) [Deep G] {i:ℕ} (b:i<=510000000) :
  ¬ Much (G.res (Q i)) (G.res (Q i))⁻¹ 1:=by
 have z:=zero_lt_one.trans_le (M6 G b)
 intro e
 have a:=e.mul_bounded (Grow.selfBound _)
 rw [inv_mul_cancel₀ z.ne'] at a
 exact a (.refl _)
lemma qCM (p:G.R):Grow p 4 1:=by
 rw [show (4:G.R)=2*2 by norm_num];exact (Grow.twoBound _).mulOne (.twoBound _)
lemma gW (G:Scale) [Deep G] {i:ℕ} (b:100 <= i) (m:i<=510000000:=by decide) :
    Grow (G.res (Q i)) (price G) 1:=by
  have k:Grow (G.res (Q i)).val (Q i) 1 :=
    ((Scale.res_approx (qDeep G m)).shrink (G.res (Q i)).mod).bounded (.selfBound _)
  have v:Grow (Q i) (Q 100) 1:=(Grow.of_nonneg_le (Q_pos 100).le (Q_strictMono.monotone b)).trans (Grow.selfBound _)
  have t:Grow (Q i) locPrice.v 1:=(QS_cmp 100).1.expand v
  exact liftGrow (p:=G.res (Q i)) (x:=locPrice.v) (t.expand k)
namespace Deck
def raw (d:Deck E) (s:Bit:=plus):=d.path spare spread s N
def probe (G:Scale) (t:(fixed ℝ)):Curve G where
  run x:=if t<=x then 1 else 0
  mono:=by intro x y h;dsimp;split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  mod:=by intros;split <;> (first | exact Grow.rfl | exact Grow.zero _)
  legal:=legal_fun λQ _ hx =>
    plot_ite (legal_truth.map (Lift.plot_map₂ (λa b:ℝ=>a<=b) (legal_auto t Q) hx))
      (legal_auto 1 Q) (legal_auto 0 Q)
variable {d:Deck E}
lemma First.trace (h:d.First) (p:d.Plays) :
   G.res (Q 1000)⁻¹<=(d.I1 spare plus).tr:=by
 let Z:=E.const 1 G.mod_one
 have z:mC Z:=by
   intro w
   have q := @Obj.Stage.Eval.const G κ C (E.V w) ((E.const 1 G.mod_one) w) ((E.const 1 G.mod_one) w)
    (Obj.stageOf ((E.const 1 G.mod_one) w) ((E.const 1 G.mod_one) w)) 1 G.mod_one
   refine Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.within_iff q 0 1)) ?_
   intros;simp
 have x:=p.zF5 spare (h.mean p _ _) (d.qk2) z
 have eq:(d.I1 spare plus).tr=(d.I1 spare plus).pair Z:=by
   refine Stat.same (Ray.stat_tr _) (Ray.stat_pair _ _) ?_
   intro w
   let A:=d.I1 spare plus w
   have a := @Obj.Stage.Eval.x G κ C (E.V w) A A (Obj.stageOf A A)
   have b := @Obj.Stage.Eval.const G κ C (E.V w) A A (Obj.stageOf A A) 1 G.mod_one
   refine Obj.Stage.finish _ (Obj.Stage.eq (Obj.Stage.Eval.tr a) (Obj.Stage.Eval.pair a b)) ?_
   intros;simp
 have k:2*G.res (Q 1000)⁻¹<=ravg (λi=>d.tap (ipair spare i) plus Z):=by
   refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (legal_fun λQ _ hi =>
    ((d.qQy.map ((legal_ipair.map (legal_auto spare Q)).app hi)).app (legal_auto plus Q)).app
      (legal_auto Z Q))) True.intro ?_
   intro i
   unfold Z
   rw [m9 G (by decide:1000<=510000000)]
   by_contra! e
   have gp:Much (price G) 1 (G.res (Q 1000)):=by
    have m:Grow (Q 100) (price G).val 1 :=
      ((Scale.res_approx (show G.Mod locPrice.v from
        (QS_strictMono.monotone (by decide:100<=510000000)).trans Deep.high)).shrink
        (qDeep G (by decide:100<=510000000))).grow (QS_cmp 100).1
    intro b
    exact Q_gap (by decide:100<1000)
      (((Scale.res_approx (qDeep G (by decide:1000<=510000000))).shrink
        (qDeep G (by decide:100<=510000000))).bounded (((RTrop.grow ..).mp b).expand m))
   have t:=((h.tail (ipair spare i)).shrink
    (gW G (by decide:100<=503500000))).tiny_by (qCM _)
   apply h.low (ipair spare i)
   refine ((gp.invTiny.tiny_by (Grow.twoBound _)).add t).of_bound (Ray.energy_nonneg _) ?_
   exact (d.zF9 _).trans (add_le_add e.le le_rfl)
 rw [eq]
 rw [m9 G (by decide:1000<=510000000)] at k ⊢
 by_contra! a
 apply zkJ G (by decide:1000<=510000000)
 have z:=zero_lt_one.trans_le (M6 G (by decide:1000<=510000000))
 have u:Much (jGoal G) (_ - _) 1:=x
 exact (u.shrink (N4 G (by decide:1000<=505000000))).of_bound
   (inv_pos.mpr z).le (by linarith only [k,a])
lemma First.upper (h:d.First) (p:d.Plays)
  {Z} (cal:d.bay.Cal Z) (z:mC Z) :
  (AlmostLE (MH G) ((d.I1 spare plus).pair Z) (G.res' (warm^2) NH*Z.tr)):=by
 have k:(AlmostLE (MH G) (ravg (λi=>d.tap (ipair spare i) plus Z)) (G.res' (warm^2) NH*Z.tr)):=by
  refine Sums.pointwise _ _ false (Sums.self _ _ (legal_fun λQ _ hi =>
   ((d.qQy.map ((legal_ipair.map (legal_auto spare Q)).app hi)).app (legal_auto plus Q)).app
    (legal_auto Z Q))) (Display.probability _ _ _ rfl) (Grow.refl (1:G.R)) ?_;intro i
  have k:=(h.warm_tail (ipair spare i)).tiny_by (qCM _)
  exact AlmostLE.relax k (mul_nonneg (by norm_num) (tI _ _)) (by linarith only [d.zF8 (ipair spare i) z])
 exact ((p.zF5 spare (h.mean p _ _) cal z).symm.shrink
  (N4 G (by decide:500000000<=505000000))).le.trans k
lemma First.qJV (h:d.First) (p:d.Plays)
    (t:(fixed ℝ)) (n:0<=divisor.val*t) (m:G.Mod (divisor.val*t)) :
    (AlmostLE (MH G) (G.res (Q 1000)⁻¹) (G.res' (divisor.val*t) m +
        G.res' (warm^2) NH*((d.raw plus).cut t).dim)) ∧
    (AlmostLE (MH G) (G.res' (divisor.val*t) m*((d.raw plus).cut t).dim) (G.res' (warm^2) NH*((d.raw plus).cut t).dim)):=by
  let X:=d.raw plus
  let Z:=X.bend (probe G t)
  have w:=d.zeb spare spread plus N
  have cal:d.bay.Cal Z:=by
    refine w.beam.fst.bendZ ?_ w.fst
    intro x;dsimp [probe];intros;split <;> (first | exact Grow.rfl | exact Grow.zero _)
  have z:mC Z:=by
    intro a;unfold Z;rw [Ray.bend_val];(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->0<=(probe G t).run x/\(probe G t).run x<=1 from (by have q1 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t));have q3:=Obj.Stage.Two.goal (Obj.Stage.Eval.within_iff q2 0 1);exact Obj.Stage.finish _ q3 q0))
    intros;dsimp [probe];split <;> (simp)
  have trace:Z.tr=(X.cut t).dim:=by
    unfold Z;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.tr (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod (probe G t).legal)=Obj.Sub.dim ((X.val w).cut t) from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),Obj.Flag.tr ((Ray.bend X (probe G t)).val w)=Obj.Sub.dim ((Ray.cut X t).val w)) q0;exact Stat.same (@Ray.stat_tr G κ C E (Ray.bend X (probe G t))) (@Cut.stat_dim G κ C E (Ray.cut X t)) q1));intro a;(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @Eq (NSA.Obj.El (fixed ℝ)) ((probe G t).run x) (@ite (NSA.Obj.El (fixed ℝ)) (t<=x) (Classical.propDecidable (t<=x)) 1 0) from (by have q1 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t));have q3:=Obj.Stage.eq (Obj.Stage.Eval.tr q2) (Obj.Stage.Mark.dim (Obj.Stage.Eval.cut q1 t));exact Obj.Stage.finish _ q3 q0))
    intros;dsimp [probe]
  have lo:(d.I1 spare plus).tr<=G.res' (divisor.val*t) m+(d.I1 spare plus).pair Z:=by
    change (divisor.on X).tr<=_+(divisor.on X).pair Z
    unfold Z;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.tr (Obj.Flag.rescore (X.val w) (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal)<=Scale.res' G (divisor.val*t) m*Obj.dim (E.V w)+Obj.Flag.pair (Obj.Flag.rescore (X.val w) (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal) (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod (probe G t).legal) from (by rename_i qi1;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),Obj.Flag.tr ((on divisor X).val w)<=Scale.res' G (divisor.val*t) m*Obj.dim (E.V w)+Obj.Flag.pair ((on divisor X).val w) ((Ray.bend X (probe G t)).val w)) q0;exact Stat.le (@Ray.stat_tr G κ C E (on divisor X)) (@Stat.add G κ C E _ _ _ _ (@stat_const G κ C E _) (@Ray.stat_pair G κ C E _ _)) q1));intro a;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve divisor G).run x<=divisor.val*t*1+(curve divisor G).run x*(probe G t).run x from (by rename_i qi1;have q1 := @Obj.Stage.dim G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a));have q2:=Obj.Stage.Val.mul_l q1 (Obj.Stage.scalar_rep _ m);have q3 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a));have q4:=Obj.Stage.Eval.rescore q3 _ (@Curve.mono G (curve divisor G)) (@Curve.mod G (curve divisor G)) (@Curve.legal G (curve divisor G));have q5:=Obj.Stage.Eval.rescore q3 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t));have q6:=Obj.Stage.le (Obj.Stage.Eval.tr q4) (Obj.Stage.Val.add q2 (Obj.Stage.Eval.pair q4 q5));exact Obj.Stage.finish _ q6 q0))
    intro x;intros;change divisor.val*x<=divisor.val*t*1+divisor.val*x*(if t<=x then 1 else 0)
    split
    · simp only [mul_one];linarith only [n]
    · simp only [mul_one,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge (by assumption)) divisor.nn
  have hi:G.res' (divisor.val*t) m*Z.tr<=(d.I1 spare plus).pair Z:=by
    change _<=(divisor.on X).pair Z
    unfold Z;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Scale.res' G (divisor.val*t) m*Obj.Flag.tr (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod (probe G t).legal)<=Obj.Flag.pair (Obj.Flag.rescore (X.val w) (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal) (Obj.Flag.rescore (X.val w) (probe G t).run (probe G t).mono (probe G t).mod (probe G t).legal) from (by rename_i qi1;have q1:=Stat.mul (@Ray.stat_tr G κ C E (Ray.bend X (probe G t))) (Scale.res' G (divisor.val*t) m);have q2 := @Ray.stat_pair G κ C E (on divisor X) (Ray.bend X (probe G t));have q3 := @id (∀ (w:NSA.Obj.El E.Ω),Scale.res' G (divisor.val*t) m*Obj.Flag.tr ((Ray.bend X (probe G t)).val w)<=Obj.Flag.pair ((on divisor X).val w) ((Ray.bend X (probe G t)).val w)) q0;exact Stat.le q1 q2 q3));intro a;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->divisor.val*t*(probe G t).run x<=(curve divisor G).run x*(probe G t).run x from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V a) (X.val a) (X.val a) (Obj.stageOf (X.val a) (X.val a));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (probe G t)) (@Curve.mod G (probe G t)) (@Curve.legal G (probe G t));have q3:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.tr q2) (Obj.Stage.scalar_rep _ m);have q4:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve divisor G)) (@Curve.mod G (curve divisor G)) (@Curve.legal G (curve divisor G));exact Obj.Stage.finish _ (Obj.Stage.le q3 (Obj.Stage.Eval.pair q4 q2)) q0))
    intro x;intros;change divisor.val*t*(if t<=x then 1 else 0)<=divisor.val*x*(if t<=x then 1 else 0)
    split
    · simp only [mul_one];exact mul_le_mul_of_nonneg_left (by assumption) divisor.nn
    · simp
  rw [←show Z.tr=((d.raw plus).cut t).dim from trace]
  have k:=h.upper p cal z
  exact ⟨(AlmostLE.of_le ((h.trace p).trans lo)).trans ((AlmostLE.refl _).add k),
    (AlmostLE.of_le hi).trans k⟩
lemma First.drop (h:d.First) (p:d.Plays)
  (a b:(fixed ℝ)) (al:0<=divisor.val*a)
  (au:divisor.val*a<=2*(Q 2000)⁻¹)
  (bl:catchMax<=divisor.val*b)
  (bu:divisor.val*b<=3*catchMax) :
  G.res catchMax⁻¹<((d.raw plus).cut a).dim - ((d.raw plus).cut b).dim:=by
 have ea:=qDeep G (by decide:2000<=510000000)
 have eb:=qDeep G (by decide:502000000<=510000000)
 have ec:=qDeep G (by decide:501000000<=510000000)
 have mb:G.Mod ((Q 2000)⁻¹):=Scale.mod_inv_of_nontiny (λe=>e (Grow.notSmall (qOne _)))
 have mg:G.Mod (2*(Q 2000)⁻¹):=Scale.Mod.mul (Grow.twoBound _) mb
 have ma:G.Mod (divisor.val*a):=Grow.boundedBy mg al au
 have bp:=(Q_pos 502000000).le.trans bl
 have three:G.Mod 3:=by
  rw [show (3:fixed ℝ)=2+1 by norm_num];exact Scale.Mod.add (.twoBound _) G.mod_one
 have mz:G.Mod (divisor.val*b):=Grow.boundedBy (three.mul eb) bp bu
 have l:=(h.qJV p a al ma).1
 have u:=(h.qJV p b bp mz).2
 have au':=(Scale.res_le_iff ma mg).mpr (AlmostLE.of_le au)
 rw [Scale.res_mul (Grow.twoBound _) mb,Scale.res_ofNat,m9 G (by decide:2000<=510000000)] at au'
 have al':=(Scale.res_le_iff G.mod_zero ma).mpr (AlmostLE.of_le al)
 rw [Scale.res_zero] at al'
 have bl':=(Scale.res_le_iff eb mz).mpr (AlmostLE.of_le bl)
 let y:=G.res warm
 let p₀:=G.res (Q 1000)
 have g₀:Grow (G.res warm) p₀ 1:=N4 G (by decide:1000<=501000000)
 have g₁:Grow (MH G) p₀ 1:=N4 G (by decide:1000<=500000000)
 have g₂:=l9 G (by decide:501000000<502000000)
 have sm:2*y^2<=G.res catchMax :=
  g₂.leftDrop ((Grow.twoBound _).mulOne ((Grow.selfBound _).powOne _))
   (zero_lt_one.trans_le (M6 G (by decide:502000000<=510000000)))
 unfold Scale.res' at l u
 rw [Scale.res_pow ec] at l u
 rw [m9 G (by decide:1000<=510000000)] at l
 let A:=((d.raw plus).cut a).dim
 let B:=((d.raw plus).cut b).dim
 have nb:0<=B:=Lab.Cut.dim_nonneg _
 have eb':Much p₀ (y^2*B) 1:=by
  have t:=u.shrink g₁
  unfold AlmostLE at t
  refine t.of_bound (mul_nonneg (sq_nonneg y) nb) (le_trans ?_ (le_max_left _ _))
  have x:=mul_le_mul_of_nonneg_right (sm.trans bl') nb
  change y^2*B<=G.res (divisor.val*b)*B - y^2*B
  linarith only [x]
 have ea':Much p₀ (G.res (divisor.val*a)) 1 :=
  (((l9 G (by decide:1000<2000)).invTiny.tiny_by (.twoBound _))).of_bound al' au'
 have t:=l.shrink g₁
 unfold AlmostLE at t
 rw [m9 G (by decide:502000000<=510000000)]
 by_contra! k
 have t':Much p₀ (y^2*(G.res catchMax)⁻¹) 1 :=
  (g₂.invTiny.tiny_by ((Grow.selfBound _).powOne 2)).shrink g₀
 apply zkJ G (by decide:1000<=510000000)
 refine (((t.add ea').add eb').add t').of_bound
  (inv_pos.mpr (zero_lt_one.trans_le (M6 G (by decide:1000<=510000000)))).le ?_
 have w:=mul_le_mul_of_nonneg_left k (sq_nonneg y)
 have u₀:=le_max_left (p₀⁻¹ - (G.res (divisor.val*a)+y^2*A)) 0
 change p₀⁻¹ <= max (p₀⁻¹ - (G.res (divisor.val*a)+y^2*A)) 0+G.res (divisor.val*a) +
  y^2*B+y^2*(G.res catchMax)⁻¹
 change y^2*(A-B)<=y^2*(G.res catchMax)⁻¹ at w
 linarith only [w,u₀]
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain Tally
structure Fuel where
 val:(fixed ℝ)
 pos:0<val
 high:accuracy.Mod val
 low:¬accuracy.Tiny val
lemma Fuel.mod (f:Fuel) (G:Scale) [Deep G]:G.Mod f.val:=f.high.mono (deepAim G)
def Fuel.constant (f:Fuel) (E:Lab C):E.Ray:=E.const f.val (f.mod G)
lemma XD:accuracy.Tiny δ⁻¹ :=
 (gapQ (by decide:503000000<503500000)).invTiny
lemma J5:0<δ:=Q_pos _
lemma Fw:accuracy.Mod catchMax:=progQ (by decide:502000000<=503000000)
lemma jN:0<divisor.val:=by
 change (0:fixed ℝ)<(N:fixed ℝ)⁻¹*(K^2)⁻¹
 exact mul_pos (inv_pos.mpr (Q_pos _)) (inv_pos.mpr (pow_pos (Q_pos _) _))
lemma qvt:accuracy.Tiny divisor.val:=by
 change Much accuracy.v ((N:fixed ℝ)⁻¹*(K^2)⁻¹) 1
 exact (gapQ (by decide:503000000<506000000)).invTiny.mul_bounded
   (Grow.invBound (Grow.notSmall (one_le_pow₀ (qOne _))))
lemma qvr:divisor.val<=(Q 2001)⁻¹:=by
 have h:=(gapQ (by decide:503000000<506000000)).leftDrop
   (progQ (by decide:2001<=503000000)) (Q_pos _)
 change (N:fixed ℝ)⁻¹*(K^2)⁻¹<=_
 refine le_trans (mul_le_of_le_one_right (inv_pos.mpr (Q_pos _)).le ?_) ?_
 · exact inv_le_one_of_one_le₀ (one_le_pow₀ (qOne _))
 · simpa only [one_div] using! one_div_le_one_div_of_le (Q_pos _) h
lemma qFW:(Q 2000)⁻¹<=catchMax :=
 (inv_le_one_of_one_le₀ (qOne _)).trans (qOne _)
lemma qFX:2*(Q 2001)⁻¹<=(Q 2000)⁻¹:=by
 have h:=(Q_gap (by decide:2000<2001)).leftDrop
   ((Grow.twoBound _).mulOne (Grow.selfBound _)) (Q_pos _)
 have p:=Q_pos 2000
 have q:=Q_pos 2001
 field_simp
 linarith only [h]
namespace Deck
structure Band (d:Deck E) where
 i:(fixed ℤ)
 j:(fixed ℤ)
 slice:Slice d.bay (d.raw plus) (d.raw (rev plus)) i j
 wide:(Grow (dGoal G) ((width (d.raw plus) i j)⁻¹) 1)
 fuel:Fuel
 center:fuel.val=divisor.val*i
 narrow:(AlmostEq accuracy.v (divisor.val*j) fuel.val)
private abbrev bins:=QN 503500000
def grid (n:(fixed ℕ)):(fixed ℤ) :=
 hfloor (((Q 2000)⁻¹+2*catchMax*(n/δ:(fixed ℝ)))/divisor.val)
lemma qO6:Legal grid:=by
 refine legal_fun λP _ hn => ?_
 have n:=Lift.plot_map (λk:ℕ=>(k:ℝ)) hn
 have x:=Lift.plot_map₂ (λa b:ℝ=>a/b) n (legal_auto δ P)
 have y:=Lift.plot_map₂ (λa b:ℝ=>a*b) (legal_auto (2*catchMax) P) x
 have z:=Lift.plot_map₂ (λa b:ℝ=>a+b) (legal_auto ((Q 2000)⁻¹) P) y
 have w:=Lift.plot_map₂ (λa b:ℝ=>a/b) z (legal_auto divisor.val P)
 exact Transfer.Prog.plot_read ((_:PUnit.{1})×ℝ) (λ _=>ℤ) (λρ => ⌊ρ.2⌋)
  (Transfer.Prog.plot_push PUnit.{1} (λ _=>ℝ) (legal_auto Transfer.Prog.empty P) w)
private lemma BJ (n) :
  divisor.val*grid n<=(Q 2000)⁻¹+2*catchMax*(n/δ:(fixed ℝ)) ∧
  (Q 2000)⁻¹+2*catchMax*(n/δ:(fixed ℝ))<divisor.val*grid n+divisor.val:=by
 have aux (x y:fixed ℝ) (p:0<y) :
   y*hfloor (x/y)<=x/\x<y*hfloor (x/y)+y:=by
  (revert p;refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ p)
  constructor
  · simpa [mul_comm] using (le_div_iff₀ p).mp (Int.floor_le (x/y))
  · simpa [add_mul,mul_add,mul_comm] using (div_lt_iff₀ p).mp (Int.lt_floor_add_one (x/y))
 exact aux _ _ jN
private lemma qF6 (n:(fixed ℕ)) :
  grid n<=grid (n+1) ∧
  (AlmostEq accuracy.v (divisor.val*grid (n+1)) (divisor.val*grid n)):=by
 have k:=BJ (n+1)
 rw [show ((n+1:(fixed ℕ)):(fixed ℝ))=(n:(fixed ℝ))+1 by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);simp,add_div,mul_add] at k
 have step:0<=2*catchMax*(1/δ) :=
  mul_nonneg (mul_nonneg (by norm_num) (Q_pos _).le) (one_div_nonneg.mpr J5.le)
 have mono:grid n<=grid (n+1):=by
  have aux (x y:fixed ℝ) (p:x<=y):hfloor x<=hfloor y:=by
   (revert p;refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ p)
   exact Int.floor_mono p
  unfold grid
  apply aux
  apply div_le_div_of_nonneg_right _ jN.le
  rw [hnatCast_add,hnatCast_one,add_div,mul_add];linarith only [step]
 refine ⟨mono,?_⟩
 have p:=mul_le_mul_of_nonneg_left ((hintCast_le (α:=ℝ)).mpr mono) jN.le
 have t:accuracy.Tiny (2*catchMax*(1/δ)):=by
  rw [one_div];exact XD.tiny_by ((Grow.twoBound _).mulOne Fw)
 exact (Much.add t qvt).of_bound (sub_nonneg.mpr p) (by linarith only [k,BJ n])
private lemma qFY (n):(Q 2001)⁻¹<=divisor.val*grid n:=by
 have p:=mul_nonneg (mul_nonneg (by norm_num:(0:fixed ℝ)<=2) (Q_pos 502000000).le)
   (div_nonneg (trop_hnatCast n) J5.le)
 linarith only [p,(BJ n).2,qvr,qFX]
variable {d:Deck E}
private lemma qF1 (h:d.First) (p:d.Plays) :
   G.res catchMax⁻¹<((d.raw plus).cut (grid 0)).dim - ((d.raw plus).cut (grid bins)).dim:=by
 have k:=BJ bins
 rw [show (bins:(fixed ℝ))=δ from rfl,div_self J5.ne',mul_one] at k
 apply h.drop p
 · exact (inv_pos.mpr (Q_pos _)).le.trans (qFY 0)
 · have a:=(BJ 0).1;rw [hnatCast_zero,zero_div,mul_zero,add_zero] at a
   linarith only [a,inv_pos.mpr (Q_pos 2000)]
 · linarith only [k.2,qvr,qFX,inv_pos.mpr (Q_pos 2000),Q_pos 502000000]
 · linarith only [k.1,qFW]
private lemma qF0 (n) (lt:n<bins)
  (gap:G.res (δ^2)⁻¹<width (d.raw plus) (grid n) (grid (n+1))) :
  Nonempty (Band d):=by
 obtain ⟨le,narrow⟩:=qF6 n
 have b:(Q 2001)⁻¹<=divisor.val*grid n/\divisor.val*grid n<=3*catchMax:=by
  constructor
  · exact qFY n
  · have:2*catchMax*((n:(fixed ℝ))/δ)<=2*catchMax :=
     mul_le_of_le_one_right (mul_nonneg (by norm_num) (Q_pos _).le)
       ((div_le_one J5).mpr ((hnatCast_le (α:=ℝ)).mpr lt.le))
    linarith only [this,(BJ n).1,qFW]
 have y:=qDeep G (by decide:503500000<=510000000)
 rw [Scale.res_inv (y.pow 2) (λe=>e (Grow.notSmall (one_le_pow₀ (qOne _)))),Scale.res_pow y] at gap
 have z:=zero_lt_one.trans_le (M6 G (by decide:503500000<=510000000))
 have pos:=inv_pos.mpr (pow_pos z 2)
 have r:Grow (dGoal G) (width (d.raw plus) (grid n) (grid (n+1)))⁻¹ 1:=by
  have e:=one_div_le_one_div_of_le pos gap.le
  rw [one_div,one_div,inv_inv] at e
  exact ((Grow.selfBound _).powOne 2).boundedBy (inv_pos.mpr (pos.trans gap)).le e
 have p₀:=(inv_pos.mpr (Q_pos 2001)).le.trans b.1
 have q:accuracy.Mod (3*catchMax) :=
  (show accuracy.Mod 3 by rw [show (3:fixed ℝ)=2+1 by norm_num];exact Scale.Mod.add (.twoBound _) accuracy.mod_one).mul Fw
 refine ⟨⟨_,_,⟨d.zeb ..,le,pos.trans gap,r.expand
  (fD G (by decide:503500000<=509000000))⟩,r,
  ⟨_,(inv_pos.mpr (Q_pos 2001)).trans_le b.1,Grow.boundedBy q p₀ b.2,?_⟩,rfl,narrow⟩⟩
 intro e
 have t:=(Much.of_bound e (inv_pos.mpr (Q_pos 2001)).le b.1).mul_bounded
  (progQ (by decide:2001<=503000000))
 rw [inv_mul_cancel₀ (Q_pos 2001).ne'] at t
 exact t (.refl _)
lemma First.band (h:d.First) (p:d.Plays):Nonempty (Band d):=by
 by_contra no
 let f (n):=((d.raw plus).cut (grid n)).dim
 have lf:Legal f:=legal_fun λQ _ hi =>
  Cut.legal_dim.map ((Ray.legal_cut.map (legal_auto (d.raw plus) Q)).app
    (Lift.plot_map (λz:ℤ=>(z:ℝ)) (qO6.map hi)))
 have:G.Small (HFin bins):=Scale.small_hFin (qDeep G (by decide:503500000<=510000000))
 have:Scale.sum (λ _:HFin bins => -(G.res (δ^2)⁻¹))<=f bins - f 0:=by
  rw [← Legal.sum_step lf];refine Scale.sum_mono (legalK _) (labStep (n:=bins) (f:=f) lf) ?_
  intro i
  have:¬ G.res (δ^2)⁻¹<f (hval i) - f (hval i+1) :=
    λgap=>no (qF0 (hval i) (by (refine (ask (ad (ad start (QN 503500000)) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt) gap)
  (linarith only [this])
 rw [Scale.sum_const] at this
 unfold f at this
 have y:=qDeep G (by decide:503500000<=510000000)
 rw [hcard_hFin,Scale.res_inv (y.pow 2) (λe=>e (Grow.notSmall (one_le_pow₀ (qOne _)))),
  Scale.res_pow y] at this
 have v:=qF1 h p
 rw [m9 G (by decide:502000000<=510000000)] at v
 have w:G.res catchMax<=G.res δ :=
  (Scale.res_le_iff (qDeep G (by decide:502000000<=510000000)) y).mpr
    (.of_le (Q_strictMono.monotone (by decide:502000000<=503500000)))
 have pos:=zero_lt_one.trans_le (M6 G (by decide:502000000<=510000000))
 have u:=one_div_le_one_div_of_le pos w
 rw [one_div,one_div] at u
 have e:G.res (bins:fixed ℝ) * -((G.res δ^2)⁻¹) = -(G.res δ)⁻¹:=by
  change G.res δ*_=_
  have nz:0<G.res δ:=pos.trans_le w
  field_simp
 rw [e] at this
 linarith only [v,this,u]
lemma Band.thick (b:Band d) :
  (Grow (dGoal G) (b.slice.tray.share⁻¹) 1):=by
 rw [b.slice.share];exact b.wide
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open OAI.NumberTheory.RankCircuits.Normal
def cdf (s x:fixed ℝ):fixed ℝ:=Lift.map₂ Normal.curve s x
lemma TD (s x):0<=cdf s x/\cdf s x<=1:=by
 (refine (ask (ad (ad start s) x) _).use ?_;rintro ⟨⟨_,s⟩,x⟩);exact curve_bounds ..
lemma VI {i j:ℕ} (h:i<=j):Grow (Q j) (Q i) 1 :=
 (Grow.of_nonneg_le (Q_pos i).le (Q_strictMono.monotone h)).trans (Grow.selfBound _)
lemma Qs:Grow clip accuracy.v 1 :=
 (QS_cmp 503000000).1.expand
  ((Grow.of_nonneg_le (Q_pos 503000000).le (Q_strictMono.monotone (by decide:503000000<=504000000))).trans (Grow.selfBound _))
lemma tickTiny {t:fixed ℝ} (h:accuracy.Mod (J*t^2)):Much clip t 1:=by
 intro k
 have b:=(Grow.refl (J:fixed ℝ)).mul (k.mul k)
 rw [one_mul,mul_one,← pow_two] at b
 exact Q_gap (by decide:504000000<505000000) (b.trans (Grow.expand h Qs))
lemma Ax:Grow clip δ 1 :=
 (Grow.of_nonneg_le (Q_pos 503500000).le (Q_strictMono.monotone (by decide:503500000<=504000000))).trans (Grow.selfBound _)
lemma qKe {s:fixed ℝ} (h:δ⁻¹ <= s):Grow clip s⁻¹ 1:=by
 have k:=one_div_le_one_div_of_le (inv_pos.mpr J5) h
 rw [one_div,one_div,inv_inv] at k
 exact Ax.boundedBy (inv_pos.mpr ((inv_pos.mpr J5).trans_le h)).le k
lemma Fu {x:fixed ℝ} (h:Much clip x 1):x<=δ⁻¹ :=
 by rw [← one_div];exact (le_div_iff₀ J5).mpr (h.mul_bounded Ax).tinyLE
private lemma shifted {s t:(fixed ℝ)} (hs:δ⁻¹ <= s)
   (small:accuracy.Mod (J*t^2)) (x y:(fixed ℝ)) :
   |htail s (x+t*y)^2 - htail s x^2 - 2*t*y*howe s x -
     cdf s x*(t^2*Deck.square y)| ≤
    t^2*(δ⁻¹+8*peel clip y ^2):=by
 have pos:0<s:=(inv_pos.mpr J5).trans_le hs
 have e :
    |htail s (x+t*y)^2 - htail s x^2 - 2*t*y*howe s x -
      cdf s x*(t^2*y^2)| ≤
     min 1 (2*|t*y|/s)*(t^2*y^2):=by
   rw [←mul_pow,mul_assoc 2];(revert pos;refine (ask (ad (ad (ad (ad start s) x) t) y) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,x⟩,t⟩,y⟩ pos);simpa only [abs_eq_max_neg] using! taylor pos x (t*y)
 by_cases k : |y| <= clip
 · unfold Deck.square;rw [min_eq_left k,sq_abs]
   apply e.trans
   rw [mul_left_comm]
   apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
   have gy:=(Grow.selfBound clip).boundedAbs k
   have u:Much clip (2*|t*y|/s*y^2) 1:=by
    rw [div_eq_mul_inv]
    exact ((((tickTiny small).mul_bounded gy).absLeft.tiny_by (.twoBound _)).mul_bounded
     (qKe hs)).mul_bounded (gy.powOne _)
   refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
   exact (Fu u).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _)))
 · have l:0<=cdf s x*(t^2*Deck.square y) ∧
     cdf s x*(t^2*Deck.square y)<=t^2*y^2:=by
    have cp:=TD s x
    constructor
    · apply mul_nonneg cp.1;unfold Deck.square;positivity
    refine (mul_le_of_le_one_left ?_ cp.2).trans ?_
    · unfold Deck.square;positivity
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [Deck.square,sq_abs] using pow_le_pow_left₀
     (le_min (abs_nonneg y) (Q_pos 504000000).le) (min_le_left |y| clip) 2
   have m:t^2*y^2<=t^2*(4*peel clip y ^2):=by
    gcongr
    exact Nj (by (linarith only [(Q_large 504000000).1])) (by (linarith only [k]))
   have z:=e.trans (mul_le_of_le_one_left (by positivity) (min_le_left ..))
   have b:0<=cdf s x*(t^2*y^2)/\cdf s x*(t^2*y^2)<=t^2*y^2 :=
    ⟨mul_nonneg (TD ..).1 (by positivity),mul_le_of_le_one_left (by positivity) (TD ..).2⟩
   rw [abs_le] at z ⊢
   constructor <;> linarith only [m,l,z,b,mul_nonneg (sq_nonneg t) (inv_pos.mpr J5).le]
private lemma que {s t r:(fixed ℝ)} (f:Fuel) (hs:δ⁻¹ <= s)
  (small:accuracy.Mod (J*t^2)) (x)
  (e:s^2+f.val*t^2=r^2) :
  |htail r x^2 - htail s x^2 - cdf s x*(f.val*t^2)| <= t^2*δ⁻¹:=by
 let a:=hsqrt f.val*t
 have eq:a^2=f.val*t^2:=by
  unfold a;rw [mul_pow,(trop_hsqrt _).2,max_eq_left f.pos.le]
 have pos:0<s:=(inv_pos.mpr J5).trans_le hs
 have step:a^2+s^2=r^2:=by rw [eq,add_comm,e]
 rw [← eq]
 apply le_trans (b:= std taylorC*(|a| / s)*a^2)
 · (revert pos step;refine (ask (ad (ad (ad (ad (ad start s) f.val) t) r) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,s⟩,cap2⟩,t⟩,r⟩,x⟩ pos step);exact heat pos x _ r step
 rw [eq,←mul_assoc,mul_comm _ (t^2)]
 apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
 have b:=Grow.expand f.high Qs
 have q:=(tickTiny small).tiny_by (b.sqrtBound (trop_hsqrt f.val).1 (trop_hsqrt f.val).2)
 apply Fu
 rw [div_eq_mul_inv]
 exact ((q.absLeft.mul_bounded (qKe hs)).tiny_by (Grow.weaken (grow_std _))).mul_bounded b
lemma qTd {s t r:(fixed ℝ)} (f:Fuel) (hs:δ⁻¹ <= s)
  (small:accuracy.Mod (J*t^2)) (x y)
  (e:s^2+f.val*t^2=r^2) :
  |htail s (x+t*y)^2 - htail r x^2 - 2*t*(y*howe s x) -
    t^2*(Deck.square y*cdf s x - f.val*cdf s x)| ≤
   t^2*(2*δ⁻¹+8*peel clip y^2):=by
 have a:=abs_le.mp (shifted hs small x y)
 have b:=abs_le.mp (que f hs small x e)
 rw [abs_le]
 constructor <;> linarith
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} [Deep H] {μ:HX.Sig H} {B:HX H μ} {D:Lab B}
open Gain
namespace Deck.Expense
variable {L:(fixed ℝ)} {d:Deck E} {e:Deck D}
lemma power (k:d.Expense e L) (g:Gain) (t) :
  (AlmostLE polish.v ((g.on (e.tok t)).energy.val) (L*(g.on (d.tok t)).energy.val)) :=
 k.energy t (g:=g.curve H) rfl g.tame
private lemma jv (d:Deck E) (g:Gain) (t u) :
  (AlmostEq polish.v (((g.on (d.tok t)).d2 (g.on (d.tok u))).val) (g.val^2*((d.tok t).d2 (d.tok u)).val)):=by
 rw [Gain.d2]
 have a:Grow (peak G) ((d.tok t).d2 (d.tok u)) 1:=by
  rw [Ray.d2_formula]
  exact (Grow.add (d.duo t).fst.mild (d.duo u).fst.mild).subOne
   ((Grow.twoBound _).mulOne ((d.duo t).fst.mild.pair (d.duo u).fst.mild))
 have b:Grow polish.v ((d.tok t).d2 (d.tok u)).val 1 :=
  ((RTrop.grow ..).mp a).expand (peakBridge G).2
 exact ((((Scale.res_approx (g.mod G)).shrink (polishDeep G)).pow g.small 2).symm.mul_right b)
lemma distance (k:d.Expense e L) (g:Gain) (t u) :
  (AlmostLE polish.v (((g.on (e.tok t)).d2 (g.on (e.tok u))).val) (L*((g.on (d.tok t)).d2 (g.on (d.tok u))).val)):=by
 have h:(AlmostLE polish.v (g.val^2*((e.tok t).d2 (e.tok u)).val) (g.val^2*(L*((d.tok t).d2 (d.tok u)).val))):=by
  exact (k.d2 t u).mul_left_nonneg (sq_nonneg _) (g.small.pow _)
 rw [mul_left_comm _ L] at h
 exact ((jv e g t u).le.trans h).trans ((jv d g t u).symm.mul_left k.mild).le
private def Z5 (G:Scale) [Deep G] (g:Gain) (b:(fixed ℝ)):Curve G where
 run x:=E1 G b (g.curve G x)
 mono:=(E1 G b).mono.comp (g.curve G).mono
 mod _ m:=(E1 G b).mod ((g.curve G).mod m)
 legal:=legal_fun λ _ _ hx=>(E1 G b).legal.map ((g.curve G).legal.map hx)
private lemma qyW (X:E.Ray) (g:Gain) (b) :
  y3 (g.on X) b=(X.bend (Z5 G g b)).energy:=by
 unfold y3;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.pair (Obj.Flag.rescore (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (E1 G b).run (E1 G b).mono (E1 G b).mod (E1 G b).legal) (Obj.Flag.rescore (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (E1 G b).run (E1 G b).mono (E1 G b).mod (E1 G b).legal)=Obj.Flag.pair (Obj.Flag.rescore (X.val w) (Z5 G g b).run (Z5 G g b).mono (Z5 G g b).mod (Z5 G g b).legal) (Obj.Flag.rescore (X.val w) (Z5 G g b).run (Z5 G g b).mono (Z5 G g b).mod (Z5 G g b).legal) from (by rename_i qi1;have q1 := @Ray.stat_energy G κ C E (Ray.bend (on g X) (E1 G b));have q2 := @Ray.stat_energy G κ C E (Ray.bend X (Z5 G g b));have q3 := @id (∀ (w:NSA.Obj.El E.Ω),Obj.Flag.pair ((Ray.bend (on g X) (E1 G b)).val w) ((Ray.bend (on g X) (E1 G b)).val w)=Obj.Flag.pair ((Ray.bend X (Z5 G g b)).val w) ((Ray.bend X (Z5 G g b)).val w)) q0;exact Stat.same q1 q2 q3));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(E1 G b).run ((curve g G).run x)*(E1 G b).run ((curve g G).run x)=(Z5 G g b).run x*(Z5 G g b).run x from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));have q3:=Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (E1 G b)) (@Curve.mod G (E1 G b)) (@Curve.legal G (E1 G b));have q4:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (Z5 G g b)) (@Curve.mod G (Z5 G g b)) (@Curve.legal G (Z5 G g b));have q5:=Obj.Stage.eq (Obj.Stage.Eval.pair q3 q3) (Obj.Stage.Eval.pair q4 q4);exact Obj.Stage.finish _ q5 q0));intros;rfl
lemma excess (k:d.Expense e L) (g:Gain) (t b) :
  (AlmostLE polish.v ((y3 (g.on (e.tok t)) b).val) (L*(y3 (g.on (d.tok t)) b).val)):=by
 rw [qyW,qyW]
 exact k.energy _ rfl (by
  intro x m
  exact (Grow.of_abs_le (zeN b (g.val*x))).trans ((peakMod G g.small).mulOne m))
private def centered (G:Scale) [Deep G] (g:Gain) (b:Fuel):Curve G where
 run x:=g.val*x - b.val
 mono:=by intro x y h;dsimp;gcongr;exact g.nn
 mod:=λ _ m=>((g.mod G).mul m).sub (b.mod G)
 legal:=legal_fun λQ _ hx=>Lift.plot_map₂ (λx y:ℝ=>x-y)
  (Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto g.val Q) hx) (legal_auto b.val Q)
private lemma Jw (X:E.Ray) (g:Gain) (b:Fuel) :
  (g.on X).d2 (b.constant E)=(X.bend (centered G g b)).energy:=by
 unfold Fuel.constant;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.d (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (Obj.const (E.V w) b.val (Fuel.mod b G))^2=Obj.Flag.pair (Obj.Flag.rescore (X.val w) (centered G g b).run (centered G g b).mono (centered G g b).mod (centered G g b).legal) (Obj.Flag.rescore (X.val w) (centered G g b).run (centered G g b).mono (centered G g b).mod (centered G g b).legal) from (by rename_i qi1;have q1 := @Fuel.mod b G qi1;have q2 := @Ray.stat_energy G κ C E (Ray.bend X (centered G g b));have q3 := @id (∀ (w:NSA.Obj.El E.Ω),Obj.Flag.d ((on g X).val w) ((const E b.val q1).val w)^2=Obj.Flag.pair ((Ray.bend X (centered G g b)).val w) ((Ray.bend X (centered G g b)).val w) :) q0;exact Stat.same (@Ray.stat_d2 G κ C E (on g X) (const E b.val q1)) q2 q3));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->((curve g G).run x - b.val)^2=(centered G g b).run x*(centered G g b).run x from (by rename_i qi1;let q1:=X.val w;have q2 := @Obj.Stage.Eval.x G κ C (E.V w) q1 q1 (Obj.stageOf q1 q1);have q3:=Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));have q4 := @Obj.Stage.Eval.const _ κ C (E.V w) q1 q1 (Obj.stageOf q1 q1) _ (@Fuel.mod b G qi1);have q5:=Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (centered G g b)) (@Curve.mod G (centered G g b)) (@Curve.legal G (centered G g b));have q6:=Obj.Stage.eq (Obj.Stage.Eval.d q3 q4) (Obj.Stage.Eval.pair q5 q5);exact Obj.Stage.finish _ q6 q0));intros
 dsimp [Gain.curve,centered];ring
lemma center (k:d.Expense e L) (g:Gain) (t) (b:Fuel) :
  (AlmostLE polish.v (((g.on (e.tok t)).d2 (b.constant D)).val) (L*((g.on (d.tok t)).d2 (b.constant E)).val)):=by
 rw [Jw,Jw]
 exact k.energy _ rfl (by
  intro x m
  exact ((peakMod G g.small).mulOne m).subOne (peakMod G (b.high.mono accuratePolish)))
end Deck.Expense
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open OAI.NumberTheory.RankCircuits.Normal
lemma xZ {G:Scale} [Deep G] {x:fixed ℝ} (h:accuracy.Tiny x) :
  Much (aim G) (G.res x) 1:=by
 have b:G.Mod x:=Scale.Mod.mono (Much.grow h) (deepAim G)
 have k:=(Scale.res_approx b).symm.shrink (aim G).mod
 have w:Much (aim G).val ((G.res x).val-x) 1:=k
 have t:=w.add (Much.shrink h (aimBridge G).2)
 rw [sub_add_cancel] at t
 exact t
namespace Heat
lemma MF {p x y:fixed ℝ} (h:Grow p x 1) (k:Grow p y 1) :
  Grow p (htail x y) 1 :=
 (h.absLeft.add k.absLeft).boundedBy (htail_bounds ..).1 (htail_bounds ..).2
lemma Mb {p x y:fixed ℝ} (h:Grow p x 1) (k:Grow p y 1) :
  Grow p (howe x y) 1 :=
 (h.absLeft.add k.absLeft).boundedBy (howe_bounds ..).1 (howe_bounds ..).2
variable (G) (a s:(fixed ℝ)) (m:accuracy.Mod a) (n:accuracy.Mod s)
def hot (m:accuracy.Mod a) (n:accuracy.Mod s):Curve G where
 run x:=htail s (x+a)
 mono:=by intro x y h;(revert h;refine (ask (ad (ad (ad (ad start x) y) s) a) _).use ?_;rintro ⟨⟨⟨⟨_,x⟩,y⟩,s⟩,a⟩ h);apply tail_mono;linarith
 mod:=by
  intro x k
  exact MF (n.mono (deepAim G)) (k.add (m.mono (deepAim G)))
 legal:=legal_fun λQ _ hx=>Lift.plot_map₂ Normal.tail (legal_auto s Q)
  (Lift.plot_map₂ (λx y:ℝ=>x+y) hx (legal_auto a Q))
lemma legal_hot:Legal (hot G):=by
 refine legal_fun λ _ a ha=>plot_fun λ _ u s hs =>
  plot_fun λ _ v m _=>plot_fun λQ w n _ => ?_
 change Plot (λi=>(hot G (a (u (v (w i)))) (s (v (w i))) (m (w i)) (n i)).run)
 exact plot_fun λ _ b _ hx=>Lift.plot_map₂ Normal.tail (((hs.reindex v).reindex w).reindex b)
  (Lift.plot_map₂ (λx y:ℝ=>x+y) hx ((((ha.reindex u).reindex v).reindex w).reindex b))
lemma qIk {p:G.R}
  (k:(Grow p.val accuracy.v 1)) :
  (hot G a s m n).Gentle p 1 where
 lip:=by
  intro x y lt;dsimp [hot]
  have t:=htail_lip s (y+a) s (x+a)
  rw [sub_self,abs_zero,zero_add,add_sub_add_right_eq_sub,abs_of_nonneg (sub_nonneg.mpr lt)] at t
  rw [one_mul];exact (le_abs_self _).trans t
 small:=by (exact Grow.rfl)
 zero:=by dsimp [hot];rw [zero_add];exact Grow.expand (MF n m) k
def slope (m:accuracy.Mod a) (n:accuracy.Mod s):Curve G where
 run x:=howe s (x+a)
 mono:=by intro x y h;(revert h;refine (ask (ad (ad (ad (ad start x) y) s) a) _).use ?_;rintro ⟨⟨⟨⟨_,x⟩,y⟩,s⟩,a⟩ h);apply owe_mono;linarith
 mod:=by
  intro x k
  exact Mb (n.mono (deepAim G)) (k.add (m.mono (deepAim G)))
 legal:=legal_fun λQ _ hx=>Lift.plot_map₂ Normal.owe (legal_auto s Q)
  (Lift.plot_map₂ (λx y:ℝ=>x+y) hx (legal_auto a Q))
lemma zzW {p:G.R}
  (k:(Grow p.val accuracy.v 1)) :
  (slope G a s m n).Gentle p 1 where
 lip:=by
  intro x y lt;dsimp [slope]
  have t:=howe_lip s (y+a) s (x+a)
  rw [sub_self,abs_zero,zero_add,add_sub_add_right_eq_sub,abs_of_nonneg (sub_nonneg.mpr lt)] at t
  rw [one_mul];exact (le_abs_self _).trans t
 small:=by (exact Grow.rfl)
 zero:=by dsimp [slope];rw [zero_add];exact Grow.expand (Mb n m) k
lemma zzX:(slope G a s m n).Tame (peak G):=by
 intro x h;dsimp [slope]
 exact Mb (peakMod G (n.mono accuratePolish)) (h.add (peakMod G (m.mono accuratePolish)))
def lamp (p:0<s):Curve G where
 run x:=cdf s (x+a)
 mono:=by intro x y h;(revert h p;refine (ask (ad (ad (ad (ad start x) y) s) a) _).use ?_;rintro ⟨⟨⟨⟨_,x⟩,y⟩,s⟩,a⟩ p h);apply curve_mono p;linarith
 mod:=by intro x _;(exact Grow.of_nonneg_le ((TD s (x+a)).1) ((TD s (x+a)).2))
 legal:=legal_fun λQ _ hx=>Lift.plot_map₂ Normal.curve (legal_auto s Q)
  (Lift.plot_map₂ (λx y:ℝ=>x+y) hx (legal_auto a Q))
omit [Deep G] in
lemma qMf (p:0<s):(lamp G a s p).Tame (peak G):=by
 intro x _;dsimp [lamp];(exact Grow.of_nonneg_le ((TD s (x+a)).1) ((TD s (x+a)).2))
variable {G}
omit [Deep G] in
lemma pale (p:0<s) (X:E.Ray):mC (X.bend (lamp G a s p)):=by
 intro w;rw [Ray.bend_val];(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->0<=(lamp G a s p).run x/\(lamp G a s p).run x<=1 from (by have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (lamp G a s p)) (@Curve.mod G (lamp G a s p)) (@Curve.legal G (lamp G a s p));have q3:=Obj.Stage.Two.goal (Obj.Stage.Eval.within_iff q2 0 1);exact Obj.Stage.finish _ q3 q0));intros;exact TD ..
lemma hot_zero :
  ((0:E.Ray).bend (hot G a s m n)).energy =
   G.res' (htail s a ^2) ((Scale.Mod.mono (MF n m) (deepAim G)).pow _):=by
 refine Stat.same (Ray.stat_energy _) (@stat_const G κ C E _) ?_
 intro w
 let A:=(E.const 1 G.mod_one) w
 let f:=hot G a s m n
 have z := @Obj.Stage.Eval.zero G κ C (E.V w) A A (Obj.stageOf A A)
 have d := @Obj.Stage.dim G κ C (E.V w) A A (Obj.stageOf A A)
 have y:=Obj.Stage.Eval.rescore z _ f.mono f.mod f.legal
 have q:=Obj.Stage.scalar_rep _ ((Scale.Mod.mono (MF n m) (deepAim G)).pow 2)
 refine Obj.Stage.finish _ (Obj.Stage.eq (Obj.Stage.Eval.pair y y) (Obj.Stage.Val.mul_l d q)) ?_
 intros;dsimp [f,hot];rw [zero_add];ring
lemma off (X:E.Ray) :
  (X.bend (hot G a 0 m (by (exact Grow.zero _)))).energy=X.tail2 0 (G.res a):=by
 refine Stat.same (Ray.stat_energy _) (Ray.stat_tail2 X 0 (G.res a)) ?_
 intro w
 let f:=hot G a 0 m accuracy.mod_zero
 have x := @Obj.Stage.Eval.x G κ C (E.V w) (X w) (X w) (Obj.stageOf (X w) (X w))
 have z := @Obj.Stage.Eval.zero G κ C (E.V w) (X w) (X w) (Obj.stageOf (X w) (X w))
 have y:=Obj.Stage.Eval.rescore x _ f.mono f.mod f.legal
 have q:=Obj.Stage.scalar_rep _ (m.mono (deepAim G))
 refine Obj.Stage.finish _ (Obj.Stage.eq (Obj.Stage.Eval.pair y y) (Obj.Stage.Eval.tail x z q)) ?_
 intros
 dsimp [f,hot];rw [htail_zero,sub_zero,pow_two]
lemma fade (tiny:accuracy.Tiny s) (X:E.Ray) :
   Ray.Near (aim G) (X.bend (hot G a s m n)) (X.bend (hot G a 0 m accuracy.mod_zero)):=by
 have h:(X.bend (hot G a s m n)).d2 (X.bend (hot G a 0 m (by (exact Grow.zero _)))) ≤
     G.res' (s^2) ((n.mono (deepAim G)).pow _):=by
   refine Stat.le (Ray.stat_d2 _ _) (@stat_const G κ C E _) ?_
   intro w
   let f:=hot G a s m n
   let g:=hot G a 0 m accuracy.mod_zero
   have x := @Obj.Stage.Eval.x G κ C (E.V w) (X w) (X w) (Obj.stageOf (X w) (X w))
   have d := @Obj.Stage.dim G κ C (E.V w) (X w) (X w) (Obj.stageOf (X w) (X w))
   have y:=Obj.Stage.Eval.rescore x _ f.mono f.mod f.legal
   have u:=Obj.Stage.Eval.rescore x _ g.mono g.mod g.legal
   have q:=Obj.Stage.scalar_rep _ ((n.mono (deepAim G)).pow 2)
   refine Obj.Stage.finish _ (Obj.Stage.le (Obj.Stage.Eval.d y u) (Obj.Stage.Val.mul_l d q)) ?_
   intro x;intros
   dsimp [f,g,hot]
   have u:=htail_lip s (x+a) 0 (x+a)
   rw [sub_self,abs_zero,add_zero,sub_zero] at u
   simpa only [sq_abs,mul_one] using pow_le_pow_left₀ (abs_nonneg _) u 2
 exact (xZ (G:=G) (x:=s^2) (by
   rw [pow_two];exact Much.mul_bounded tiny n)).of_bound (Ray.d2_nonneg ..) h
end Heat
end OAI.NumberTheory.RankCircuits.XTR.Player
end
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
lemma ND (G:Scale) [Deep G]:Grow (peak G) (aim G) 1:=peakRes G accuratePolish
lemma Zs (G:Scale) [Deep G]:Grow (dGoal G) (aim G) 1:=by
 have k:Grow (dGoal G).val δ 1 :=
  ((Scale.res_approx (qDeep G (by decide:503500000<=510000000))).shrink
    (dGoal G).mod).bounded (.selfBound _)
 exact liftGrow (p:=dGoal G) (x:=accuracy.v) (((QS_cmp 503000000).1.expand (VI (by decide:503000000<=503500000))).expand k)
lemma jD (G:Scale) [Deep G]:Grow (jGoal G) (dGoal G) 1 :=
 N4 G (by decide:503500000<=505000000)
lemma NR (G:Scale) [Deep G]:Grow (jGoal G) (aim G) 1:=(Zs G).expand (jD G)
lemma U8 (G:Scale) [Deep G] {i:ℕ} (h:i<=510000000) :
  Grow (G.res (Q i)).val (Q i) 1 :=
 ((Scale.res_approx (qDeep G h)).shrink (G.res (Q i)).mod).bounded (.selfBound _)
lemma MR:Grow δ accuracy.v 1:=(QS_cmp 503000000).1.expand
 (VI (by decide:503000000<=503500000))
lemma bN:Grow (Q 505000000) δ 1:=VI (by decide:503500000<=505000000)
namespace Deck
structure Late (d:Deck E) (f:Fuel):Prop where
 plays:d.Plays
 melt:d.SH
 mild (u s):(d.X u s).Mild (dGoal G)
 tail (u s):(Much (dGoal G) (y3 (d.X u s) clip) 1)
 mean (s):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (jGoal G) (d.M live s) 0)
 Sq:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) (d.I1 live plus) (f.constant E))
lemma Band.inside {d:Deck E} (b:d.Band) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) ((Deck.slice b.slice).I1 spare plus) (b.fuel.constant _)):=by
 let S:=b.slice.tray.lab
 let R:S.Ray:=b.slice.tray.see (d.raw plus)
 have m:G.Mod (divisor.val*b.j - b.fuel.val) :=
  Scale.Mod.mono (Much.grow b.narrow) (deepAim G)
 change (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) (divisor.on R) (b.fuel.constant S))
 have dist:(divisor.on R).d2 (b.fuel.constant S) ≤
   G.res' (divisor.val*b.j - b.fuel.val) m^2:=by
  unfold Fuel.constant;(suffices q0:∀ (w:NSA.Obj.El S.Ω),Obj.Flag.d (Obj.Flag.rescore (R.val w) (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal) (Obj.const (S.V w) b.fuel.val (Fuel.mod b.fuel G))^2<=Scale.res' G (divisor.val*hintCast b.j - b.fuel.val) m^2*Obj.dim (S.V w) from (by rename_i qi1;have q1 := @Fuel.mod b.fuel G qi1;have q2 := @id (∀ (w:NSA.Obj.El S.Ω),Obj.Flag.d ((on divisor R).val w) ((const S b.fuel.val q1).val w)^2<=Scale.res' G (divisor.val*hintCast b.j - b.fuel.val) m^2*Obj.dim (S.V w) :) q0;exact Stat.le (@Ray.stat_d2 G κ C S _ _) (@stat_const G κ C S _) q2));intro w
  have h:(R w).Within b.i b.j:=b.slice.within w
  (suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->hintCast b.i<=x/\x<=hintCast b.j->((curve divisor G).run x - b.fuel.val)^2<=(divisor.val*hintCast b.j - b.fuel.val)^2*1 from (by rename_i qi1;let q1:=R.val w;have q2 := @Obj.Stage.Eval.x G κ C (S.V w) q1 q1 (Obj.stageOf q1 q1);have q3:=Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve divisor G)) (@Curve.mod G (curve divisor G)) (@Curve.legal G (curve divisor G));have q4 := @Obj.Stage.Eval.const _ κ C (S.V w) q1 q1 (Obj.stageOf q1 q1) _ (@Fuel.mod b.fuel G qi1);have q5 := @Obj.Stage.dim G κ C (S.V w) q1 q1 (Obj.stageOf q1 q1);have q6:=Obj.Stage.Scalar.pow (@Obj.Stage.scalar_rep G _ m) 2;have q7:=Obj.Stage.le (Obj.Stage.Eval.d q3 q4) (Obj.Stage.Val.mul_l q5 q6);have q8:=Obj.Stage.usingHyp _ q7 (@Obj.Stage.Two.hyp G κ C _ q1 q1 _ _ _ (@Obj.Stage.Eval.within_iff G κ C _ q1 q1 _ q1 _ q2 _ _)) h;exact Obj.Stage.finish _ q8 q0))
  rintro x _ _ _ ⟨lo,hi⟩
  change (divisor.val*x - b.fuel.val)^2<=(divisor.val*b.j - b.fuel.val)^2*1
  rw [mul_one]
  refine pow_le_pow_left₀ (sub_nonneg.mpr ?_) (sub_le_sub_right ?_ _) _
  · rw [b.center];exact mul_le_mul_of_nonneg_left lo jN.le
  · exact mul_le_mul_of_nonneg_left hi jN.le
 have k:=xZ (G:=G) (x:=divisor.val*b.j - b.fuel.val) b.narrow
 rw [pow_two] at dist
 exact (k.mul_bounded k.grow).of_bound (Ray.d2_nonneg ..) dist
variable {H:Scale} [Deep H] {μ:HX.Sig H} {B:HX H μ} {D:Lab B}
variable {e:Deck D} {L:(fixed ℝ)}
lemma ZF {x:H.R} {y:G.R} {r:fixed ℝ} {a:G.R} {b:H.R}
  (d:AlmostLE polish.v x.val (L*y.val)) (n:0<=x)
  (q:Grow polish.v r 1) (u:Grow a.val r 1) (v:Grow r b.val 1)
  (m:Grow r L 1) (t:Much a y 1):Much b x 1:=by
 have h:Much r y.val 1:=(show Much a.val y.val 1 from t).shrink u
 have l:=h.tiny_by m
 have k:Much r (max (x.val-L*y.val) 0) 1:=d.shrink q
 have p:0<=x.val:=n
 exact ((k.add l).of_bound p (by linarith only [le_max_left (x.val-L*y.val) 0])).shrink v
lemma Band.sent {d:Deck E} (b:d.Band) (k:(Deck.slice b.slice).Expense e L)
  (m:accuracy.Mod L) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim H) (e.I1 spare plus) (b.fuel.constant D)):=by
 have h:(AlmostLE polish.v (((e.I1 spare plus).d2 (b.fuel.constant D)).val) (L*(((Deck.slice b.slice).I1 spare plus).d2 (b.fuel.constant _)).val)) :=
  k.center _ _ _
 exact ZF h (Ray.d2_nonneg ..) accuratePolish (aimBridge G).1 (aimBridge H).2 m b.inside
lemma Expense.melt {d:Deck E} (k:d.Expense e L) (n:(Grow δ L 1))
   (u:d.SH):e.SH:=by
 intro b v h
 have dist:(AlmostLE polish.v (((e.run b v plus N).d2 (e.Y (marks b v N) plus)).val) (L*((d.run b v plus N).d2 (d.Y (marks b v N) plus)).val)) :=
   k.distance _ _ _
 exact ZF dist (Ray.d2_nonneg ..) (qPay (by decide:506000000<=509000000))
   (U8 G (by decide:506000000<=510000000)) (dD H (by decide:506000000<=510000000))
   (n.expand (VI (by decide:503500000<=506000000))) (u b v h)
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
lemma First.late {d:Deck (room Ω pos)}
   (h:d.First) (p:d.Plays) (ev:d.Even)
   (b:d.Band) (k:(Deck.slice b.slice).Expense e L) (m:accuracy.Mod L)
   (q:e.Plays):e.Late b.fuel:=by
 let cost:=L*b.slice.tray.share⁻¹.val
 have n:Grow δ cost 1:=(Grow.expand m MR).mulOne (((RTrop.grow ..).mp b.thick).expand
   (dD G (by decide:503500000<=510000000)))
 have t:d.Expense e cost:=(zzL b.slice).trans k
 refine ⟨q,t.melt n (h.melt p),?_,?_,?_,?_⟩
 · intro u s
   have:(AlmostLE polish.v ((e.X u s).energy.val) (cost*(d.X u s).energy.val)):=t.power _ _
   have r:=((RTrop.grow ..).mp (Grow.expand (h.mild u s)
     (gW G (by decide:100<=503500000)))).expand
       (dD G (by decide:503500000<=510000000))
   have b:=n.mulOne r
   have z:=this.shrink (qPay (by decide:503500000<=509000000))
   have u₀:Grow δ (max ((e.X u s).energy.val - cost*(d.X u s).energy.val) 0) 1:=Much.grow z
   have pos:0<=(e.X u s).energy.val:=Ray.energy_nonneg _
   exact ((u₀.add b).boundedBy pos (sub_le_iff_le_add.mp (le_max_left _ _))).expand
       (U8 H (by decide:503500000<=510000000))
 · intro u s
   have:(AlmostLE polish.v ((y3 (e.X u s) clip).val) (cost*(y3 (d.X u s) clip).val)) :=
     t.excess _ _ _
   exact ZF this (tI ..) (qPay (by decide:503500000<=509000000))
     (U8 G (by decide:503500000<=510000000))
     (dD H (by decide:503500000<=510000000)) n (h.qkG u s)
 · intro s
   have:(AlmostLE polish.v ((e.M live s).energy.val) (cost*(d.M live s).energy.val)):=t.power _ _
   rw [Ray.near_zero]
   exact ZF this (Ray.energy_nonneg _) (qPay (by decide:505000000<=509000000))
     (MJ G) (dD H (by decide:505000000<=510000000))
     (n.expand bN) (Ray.near_zero.mp (h.mean p live s))
 · refine Ray.Near.trans ?_ (b.sent k m)
   have:(AlmostLE polish.v (((e.I1 live plus).d2 (e.I1 spare plus)).val) (cost*((d.I1 live plus).d2 (d.I1 spare plus)).val)) :=
     t.distance _ _ _
   exact ZF this (Ray.d2_nonneg ..) (qPay (by decide:505000000<=509000000))
     (MJ G) (Grow.expand (aimBridge H).2 (MR.expand bN))
     (n.expand bN) (h.Sq p ev live spare plus)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq
def Playhouse.qad (z:Playhouse):Obj :=
 (obj (adB1 start z.1) (λ(ρ:(_:Unit)×Production)=>Flyer ρ.2.toScenery))
abbrev Advert (z:Playhouse):=z.qad.El
lemma Playhouse.Z8 (z:Playhouse):StageSize.R.Mod z.master:=by
 rw [Playhouse.master,z.facts.1]
 exact (show StageSize.R.Mod StageSize.R.v from Grow.selfBound _).pow 2
lemma Playhouse.qU8 (z:Playhouse) :
  z.master+1<(StageSize.rolls:Hy ℝ)/2:=by
 have m:Much StageSize.R.v 1 (StageSize.rolls:Hy ℝ) :=
  (Q_gap (by decide:300000000<500000000)).shrink (QS_cmp _).1
 rw [lt_div_iff₀ zero_lt_two]
 exact m.lt_of_mod ((z.Z8.add StageSize.R.mod_one).mul
  (show StageSize.R.Mod 2 from Grow.twoBound _)) (Q_pos 500000000).le
lemma Playhouse.aV (z:Playhouse):z.master+1<(z.n:Hy ℝ):=by
 rw [z.facts.2.1]
 exact z.qU8.trans_le ((half_le_self (Q_pos 500000000).le).trans
  (Q_strictMono.monotone (show 500000000<=1000000000 by decide)))
lemma Playhouse.uA (z:Playhouse):2<=(z.n:Hy ℝ):=by
 rw [z.facts.2.1];exact (Q_large _).2.le_two (Q_pos _)
namespace Advert
variable {z:Playhouse} (f:Advert z)
def x:(Arr z.Pod (fixed ℝ)):=(by refine (imB1 (adB1 (adB1 start z.p) f) _).pick ?_;exact (λρ=>ρ.2.x))
def y:(fixed ℝ):=(by refine (imB1 (adB1 (adB1 start z.1) f) _).pick ?_;exact (λρ=>ρ.2.y))
def s:Slot:=(by refine (imB1 (adB1 (adB1 start z.1) f) _).pick ?_;exact (λρ=>ρ.2.s))
def A:(Arr z.Pod z.Col):=(by refine (imB1 (adB1 (adB1 start z.1) f) _).pick ?_;exact (λρ=>ρ.2.A))
def mk (s:Slot) (x:(Arr z.Pod (fixed ℝ))) (y:(fixed ℝ)) (A:(Arr z.Pod z.Col)) :
   Advert z :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.p) s) x) y) A) _).pick ?_
     exact λρ=>⟨ρ.1.1.2,ρ.1.2,ρ.1.1.1.2,ρ.2⟩)
section
variable (s:Slot) (x:(Arr z.Pod ((fixed ℝ)))) (y:(fixed ℝ)) (A:(Arr z.Pod z.Col))
end
def Fit :=
 (∀ j,0<=f.x j/\f.x j<=z.master) ∧
  0<=f.y/\f.y<=z.master ∧
  f.s.t<=z.master/\f.s.b<=z.master/\f.s.a⁻¹<=z.master ∧
  ∀ j,z.high.priceB (f.A j)<=z.master
def total:(fixed ℝ):=(by refine (imB1 (adB1 (adB1 start z.1) f) _).pick ?_;exact (λρ => ∑ j,ρ.2.x j))
def earn:=f.total+f.y - f.s.mu
namespace Fit
variable {f} (h:f.Fit)
include h
lemma range (j):0<=f.x j/\f.x j<=z.master:=h.1 j
lemma span :
  0<=f.y/\f.y<=z.master ∧
   f.s.t<=z.master/\f.s.b<=z.master/\f.s.a⁻¹<=z.master :=
 ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
lemma price (j):z.high.priceB (f.A j)<=z.master:=h.2.2.2.2.2.2 j
lemma total:0<=f.total/\f.total<=hcard z.Pod*z.master:=by
 (revert h;refine (askSt (adB1 (adB1 start z.p) f) _).use ?_;rintro ⟨⟨_,P⟩,f⟩ h)
 exact ⟨Finset.sum_nonneg λj _=>(h.1 j).1,
  (Finset.sum_le_sum (λj _=>(h.1 j).2)).trans_eq (by simp)⟩
lemma qwy :
  View.mid.level.Mod f.total/\View.mid.level.Mod f.earn:=by
 have e:StageSize.R<=View.mid.level:=z.sound.raw .mid |>.rG.le
 have m:=z.Z8.mono e
 have c:View.mid.level.Mod (hcard z.Pod):=Scale.Small.mod
 have t:=Scale.Mod.of_between (c.mul m) h.total.1 h.total.2
 have y:=Scale.Mod.of_between m h.span.1 h.span.2.1
 have μ:=Scale.Mod.of_between m f.s.mu_pos.le
  ((mul_le_of_le_one_right f.s.t_pos.le f.s.ell_lt.le).trans h.span.2.2.1)
 exact ⟨t,(t.add y).sub μ⟩
end Fit
end Advert
end OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
open Gain
namespace Deck
structure Predict (d:Deck (room Ω pos)) (i:Bank) (Z:(room Ω pos).Ray):Prop where
 cal:d.bay.Cal Z
 moves (k) (ge:hval i<=hval k) :
  ∃ a,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (Z.pull a) Z)/\d.Spot a (ipair live i) (ipair live k)
variable {d:Deck (room Ω pos)}
lemma Plays.predict (p:d.Plays) (m:d.Free) (i q s)
  {c:Curve G} (t:c.Tame (peak G)) :
  d.Predict i ((d.path live q s (hval i)).bend c):=by
 have w:=d.zeb live q s (hval i)
 refine ⟨w.beam.fst.bendZ t w.fst,?_⟩
 intro k ge
 obtain ⟨a,h⟩:=m (switch k i)
 refine ⟨a,?_,by simpa using h k⟩
 rw [Ray.bend_pull]
 apply Ray.Near.bendZ t (w.fst.pull _) w.fst
 apply p.hold _ _ _ (by (refine (ask (ad (ad start (QN 506000000)) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt.le)
 intro j lt
 have jki:j≠k/\j≠i:=⟨by rintro rfl;exact (not_lt_of_ge ge lt),by rintro rfl;exact lt_irrefl _ lt⟩
 simpa [zFJ jki.1 jki.2] using h j
lemma Plays.model (p:d.Plays) (m:d.Free) (g v s i)
  {c:Curve G} (t:c.Tame (peak G)) :
  d.Predict i ((d.line g v s (hval i)).bend c):=by
 let r:=(g*cool).curve G
 let b:Curve G :=
  ⟨λx=>c (r x),c.mono.comp r.mono,λ _ h=>c.mod (r.mod h),legal_fun λ _ _ hx=>c.legal.map (r.legal.map hx)⟩
 have bt:b.Tame (peak G):=λ _ h=>t ((g*cool).tame h)
 set R:=d.path live (linear v) s (hval i)
 have:((g*cool).on R).bend c=R.bend b:=by
  (suffices q0:∀ (w:NSA.Obj.El Ω), @Eq (Obj.Flag V) (Obj.Flag.rescore (Obj.Flag.rescore (R.val w) (curve (g*cool) G).run (curve (g*cool) G).mono (curve (g*cool) G).mod (curve (g*cool) G).legal) c.run c.mono c.mod c.legal) (Obj.Flag.rescore (R.val w) b.run b.mono b.mod b.legal) from (by rename_i qi1 qi2 qi3 qi4;have q1 := @id (∀ (w:NSA.Obj.El (room Ω pos).Ω),(Ray.bend (on (g*cool) R) c).val w=(Ray.bend R b).val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->c.run ((curve (g*cool) G).run x)=b.run x from (by rename_i qi1 qi2 qi3 qi4;have q1 := @Obj.Stage.Eval.x G κ C ((room Ω pos).V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G b) (@Curve.mod G b) (@Curve.legal G b);have q3:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (g*cool) G)) (@Curve.mod G (curve (g*cool) G)) (@Curve.legal G (curve (g*cool) G));have q4:=Obj.Stage.Eval.rescore q3 _ (@Curve.mono G c) (@Curve.mod G c) (@Curve.legal G c);exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q4 q2)) q0));intros;rfl
 rw [Deck.line,this]
 exact p.predict m _ _ _ bt
variable {f:Fuel} {i:Bank} {Z:(room Ω pos).Ray}
lemma Late.X_j {d:Deck E} (l:d.Late f) (u s) :
 (d.X u s).Mild (jGoal G):=Grow.expand (l.mild u s) (jD G)
lemma Late.W_j {d:Deck E} (l:d.Late f) (u s) :
  (d.Wind u s).Mild (jGoal G):=by
 have a:Grow (jGoal G) (G.res (2*clip^4)) 1 :=
  liftGrow ((Grow.twoBound _).mulOne ((If G).powOne _))
 have b:=((Grow.twoBound (jGoal G)).mulOne ((yO G).powOne 2)).mulOne (l.X_j u s)
 exact (a.add b).boundedBy (Ray.energy_nonneg _) (d.zOa u s)
lemma Predict.qgv (h:d.Predict i Z) (l:d.Late f)
  (n:(Grow (Q 505000000) ((hval i:(fixed ℝ))) 1))
  (z:Z.Mild (jGoal G)) (s) :
  (AlmostEq (jGoal G) ((d.X (ipair live i) s).pair Z) ((d.M live s).pair Z)):=by
 have eq:(AlmostEq (jGoal G) ((d.X (ipair live i) s).pair Z) (ravg (λk=>(d.X (ipair live k) s).pair Z))):=by
  apply ziF _ _ _ n
  · intro k ge
    obtain ⟨a,y,b⟩:=h.moves k ge
    rw [← Ray.pull_pair a]
    exact ((b.X s).pair y (DE (d.eI ..).fst.mild _) (DE h.cal.mild _)).shrink (e6 G)
  · exact legal_fun λQ _ hk=>(Ray.legal_pair.map
     ((d.legal_X.map (((legal_ipair Q).app (legal_auto live Q)).app hk)).app (legal_auto s Q))).app
     (legal_auto Z Q)
  · intro k;exact (l.X_j (ipair live k) s).pair z
 exact eq.trans ((l.plays.Fs live s h.cal).symm.shrink (e6 G))
lemma Predict.qgu (h:d.Predict i Z) (l:d.Late f)
  (n:(Grow (Q 505000000) ((hval i:(fixed ℝ))) 1))
  (z:Z.Mild (jGoal G)) (s) :
  (AlmostEq (jGoal G) ((d.Wind (ipair live i) s).pair Z) ((d.I1 live s).pair Z)):=by
 have eq:(AlmostEq (jGoal G) ((d.Wind (ipair live i) s).pair Z) (ravg (λk=>(d.Wind (ipair live k) s).pair Z))):=by
  apply ziF _ _ _ n
  · intro k ge
    obtain ⟨a,y,b⟩:=h.moves k ge
    rw [← Ray.pull_pair a]
    exact ((b.Wind s).pair y (DE (d.jM ..).fst.mild _) (DE h.cal.mild _)).shrink (e6 G)
  · exact legal_fun λQ _ hk=>(Ray.legal_pair.map
     ((d.KU.map (((legal_ipair Q).app (legal_auto live Q)).app hk)).app (legal_auto s Q))).app
     (legal_auto Z Q)
  · intro k;exact (l.W_j (ipair live k) s).pair z
 exact eq.trans ((l.plays.YH live s h.cal).symm.shrink (e6 G))
lemma Predict.first (h:d.Predict i Z) (l:d.Late f)
  (n:(Grow (Q 505000000) ((hval i:(fixed ℝ))) 1))
  (z:Z.Mild (jGoal G)) (s) :
  (AlmostEq (jGoal G) ((d.X (ipair live i) s).pair Z) 0):=by
 have e:=(l.mean s).pair_l z
 rw [Ray.zero_pair] at e;(apply AlmostEq.absorb (qgv h l n z s) e;linarith only [])
lemma zyQ (G:Scale) (s):G.Mod (sign s):=by
 rcases signs s with rfl|rfl
 · rw [sign_plus];exact G.mod_one
 · rw [sign_minus];exact G.mod_one.neg
def RX (d:Deck E) (u:Pairing) (s:Bit) (Y:E.Ray) :=
 G.res' (sign s) (zyQ G s)*d.tap u s Y
lemma Predict.second (h:d.Predict i Z) (l:d.Late f)
   (n:(Grow (Q 505000000) ((hval i:(fixed ℝ))) 1))
   (p:mC Z) (s) :
   (AlmostEq (aim G) (d.RX (ipair live i) s Z) (G.res f.val*Z.tr)):=by
 have z:Z.Mild (jGoal G):=Grow.of_nonneg_le Z.energy_nonneg (p.value.1.trans p.value.2)
 have e:=l.Sq.pair_l (show Z.Mild (aim G) from
   Grow.of_nonneg_le Z.energy_nonneg (p.value.1.trans p.value.2))
 rw [show (f.constant _).pair Z=G.res' f.val (f.mod G)*Z.tr by
   refine Stat.same (Ray.stat_pair _ _) (Stat.mul (Ray.stat_tr Z) _) ?_
   intro w
   have x := @Obj.Stage.Eval.x G κ C ((room Ω pos).V w) (Z w) (Z w) (Obj.stageOf (Z w) (Z w))
   have y := @Obj.Stage.Eval.const G κ C ((room Ω pos).V w) (Z w) (Z w)
    (Obj.stageOf (Z w) (Z w)) f.val (f.mod G)
   have c:=Obj.Stage.scalar_rep _ (f.mod G)
   refine Obj.Stage.finish _ (Obj.Stage.eq (Obj.Stage.Eval.pair y x)
    (Obj.Stage.Val.mul_l (Obj.Stage.Eval.tr x) c)) ?_
   intros;rfl] at e
 have u:(AlmostEq (aim G) (d.tap (ipair live i) plus Z) (G.res f.val*Z.tr)):=by
   unfold tap
   have a:=((h.qgu l n z plus).shrink (NR G)).trans e
   have b:=((h.first l n z plus).mul_left (yO G)).shrink (NR G)
   exact (a.sub b).balance (by unfold Scale.res';ring)
 have op:=d.zF6 (ipair live i) plus h.cal
 rw [rev_plus] at op
 unfold RX Scale.res';rcases signs s with rfl|rfl
 · rw [sign_plus,Scale.res_one,one_mul];exact u
 · rw [sign_minus,Scale.res_neg,Scale.res_one,neg_one_mul]
   exact (u.sub (op.shrink (ND G))).balance (by ring)
end Deck
end Player
namespace Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
def o8 (r t:(fixed ℝ)) (v:Weights) (j:(fixed ℕ)):(fixed ℝ) :=
 (by refine (im (ad (ad (ad (ad (ad start r) (QN 506000000)) j) t) v) _).pick ?_;exact (λρ=>ρ.1.1.1.1.2 * ∑ i,if ρ.1.1.2 <= i.val then (ρ.1.2*Int.cast (ρ.2 i))^2 else 0))
structure Walk (f:Fuel) (g:Gain) (v:Weights) (n:(fixed ℕ)) (sd:(fixed ℝ)):Prop where
 valid:Valid v
 le:n<=N
 size:(Grow accuracy.v ((n:(fixed ℝ))) J)
 short (i):n<=hval i->v i=0
 small (i):accuracy.Mod (J*(o3 g (v i)).val^2)
 total:o8 f.val g.val v 0=sd^2
 nn:0 <= sd
 bound:accuracy.Mod sd
def blur (f:Fuel) (g:Gain) (v:Weights) (j:(fixed ℕ)) :=
 hsqrt (o8 f.val g.val v j+(δ⁻¹)^2)
lemma qPp (r:fixed ℝ):Legal (o8 r):=by
 refine legal_fun λ _ _ ht=>plot_fun λ _ u _ hv=>plot_fun λQ v _ hj => ?_
 let A:=(_:(_:Unit)×ℝ)×ℕ
 let B:=(_:A)×(ℕ)
 let C:=(_:B)×(ℝ)
 let D:=(ρ:C)×(Fin ρ.1.1.2->ℤ)
 exact Transfer.Prog.plot_read D (λρ=>ℝ)
  (λρ=>ρ.1.1.1.1.2 * ∑ i:Fin ρ.1.1.1.2,if ρ.1.1.2 <= i.val then (ρ.1.2*Int.cast (ρ.2 i))^2 else 0)
  (Transfer.Prog.plot_push C (λρ=>Fin ρ.1.1.2->ℤ)
   (Transfer.Prog.plot_push B (λ _=>ℝ)
   (Transfer.Prog.plot_push A (λ _=>ℕ)
   (legal_auto _ Q) hj) ((ht.reindex u).reindex v)) (hv.reindex v))
lemma qO9:Legal hsqrt:=by
 refine legal_fun λQ _ hx => ?_
 exact Transfer.Prog.plot_read ((_:PUnit.{1})×ℝ) (λ _=>ℝ) (λρ=>Real.sqrt ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (λ _=>ℝ) (legal_auto Transfer.Prog.empty Q) hx)
lemma qOb (f):Legal (blur f):=by
 refine legal_fun λ _ _ hg=>plot_fun λ _ u _ hv=>plot_fun λQ v _ hj => ?_
 have a:=(((qPp f.val).map (Gain.legal_val.map ((hg.reindex u).reindex v))).app
  (hv.reindex v)).app hj
 exact qO9.map (Lift.plot_map₂ (λx y:ℝ=>x+y) a (legal_auto ((δ⁻¹)^2) Q))
lemma wM (f g v j) :
  δ⁻¹<=blur f g v j/\blur f g v j ^2 =
   o8 f.val g.val v j+(δ⁻¹)^2:=by
 have:0<=o8 f.val g.val v j:=by
  have hp:=f.pos
  (revert hp;refine (ask (ad (ad (ad (ad (ad start f.val) (QN 506000000)) j) g.val) v) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap2⟩,j⟩,cap4⟩,v⟩ hp)
  apply mul_nonneg hp.le;apply Finset.sum_nonneg;intros;split <;> positivity
 unfold blur
 have u:=trop_hsqrt (o8 f.val g.val v j+(δ⁻¹)^2)
 rw [max_eq_left (add_nonneg this (sq_nonneg _))] at u
 exact ⟨le_of_sq_le_sq (by rw [u.2];exact le_add_of_nonneg_left this) u.1,u.2⟩
private lemma qRV (r:ℝ) {m:ℕ} (j:ℕ) (t:ℝ) (v:Fin m->ℤ)
  (p:0<r) :
  r*(∑ i:Fin m,if j <= i.val then (t*(v i:ℝ))^2 else 0)
   <= r*(∑ i:Fin m,if 0 <= i.val then (t*(v i:ℝ))^2 else 0):=by
 apply mul_le_mul_of_nonneg_left _ p.le
 apply Finset.sum_le_sum;intro i _
 rw [if_pos (Nat.zero_le i.val)]
 split
 · exact le_rfl
 · exact sq_nonneg _
private lemma qRT {m n:ℕ} (v:Fin m->ℤ) (r t:ℝ)
  (h:∀ i:Fin m,n <= i.val->v i=0) :
  r * ∑ i:Fin m,(if n <= i.val then (t*(v i:ℝ))^2 else 0)=0:=by
 apply mul_eq_zero_of_right
 apply Finset.sum_eq_zero;intro i _
 split
 · rw [h i (by assumption)];simp
 · rfl
private lemma qRW (r:ℝ) {m:ℕ} (i:Fin m) (t:ℝ) (v:Fin m->ℤ) :
    r*(∑ j:Fin m,if i.val<=j.val then (t*(v j:ℝ))^2 else 0)
      - r*(∑ j:Fin m,if i.val+1<=j.val then (t*(v j:ℝ))^2 else 0)
      = r*(t*(v i:ℝ))^2:=by
  rw [← mul_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    split_ifs <;> first | rw [sub_self] | omega
  · simp
variable {f:Fuel} {g:Gain} {v:Weights} {n:(fixed ℕ)} {sd:(fixed ℝ)}
namespace Walk
variable (w:Walk f g v n sd)
include w
lemma soft (j):accuracy.Mod (blur f g v j):=by
 have k:o8 f.val g.val v j<=o8 f.val g.val v 0:=by
  have hp:=f.pos;(revert hp;refine (ask (ad (ad (ad (ad (ad start f.val) (QN 506000000)) j) g.val) v) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap2⟩,j⟩,cap4⟩,v⟩ hp)
  exact qRV cap0 j cap4 v hp
 rw [w.total] at k
 have a:=wM f g v j
 have pos:=(inv_pos.mpr J5).le.trans a.1
 have y:=(w.bound.pow 2).add (Scale.Mod.pow (Much.grow XD) 2)
 have g:Grow accuracy.v (blur f g v j^2) 1 :=
  Grow.boundedBy y (sq_nonneg _) (by rw [a.2];exact add_le_add k le_rfl)
 exact g.sqrtBound pos (max_eq_left (sq_nonneg _)).symm
lemma first:(AlmostEq accuracy.v (blur f g v 0) sd):=by
 have k:=wM f g v 0
 rw [w.total] at k
 have:sd<=blur f g v 0/\blur f g v 0 <= sd+δ⁻¹:=by
  constructor
  · exact le_of_sq_le_sq (by rw [k.2];exact le_add_of_nonneg_right (sq_nonneg _))
      ((inv_pos.mpr J5).le.trans k.1)
  · apply le_of_sq_le_sq _ (add_nonneg w.nn (inv_pos.mpr J5).le)
    nlinarith only [k.2,mul_nonneg w.nn (inv_pos.mpr J5).le]
 exact Much.of_bound XD (sub_nonneg.mpr this.1) (by linarith only [this.2])
lemma last:blur f g v n=δ⁻¹:=by
 have:o8 f.val g.val v n=0:=by
  have z:=w.short;(revert z;refine (ask (ad (ad (ad (ad (ad start (QN 506000000)) n) v) f.val) g.val) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,n⟩,v⟩,cap4⟩,cap5⟩ z)
  exact qRT (n:=n) v cap4 cap5 z
 unfold blur;rw [this,zero_add]
 have k:=trop_hsqrt ((δ⁻¹)^2)
 rw [max_eq_left (sq_nonneg _)] at k
 exact le_antisymm (le_of_sq_le_sq k.2.le (inv_pos.mpr J5).le) (le_of_sq_le_sq k.2.ge k.1)
lemma step (i) :
  blur f g v (hval i+1)^2+f.val*(o3 g (v i)).val^2=blur f g v (hval i)^2:=by
 rw [(wM ..).2,(wM ..).2,Fp _ (w.valid i)]
 rw [mul_pow,sq_abs,←mul_pow]
 have :
   o8 f.val g.val v (hval i) - o8 f.val g.val v (hval i+1)
    = f.val*(g.val*v i)^2:=by
  (refine (ask (ad (ad (ad (ad (ad start f.val) (QN 506000000)) i) g.val) v) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,i⟩,cap3⟩,v⟩)
  exact qRW cap0 i cap3 v
 linarith
lemma qQ8 (i:fixed ℕ) (le:i<=n):Grow (Q 505000000) (i:fixed ℝ) 1 :=
 (Grow.of_nonneg_le (trop_hnatCast _) (hnatCast_le.mpr le)).trans
  ((w.size.expand (MR.expand bN)).trans (Grow.selfBound _))
lemma qJz (i) (lt:(hval i:(fixed ℕ))<n) :
  (Grow (Q 505000000) ((hval (i:Bank):(fixed ℝ))) 1):=by
 exact w.qQ8 _ lt.le
lemma mild {d:Deck E} (l:d.Late f) (s) {j} (le:j<=n) :
  (d.line g v s j).Mild (jGoal G):=by
 let P (k):=(d.line g v s k).chord 0
 have fold:=l.plays.line g v s
 have z:Much (peak G) (P 0) 1:=fold.zero.chord
 suffices (Grow (jGoal G) (P j) 1) by
  have a:=this.powOne 2
  unfold P at a
  rw [((d.line g v s j).chord_spec 0).2,Ray.d2_zero] at a
  exact a
 rcases (show 0<=j by (refine (ask (ad start j) _).use ?_;rintro ⟨_,j⟩);omega).eq_or_lt with e|pos
 · rw [←e];exact (z.shrink (e6 G)).grow
 obtain ⟨i,_,k⟩:=je pos (le.trans w.le) P (legal_fun λQ _ hk=>(Ray.legal_chord.map
  ((((d.legal_line.map (legal_auto g Q)).app (legal_auto v Q)).app (legal_auto s Q)).app hk)).app (legal_auto 0 Q))
 let A:=d.line g v s (hval i)
 let U:=d.cell g v s i
 let B:=d.line g v s (hval i+1)
 have cell:U.Mild (jGoal G):=by
  unfold U Deck.cell Ray.Mild
  rw [Gain.energy]
  have t:=xO G ((tickTiny (w.small i)).grow.expand
   (VI (by decide:504000000<=505000000)))
  exact (t.powOne 2).mulOne (l.X_j (ipair live i) (turn s (v i)))
 have zip:(Grow (jGoal G) ((A+U).chord A) 1):=by
  rw [Ray.plus_comm]
  have t:=U.chord_zip 0 A
  rw [Ray.zero_plus] at t
  have b:=U.chord_spec 0
  rw [Ray.d2_zero] at b
  exact (Grow.sqrtBound (show Grow (jGoal G) U.energy 1 from cell) b.1
   (b.2.trans (max_eq_left U.energy_nonneg).symm)).boundedBy (Ray.chord_spec ..).1 t
 have e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) B (A+U)):=fold.step i
 have m:(Grow (jGoal G) (P (hval i+1) - P (hval i)) 1):=by
  have near:=B.chord_triangle (A+U) A
  have ba:B.chord A=A.chord B:=by unfold Ray.chord;rw [Ray.d2_comm]
  change (Grow _ (B.chord 0 - A.chord 0) 1)
  have u:=(((e.chord.shrink (e6 G)).grow.add zip).boundedBy (B.chord_spec A).1 near)
  exact u.boundedAbs (by
   rw [abs_le]
   constructor <;> linarith only [B.chord_triangle A 0,A.chord_triangle B 0,ba])
 have a:=(xO G (w.qQ8 j le)).mulOne m
 exact (a.add (z.shrink (e6 G)).grow).boundedBy (Ray.chord_spec ..).1
  (by linarith only [k])
end Walk
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain Heat OAI.NumberTheory.RankCircuits.Normal
namespace Deck
variable {a r s:(fixed ℝ)} {f:Fuel}
private lemma zmg (m:accuracy.Mod a) (ns:accuracy.Mod s) (nr:accuracy.Mod r)
  (lo:δ⁻¹ <= s) (p:0<s)
  (d:Deck E) (t:Gain)
  (small:accuracy.Mod (J*t.val^2))
  (e:s^2+f.val*t.val^2=r^2)
  (A:E.Ray) (u:Pairing) (b:Bit) :
  let X:=d.X u b
  let D:=A.bend (slope G a s m ns)
  let C:=A.bend (lamp G a s p)
  |((A+t.on X).bend (hot G a s m ns)).energy -
    (A.bend (hot G a r m nr)).energy -
    (2*t.qEa G)*(X.pair D) -
    t.qEa G^2*(d.RX u b C - G.res f.val*C.tr)| ≤
   t.qEa G^2*(G.res (2*δ⁻¹)+8*y3 X clip):=by
 dsimp only
 unfold RX tap qEa y3 A8
 rw [d.wind]
 have dm:G.Mod (2*δ⁻¹) :=
  Scale.Mod.mul (Grow.twoBound _) (Scale.Mod.mono (Much.grow XD) (deepAim G))
 let U:=d.X u b
 let L:=A.bend (lamp G a s p)
 have y₁:=Stat.mul (Stat.sub (Ray.stat_pair (U.bend (Z2 G b)) L)
  (Stat.mul (Ray.stat_pair U L) (A8 G))) (G.res (sign b))
 have y₂:=Stat.mul (Ray.stat_tr L) (G.res f.val)
 have y₃:=Ray.stat_energy ((A+t.on U).bend (hot G a s m ns))
 have y₄:=Ray.stat_energy (A.bend (hot G a r m nr))
 have y₅:=Ray.stat_pair U (A.bend (Heat.slope G a s m ns))
 have y₆:=Stat.sub (Stat.sub y₃ y₄) (Stat.mul y₅ (2*t.qEa G))
 have y₇:=Ray.stat_energy (U.bend (E1 G clip))
 have y₈:=Stat.add (@stat_const G κ C E (G.res (2*δ⁻¹))) (Stat.mul y₇ 8)
 refine Stat.abs (Stat.sub y₆ (Stat.mul (Stat.sub y₁ y₂) (t.qEa G^2)))
  (Stat.mul y₈ (t.qEa G^2)) ?_
 intro w
 have x₀ := @Obj.Stage.Eval.x G κ C (E.V w) (A w) (U w) (Obj.stageOf (A w) (U w))
 have y₀ := @Obj.Stage.Eval.y G κ C (E.V w) (A w) (U w) (Obj.stageOf (A w) (U w))
 have dim := @Obj.Stage.dim G κ C (E.V w) (A w) (U w) (Obj.stageOf (A w) (U w))
 have st:=Obj.Stage.scalar_rep _ (t.mod G)
 have ts:=Obj.Stage.Scalar.pow st 2
 have g:=Obj.Stage.Eval.rescore y₀ _ (t.curve G).mono (t.curve G).mod (t.curve G).legal
 have h:=Obj.Stage.Eval.rescore (Obj.Stage.Eval.add x₀ g) _ (hot G a s m ns).mono (hot G a s m ns).mod (hot G a s m ns).legal
 have i:=Obj.Stage.Eval.rescore x₀ _ (hot G a r m nr).mono (hot G a r m nr).mod (hot G a r m nr).legal
 have j:=Obj.Stage.Eval.rescore x₀ _ (Heat.slope G a s m ns).mono (Heat.slope G a s m ns).mod (Heat.slope G a s m ns).legal
 have k:=Obj.Stage.Eval.rescore x₀ _ (lamp G a s p).mono (lamp G a s p).mod (lamp G a s p).legal
 have l:=Obj.Stage.Eval.rescore y₀ _ (Z2 G b).mono (Z2 G b).mod (Z2 G b).legal
 have o:=Obj.Stage.Eval.rescore y₀ _ (E1 G clip).mono (E1 G clip).mod (E1 G clip).legal
 have r₁:=Obj.Stage.Val.sub (Obj.Stage.Eval.pair h h) (Obj.Stage.Eval.pair i i)
 have r₂:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair y₀ j)
  (Obj.Stage.Scalar.mul (@Obj.Stage.scalar_default G 2) st)
 have r₃:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair y₀ k)
  (Obj.Stage.scalar_rep _ (Scale.Mod.mul (Grow.twoBound _) (JF (G:=G))))
 have r₄:=Obj.Stage.Val.mul_l (Obj.Stage.Val.sub (Obj.Stage.Eval.pair l k) r₃)
  (Obj.Stage.scalar_rep _ (zyQ G b))
 have r₅:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.tr k) (Obj.Stage.scalar_rep _ (f.mod G))
 have r₆:=Obj.Stage.Val.mul_l (Obj.Stage.Val.sub r₄ r₅) ts
 have r₇:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair o o) (@Obj.Stage.scalar_default G 8)
 have r₈:=Obj.Stage.Val.add (Obj.Stage.Val.mul_l dim (Obj.Stage.scalar_rep _ dm)) r₇
 have q:=Obj.Stage.goal_abs (Obj.Stage.Val.sub (Obj.Stage.Val.sub r₁ r₂) r₆) (Obj.Stage.Val.mul_l r₈ ts)
 refine Obj.Stage.finish _ q ?_
 intro x y;intros;dsimp [Heat.slope,lamp,hot,Gain.curve,E1]
 rw [tY]
 have alg (q c z y) :
   sign b*((sign b*q+c*y)*z - c*(y*z))=q*z:=by
  rcases signs b with rfl|rfl <;> simp only [sign_plus,sign_minus] <;> ring
 rw [alg,add_right_comm x _ a]
 simpa only [pow_two,mul_one] using qTd f lo small (x+a) y e
private lemma through (t:Gain)
  (small:accuracy.Mod (J*t.val^2))
  {H K X Gap Burn:G.R}
  (err : |H - K - (2*t.qEa G)*X - t.qEa G^2*Gap| ≤
    t.qEa G^2*(G.res (2*δ⁻¹)+8*Burn))
  (tiny:(Much (dGoal G) Burn 1))
  (zero:(AlmostEq (jGoal G) X 0))
  (matchgap:(Much (aim G) Gap 1)) :
  (Much (aim G) (G.res J*(H-K)) 1):=by
 have m1:Grow (aim G) (G.res J*(t.qEa G^2)) 1:=by
  have h:=aimRes G small
  have jm:G.Mod (J:fixed ℝ):=qDeep G (by decide:505000000<=510000000)
  rw [Scale.res_mul jm ((t.mod G).pow 2),
   Scale.res_pow (t.mod G)] at h
  exact h
 have pos:0<G.res J:=zero_lt_one.trans_le (M6 G (by decide:505000000<=510000000))
 have tm:Grow (jGoal G) (t.qEa G) 1 :=
  xO G ((tickTiny small).grow.expand (VI (by decide:504000000<=505000000)))
 have zo:Much (jGoal G) X 1:=by unfold AlmostEq at zero;rwa [sub_zero] at zero
 have t₁:=((zo.tiny_by ((Grow.twoBound _).mulOne tm)).tiny_by
  (show Grow (jGoal G) (G.res J) 1 from Grow.selfBound _)).shrink (NR G)
 have t₂:=matchgap.tiny_by m1
 have t₃:Much (aim G) (G.res (2*δ⁻¹)) 1 :=
  xZ (Much.tiny_by XD (Grow.twoBound _))
 have t₄:Grow (aim G) 8 1:=by
  rw [show (8:G.R)=2^3 by norm_num];exact (Grow.twoBound _).powOne _
 have u:=(t₃.add ((tiny.shrink (Zs G)).tiny_by t₄)).tiny_by m1
 have v:Much (aim G)
   (G.res J*(H - K - (2*t.qEa G)*X - t.qEa G^2*Gap)) 1 :=
  u.of_abs_bound (by rw [abs_mul,abs_of_pos pos,mul_assoc (G.res J) (t.qEa G^2)];exact mul_le_mul_of_nonneg_left err pos.le)
 convert (v.add t₁).add t₂ using 1 <;> ring
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {d:Deck (room Ω pos)}
variable {g:Gain} {v:Weights} {n:(fixed ℕ)} {sd:(fixed ℝ)}
lemma Late.step (l:d.Late f) (free:d.Free) (w:Walk f g v n sd)
  (m:accuracy.Mod a) (b:Bit)
  (i:Bank) (lt:hval i<n) :
  (Much (aim G) (G.res J *
   (((d.line g v b (hval i+1)).bend
     (hot G a (blur f g v (hval i+1)) m (w.soft _))).energy -
    ((d.line g v b (hval i)).bend
     (hot G a (blur f g v (hval i)) m (w.soft _))).energy)) 1):=by
 set s:=blur f g v (hval i+1)
 set r:=blur f g v (hval i)
 have lo:δ⁻¹ <= s:=(wM ..).1
 have p:0<s:=(inv_pos.mpr J5).trans_le lo
 set A:=d.line g v b (hval i)
 set A':=d.line g v b (hval i+1)
 have first:=(l.plays.model free g v b i
  (zzX G a s m (w.soft _))).first l (w.qJz i lt)
   ((w.mild l b lt.le).bend (zzW G a s m (w.soft _) (MR.expand (bN.expand (MJ G)))))
   (turn b (v i))
 have second:=(l.plays.model free g v b i
  (qMf G a s p)).second l (w.qJz i lt) (pale a s p A)
   (turn b (v i))
 set H:=hot G a s m (w.soft _)
 set K:=hot G a r m (w.soft _)
 have k:(Much (aim G) (G.res J*(((A+d.cell g v b i).bend H).energy - (A.bend K).energy)) 1) :=
  through _ (w.small i)
   (zmg m (w.soft _) (w.soft _) lo p d _ (w.small i) (w.step i) A
    (ipair live i) (turn b (v i)))
   (l.tail _ _) first second
 have soft:H.Gentle (peak G) 1:=qIk _ _ _ _ _ (peakMod G accuratePolish)
 have join:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) A' (A+d.cell g v b i)):=(l.plays.line ..).step i
 have e:=(join.bend soft).energy
  ((show A'.Mild (peak G) from (d.zG ..).fst.mild).bend soft)
 exact LA ((e.mul_left (e6 G) |>.shrink (ND G)).symm.balance (by rw [show jGoal G=G.res J from rfl];ring)) k
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
open Heat OAI.NumberTheory.RankCircuits.Normal
namespace Deck
variable {d:Deck (room Ω pos)}
variable {f:Fuel} {g:Gain} {v:Weights} {n:(fixed ℕ)} {sd a:(fixed ℝ)}
lemma jt {x y:G.R} (e:AlmostEq (aim G) x y):AlmostEq accuracy.v x.val y.val :=
 (show AlmostEq (aim G).val x.val y.val from e).shrink (aimBridge G).1
lemma zAu {x y a:fixed ℝ} (p:AlmostEq accuracy.v x y) (u:accuracy.Mod x)
  (m:accuracy.Mod a):AlmostEq accuracy.v (htail x a^2) (htail y a^2):=by
 have t:=htail_lip x a y a
 rw [sub_self,abs_zero,add_zero] at t
 have b:AlmostEq accuracy.v (htail x a) (htail y a) :=
  (Grow.of_abs_le t).trans_much p
 exact b.pow (MF u m) 2
lemma Late.clt (l:d.Late f) (free:d.Free) (w:Walk f g v n sd)
  (m:accuracy.Mod a) (b:Bit) :
  (AlmostEq accuracy.v (((d.line g v b N).tail2 0 (G.res a)).val) (htail sd a ^2)):=by
 let H (i):=hot G a (blur f g v i) m (w.soft i)
 let F (i):=(d.line g v b i).bend (H i)
 have soft (i):(H i).Gentle (aim G) 1:=qIk _ _ _ _ _ (aimBridge G).1
 have bridge:(AlmostEq (aim G) ((F n).energy) ((F 0).energy)) :=
  zIF w.le w.size (λj=>(F j).energy)
   (legal_fun λQ _ hj =>
    have u:=(((d.legal_line.map (legal_auto g Q)).app (legal_auto v Q)).app (legal_auto b Q)).app hj
    have y:=(((legal_hot G Q).app (legal_auto a Q)).app
     ((((qOb f Q).app (legal_auto g Q)).app (legal_auto v Q)).app hj))
    have z:=(Ray.legal_bend.map u).app ((y.app (plot_proof _)).app (plot_proof _))
    (Ray.legal_pair.map z).app z) (l.step free w m b)
 let O:=(0:(room Ω pos).Ray).bend (H 0)
 have oz:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) O (F 0)) :=
  ((l.plays.line g v b).zero.symm.mono (ND G)).bend (soft 0)
 have op:O.energy=G.res (htail (blur f g v 0) a ^2) :=
  hot_zero a _ m (w.soft _)
 have mo:O.Mild (aim G):=Ray.Mild.zero.bend (soft 0)
 have energy:(AlmostEq (aim G) ((F n).energy) O.energy):=by (apply AlmostEq.absorb bridge (AlmostEq.symm (Ray.Near.energy oz mo));linarith only [])
 have mn:(F n).Mild (aim G):=energy.bounded mo
 have close:Ray.Near (aim G) (F n) ((d.line g v b N).bend (hot G a 0 m accuracy.mod_zero)) :=
  (((l.plays.finish _ _ _ w.le w.short).symm.mono (ND G)).bend (soft n)).trans
   (fade a _ m (w.soft n) (by rw [w.last];exact XD) _)
 have close_sq:=close.energy mn
 rw [off] at close_sq
 have eq:=jt (close_sq.symm.trans energy)
 rw [op] at eq
 have v:accuracy.Mod (htail (blur f g v 0) a ^2):=(MF (w.soft _) m).powOne 2
 exact (eq.trans ((Scale.res_approx (v.mono (deepAim G))).symm.shrink (deepAim G))).trans
  (zAu w.first (w.soft _) m)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open Gain Finset
lemma qME (f:Fuel):accuracy.Mod (hlog 2/(f.val*J)):=by
 have a:accuracy.Mod (hlog 2) :=
  Grow.of_nonneg_le (by linarith only [hlog_two.1]) hlog_two.2
 rw [div_eq_mul_inv,mul_inv_rev]
 exact a.mul (Scale.Mod.mul (Grow.invBound (Grow.notSmall (qOne _))) (Scale.mod_inv_of_nontiny f.low))
lemma qMF (f:Fuel):accuracy.Mod (hsqrt (hlog 2/(f.val*J))) :=
 Grow.sqrtBound (qME f) (trop_hsqrt _).1 (trop_hsqrt _).2
def launch (f:Fuel):Gain :=
 ⟨hsqrt (hlog 2/(f.val*J)),(trop_hsqrt _).1,(qMF f).mono accuratePolish⟩
lemma FU (f) :
  J*f.val*(launch f).val^2=hlog 2 ∧
  accuracy.Mod (J*(launch f).val^2) ∧
  accuracy.Mod (launch f).val:=by
 have p:=f.pos
 have q:0<(J:fixed ℝ):=Q_pos _
 have a:0<=hlog 2:=by linarith only [hlog_two.1]
 have e:J*f.val*(launch f).val^2=hlog 2:=by
  dsimp [launch]
  rw [(trop_hsqrt _).2,max_eq_left (div_nonneg a (mul_pos p q).le),mul_comm (J:fixed ℝ),
   mul_div_cancel₀ _ (mul_pos p q).ne']
 refine ⟨e,?_,qMF f⟩
 have r:accuracy.Mod (hlog 2):=Grow.of_nonneg_le a hlog_two.2
 have k:=r.mul (Scale.mod_inv_of_nontiny f.low)
 rw [← e] at k
 convert k using 1
 field_simp
def jump (f:Fuel):Gain :=
 ⟨(launch f).val/δ,div_nonneg (launch f).nn J5.le,
  by rw [div_eq_mul_inv];exact (launch f).small.mul (XD.mod.mono accuratePolish)⟩
lemma xU (f):(jump f).val=(launch f).val/δ:=rfl
variable {I:NSA.Obj.{0}}
private lemma zpw {m:ℕ} {A B:Type} [Fintype A] [Fintype B]
   (e:Fin m×A ↪ B) (v:A->ℤ) (c:ℝ) :
   ∑ i,(c*((Function.extend e (λt=>v t.2) (λ _=>0)) i:ℤ))^2 =
    m * ∑ j,(c*(v j:ℝ))^2:=by
 rw [←sum_subset (subset_univ (univ.map e)),sum_map]
 · simp [e.injective.extend_apply,Fintype.sum_prod_type]
 · intro i _ h
   simp at h
   rw [Function.extend_apply']
   · simp
   · rintro ⟨⟨j,a⟩,k⟩;exact h j a k
private def jI (v:IV I):fixed ℝ :=
 (by refine (im (ad (ad start I) v) _).pick ?_;exact λρ => ∑' i:ρ.1.2,((ρ.2 i:ℤ):ℝ)^2)
private lemma qRU (r t:fixed ℝ) (v:Weights) :
  o8 r t v 0=r*t^2*jI v:=by
 refine (ask (ad (ad (ad (ad start (QN 506000000)) r) t) v) _).use ?_
 rintro ⟨⟨⟨⟨_,n⟩,r⟩,t⟩,v⟩
 simp only [Nat.zero_le,ite_true,tsum_fintype,mul_pow,← Finset.mul_sum,mul_assoc]
private def qUZ {j:fixed ℕ} {U:NSA.Obj.{0}} (e:FieldPatch j I U) (v:IV I):IV U :=
 (by refine (im (ad (ad (ad (ad (ad start j) I) U) e) v) _).pick ?_;exact (λρ=>Function.extend (DFunLike.coe ρ.1.2) (λt=>ρ.2 (t.2)) λx=>0))
private lemma massUnit {A B:Type} [Finite A] [Finite B] {m:ℕ}
  (e:Fin m×A ↪ B) (v:A->ℤ) :
  ∑' i:B,((Function.extend e (λt=>v t.2) (λ _=>0) i:ℤ):ℝ)^2 =
   m * ∑' j:A,(v j:ℝ)^2:=by
 let _:=Fintype.ofFinite A
 let _:=Fintype.ofFinite B
 simpa only [tsum_fintype,one_mul] using zpw e v 1
private lemma qUY {B:NSA.Obj.{0}} {j:fixed ℕ}
  (fin:HFinite I) (fb:HFinite B) (e:FieldPatch j I B) (v:IV I) :
  jI (qUZ e v)=j*jI v:=by
 revert fin fb
 refine (ask (ad (ad (ad (ad (ad start B) j) I) e) v) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,B⟩,j⟩,I⟩,e⟩,v⟩ fi fb
 exact massUnit e v
private lemma zpt (fin:HFinite I) (e:Seats I) (v:IV I) :
  jI (stamp e v)=J*jI v :=
 qUY fin (inferInstance:HFinite Bank) e v
private lemma qUX {A:Type} [Finite A] (s:ℝ) (v w:A->ℤ) :
  Real.sqrt (Real.log 2 * ∑' i:A,((v i:ℝ)/s - (w i:ℝ)/s)^2)^2 =
   Real.log 2*((∑' i:A,((v i - w i:ℤ):ℝ)^2)/s^2):=by
 let _:=Fintype.ofFinite A
 rw [Real.sq_sqrt (by positivity),tsum_fintype,tsum_fintype,Finset.sum_div]
 congr 1
 apply Finset.sum_congr rfl
 intro i _
 rw [← sub_div,div_pow,Int.cast_sub]
private lemma zhy (fin:HFinite I) (v w:IV I) :
  sigma (point v) (point w)^2 =
   hlog 2*(jI (changeBy v w)/δ^2):=by
 revert fin
 refine (ask (ad (ad (ad (ad start I) (Q 503500000)) v) w) _).use ?_
 rintro ⟨⟨⟨⟨_,I⟩,s⟩,v⟩,w⟩ fi
 exact qUX s v w
lemma zDy [fin:HFinite I] (f:Fuel) (e:Seats I) (v w:IV I) :
  o8 f.val (jump f).val (stamp e (changeBy v w)) 0 =
   sigma (point v) (point w)^2:=by
 rw [xU,qRU,zpt fin,zhy fin,← (FU f).1]
 ring
lemma Seating.walk [HFinite I] {e:Seats I} (h:Seating e) (f:Fuel) {v w:Temp I}
   (mv:∀ i,accuracy.Mod (v i)) (mw:∀ i,accuracy.Mod (w i)) :
   Walk f (jump f) (stamp e (changeBy (quant v) (quant w)))
    (spanN I) (sigma (point (quant v)) (point (quant w))):=by
 have V (i):accuracy.Mod (point (quant v) i):=by (exact AlmostEq.grow (point_near mv i) (mv i))
 have W (i):accuracy.Mod (point (quant w) i):=by (exact AlmostEq.grow (point_near mw i) (mw i))
 refine ⟨stamp_change_valid e v w,h.le,h.span,h.short _,?_,zDy ..,
   Sigma.nn .., Sigma.mild h.size V W⟩
 intro b
 rw [Fp _ (stamp_change_valid _ _ _ _)]
 rcases bank_cases e b with ⟨j,i,rfl⟩|k
 · rw [stamp_hit,show isnd (ipair j i)=i by simp,change_apply,hintCast_sub]
   specialize V i;specialize W i;rw [point_apply] at V W
   rw [xU,mul_pow,sq_abs]
   convert (FU f).2.1.mul ((V.sub W).pow 2) using 1
   ring
 · rw [stamp_miss _ _ _ k,hintCast_zero,abs_zero,mul_zero,zero_pow (by decide),mul_zero]
   exact accuracy.mod_zero
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
namespace Deck
variable {I:NSA.Obj.{0}}
def field (d:Deck E) (e:Seats I) (f:Fuel) (v:Temp I):E.Ray :=
 open Classical in if v=tempZero I then 0 else d.line (jump f) (stamp e (quant v)) plus N
lemma zf7:Legal (@quant I):=by
 refine legal_fun λQ _ hv => ?_
 let A:=(_:(_:Unit)×Type)×ℕ
 let B:=(ρ:A)×(ρ.1.2->ℝ)
 exact Transfer.Prog.plot_read B (λρ=>ρ.1.1.2->ℤ)
  (λρ i=>min (Nat.cast ρ.1.2*Nat.cast ρ.1.2) (max (-(Nat.cast ρ.1.2*Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2)*ρ.2 i⌋))
  (Transfer.Prog.plot_push A (λρ=>ρ.1.2->ℝ)
   (legal_auto _ Q) hv)
lemma zf9 (e:Seats I):Legal (stamp e):=by
 classical
 refine legal_fun λQ _ hv => ?_
 let A:=(ρ:(_:(_:(_:Unit)×ℕ)×Type)×Type)×((Fin ρ.1.1.2×ρ.1.2) ↪ ρ.2)
 let B:=(ρ:A)×(ρ.1.1.2->ℤ)
 exact Transfer.Prog.plot_read B (λρ=>ρ.1.1.2->ℤ)
  (λρ=>Function.extend (DFunLike.coe ρ.1.2) (λt=>ρ.2 (t.2)) λ _=>0)
  (Transfer.Prog.plot_push A (λρ=>ρ.1.1.2->ℤ)
   (legal_auto _ Q) hv)
lemma qOU (d:Deck E) (e:Seats I) (f) :
  Legal (d.field e f):=by
 classical
 refine legal_fun λQ _ hv => ?_
 exact plot_ite ((((legal_internal_eq Q).app (legal_auto (Temp I) Q)).app hv).app
   (legal_auto (tempZero I) Q)) (legal_auto 0 Q)
  ((((d.legal_line.map (legal_auto (jump f) Q)).app
   ((zf9 e).map (zf7.map hv))).app (legal_auto plus Q)).app (legal_auto N Q))
variable {d:Deck E}
lemma Plays.field (p:d.Plays) (e:Seats I) (f) (v) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (d.field e f v) (d.line (jump f) (stamp e (quant v)) plus N)):=by
 unfold Deck.field;split
 · subst v;exact (p.qR5 _ _ (stamp_zero e)).symm
 · exact Ray.Near.refl _
lemma Safe.on {ok} (s:d.Safe ok) (t) (g:Gain) (w i) :
  ok w ((g.on (d.tok t) w).cut i):=by
 obtain ⟨j,h⟩:=Ray.bend_cuts (d.duo t).fst (g.curve G) i
 change ok w (((d.tok t).bend (g.curve G)).cut i w)
 rw [h];exact s ..
lemma Safe.field {ok} (s:d.Safe ok) (e:Seats I) (f) (v w i) :
   ok w ((d.field e f v w).cut i):=by
 unfold Deck.field;split
 · let g:Gain:=⟨0,le_rfl,by (exact Grow.zero _)⟩
   let t:=ipair (readName ∅) plus
   have:g.on (d.tok t)=0:=by
    (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore ((d.tok t).val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal=0 from (by rename_i qi1 _;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(Gain.on g (d.tok t)).val w=Ray.val 0 w) q0;exact Ray.pilot_eq _ _ q1));intro z;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve g G).run x=0 from (by rename_i qi1 _;have q1 := @Obj.Stage.Eval.x G κ C (E.V z) ((d.tok t).val z) ((d.tok t).val z) (Obj.stageOf ((d.tok t).val z) ((d.tok t).val z));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));have q3 := @Obj.Stage.Eval.zero G κ C (E.V z) ((d.tok t).val z) ((d.tok t).val z) (Obj.stageOf ((d.tok t).val z) ((d.tok t).val z));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q3)) q0));intros;simp [curve,g]
   rw [← this];exact s.on ..
 · exact s.on ..
end Deck
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
end
