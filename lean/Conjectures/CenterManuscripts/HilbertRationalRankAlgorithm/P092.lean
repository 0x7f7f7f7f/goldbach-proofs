import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P091
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
namespace OAI.NumberTheory.RFS
namespace FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] [FlagTheory.{1}] (S:FinSum D)
 {p:Nat.Primes} (hp:Unram D.K p)
 {Q R:VPlace D.K p->S.State}
include hp
section
variable {g f:Levels} (h:∀ v,g.Supports (Q v))
include h
lemma gridPrice_mono (k:∀ v,f.Supports (R v)) (le:Q<=R) :
  S.gridPrice g Q<=S.gridPrice f R:=by
 rw [← S.rawFlag_le_rawFlag,S.raw_gridPrice _ _ hp,S.raw_gridPrice _ _ hp]
 refine (S.tape.atPrice _).compare (S.tape.atPrice _) _ _ (λ _=>Iff.rfl) ?_
 intro X Y hx hy hxy
 have ax:=Tape.Small.adm hx
 have ay:=Tape.Small.adm hy
 have b:=S.rel_bid_le (λv=>(h v).simple) (λv=>(k v).simple) le ax ay hxy
 rw [S.bid_eq h ax,S.bid_eq h ay,S.bid_eq k ax,S.bid_eq k ay] at b
 exact b
lemma gridPrice_congr (k:∀ v,f.Supports (Q v)) :
  S.gridPrice g Q=S.gridPrice f Q :=
 (S.gridPrice_mono hp h k le_rfl).antisymm (S.gridPrice_mono hp k h le_rfl)
lemma simplePrice_eq:S.simplePrice Q=S.gridPrice g Q:=by
 have e:∃ g:Levels, ∀ v,g.Supports (Q v):=⟨_,h⟩
 rw [simplePrice,dite_eq_left e]
 exact S.gridPrice_congr hp e.choose_spec h
lemma gridPrice_shift (r:VPlace D.K p->ℝ) (k:∀ v,f.Supports (shift (Q v) (r v))) :
  S.gridPrice f (λv=>shift (Q v) (r v)) =
   shift (S.gridPrice g Q) (∑ v,v.weight*r v):=by
 apply S.isometry_rawFlag.injective
 rw [S.rawFlag_shift,S.raw_gridPrice _ _ hp,S.raw_gridPrice _ _ hp,shift_shift]
 refine (S.tape.atPrice _).congr (S.tape.atPrice _) _ _ (λ _=>Iff.rfl) ?_
 intro X hx
 have ax:=Tape.Small.adm hx
 rw [add_mul, <- add_assoc]
 have b:=S.bid_shift (λv=>(h v).simple) r ax
 rw [S.bid_eq k ax,S.bid_eq h ax] at b
 exact b
lemma len_gridPrice:len (S.gridPrice g Q) = ∑ v,v.weight*len (Q v):=by
 rw [← S.len_rawFlag,S.raw_gridPrice _ _ hp,len_shift,S.tape.len_price,S.rate_raw,
  one_mul, <- S.bid_top (λv=>(h v).simple),S.bid_eq h S.tape.adm_top,
  S.tape.len_top,mul_one]
end
lemma simple_cashLaw :
    Ops.CashLaw VPlace.weight {x | Simple x} (S.simplePrice (p:=p)) where
  pos:=VPlace.weight_pos
  sum_one:=VPlace.sum_weight
  sup_mem _ _:=Simple.sup
  shift_mem _:=Simple.shift
  mono Q R hx hy le:=by
    obtain ⟨g,h⟩:=exists_common_levels hx
    obtain ⟨f,k⟩:=exists_common_levels hy
    rw [S.simplePrice_eq hp h,S.simplePrice_eq hp k]
    exact S.gridPrice_mono hp h k le
  cash Q hx r:=by
    obtain ⟨g,h⟩:=exists_common_levels hx
    obtain ⟨f,k⟩:=exists_common_levels (λv=>(h v).simple.shift (r v))
    rw [S.simplePrice_eq hp k,S.simplePrice_eq hp h]
    exact S.gridPrice_shift hp h r k
  trace Q hx:=by
    obtain ⟨g,h⟩:=exists_common_levels hx
    rw [S.simplePrice_eq hp h,S.len_gridPrice hp h]
lemma cashLaw:Ops.CashLaw VPlace.weight Set.univ (S.price (p:=p)) :=
 (S.simple_cashLaw hp).extend dense_simple
lemma extension_grid {g:Levels} (h:∀ v,g.Supports (Q v)) :
  S.price Q=S.gridPrice g Q :=
 ((S.simple_cashLaw hp).cashExtend_eq dense_simple (λv=>(h v).simple)).trans
  (S.simplePrice_eq hp h)
lemma extension_zero:S.price (p:=p) 0=0:=by
 obtain ⟨g,h⟩:=exists_common_levels (x:=(0:VPlace D.K p->S.State))
  (λ _=>simple_zero)
 apply S.isometry_rawFlag.injective
 rw [S.extension_grid hp h,S.raw_gridPrice _ _ hp,S.rawFlag_zero]
 suffices shift (S.tape.price (S.charges (p:=p) g 0)) g.hi =
   shift (S.tape.price []) 0 by simpa
 refine (S.tape.atPrice _).congr (S.tape.atPrice []) _ _ (λ _=>Iff.rfl) ?_
 intro X hx
 change S.tape.deg _ X+_=S.tape.deg [] X+_
 rw [← S.bid_eq h (Tape.Small.adm hx),S.bid_zero,zero_mul,add_zero]
end OAI.NumberTheory.RFS.FinSum
noncomputable section
namespace OAI.NumberTheory.RFS.Arch.Canvas
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits NSA NumberField Stage Obj Paint
variable {D:Script} {S:Square D} {n:ℕ} {w:ℝ} {t:Tape S}
 (c:Canvas t n w) [t.Register] [IsTotallyComplex D.K]
 {ε:ℝ} {M:Paint D}
lemma rank_thin (h:Rate M 0) (k:Thin M ε) :
  len (c.bracket M).range<=ε:=by
 obtain ⟨p,A,B,hp,ha,hb,rfl⟩:=factor h k
 rw [c.bracket_mul (ha.mul' (rate_mask D p)) hb,c.bracket_mul ha (rate_mask D p),
  c.bracket_mask]
 refine (Hom.len_mul_range_le_left ..).trans ((Hom.len_mul_range_le_right ..).trans ?_)
 rw [t.len_act_range (Op.rat_mask ..) (Op.pure_mask ..)]
 exact hp
lemma rank_dust (h:Rate M 0) (k:Dust M w ε) :
  len (c.bracket M).range<=ε:=by
 obtain ⟨N,hn,hk⟩:=k
 have r:Rate N 0:=by simpa using h.sub (hk.mono (neg_nonpos.mpr c.wide.le))
 rw [sub_eq_zero.mp ((c.bracket_sub h r).symm.trans (c.bracket_tiny hk))]
 exact c.rank_thin r hn
variable {ι:Type} [Fintype ι] {b:(Arr D.S (fixed ι))}
 {R:InfinitePlace D.K->ι->ι->Prop}
private def cellData (b:(Arr D.S (fixed ι))) (M:Paint D)
  (v v':InfinitePlace D.K) (i j:ι) :=
 spot v*wet D (Op.block b i)*M*(spot v'*wet D (Op.block b j))
private lemma mesh_cell (b:(Arr D.S (fixed ι))) (h:Rate M 0) (v v' i j) :
  (c.mesh b).cell (c.bracket M) (v,i) (v',j) =
   c.bracket (cellData b M v v' i j):=by
 have hr (i):Rate (wet D (Op.block b i)) 0:=rate_mask D _
 have ht (i):c.bracket (wet D (Op.block b i))=t.act (Op.block b i):=c.bracket_mask _
 rw [cellData,c.bracket_mul (((rate_spot v).mul' (hr i)).mul' h) ((rate_spot v').mul' (hr j)),
  c.bracket_mul ((rate_spot v).mul' (hr i)) h,c.bracket_mul (rate_spot v) (hr i),
  c.bracket_mul (rate_spot v') (hr j),ht,ht]
 rfl
omit [IsTotallyComplex D.K] [Fintype ι] in
private lemma cell_eq_zero (M:Paint D) {v v':InfinitePlace D.K} {i j}
   (h:¬(v=v'∧R v i j)) :
   cellData b (M - off b R M) v v' i j=0:=by
 funext z
 by_cases h₁:v=z
 · subst z
   by_cases h₂:v'=v
   · subst v'
     simpa [cellData,spot] using hit_off (b:=b)
      (show ¬R v i j from λhr=>h ⟨rfl,hr⟩) M
   · simp [cellData,spot,h₂]
 · simp [cellData,spot,h₁]
lemma gap_sharp (h:Rate M 0) (k:Sharp b R M w ε)
   {X Y:InfinitePlace D.K×ι->t.Cut}
   (hx:∀ z,t.Cheap (X z)) (hs:∀ z,t.Sp (X z))
   (hm:∀ v i j,R v i j->X (v,j)<=Y (v,i)) :
   gap ((c.bracket M).map ((c.mesh b).blocks.glue X)) ((c.mesh b).blocks.glue Y)<=ε:=by
 have h₁:=h.off b R
 have h₂:=h.sub h₁
 rw [show c.bracket M=_ from (sub_eq_iff_eq_add.mp (c.bracket_sub h h₁).symm)]
 refine (Hom.gap_add_map ..).trans ?_
 rw [gap_of_le ((c.mesh b).map_glue_le ?_),zero_add]
 · exact (gap_le_len ..).trans
    ((len_mono (Hom.map_le_range ..)).trans (c.rank_dust h₁ k))
 rintro ⟨v,i⟩ ⟨v',j⟩
 rw [c.mesh_cell b h₂]
 by_cases hr:v=v'∧R v i j
 · obtain ⟨rfl,hr⟩:=hr
   exact le_trans (c.stable_bracket (hx _) (hs _) _) (hm v i j hr)
 rw [cell_eq_zero _ hr,c.bracket_zero,Hom.zero_map]
 exact bot_le
end Arch.Canvas
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} (ω:Oracle.Eye) {c d:Stage z}
abbrev frameCtx (z:Input):=Pin21.extend Pin21.start z.f constV
abbrev stageCtx (z:Input) (c:Stage z):=Pin21.extend (frameCtx z) c (typeV (pushV emptyV here))
abbrev modeCtx (z:Input) (v:Mode z):=Pin21.extend (frameCtx z) v (typeV (pushV emptyV here))
lemma Stage.Sound.project (h:c.Sound) (p:(show Prop from by refine pred (Pin21.extend (stageCtx z c) d (typeV (pushV emptyV here1))) ?_;exact (λρ=>∃ f,Ctx.Project ρ.1.2 ρ.2 f))):d.Sound:=by
  obtain ⟨s,a⟩:hcard d.idx<=hcard c.idx ∧
    ∀ j, ∃ i,d.atSlot j=c.atSlot i:=by
   let D:=(Pin21.extend (stageCtx z c) d (typeV (pushV emptyV here1)))
   let J:Image D d.idx:=by
    constructor
    (apply typeV;apply pushV;apply pushV;apply emptyV;exact here2;exact here)
   have hj:Val D d.idx (a:=λ _=>Type) (λt=>t.2.I) :=
    J.val
   (revert p;refine (ask (Pin21.extend (stageCtx z c) d (typeV (pushV emptyV here1))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact here2;exact here1;exact here);(apply andV;(apply leAt;(apply dataD;apply pushV;apply emptyV;(apply typeV;apply pushV;apply pushV;apply emptyV;exact here2;exact here);rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply typeV;apply pushV;apply pushV;apply emptyV;exact here2;exact here1);rfl;rfl));(apply (everyV (C:=D) (a:=λt=>t.2.I) (q:=λr=>∃ i,r.1.2.slot r.2=r.1.1.2.slot i) hj);(intro;apply laterV;(apply someV;(case h=>(apply typeV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2));(intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here;rfl;rfl));rfl));rfl)))));rintro ⟨⟨⟨_,cap0⟩,c⟩,d⟩ p)
   obtain ⟨_,i,a,_⟩:=p
   exact ⟨Nat.card_le_card_of_injective _ i.injective,λ _=>⟨_,a _⟩⟩
  have:=h.small
  refine ⟨Scale.small_of_card_le s,λj => ?_⟩
  obtain ⟨i,e⟩:=a j;rw [e];exact h.awake _
namespace Scan
private def splitTest (F:Frame) {c d:Gems.Ctx F.C.tokens.Sym} (x:Shot c.Ω)
  (e:Gems.Ctx F.C.tokens.Sym) (y:Shot d.Ω) :=
 Block.Same (P:=Clock.ports F.K none) (Tape.tap c 1 x.fn).block
  ((Tape.tap d 1 y.fn).prod (.step e 0)).block
def Marginal (x:Scan c) (y:Scan d) :=
 (show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) d (typeV (pushV emptyV here1))) x (typeV (pushV (pushV emptyV here2) here1))) y (typeV (pushV (pushV emptyV (prev here2)) here1))) ?_;exact (λρ=>∃ f,Ctx.Project ρ.1.1.1.2 ρ.1.1.2 f /\ ∀ (a b:ρ.1.1.1.2.Ω),ρ.1.2.fn a=ρ.1.2.fn b↔ρ.2.fn (f a)=ρ.2.fn (f b)))
private lemma splitTest_of_project (F:Frame) {c d:Gems.Ctx F.C.tokens.Sym}
   (x:Shot c.Ω) (y:Shot d.Ω) (m:∃ f,Gems.Ctx.Project c d f ∧
    ∀ a b,x a=x b↔y (f a)=y (f b)) :
   ∃ e,(∃ f,Gems.Ctx.Project c d f)/\(∃ f,Gems.Ctx.Project c e f) ∧
    splitTest F (c:=c) (d:=d) x e y:=by
 obtain ⟨f,p,q⟩:=m
 obtain ⟨e,r,t⟩:=p.split
 refine ⟨_,⟨_,p⟩,⟨_,(Gems.Ctx.Project.snd _ _).comp (.of_reindex r)⟩, ?_⟩
 unfold splitTest
 exact (Block.Same.tap r 1 x (y.fn ∘ Prod.fst) (λa b=>by rw [q,t,t];rfl)).trans
   (.tap_fst _ _ _)
private def splitPair (x:Scan c) (e:Stage z) (y:Scan d) :=
 (show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) x (typeV (pushV (pushV emptyV here1) here))) d (typeV (pushV emptyV here2))) e (typeV (pushV emptyV (prev here2)))) y (typeV (pushV (pushV emptyV (prev (prev here2))) here1))) ?_;exact (λρ=>splitTest ρ.1.1.1.1.1.2 (c:=ρ.1.1.1.1.2) (d:=ρ.1.1.2) ρ.1.1.1.2 ρ.1.2 ρ.2))
private lemma margSplit (x:Scan c) (y:Scan d) (m:x.Marginal y) :
  ∃ e:Stage z,(show Prop from by refine pred (Pin21.extend (stageCtx z c) d (typeV (pushV emptyV here1))) ?_;exact (λρ=>∃ f,Ctx.Project ρ.1.2 ρ.2 f))/\(show Prop from by refine pred (Pin21.extend (stageCtx z c) e (typeV (pushV emptyV here1))) ?_;exact (λρ=>∃ g,Ctx.Project ρ.1.2 ρ.2 g)) ∧
    splitPair x e y:=by
 (revert m;refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) d (typeV (pushV emptyV here1))) x (typeV (pushV (pushV emptyV here2) here1))) y (typeV (pushV (pushV emptyV (prev here2)) here1))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here);(apply someV;(case h=>(apply typeV;apply pushV;apply emptyV;exact prev (prev here2)));(intro;apply laterV;(apply andV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2);(apply andV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here2;exact prev here2;exact here;exact here1)));rfl))));intro t m)
 exact splitTest_of_project t.1.1.1.1.2 (c:=t.1.1.1.2) (d:=t.1.1.2) t.1.2 t.2 m
lemma marginal (x:Scan c) (y:Scan d) (h:c.Sound) (m:x.Marginal y) :
  x.h ω=y.h ω:=by
 refine (margSplit x y m).elim ?_
 intro e eqs
 have p:=eqs.1;have q:=eqs.2.1;have s:=eqs.2.2
 have t:=(y.recOne ω (h.project p)).prod ((h.project q).zero ω _)
 have pairEq:x.h ω=y.h ω+0:=(x.recOne ω h).same t (by (revert s;refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) x (typeV (pushV (pushV emptyV here1) here))) d (typeV (pushV emptyV here2))) e (typeV (pushV emptyV (prev here2)))) y (typeV (pushV (pushV emptyV (prev (prev here2))) here1))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact prev (prev here2);apply constV;exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact here2;exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact here2;apply constV;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact here1;apply constV;rfl;rfl);rfl;rfl))));intro _ s);exact s)
 exact pairEq.trans (add_zero _)
private lemma local_pair {W:Type} {α:W->Type} {c:Ctx α} {K:Clock}
  {p:Db α K} (h:p.LocalCore c)
  (x y z:Shot c.Ω) (hx:∀ a b,y a=y b->z a=z b->x a=x b) :
  p.ent c x<=p.ent c y+p.ent c z:=by
 apply h.merge (v:=none) (x := .tap c 1 y) (y := .tap c 1 z) (z := .tap c 1 x)
 apply (Tape.tap_pair _ _ _ _).down
 rw [Tape.tap_scene c 1 x]
 refine Test.add_le.mpr ⟨Tape.zero_le_tap ..,Test.exact_le.mpr ?_⟩
 intro a b e
 obtain ⟨u,v⟩:=Prod.mk.inj (e.eq (f:=λv=>(y v,z v)) (Tape.tap_read ..))
 exact hx a b u v
lemma pair_le (x y z':Scan c) (hc:c.Sound)
  (e:(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) y (typeV (pushV (pushV emptyV here1) here))) z' (typeV (pushV (pushV emptyV here2) here1))) x (typeV (pushV (pushV emptyV (prev here2)) here2))) ?_;exact (λρ=>∀ (a b:ρ.1.1.1.2.Ω),ρ.1.1.2.fn a=ρ.1.1.2.fn b->ρ.1.2.fn a=ρ.1.2.fn b->ρ.2.fn a=ρ.2.fn b))) :
  x.h ω<=y.h ω+z'.h ω:=by
 refine (x.recOne ω hc).stitch (y.recOne ω hc) (z'.recOne ω hc) ?_
 (revert e;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) x (typeV (pushV (pushV emptyV here1) here))) y (typeV (pushV (pushV emptyV here2) here1))) z' (typeV (pushV (pushV emptyV (prev here2)) here2))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here1;exact here;exact here2);(apply everyV;(case h=>apply constV);(intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here);(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact prev (prev here2);apply constV;exact prev here2;rfl;rfl);rfl;rfl);exact here;rfl;rfl);(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact prev (prev here2);apply constV;exact here2;rfl;rfl);rfl;rfl);exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact prev (prev here2);apply constV;exact here1;rfl;rfl);rfl;rfl);exact here;rfl;rfl))));rfl))));rintro ⟨⟨⟨⟨⟨_,F⟩,c⟩,x⟩,y⟩,z'⟩ e);exact λ _ h=>local_pair h.db.toLocalCore _ _ _ e
private lemma local_many {W:Type} {α:W->Type} {c:Ctx α} {K:Clock}
    {p:Db α K} (h:p.LocalCore c) {I:Type} (y:I->Shot c.Ω)
    (s:Finset I) (x:Shot c.Ω)
    (hx:∀ a b,(∀ i∈s,(y i) a=(y i) b)->x a=x b) :
    p.ent c x <= ∑ i∈s,p.ent c (y i):=by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e:=Tape.step_stitch (P:=Clock.dry) (Q:=Clock.dry) c 0 0 0 (by simp)
    rw [Finset.sum_empty,show (0:ℝ)=p.fare none (0:Tape c _)+p.fare none (0:Tape c _) from
      by simp [h.fare_zero]]
    apply h.merge (z := .tap c 1 x)
    apply e.down
    rw [Tape.tap_scene]
    exact Test.add_le.mpr ⟨le_rfl,Test.exact_le.mpr (λ _ _ _=>hx _ _ (by simp))⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    let z:Shot c.Ω:=⟨∀ j:s,(y j).Dest,λa j=>y j a⟩
    refine le_trans (local_pair h x (y i) z ?_) (add_le_add le_rfl (ih z ?_))
    · intro a b u v;apply hx;intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact u
      · exact congrFun v ⟨j,hj⟩
    · exact λa b l=>funext λj=>l _ j.property
variable {I:Obj.{0}} [HFinite I] [z.G.Small I]
abbrev MatchMany (x:Scan c) (y:(Arr I (scans c))) :=
 (show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) I constV) y (typeV (pushV (pushV emptyV here) (typeV (pushV (pushV emptyV here2) here1))))) x (typeV (pushV (pushV emptyV (prev here2)) here2))) ?_;exact (λρ=>∀ (a b:ρ.1.1.1.2.Ω),(∀ (i:ρ.1.1.2),(ρ.1.2 i).fn a=(ρ.1.2 i).fn b)->ρ.2.fn a=ρ.2.fn b))
lemma plot_one_reader {P:Probe} {c:P->Stage z} {f:∀ i,Scan (c i)}
   (hc:Plot c) (hx:Plot f):Plot (λi=>(f i).one.reader):=by
 apply Transfer.Prog.plot_read
 apply Transfer.Prog.plot_push
 · apply Transfer.Prog.plot_push
   · apply Transfer.Prog.plot_push
     · exact constPlot
     · exact hc
   · exact constPlot
 · apply Transfer.Prog.plot_read
   apply Transfer.Prog.plot_push
   · apply Transfer.Prog.plot_push
     · apply Transfer.Prog.plot_push
       · exact constPlot
       · exact hc
     · exact constPlot
   · exact hx
lemma many_le (x:Scan c) (y:(Arr I (scans c))) (hc:c.Sound)
  (e:MatchMany x y) :
  x.h ω<=Scale.sum (λi=>h ω (y i)):=by
 let r:=opack λi=>(one (y i)).reader
 have t:∀ i,Reads z ω (r i) (h ω (y i)):=λi=>by
  letI:=Scale.Small.testable z.G I
  have he:Legal (λi=>(one (y i)).reader):=by
   refine legal_fun λP u hu => ?_
   exact plot_one_reader constPlot ((legal_ieval_const y).map hu)
  rw [show r i=(one (y i)).reader from opack_apply he i]
  exact (recOne ω (y i) hc).reads
 refine (x.recOne ω hc).reads.le (reads_sum r t) hc.on ?_
 have fin:=(inferInstance:HFinite I).out
 (revert fin;revert e;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (stageCtx z c) I constV) x (typeV (pushV (pushV emptyV here2) here1))) y (typeV (pushV (pushV emptyV here1) (typeV (pushV (pushV emptyV (prev here2)) here2))))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here;exact here1);(apply impV;(apply finiteAt;exact here2);(apply everyV;(case h=>apply constV);(intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here);(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev here2));rfl;rfl);exact prev (prev here2);apply constV;exact here2;rfl;rfl);rfl;rfl);exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply totalReadV;exact prev here2;(apply packInterD;(case hi=>exact prev here2);(case hj=>(apply typeV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));(apply dataD;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));rfl;rfl);exact prev (prev (prev here2));apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply typeV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2)));exact here2;exact here;rfl;rfl);rfl;rfl);rfl;rfl));rfl;rfl));exact here;rfl;rfl)));rfl)))));rintro ⟨⟨⟨⟨⟨_,F⟩,c⟩,I⟩,x⟩,y⟩ e fin)
 letI:=fin
 intro w hw
 letI:=Fintype.ofFinite I
 simp only [totalRead,dif_pos fin];exact local_many hw.db.toLocalCore y Finset.univ x (by simpa using e)
abbrev hs (x:Scan c) (_:Stage.Sound c):=x.h ω
end Scan
end Press
namespace Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input}
def beds (z:Input):Obj.{1}:=(by refine obj (frameCtx z) ?_;exact (λρ=>Slab (Catalog.Sym (Catalog.tokens ρ.2.C))))
abbrev Bed (z:Input):Type 1:=beds z
abbrev bedCtx (z:Input) (x:Bed z):=Pin21.extend (frameCtx z) x (typeV (pushV emptyV here))
namespace Bed
def stage (x:Bed z):Stage z:=(by refine (im (bedCtx z x) _).pick ?_;exact (λρ=>ρ.2.c))
def start (x:Bed z) (i:x.stage.idx):(fixed ℝ):=(by refine (im (adB1 (bedCtx z x) i) _).pick ?_;exact (λρ=>ρ.1.2.s ρ.2))
def Clamp (x:Bed z) (H:(fixed ℝ)):=(show Prop from by refine pred (Pin21.extend (bedCtx z x) H constV) ?_;exact (λρ=>Slab.Clamp ρ.1.2 ρ.2))
structure Ready (x:Bed z):Prop where
 sound:x.stage.Sound
 moderate:∀ i,z.G.Mod (x.start i)
variable {x y:Bed z}
lemma Ready.bounds (h:x.Ready):∃ H,z.G.Mod H/\x.Clamp H:=by
 have:=h.sound.small
 obtain ⟨H,m,_,b⟩:=Legal.exists_mod_bound (by exact λJ=>plot_fun λP _ _ a=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) a)) h.moderate
 exact ⟨H,m,by (revert b;refine (ask (Pin21.extend (bedCtx z x) H constV) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,H⟩ b);exact b⟩
def prod (x y:Bed z):Bed z:=(by refine (im (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).pick ?_;exact (λρ=>Slab.prod ρ.1.2 ρ.2))
lemma stage_prod (x y:Bed z) :
 (x.prod y).stage=x.stage.prod y.stage:=by (refine (ask (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩);rfl
lemma Ready.prod (hx:x.Ready) (hy:y.Ready):(x.prod y).Ready:=by
 refine ⟨by rw [stage_prod];exact hx.sound.prod hy.sound,λi => ?_⟩
 have:(∃ j,(x.prod y).start i=x.start j) \/ ∃ j,(x.prod y).start i=y.start j:=by
  (refine (ask (adB1 (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) i) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,x⟩,y⟩,i⟩);cases i;exact .inl ⟨_,rfl⟩;exact .inr ⟨_,rfl⟩
 rcases this with ⟨j,e⟩|⟨j,e⟩
 · rw [e];exact hx.moderate _
 · rw [e];exact hy.moderate _
def late (x:Bed z) (d:(fixed ℝ)):Bed z:=(by refine (im (Pin21.extend (bedCtx z x) d constV) _).pick ?_;exact (λρ=>Slab.late ρ.1.2 ρ.2))
lemma stage_late (x:Bed z) (d):(x.late d).stage=x.stage:=by (refine (ask (Pin21.extend (bedCtx z x) d constV) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,d⟩);rfl
lemma Ready.late (h:x.Ready) {d} (hd:z.G.Mod d):(x.late d).Ready:=by
 refine ⟨by rw [stage_late];exact h.sound,λi => ?_⟩
 obtain ⟨j,e⟩:∃ j,(x.late d).start i=x.start j+d:=by (refine (ask (adB1 (Pin21.extend (bedCtx z x) d constV) i) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,x⟩,d⟩,i⟩);exact ⟨_,rfl⟩
 rw [e];exact (h.moderate _).add hd
variable {I:Obj.{0}} [hi:HFinite I]
def basket {W:Type} {α:W->Type} {J:Type} (u:J->Slab α) :
  Σ x:Slab α, ∀ i,Slab.Hom x (u i):=by
 classical
 exact if h:Finite J then
  letI := @Fintype.ofFinite J h
  ⟨Slab.pi u,λi=>Pi.evalAddMonoidHom (λj=>(u j).A) i⟩
 else ⟨Slab.pi (λi:Empty=>i.elim),λ _=>0⟩
lemma basket_eq {W:Type} {α:W->Type} {J:Type} (u:J->Slab α)
  (h:Finite J):basket u=(letI := @Fintype.ofFinite J h;⟨Slab.pi u,λi=>Pi.evalAddMonoidHom (λj=>(u j).A) i⟩):=by
 unfold basket
 split
 · rfl
 · contradiction
private lemma basket_start {W:Type} {α:W->Type} {J:Type} (u:J->Slab α)
  (h:Finite J):∀ l, ∃ i k,(basket u).1.s l=(u i).s k:=by
 rw [basket_eq u h]
 exact λl=>⟨l.1,l.2,rfl⟩
def pi (x:(Arr I (beds z))):Bed z:=by
 let _:=hi
 refine (im (Pin21.extend (Pin21.extend (Pin21.extend Pin21.start I constV) z.f constV) x (typeV (pushV (pushV emptyV here1) (typeV (pushV emptyV here))))) _).pick ?_
 exact λρ=>(basket ρ.2).1
def stages (x:(Arr I (beds z))):(Arr I (contexts z)) :=
 (by refine (im (Pin21.extend (Pin21.extend (Pin21.extend Pin21.start I constV) z.2 constV) x (typeV (pushV (pushV emptyV here1) (typeV (pushV emptyV here))))) _).pick ?_;exact (λρ i=>(ρ.2 i).c))
lemma stage_pi (x:(Arr I (beds z))) :
 (pi x).stage=Stage.pi (stages x):=by have hf:=(inferInstance:HFinite I).out;(revert hf;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend Pin21.start I constV) z.f constV) x (typeV (pushV (pushV emptyV here1) (typeV (pushV emptyV here))))) _).use ?_;rintro ⟨⟨⟨_,I⟩,F⟩,x⟩ hf);simp only [basket,dif_pos hf] <;> rfl
omit hi in
lemma stages_apply (x:(Arr I (beds z))) (i:I) :
 stages x i=stage (x i):=by (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (frameCtx z) I constV) x (typeV (pushV (pushV emptyV here) (typeV (pushV emptyV here1))))) i here1) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,I⟩,x⟩,i⟩);rfl
variable [z.G.Small I]
lemma Ready.pi {x:(Arr I (beds z))} (h:∀ i,Ready (x i)) :
   (pi x).Ready:=by
 constructor
 · rw [stage_pi];exact .pi (λi=>by rw [stages_apply];exact (h i).sound)
 · intro j
   have he:∀ l, ∃ i k,(Bed.pi x).start l=start (x i) k:=by
    have hf:=(inferInstance:HFinite I).out
    let D:=(Pin21.extend (Pin21.extend (Pin21.extend Pin21.start I constV) z.f constV) x (typeV (pushV (pushV emptyV here1) (typeV (pushV emptyV here)))))
    let J:Image D (Bed.pi x).stage.idx:=by
      constructor
      (apply typeV;apply pushV;apply pushV;apply emptyV;exact here1;(apply dataD;apply pushV;apply pushV;apply emptyV;exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact here2;exact here1;exact here;rfl;rfl);rfl;rfl))
    have hl:Val D (Bed.pi x).stage.idx (a:=λ _=>Type)
        (λt=>(basket t.2).1.c.I):=J.val
    revert hf
    refine (askWire D _ (d := ?_)).use ?_
    · constructor
      apply impV
      · apply finiteAt;exact prev here1
      · apply everyV (C:=D) (a:=λt=>(basket t.2).1.c.I)
         (q:=λt=>∃ i k,(basket t.1.2).1.s t.2=(t.1.2 i).s k) hl
        intro l
        (apply someV (C:=Pin21.extend D l hl) (a:=λt=>t.1.1.1.2) (q:=λt=>∃ k,(basket t.1.1.2).1.s t.1.2=(t.1.1.2 t.2).s k) (prev here2);(intro;apply laterV;(apply someV;(case h=>(apply typeV;apply pushV;apply pushV;apply emptyV;exact prev here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply typeV;apply pushV;apply emptyV;exact prev here2);exact here2;exact here;rfl;rfl);rfl;rfl)));(case k=>intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply typeV;apply pushV;apply emptyV;exact prev (prev here2));exact prev here2;exact here1;rfl;rfl);exact here;rfl;rfl));rfl));rfl))
    rintro ⟨⟨⟨_,I⟩,F⟩,x⟩ hf
    exact basket_start x hf
   obtain ⟨i,k,e⟩:=he j
   rw [e];exact (h i).moderate _
variable (ω:Oracle.Eye)
abbrev rate (x:Bed z):=x.stage.rate ω
lemma rate_prod (hx:x.Ready) (hy:y.Ready) :
  (x.prod y).rate ω=x.rate ω+y.rate ω:=by
 rw [rate,stage_prod];exact hx.sound.rate_prod _ hy.sound
lemma rate_pi {x:(Arr I (beds z))} (h:∀ i,Ready (x i)) :
  (pi x).rate ω=Scale.sum (λi=>rate ω (x i)):=by
 rw [rate,stage_pi,Stage.Sound.rate_pi ω (λi=>by rw [stages_apply];exact (h i).sound)]
 simp [rate,stages_apply]
end Bed
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input}
def links (x y:Bed z):Obj.{0}:=(by refine obj (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) ?_;exact (λρ=>Slab.Hom ρ.1.2 ρ.2))
abbrev Link (x y:Bed z):Type:=links x y
namespace Link
variable {x y w:Bed z}
instance (x y:Bed z):Zero (Link x y):=⟨(by refine (im (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).pick ?_;exact (λρ=>0))⟩
def refl (x:Bed z):Link x x:=(by refine (im (bedCtx z x) _).pick ?_;exact (λρ=>AddMonoidHom.id ρ.2.A))
def comp (f:Link y w) (g:Link x y):Link x w:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) w (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here1) here))) g (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here2))) _).pick ?_;exact (λρ=>AddMonoidHom.comp ρ.1.2 ρ.2))
def fst (x y:Bed z):Link (x.prod y) x:=(by refine (im (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).pick ?_;exact (λρ=>AddMonoidHom.fst ρ.1.2.A ρ.2.A))
def snd (x y:Bed z):Link (x.prod y) y:=(by refine (im (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).pick ?_;exact (λρ=>AddMonoidHom.snd ρ.1.2.A ρ.2.A))
def pair (f:Link x y) (g:Link x w):Link x (y.prod w):=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) w (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) g (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here1))) _).pick ?_;exact (λρ=>AddMonoidHom.prod ρ.1.2 ρ.2))
def twist (f:Link x y):Link (x.prod y) y:=(by refine (im (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) f (typeV (pushV (pushV (pushV emptyV here2) here1) here))) _).pick ?_;exact (λρ=>Slab.twist ρ.1.1.2 ρ.1.2 ρ.2))
def Timely (f:Link x y):=(show Prop from by refine pred (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) f (typeV (pushV (pushV (pushV emptyV here2) here1) here))) ?_;exact (λρ=>Slab.Timely ρ.1.1.2 ρ.1.2 ρ.2))
def Face (f:Link x y) :=
 f.Timely/\(show Prop from by refine pred (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) f (typeV (pushV (pushV (pushV emptyV here2) here1) here))) ?_;exact (λρ=>∃ g,Ctx.Project ρ.1.1.2.c ρ.1.2.c g /\ ∀ (a:ρ.1.1.2.c.Ω),DFunLike.coe ρ.2 (ρ.1.1.2.code a)=ρ.1.2.code (g a)))
def mix (f:Link x y):Scan (x.prod y).stage:=(by refine (im (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) f (typeV (pushV (pushV (pushV emptyV here2) here1) here))) _).pick ?_;exact (λρ=>{ Dest:=ρ.1.2.A,fn:=Slab.mix ρ.1.1.2 ρ.1.2 ρ.2 }))
structure Sink (ω:Oracle.Eye) (f:Link x y):Prop where
 source:x.Ready
 target:y.Ready
 timely:f.Timely
 bound:f.mix.h ω<=y.rate ω
variable {ω:Oracle.Eye}
private lemma fstTimelyStd {W:Type} {α:W->Type} (x y:Slab α) :
  Slab.Timely (Slab.prod x y) x (AddMonoidHom.fst x.A y.A) :=
 λp=>by rw [Slab.dawn_prod];exact Test.fst_le
private lemma sndTimelyStd {W:Type} {α:W->Type} (x y:Slab α) :
  Slab.Timely (Slab.prod x y) y (AddMonoidHom.snd x.A y.A) :=
 λp=>by rw [Slab.dawn_prod];exact Test.snd_le
lemma face_fst (x y:Bed z):(fst x y).Face:=by
 (refine (ask (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩)
 exact ⟨fstTimelyStd x y,_, .fst _ _,λ _=>rfl⟩
lemma face_snd (x y:Bed z):(snd x y).Face:=by
 (refine (ask (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩)
 exact ⟨sndTimelyStd x y,_, .snd _ _,λ _=>rfl⟩
lemma timely_refl (x:Bed z):(refl x).Timely:=by
 (refine (ask (bedCtx z x) _).use ?_;rintro ⟨⟨_,cap0⟩,x⟩)
 intro p;exact le_of_eq (Test.pull_id _)
def faceStd {W:Type} {α:W->Type} (x y:Slab α) (f:x.Hom y) :=
 x.Timely y f /\ ∃ g,Gems.Ctx.Project x.c y.c g /\ ∀ a,f (x.code a)=y.code (g a)
private lemma preTimely {W:Type} {α:W->Type} (x y w:Slab α)
  (f:y.Hom w) (g:x.Hom y) (t:y.Timely w f) (e:faceStd x y g) :
  x.Timely w (f.comp g):=by
 intro p
 have j:=Test.pull_mono (t p) g
 rw [Test.pull_pull] at j
 exact j.trans (e.1 p)
private lemma preMix {W:Type} {α:W->Type} (x y w:Slab α)
  (f:y.Hom w) (g:x.Hom y) (e:faceStd x y g) :
  ∃ r,Gems.Ctx.Project (x.prod w).c (y.prod w).c r /\ ∀ a b,
   Slab.mix x w (f.comp g) a=Slab.mix x w (f.comp g) b ↔
    Slab.mix y w f (r a)=Slab.mix y w f (r b):=by
 obtain ⟨_,v,p,a⟩:=e
 refine ⟨_,p.prod (.refl w.c), ?_⟩
 intro s t
 change w.code s.2 - f (g (x.code s.1))=w.code t.2 - f (g (x.code t.1))↔_
 rw [a,a];rfl
private lemma postMix {W:Type} {α:W->Type} (x y w:Slab α)
  (f:x.Hom y) (g:y.Hom w) (e:faceStd y w g) :
  ∃ r,Gems.Ctx.Project (x.prod y).c (x.prod w).c r /\ ∀ a b,
   g (Slab.mix x y f a)=g (Slab.mix x y f b) ↔
    Slab.mix x w (g.comp f) (r a)=Slab.mix x w (g.comp f) (r b):=by
 obtain ⟨_,v,p,a⟩:=e
 refine ⟨_,(Gems.Ctx.Project.refl x.c).prod p, ?_⟩
 intro s t
 change g (y.code s.2 - f _)=g (y.code t.2 - f _)↔_
 rw [map_sub,map_sub,a,a];rfl
lemma Sink.pre {f:Link y w} (h:f.Sink ω)
   {g:Link x y} (e:g.Face) (hx:x.Ready) :
   (f.comp g).Sink ω:=by
 refine ⟨hx,h.target,?_,le_trans (le_of_eq ?_) h.bound⟩
 · have t:=h.timely
   (revert e;revert t;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) w (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here1) here))) g (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here2))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;exact here2;exact here1);(apply impV;(apply andV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here;rfl;rfl)))));rintro ⟨⟨⟨⟨⟨⟨_,F⟩,x⟩,y⟩,w⟩,f⟩,g⟩ t e)
   exact preTimely x y w f g t e
 · apply Scan.marginal _ _ _ (hx.prod h.target).sound
   (revert e;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) w (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here1) here))) g (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here2))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply andV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here2;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;exact here2;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;exact here2;exact here1;rfl;rfl))));rintro ⟨⟨⟨⟨⟨⟨_,F⟩,x⟩,y⟩,w⟩,f⟩,g⟩ e)
   exact preMix x y w f g e
lemma Sink.fst_pre {f:Link x w} (h:f.Sink ω) (hy:y.Ready) :
 (f.comp (fst x y)).Sink ω:=h.pre (face_fst ..) (h.source.prod hy)
lemma Sink.snd_pre {f:Link y w} (h:f.Sink ω) (hx:x.Ready) :
 (f.comp (snd x y)).Sink ω:=h.pre (face_snd ..) (hx.prod h.source)
private lemma zeroMix {W:Type} {α:W->Type} (x y:Slab α) :
  ∃ r,Gems.Ctx.Project (x.prod y).c y.c r /\ ∀ a b,
   Slab.mix x y 0 a=Slab.mix x y 0 b↔y.code (r a)=y.code (r b):=by
 refine ⟨_, .snd .., ?_⟩
 intro s t
 change y.code s.2 - 0=y.code t.2 - 0↔y.code s.2=y.code t.2
 simp only [sub_zero]
lemma sink_zero (hx:x.Ready) (hy:y.Ready):Sink ω (0:Link x y):=by
 let a:Scan y.stage:=(by refine (im (bedCtx z y) _).pick ?_;exact (λρ=>{ Dest:=ρ.2.A,fn:=ρ.2.code }))
 refine ⟨hx,hy,?_,le_trans (le_of_eq ?_) (a.le_rate ω hy.sound)⟩
 · (refine (ask (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩);intro p;exact Test.pull_const ..
 · apply Scan.marginal _ _ _ (hx.prod hy).sound
   (refine (ask (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩)
   exact zeroMix x y
def aspect (f:Link x y) (g:Link y w):Scan (x.prod y).stage :=
 (by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) w (typeV (pushV emptyV here2))) g (typeV (pushV (pushV (pushV emptyV (prev here2)) here1) here))) f (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here2))) _).pick ?_;exact (λρ=>{ Dest:=ρ.1.1.2.A,fn:=DFunLike.coe ρ.1.2 ∘ Slab.mix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.2 }))
lemma aspect_price (f:Link x y) (hx:x.Ready) (hy:y.Ready)
  {g:Link y w} (e:g.Face) :
  (f.aspect g).h ω=(g.comp f).mix.h ω:=by
 apply Scan.marginal _ _ _ (hx.prod hy).sound
 (revert e;refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z y) w (typeV (pushV emptyV here1))) g (typeV (pushV (pushV (pushV emptyV here2) here1) here))) x (typeV (pushV emptyV (prev here2)))) f (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here) (prev here2)))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply andV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here1;exact prev (prev here2);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here1;exact prev here2;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here1;exact prev (prev here2);exact prev here2;exact here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here1;exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here1;exact prev (prev here2);exact prev here2;exact here2;exact here;rfl;rfl);rfl;rfl))));rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,y⟩,w⟩,g⟩,x⟩,f⟩ e)
 exact postMix x y w f g e
private abbrev prodLinkCtx (f:Link x (y.prod w)) :=
 let D:=(Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) w (typeV (pushV emptyV here2)))
 let J:Image D (links x (y.prod w)):=(by constructor;apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl)
 have a:Val D (links x (y.prod w)) (a:=λ _=>Type) (λρ=>Slab.Hom ρ.1.1.2 (Slab.prod ρ.1.2 ρ.2)):=J.val
 Pin21.extend D f a
private lemma pairMixStd {W:Type} {α:W->Type} (x y w:Slab α) (f:x.Hom (y.prod w)) :
  ∀ a b,Prod.fst (x.mix (y.prod w) f a)=Prod.fst (x.mix (y.prod w) f b) →
   Prod.snd (x.mix (y.prod w) f a)=Prod.snd (x.mix (y.prod w) f b) →
   x.mix (y.prod w) f a=x.mix (y.prod w) f b :=
 λ _ _ ha hb=>Prod.ext ha hb
private lemma timelyProdStd {W:Type} {α:W->Type} (x y w:Slab α) (f:x.Hom (y.prod w))
  (a:x.Timely y ((AddMonoidHom.fst y.A w.A).comp f))
  (b:x.Timely w ((AddMonoidHom.snd y.A w.A).comp f)):x.Timely (y.prod w) f:=by
 intro p;erw [Slab.dawn_prod,Test.add_pull]
 apply Test.add_le.mpr
 constructor
 · erw [Test.pull_pull];exact a p
 · erw [Test.pull_pull];exact b p
lemma sink_prod {f:Link x (y.prod w)}
   (h:((fst y w).comp f).Sink ω) (k:((snd y w).comp f).Sink ω) :
   f.Sink ω:=by
 have t:=h.target.prod k.target
 refine ⟨h.source,t, ?_, ?_⟩
 · have a:=h.timely
   have b:=k.timely
   (revert b;revert a;refine (askWire (prodLinkCtx f) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here;rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here;rfl;rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here))));intro ρ a b)
   exact timelyProdStd ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2 a b
 · rw [Bed.rate_prod _ h.target k.target]
   apply le_trans _ (add_le_add h.bound k.bound)
   rw [← aspect_price f h.source t (face_fst ..), <- aspect_price f h.source t (face_snd ..)]
   apply Scan.pair_le _ _ _ _ (h.source.prod t).sound
   (refine (askWire (prodLinkCtx f) _ (d := ?_)).use ?_;(constructor;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here;rfl;rfl)));intro ρ);exact pairMixStd ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
lemma Sink.pair {f:Link x y} {g:Link x w}
   (h:f.Sink ω) (k:g.Sink ω):(f.pair g).Sink ω:=by
 apply sink_prod
 · have e:(fst y w).comp (f.pair g)=f:=by (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) w (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) g (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here1))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;exact here2;rfl;rfl);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here;rfl;rfl);rfl;rfl);exact here1));rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,x⟩,y⟩,w⟩,f⟩,g⟩);rfl
   exact Eq.mpr (congrArg (Sink ω) e) h
 · have e:(snd y w).comp (f.pair g)=g:=by (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) w (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here))) g (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here2))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;exact prev here2;rfl;rfl);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here2;exact prev here2;exact here1;exact here;rfl;rfl);rfl;rfl);exact here));rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,x⟩,w⟩,y⟩,f⟩,g⟩);rfl
   exact Eq.mpr (congrArg (Sink ω) e) k
end Link
end Press
end EllipticRank
end NumberTheory
end OAI
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} {ω:Oracle.Eye}
abbrev Bed.rate' (ω:Oracle.Eye) (x:Bed z) (_:x.Ready):=x.rate ω
lemma plot_bed_reader {P:Probe} {x:P->Bed z}
   (hx:Plot x):Plot (λi=>(x i).stage.rateRead):=by
 apply Transfer.Prog.plot_read
 apply Transfer.Prog.plot_push
 · exact constPlot
 · apply Transfer.Prog.plot_read
   apply Transfer.Prog.plot_push
   · exact constPlot
   · exact hx
namespace Link
variable {x:Bed z} {I:Obj.{0}} [HFinite I]
def proj (y:(Arr I (beds z))) (i:I):Link (Bed.pi y) (y i) :=
 (by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend Pin21.start I constV) z.2 constV) y (typeV (pushV (pushV emptyV here1) (typeV (pushV emptyV here))))) i here2) _ (d := ?_)).pick ?_;(constructor;(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;(apply typeV;apply pushV;apply emptyV;exact here2);exact here1;exact here;rfl;rfl)));exact (λρ=>(Bed.basket ρ.1.2).2 ρ.2))
end Link
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} {ω:Oracle.Eye}
namespace Link
variable {x:Bed z} {I:Obj.{0}} [HFinite I]
private lemma projFaceStd {W:Type} {α:W->Type} {I:Type}
  (y:I->Slab α) (i:I) (hf:Finite I) :
  faceStd (Bed.basket y).1 (y i) ((Bed.basket y).2 i):=by
 rw [Bed.basket_eq y hf]
 letI := @Fintype.ofFinite I hf
 refine ⟨λp => ?_,_, .proj .., λ _=>rfl⟩
 rw [Slab.dawn_pi]
 exact Test.le_total (λj=>(y j).dawn.pull (λt:(Slab.pi y).A=>t j)) i
private lemma piTimelyStd {W:Type} {α:W->Type} {I:Type}
  (x:Slab α) (y:I->Slab α) (hf:Finite I):∀ f:x.Hom (Bed.basket y).1,
  (∀ i,x.Timely (y i) (((Bed.basket y).2 i).comp f))->x.Timely (Bed.basket y).1 f:=by
 rw [Bed.basket_eq y hf]
 letI := @Fintype.ofFinite I hf
 intro f a p
 rw [Slab.dawn_pi,Test.sum_pull]
 apply Test.sum_le.mpr
 intro i _
 rw [Test.pull_pull];exact a i p
private lemma piMixStd {W:Type} {α:W->Type} {I:Type}
  (x:Slab α) (y:I->Slab α) (hf:Finite I):∀ f:x.Hom (Bed.basket y).1, ∀ a b,
  (∀ i,(Bed.basket y).2 i (x.mix (Bed.basket y).1 f a) =
   (Bed.basket y).2 i (x.mix (Bed.basket y).1 f b)) →
  x.mix (Bed.basket y).1 f a=x.mix (Bed.basket y).1 f b:=by
 rw [Bed.basket_eq y hf]
 exact λ _ _ _=>funext
lemma face_proj (y:(Arr I (beds z))) (i:I):(proj y i).Face:=by
 have hf:=(inferInstance:HFinite I).out;(revert hf;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (frameCtx z) I constV) y (typeV (pushV (pushV emptyV here) (typeV (pushV emptyV here1))))) i here1) _).use ?_;rintro ⟨⟨⟨⟨_,F⟩,I⟩,y⟩,i⟩ hf);exact projFaceStd y i hf
variable {y:(Arr I (beds z))} [z.G.Small I]
private abbrev piLinkCtx (f:Link x (Bed.pi y)) :=
 let D:=(Pin21.extend (Pin21.extend (Pin21.extend (frameCtx z) I constV) x (typeV (pushV emptyV here1))) y (typeV (pushV (pushV emptyV here1) (typeV (pushV emptyV here2)))))
 let J:Image D (links x (Bed.pi y)):=(by constructor;apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact here2;exact prev here2;exact here;rfl;rfl)
 have a:Val D (links x (Bed.pi y)) (a:=λ _=>Type) (λρ=>Slab.Hom ρ.1.2 (Bed.basket ρ.2).1):=J.val
 Pin21.extend D f a
private lemma timely_pi (f:Link x (Bed.pi y))
  (a:∀ i,((proj y i).comp f).Timely):f.Timely:=by
 have hf:=(inferInstance:HFinite I).out;(revert a;revert hf;refine (askWire (piLinkCtx f) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply finiteAt;exact prev here2);(apply impV;(apply everyV;(case h=>exact prev here2);(case k=>intro;apply laterV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply typeV;apply pushV;apply emptyV;exact prev (prev (prev here2)));exact here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev (prev (prev here2));exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply typeV;apply pushV;apply emptyV;exact prev (prev (prev here2)));exact here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev (prev (prev here2));exact here2;exact here;rfl;rfl);exact here1;rfl;rfl));rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact prev (prev here2);exact here1;rfl;rfl);exact here))));intro ρ hf);exact piTimelyStd ρ.1.1.2 ρ.1.2 hf ρ.2
private lemma match_pi (f:Link x (Bed.pi y)) :
  Scan.MatchMany f.mix (opack λi=>aspect f (proj y i)):=by
 have hf:=(inferInstance:HFinite I).out;(revert hf;refine (askWire (piLinkCtx f) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply finiteAt;exact prev here2);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact prev (prev here2);exact here1;rfl;rfl);rfl;rfl);rfl;rfl);exact prev here2;(apply packInterD;(case hi=>exact prev here2);(case hj=>(apply typeV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact prev (prev here2);exact here1;rfl;rfl);rfl;rfl);rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev (prev (prev here2));exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply typeV;apply pushV;apply emptyV;exact prev (prev (prev here2)));exact here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev (prev (prev here2));exact here2;exact here;rfl;rfl);exact here1;rfl;rfl));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact prev (prev here2);exact here1;rfl;rfl);exact here;rfl;rfl))));intro ρ hf);exact piMixStd ρ.1.1.2 ρ.1.2 hf ρ.2
private lemma legal_aspect_proj (f:Link x (Bed.pi y)) :
   Legal (λi=>aspect f (proj y i)):=by
 refine legal_fun λP u hu => ?_
 apply Transfer.Prog.plot_read
 apply Transfer.Prog.plot_push
 · apply Transfer.Prog.plot_push
   · apply Transfer.Prog.plot_push
     · exact constPlot
     · exact (legal_ieval_const y).map hu
   · apply Transfer.Prog.plot_read
     apply Transfer.Prog.plot_push
     · exact constPlot
     · exact hu
 · exact constPlot
lemma sink_pi (hx:x.Ready) {f:Link x (Bed.pi y)}
   (h:∀ i,((proj y i).comp f).Sink ω):f.Sink ω:=by
 have t:=Bed.Ready.pi λi=>(h i).target
 refine ⟨hx,t,?_,?_⟩
 · exact timely_pi f λi=>(h i).timely
 · rw [Bed.rate_pi _ (λi=>(h i).target)]
   let g:=opack λi=>aspect f (proj y i)
   refine (Scan.many_le ω _ g (hx.prod t).sound ?_).trans ?_
   · exact match_pi f
   refine Scale.sum_mono ?_ ?_ ?_
   · change Legal λi=>Scan.hs ω (g i) (hx.prod t).sound
     refine legal_fun λP u hu => ?_
     exact plot_reads (r:=λi=>(Scan.one (g (u i))).reader) (Scan.plot_one_reader constPlot ((legal_ieval_const g).map hu))
      (λi=>(Scan.recOne ω _ (hx.prod t).sound).reads)
   · change Legal λi=>Bed.rate' ω (y i) (h i).target
     refine legal_fun λP u hu => ?_
     exact plot_reads (r:=λi=>(Bed.stage (y (u i))).rateRead) (plot_bed_reader (z:=z) (x:=λi=>y (u i)) ((legal_ieval_const y).map hu))
      (λi=>(h (u i)).target.sound.rate_reads ω)
   · intro i
     letI:=Scale.Small.testable z.G I
     have he:g i=aspect f (proj y i):=opack_apply (legal_aspect_proj f) i
     rw [he,
      aspect_price f hx t (face_proj ..)]
     exact (h i).bound
end Link
namespace Bed
def Mirror (ω:Oracle.Eye) (x:Bed z):=(Link.refl x).Sink ω
variable {x y:Bed z}
lemma Mirror.ready (h:x.Mirror ω):x.Ready:=h.source
lemma Mirror.face (h:y.Mirror ω) (hx:x.Ready) {f:Link x y}
  (e:f.Face):f.Sink ω:=by
 have a:=h.pre e hx
 rwa [show (Link.refl y).comp f=f from by (refine (ask (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) f (typeV (pushV (pushV (pushV emptyV here2) here1) here))) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,x⟩,y⟩,f⟩);rfl] at a
lemma Mirror.prod (hx:x.Mirror ω) (hy:y.Mirror ω) :
   (x.prod y).Mirror ω:=by
 apply Link.sink_prod
 · rw [show (Link.fst _ _).comp (Link.refl (x.prod y))=Link.fst _ _ from by (refine (ask (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩);rfl]
   exact hx.face (hx.ready.prod hy.ready) (Link.face_fst ..)
 · rw [show (Link.snd _ _).comp (Link.refl (x.prod y))=Link.snd _ _ from by (refine (ask (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩);rfl]
   exact hy.face (hx.ready.prod hy.ready) (Link.face_snd ..)
lemma Mirror.pi {I:Obj.{0}} [HFinite I] [z.G.Small I] {x:(Arr I (beds z))}
  (h:∀ i,Mirror ω (x i)):(pi x).Mirror ω:=by
 have a:=Ready.pi (λi=>(h i).ready)
 refine Link.sink_pi a (λi => ?_)
 rw [show (Link.proj x i).comp (Link.refl (Bed.pi x))=Link.proj x i from by (refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (frameCtx z) I constV) x (typeV (pushV (pushV emptyV here) (typeV (pushV emptyV here1))))) i here1) _).use ?_;rintro ⟨⟨⟨⟨_,F⟩,I⟩,x⟩,i⟩);rfl]
 exact (h i).face a (Link.face_proj ..)
end Bed
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} (ω:Oracle.Eye)
def songs (x:Bed z) (v:Mode z):Obj.{1} :=
 (by refine obj (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) ?_;exact (λρ=>Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A))
abbrev Song (x:Bed z) (v:Mode z):Type 1:=songs x v
namespace Song
variable {x y:Bed z} {v:Mode z}
instance:Zero (Song x v):=⟨(by refine (im (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) _).pick ?_;exact (λρ=>0))⟩
instance:Add (Song x v):=⟨λt u=>(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) u (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) _).pick ?_;exact (λρ=>ρ.1.2+ρ.2))⟩
instance:LE (Song x v):=⟨λt u=>(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) u (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) ?_;exact (λρ=>ρ.1.2<=ρ.2))⟩
def pull (t:Song y v) (f:Link x y):Song x v:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) y (typeV (pushV emptyV here1))) x (typeV (pushV emptyV here2))) t (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) f (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here1) here2))) _).pick ?_;exact (λρ=>Test.pull ρ.1.2 (DFunLike.coe ρ.2)))
def play (t:Song x v):Reel x.stage v:=(by refine (im (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) _ (d := ?_)).pick ?_;(constructor;(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;rfl;rfl);exact here2));exact (λρ=>Slab.play ρ.1.2 ρ.2))
def reader (t:Song x v) :=
 t.play.reader - (0:Song x v).play.reader
def gross (t:Song x v):=t.play.fare ω
def price (t:Song x v):=t.gross ω - (0:Song x v).gross ω
def Clear (t:Song x v) :=
 (show Prop from by refine pred (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) ?_;exact (λρ=>Test.Additive ρ.2/\Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2))
def Bound (t:Song x v) (H:(fixed ℝ)):=(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) H constV) ?_;exact (λρ=>Test.Bounded ρ.1.2 ρ.2))
structure Good (t:Song x v):Prop where
 ready:x.Ready
 clear:t.Clear
 bounded:∃ H,z.G.Mod H/\t.Bound H
variable {t u:Song x v}
lemma Good.play (h:t.Good):t.play.Good:=by
 refine ⟨h.ready.sound, ?_, ?_⟩
 · have c:=h.clear
   (revert c;refine (askWire (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;exact here1;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;exact here1;exact here;rfl;rfl))));intro ρ c);exact c.2.pull
 · obtain ⟨a,ma,hx⟩:=h.ready.bounds
   obtain ⟨b,mb,bt⟩:=h.bounded
   refine ⟨max a b,ma.max mb,?_⟩
   (revert bt;revert hx;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) a constV) b constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;exact here1);(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;rfl;rfl);(apply mapV₂;exact here1;exact here)))));intro ρ hx bt)
   exact ⟨hx.mono (le_max_left ..),
    Test.bounded_pull.mpr (bt.mono (le_max_right ..))⟩
lemma good_zero (hx:x.Ready) (v):Good (0:Song x v) :=
 ⟨hx,by (refine (ask (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,v⟩,x⟩);simp,
  0,z.G.mod_zero,by (refine (ask (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,v⟩,x⟩);simp⟩
lemma Good.add (h:t.Good) (k:u.Good):(t+u).Good:=by
 obtain ⟨a,p,r⟩:=h.bounded
 obtain ⟨b,q,s⟩:=k.bounded
 refine ⟨h.ready, ?_,max a b,p.max q,?_⟩
 · have i:=h.clear
   have j:=k.clear
   (revert j;revert i;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) u (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1);(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here;rfl;rfl)))));intro ρ i j);exact ⟨i.1.add j.1,i.2.add j.2⟩
 · (revert s;revert r;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) u (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) a constV) b constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here1);(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev (prev here2);exact here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;rfl;rfl);(apply mapV₂;exact here1;exact here)))));intro ρ r s)
   exact Test.bounded_add.mpr ⟨r.mono (le_max_left ..),s.mono (le_max_right ..)⟩
lemma Good.pull (h:t.Good) (f:Link y x) (hy:y.Ready):(t.pull f).Good:=by
 obtain ⟨a,p,r⟩:=h.bounded
 refine ⟨hy, ?_,a,p,?_⟩
 · have i:=h.clear
   (revert i;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2))) t (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) f (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here1) here2))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here1);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here;rfl;rfl))));intro ρ i);exact ⟨i.1.pull ρ.2,i.2.pull⟩
 · (revert r;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2))) t (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) f (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here1) here2))) a constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev (prev here2);exact here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;rfl;rfl);exact here)));intro ρ r);exact Test.bounded_pull.mpr r
lemma Good.record (h:t.Good):Record ω t.play (t.gross ω) :=
 h.play.record _
lemma Good.reads (h:t.Good):Reads z ω t.reader (t.price ω) :=
 (h.record ω).reads.sub ((good_zero h.ready v).record ω).reads
@[simp] theorem price_zero:(0:Song x v).price ω=0:=sub_self _
private lemma play_mono_std {W:Type} {α:W->Type} {P:Ports} (x:Slab α)
  (t u:Test P x.A) (l:t<=u):(x.play t).scene<=(x.play u).scene:=by
 rw [Slab.scene_play,Slab.scene_play]
 exact add_le_add le_rfl (Test.pull_mono l _)
lemma Good.mono (h:t.Good) (k:u.Good) (l:t<=u) :
  t.price ω<=u.price ω:=by
 unfold price
 refine sub_le_sub ((h.record ω).mono (k.record ω) ?_) le_rfl
 (revert l;refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) u (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here;rfl;rfl))));intro ρ l)
 exact play_mono_std ρ.1.1.2 ρ.1.2 ρ.2 l
def prod (t:Song x v) (s:Song y v):Song (x.prod y) v :=
 t.pull (.fst x y)+s.pull (.snd x y)
lemma Good.prod (h:t.Good) {s:Song y v} (k:s.Good):(t.prod s).Good :=
 let r:=h.ready.prod k.ready
 (h.pull _ r).add (k.pull _ r)
private lemma sameFareStd (F:Frame) (x y:Slab F.C.tokens.Sym) (v:Option F.K.V)
  (t:Test (Clock.ports F.K v) x.A) (s:Test (Clock.ports F.K v) y.A) (w:Oracle.World) :
  (F.reader.table w).fare v ((x.prod y).play (t.pull Prod.fst+s.pull Prod.snd)) =
  (F.reader.table w).fare v ((x.play t).prod (y.play s)):=by
 rw [Slab.play_prod] <;> rfl
private abbrev pairSongCtx (t:Song x v) (s:Song y v):=(Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) v (typeV (pushV emptyV here2))) t (typeV (pushV (pushV (pushV emptyV (prev here2)) here) here2))) s (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here1) here2)))
private lemma firstSongVal (t:Song x v) (s:Song y v) :
  Val (pairSongCtx t s) (t.pull (Link.fst x y)) (a:=λρ=>Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.2) (ρ.1.1.1.1.2.A×ρ.1.1.1.2.A))
   (λρ=>Test.pull ρ.1.2 Prod.fst):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);rfl;rfl)
private lemma secondSongVal (t:Song x v) (s:Song y v) :
  Val (pairSongCtx t s) (s.pull (Link.snd x y)) (a:=λρ=>Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.2) (ρ.1.1.1.1.2.A×ρ.1.1.1.2.A))
   (λρ=>Test.pull ρ.2 Prod.snd):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);exact here;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);rfl;rfl)
private lemma bothSongVal (t:Song x v) (s:Song y v) :
  Val (pairSongCtx t s) (t.prod s) (a:=λρ=>Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.2) (ρ.1.1.1.1.2.A×ρ.1.1.1.2.A))
   (λρ=>Test.pull ρ.1.2 Prod.fst+Test.pull ρ.2 Prod.snd):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);exact firstSongVal t s;exact secondSongVal t s;rfl;rfl)
private lemma prodReaderEq (t:Song x v) (s:Song y v) :
  (t.prod s).play.reader=(t.play.prod s.play).reader:=by
 (refine (ask (pairSongCtx t s) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);rfl;rfl);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;rfl;rfl);(exact bothSongVal t s);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;rfl;rfl);rfl;rfl);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;exact prev (prev here2);exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact here2;exact prev here2;exact here;rfl;rfl);rfl;rfl);rfl;rfl)));intro ρ)
 exact funext (sameFareStd ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)
lemma gross_prod (h:t.Good) {s:Song y v} (k:s.Good) :
  (t.prod s).gross ω=t.gross ω+s.gross ω:=by
 exact ((h.prod k).record ω).same_read ((h.record ω).prod (k.record ω))
  λw=>congrArg (λf:Oracle.Read=>f w) (prodReaderEq t s)
private lemma zeroTestProd {P:Ports} (A B:Type) :
  (0:Test P (A×B))=(0:Test P A).pull Prod.fst+(0:Test P B).pull Prod.snd:=by
 simp
lemma gross_zero_prod (hx:x.Ready) (hy:y.Ready) (v) :
  (0:Song (x.prod y) v).gross ω=(0:Song x v).gross ω+(0:Song y v).gross ω:=by
 rw [← gross_prod ω (good_zero hx v) (good_zero hy v)]
 congr 1;(refine (ask (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;exact here;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl);rfl;rfl);rfl;rfl)));intro ρ);exact zeroTestProd ρ.1.2.A ρ.2.A
lemma price_prod (h:t.Good) {s:Song y v} (k:s.Good) :
  (t.prod s).price ω=t.price ω+s.price ω:=by
 rw [price,gross_prod ω h k,gross_zero_prod ω h.ready k.ready,price,price]
 ring
end Song
end Press
namespace Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
namespace Song
variable {z:Input} (ω:Oracle.Eye) {x:Bed z} {v:Mode z} {t u:Song x v}
def late (t:Song x v) (d):Song (x.late d) v:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) d constV) _ (d := ?_)).pick ?_;(constructor;(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here;rfl;rfl)));exact (λρ=>Test.shift ρ.1.2 ρ.2))
lemma Good.late (h:t.Good) {d} (hd:z.G.Mod d):(t.late d).Good:=by
 obtain ⟨a,m,l⟩:=h.bounded
 refine ⟨h.ready.late hd, ?_,a+d,m.add hd,?_⟩
 · have c:=h.clear
   (revert c;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) d constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here;rfl;rfl))));intro ρ c);exact ⟨c.1.shift _,c.2.shift⟩
 · (revert l;refine (askWire (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) d constV) a constV) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;rfl;rfl);(apply mapV₂;exact here;exact here1))));intro ρ l);exact l.shift ρ.1.2
private lemma give {W:Type} {α:W->Type} {c:Ctx α} {P:Ports}
   (t:Test P c.Ω) (d):t.Stitch (Tape.step c d (P:=Clock.dry)).scene (t.shift d):=by
 simpa using Test.Stitch.carry t id 0 d (by simp:(t.pull id).shift 0<=t)
   (Tape.step_read c d id (P:=Clock.dry))
private def mergeable (F:Frame) (v M:Option F.K.V) {C D E:Gems.Ctx F.C.tokens.Sym}
  (X:Tape C (F.K.ports v)) (Y:Tape D (F.K.ports v)) (B:Tape E (F.K.ports M)) :=
 ∀ w,Window F C w->(F.reader.table w).fare v X ≤
  (F.reader.table w).fare v Y+(F.reader.table w).fare M B
lemma mergeable_of_stitch {F:Frame} {v:Option F.K.V} {C:Gems.Ctx F.C.tokens.Sym}
  {X Y:Tape C (F.K.ports v)} {B:Tape C (F.K.ports none)}
  (h:Y.scene.Stitch B.scene X.scene):mergeable F v none X Y B :=
 λ _ hw=>hw.db.merge h
def canMerge {z:Input} {v M:Mode z} {C D E:Stage z}
  (X:Reel C v) (Y:Reel D v) (B:Reel E M) :=
 (show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) C (typeV (pushV emptyV here1))) X (typeV (pushV (pushV (pushV emptyV here2) here) here1))) D (typeV (pushV emptyV (prev here2)))) Y (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here) (prev here2)))) M (typeV (pushV emptyV (prev (prev (prev here2)))))) E (typeV (pushV emptyV (prev (prev (prev (prev here2))))))) B (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) here) here1))) ?_;exact λρ=>mergeable ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2)
lemma readMerge {z:Input} {v M:Mode z} {C D E:Stage z}
  {X:Reel C v} {Y:Reel D v} {B:Reel E M} (s:canMerge X Y B) :
  ∀ w,window C w->X.reader w<=Y.reader w+B.reader w:=by
 (revert s;refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) C (typeV (pushV emptyV here1))) X (typeV (pushV (pushV (pushV emptyV here2) here) here1))) D (typeV (pushV emptyV (prev here2)))) Y (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here) (prev here2)))) M (typeV (pushV emptyV (prev (prev (prev here2)))))) E (typeV (pushV emptyV (prev (prev (prev (prev here2))))))) B (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here2)))))) here) here1))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev (prev (prev here2)))));exact prev (prev (prev (prev (prev here2))));exact prev (prev (prev (prev here2)));exact prev (prev (prev here2));exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here);(apply everyV;(case h=>apply constV);(case k=>intro;apply laterV;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev (prev (prev (prev here2))))));exact prev (prev (prev (prev (prev here2))));exact here);(apply leAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev (prev (prev (prev here2))))));exact prev (prev (prev (prev (prev here2))));exact prev (prev (prev (prev (prev (prev here2)))));exact prev (prev (prev (prev here2)));rfl;rfl);exact here;rfl;rfl);(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev (prev (prev (prev here2))))));exact prev (prev (prev here2));exact prev (prev (prev (prev (prev (prev here2)))));exact prev (prev here2);rfl;rfl);exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;apply constV;apply constV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev (prev (prev (prev (prev (prev here2))))));exact here2;exact prev here2;exact here1;rfl;rfl);exact here;rfl;rfl))));rfl))));intro ρ s)
 exact s
private lemma ahead {W:Type} {α:W->Type} {P:Ports}
  (x:Slab α) (t:Test P x.A) (d:ℝ) :
  (x.play t).scene.Stitch (Tape.step x.c d (P:=Clock.dry)).scene
   ((x.late d).play (t.shift d)).scene:=by
 rw [Slab.scene_late]
 exact give _ d
private lemma behind {W:Type} {α:W->Type} {P:Ports}
  (x:Slab α) (t:Test P x.A) (d:ℝ) :
  ((x.late d).play (t.shift d)).scene.Stitch (Tape.step x.c (-d) (P:=Clock.dry)).scene
   (x.play t).scene:=by
 rw [Slab.scene_late]
 simpa using! give ((x.play t).scene.shift d) (-d)
private lemma near {W:Type} {α:W->Type} {P:Ports}
  (x:Slab α) (t u:Test P x.A) (d:ℝ) (l:0<=d) (q:t<=u.shift d) :
  (x.play u).scene.Stitch (Tape.step x.c d (P:=Clock.dry)).scene (x.play t).scene:=by
 apply (give _ d).down
 rw [Slab.scene_play,Slab.scene_play,Test.add_shift,Test.pull_shift]
 exact add_le_add (Test.le_shift _ l) (Test.pull_mono q _)
lemma gross_late (h:t.Good) {d} (hd:z.G.Mod d) :
   (t.late d).gross ω=t.gross ω+z.G.res d*x.rate ω:=by
 let r:=h.record ω
 let s:=(h.late hd).record ω
 apply le_antisymm
 · refine s.stitch r (h.ready.sound.step ω (cold z) hd) ?_
   apply readMerge
   (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) d constV) v (typeV (pushV emptyV here2))) t (typeV (pushV (pushV (pushV emptyV (prev here2)) here) here2))) _ (d := ?_)).use ?_;(constructor;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here1;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here1;exact prev here2;exact here;exact here2;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here1;exact prev here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply emptyV;exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply emptyV;exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;rfl;rfl);exact here2;rfl;rfl)));intro ρ)
   apply mergeable_of_stitch
   exact ahead ρ.1.1.1.2 ρ.2 ρ.1.1.2
 · have a:t.gross ω<=(t.late d).gross ω+z.G.res (-d)*x.rate ω:=by
    refine r.stitch s (h.ready.sound.step ω (cold z) hd.neg) ?_
    apply readMerge
    (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) v (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here) here1))) d constV) _ (d := ?_)).use ?_;(constructor;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact prev here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact prev here2;exact here1;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply emptyV;exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply emptyV;exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;rfl;rfl);(apply mapV;exact here);rfl;rfl)));intro ρ)
    apply mergeable_of_stitch
    exact behind ρ.1.1.1.2 ρ.1.2 ρ.2
   rw [Scale.res_neg d] at a
   linarith
private lemma zeroTestLate {P:Ports} (A:Type) (d:ℝ) :
 (0:Test P A)=(0:Test P A).shift d:=by simp
lemma price_late (h:t.Good) {d} (hd:z.G.Mod d):(t.late d).price ω=t.price ω:=by
 rw [price,price,show (0:Song (x.late d) v)=late 0 d from by (refine (ask (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) d constV) _).use ?_;intro ρ);exact zeroTestLate ρ.1.2.A ρ.2,
   gross_late ω h hd,gross_late ω (good_zero h.ready v) hd]
 ring
lemma tiny (h:t.Good) (k:u.Good) {d} (hd:z.G.Tiny d) (l:0<=d)
  (q:(show Prop from by refine pred (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) u (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) d constV) ?_;exact (λρ=>ρ.1.1.2<=Test.shift ρ.1.2 ρ.2))):t.price ω<=u.price ω:=by
 have a:=(h.record ω).stitch (k.record ω)
  (h.ready.sound.step ω (cold z) hd.mod) (by
   apply readMerge
   (revert q;revert l;refine (ask (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend Pin21.start d constV) z.f constV) v (typeV (pushV emptyV here))) x (typeV (pushV emptyV here1))) t (typeV (pushV (pushV (pushV emptyV here2) here1) here))) u (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply leAt;apply constV;exact prev (prev (prev here2)));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1;exact here;exact prev (prev (prev here2)));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here2;exact here;rfl;rfl);(apply dataD;apply pushV;apply emptyV;exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);(apply dataD;apply pushV;apply emptyV;exact prev (prev here2);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;rfl;rfl);exact prev (prev (prev here2));rfl;rfl)))));intro ρ l q)
   apply mergeable_of_stitch
   exact near ρ.1.1.2 ρ.1.2 ρ.2 ρ.1.1.1.1.1.2 l q)
 rw [show z.G.res d=0 from Scale.res_eq (show AlmostEq z.G.v d (0:z.G.R).val from AlmostEq.ofTiny hd),zero_mul,add_zero] at a
 exact sub_le_sub a le_rfl
end Song
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth OAI.NumberTheory.RankCircuits.Flow Press Engine
variable (F:Frame)
structure SocketKind where
 a:Shape F.g
 lot:Bundle F.C.tokens a
 r:Voice a
structure SocketType where
 a:Shape F.g
 r:Voice a
abbrev letters:Alphabet where
 Tag:=SocketKind F
 Target:=SocketType F
 Coef k t:=k.a.Hom t.a×(k.r.Band →+ t.r.Band)
 Sensor t:=F.Cmd t.r
abbrev V:=Option F.K.V
variable {F}
variable {a b:Shape F.g}
abbrev Amp (t:(letters F).Target):=t.a.Label×t.r.Band
abbrev port (F:Frame) (a:Shape F.g):(letters F).Target:=⟨a,.std a⟩
def eye (F:Frame) (a:Shape F.g):(letters F).Sensor (port F a) :=
 λ _=>Test.exact 0 id
variable {k:(letters F).Tag} {t:(letters F).Target}
abbrev liftHom {g:Grid} {a b:Shape g} (f:a.Hom b):a.Label →+ b.Label :=
 (f.compLeft _).toAddMonoidHom
@[simp] theorem liftHom_apply {g:Grid} {a b:Shape g} (f:a.Hom b) (x) (i) :
 liftHom f x i=f (x i):=rfl
def amp:(letters F).Coef k t →+ (k.r.Band →+ Amp t) where
 toFun c:=((liftHom c.1).comp k.r.cast).prod c.2
 map_zero':=AddMonoidHom.ext λ _=>rfl
 map_add' _ _:=AddMonoidHom.ext λ _=>rfl
@[simp] theorem amp_apply (c:(letters F).Coef k t) (x) :
 amp c x=(liftHom c.1 (k.r.cast x),c.2 x):=rfl
def route (F:Frame) {a b:Shape F.g} (f:a.Hom b) :
  (letters F).WireMap (port F a) (port F b):=λ _=>{
 toFun c:=(f.comp c.1,(liftHom f).comp c.2)
 map_zero':=Prod.ext (LinearMap.ext λ _=>f.map_zero)
  (AddMonoidHom.ext λ _=>(liftHom f).map_zero)
 map_add' _ _:=Prod.ext (LinearMap.ext λ _=>f.map_add ..)
  (AddMonoidHom.ext λ _=>(liftHom f).map_add ..)
}
def wire (F:Frame) {a b:Shape F.g} (f:a.Hom b) :
  Amp (port F a) →+ Amp (port F b) :=
 (liftHom f).prodMap (liftHom f)
def δ {α}:Option α->(ℝ →+ ℝ)
  | none=>0
  | some _ => .id _
def hurdle (F:Frame):V F->ℝ
  | none=>1
  | some _=>F.depth
def ping (s:(letters F).Sensor t) (d:ℝ) :
    (v:V F)->Test (F.K.ports v) (Amp t)
  | none=>Test.exact 1 Prod.fst
  | some v=>((s v).shift (F.depth+d)).pull Prod.snd
variable (s:(letters F).Sensor t) (v:V F)
@[simp] theorem ping_none (d):ping s d none=Test.exact 1 Prod.fst:=rfl
@[simp] theorem ping_some (d u) :
 ping s d (some u)=((s u).shift (F.depth+d)).pull Prod.snd:=rfl
lemma ping_shift (d e) :
  ping s (d+e) v=(ping s d v).shift (δ v e):=by
 cases v <;> simp [δ, <- Test.pull_shift,add_assoc]
lemma δ_nn {α} (u:Option α) {d} (h:0<=d):0<=δ u d:=by cases u <;> simp [δ,h]
lemma ping_mono {d e} (l:d<=e):ping s d v<=ping s e v:=by
 rw [show e=d+(e-d) by ring,ping_shift]
 exact Test.le_shift _ (δ_nn _ (sub_nonneg.mpr l))
def SensorOk (s:(letters F).Sensor t):=F.Valid s
lemma ok_eye:SensorOk (eye F a):=by
 intro u
 exact ⟨Test.additive_exact _ (.id _),Test.bounded_exact.mpr le_rfl,Qualified.exact⟩
variable {s} {d:ℝ}
lemma SensorOk.additive (h:SensorOk s):(ping s d v).Additive:=by
 cases v
 · exact Test.additive_exact _ (.fst t.a.Label t.r.Band)
 · exact ((h _).1.shift _).pull (.snd t.a.Label t.r.Band)
lemma SensorOk.qualified (h:SensorOk s) :
  Qualified (admits F.book v) (ping s d v):=by
 cases v
 · exact Qualified.exact
 · exact (h _).2.2.shift.pull
lemma SensorOk.bounded (h:SensorOk s) :
    (ping s d v).Bounded (hurdle F v+δ v d):=by
  cases v with
  | none=>simp [hurdle,δ]
  | some u =>
    simp [hurdle,δ]
    simpa using (h u).2.1.shift (F.depth+d)
@[simp] theorem ping_eye_some (u) :
 ping (eye F a) d (some u)=Test.exact (F.depth+d) Prod.snd:=by simp [eye]
lemma ping_wire (f:a.Hom b) :
   (ping (eye F b) d v).pull (wire F f)<=ping (eye F a) d v:=by
 cases v
 · rw [ping_none,ping_none,Test.exact_pull]
   exact Test.exact_le.mpr λ _ _ h=>congrArg (liftHom f) (h.eq le_rfl)
 · rw [ping_eye_some,ping_eye_some,Test.exact_pull]
   exact Test.exact_le.mpr λ _ _ h=>congrArg (liftHom f) (h.eq le_rfl)
abbrev Material (F:Frame):=Slab F.C.tokens.Sym
abbrev seed (k:(letters F).Tag) (d:ℝ):Material F where
  c:=k.lot.ctx
  A:=k.r.Band
  code:=k.r.code
  peel:=k.r.cast
  left:=k.r.cast_code
  s _:=d
  additive p:=by
    refine Test.Additive.pull (Ω:=k.a.Label) ?_ k.r.cast
    first | unfold Gems.Ctx.reveals | unfold OAI.NumberTheory.RankCircuits.Flow.Ctx.reveals
    apply Test.additive_sum
    intro i _
    exact Test.additive_exact _
      (liftHom ((LinearMap.proj i).comp k.lot.coords.toLinearMap))
abbrev temper (v:V F) (j:(letters F).Key):Material F :=
 seed j.tag (δ v j.time)
end Forge
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} (ω:Oracle.Eye) {x y:Bed z} {v:Mode z}
def Link.inl (x y:Bed z):Link x (x.prod y) :=
 .pair (.refl x) 0
namespace Song
private abbrev prodSongCtx (t:Song (x.prod y) v) :=
 let D:=(Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2)))
 let J:Image D (songs (x.prod y) v):=(by constructor;apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here2;apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev here2;exact here1;exact here;rfl;rfl)
 have a:Val D (songs (x.prod y) v) (a:=λ _=>Type 1) (λρ=>Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) (Slab.prod ρ.1.2 ρ.2).A):=J.val
 Pin21.extend D t a
section
variable (t:Song (x.prod y) v) (u:Song y v) (B H d:fixed ℝ)
private abbrev trCtx:=(Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (prodSongCtx t) u (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here1))) B constV) H constV) d constV)
private lemma trFrame:Val (trCtx t u B H d) (z.f)
  (a:=λρ=>Frame) (λρ=>ρ.1.1.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev (prev (prev here2)))))
private lemma trV:Val (trCtx t u B H d) (v)
  (a:=λρ=>Option ρ.1.1.1.1.1.1.1.1.2.K.V) (λρ=>ρ.1.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev (prev here2))))
private lemma trX:Val (trCtx t u B H d) (x)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>ρ.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev here2)))
private lemma trY:Val (trCtx t u B H d) (y)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>ρ.1.1.1.1.1.2):=by
 exact prev (prev (prev here2))
private lemma trQ:Val (trCtx t u B H d) (x.prod y)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>(ρ.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;exact trY t u B H d;rfl;rfl)
private lemma trL:Val (trCtx t u B H d) (y.late d)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>(ρ.1.1.1.1.1.2.late ρ.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trY t u B H d;exact here;rfl;rfl)
private lemma trPull:Val (trCtx t u B H d) (t.pull (Link.inl x y))
  (a:=λρ=>Test (ρ.1.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2.A) (λρ=>Test.pull ρ.1.1.1.1.2 (λa=>(a,0))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trQ t u B H d;exact trX t u B H d;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;exact trX t u B H d;exact trY t u B H d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;exact trY t u B H d;rfl;rfl);rfl;rfl);rfl;rfl)
private lemma trAdd:Val (trCtx t u B H d) (t+u.pull (.snd x y))
  (a:=λρ=>Test (ρ.1.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.1.2) (ρ.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.2).A) (λρ=>ρ.1.1.1.1.2+Test.pull ρ.1.1.1.2 (λp:(ρ.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.2).A=>Prod.snd p)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trQ t u B H d;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trY t u B H d;exact trQ t u B H d;exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;exact trY t u B H d;rfl;rfl);rfl;rfl);rfl;rfl)
private lemma trLeft:Val (trCtx t u B H d) ((t.pull (Link.inl x y)).play.prod (u.late d).play)
  (a:=λρ=>Tape (ρ.1.1.1.1.1.1.2.c.prod (ρ.1.1.1.1.1.2.late ρ.2).c) (ρ.1.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.1.2)) (λρ=>(ρ.1.1.1.1.1.1.2.play (Test.pull ρ.1.1.1.1.2 (λa=>(a,0)))).prod ((ρ.1.1.1.1.1.2.late ρ.2).play (ρ.1.1.1.2.shift ρ.2))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trL t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trX t u B H d;exact trPull t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trL t u B H d;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trY t u B H d;exact prev here2;exact here;rfl;rfl);rfl;rfl);rfl;rfl)
private lemma trPlay:Val (trCtx t u B H d) ((t+u.pull (.snd x y)).play)
  (a:=λρ=>Tape (ρ.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.2).c (ρ.1.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.1.2)) (λρ=>(ρ.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.2).play (ρ.1.1.1.1.2+Test.pull ρ.1.1.1.2 (λp:(ρ.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.2).A=>Prod.snd p))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trQ t u B H d;exact trAdd t u B H d;rfl;rfl)
private lemma trStep:Val (trCtx t u B H d) ((Reel.step x.stage (cold z) 0).prod (Reel.step y.stage (cold z) d))
  (a:=λρ=>Tape (ρ.1.1.1.1.1.1.2.c.prod ρ.1.1.1.1.1.2.c) (ρ.1.1.1.1.1.1.1.1.2.K.ports none)) (λρ=>(Tape.step ρ.1.1.1.1.1.1.2.c 0).prod (Tape.step ρ.1.1.1.1.1.2.c ρ.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;(apply dataD;apply pushV;apply emptyV;exact trFrame t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trY t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;(apply dataD;apply pushV;apply emptyV;exact trFrame t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;rfl;rfl);apply constV;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;(apply dataD;apply pushV;apply emptyV;exact trFrame t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trY t u B H d;rfl;rfl);exact here;rfl;rfl);rfl;rfl)
end
private lemma triangleMerge {t:Song (x.prod y) v} {u:Song y v} {B H d:fixed ℝ}
  (a:t.Clear) (b:t.Bound B) (c:y.Clamp H) (l:0<=d) (f:B <= -H+d) :
  canMerge (((t.pull (Link.inl x y)).play.prod (u.late d).play)) ((t+u.pull (.snd x y)).play) (((Reel.step x.stage (cold z) 0).prod (Reel.step y.stage (cold z) d))):=by
 (revert f;revert l;revert c;revert b;revert a;refine (askWire (trCtx t u B H d) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trQ t u B H d;exact prev (prev here2));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;exact trQ t u B H d;exact prev (prev here2);exact here2);(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trY t u B H d;exact here1);(apply impV;(apply leAt;apply constV;exact here);(apply impV;(apply leAt;exact here2;(apply mapV₂;(apply mapV;exact here1);exact here));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trV t u B H d;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trL t u B H d;rfl;rfl);rfl;rfl);exact trLeft t u B H d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trQ t u B H d;rfl;rfl);exact trPlay t u B H d;(apply dataD;apply pushV;apply emptyV;exact trFrame t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trX t u B H d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact trFrame t u B H d;exact trY t u B H d;rfl;rfl);rfl;rfl);exact trStep t u B H d)))))));intro ρ a b c l f)
 apply mergeable_of_stitch
 exact (Slab.wall ρ.1.1.1.2 a.1 b c l f)
lemma triangle {t:Song (x.prod y) v} {u:Song y v} (hx:x.Ready)
  (h:t.Good) (k:u.Good) :
  (t.pull (.inl x y)).price ω+u.price ω<=(t+u.pull (.snd x y)).price ω:=by
 obtain ⟨B,mb,b⟩:=h.bounded
 obtain ⟨H,mh,c⟩:=k.ready.bounds
 obtain ⟨d,l,md,f⟩:∃ d,0<=d/\z.G.Mod d/\B <= -H+d :=
  ⟨max (B+H) 0,le_max_right ..,(mb.add mh).max z.G.mod_zero,by linarith only [le_max_left (B+H) 0]⟩
 have a:=(((h.pull (.inl x y) hx).record ω).prod ((k.late md).record ω)).stitch
  ((h.add (k.pull (.snd x y) h.ready)).record ω)
  ((hx.sound.zero ω (cold z)).prod (k.ready.sound.step ω (cold z) md))
  (readMerge (triangleMerge (u:=u) h.clear b c l f))
 rw [gross_late ω k md] at a
 unfold price
 rw [gross_zero_prod ω hx k.ready]
 linarith only [a]
private lemma pullZeroStd {P:Ports} {A B:Type} (t:Test P (A×B)) :
 t+(0:Test P B).pull Prod.snd=t:=by simp
lemma restrict {t:Song (x.prod y) v} (hx:x.Ready) (hy:y.Ready) (h:t.Good) :
  (t.pull (.inl x y)).price ω<=t.price ω:=by
 have a:=triangle ω hx h (good_zero hy v)
 rwa [price_zero,add_zero,
  show t+pull 0 (.snd x y)=t from by (refine (ask (prodSongCtx t) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);exact here;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here1;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact prev here2;exact here1;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact prev (prev here2);exact here2;exact here1;rfl;rfl);rfl;rfl);rfl;rfl);exact here));intro ρ);exact pullZeroStd ρ.2] at a
section
variable (f:Link x y) (t:Song y v) (B H K d:fixed ℝ)
private abbrev auCtx:=(Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here1) here))) t (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here1))) B constV) H constV) K constV) d constV)
private lemma auFrame:Val (auCtx f t B H K d) (z.f)
  (a:=λρ=>Frame) (λρ=>ρ.1.1.1.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev (prev (prev (prev here2))))))
private lemma auV:Val (auCtx f t B H K d) (v)
  (a:=λρ=>Option ρ.1.1.1.1.1.1.1.1.1.2.K.V) (λρ=>ρ.1.1.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev (prev (prev here2)))))
private lemma auX:Val (auCtx f t B H K d) (x)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>ρ.1.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev (prev here2))))
private lemma auY:Val (auCtx f t B H K d) (y)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>ρ.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev here2)))
private lemma auQ:Val (auCtx f t B H K d) (x.prod y)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>(ρ.1.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.1.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auX f t B H K d;exact auY f t B H K d;rfl;rfl)
private lemma auL:Val (auCtx f t B H K d) (y.late (-d))
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>(ρ.1.1.1.1.1.1.2.late (-ρ.2))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auY f t B H K d;(apply mapV;exact here);rfl;rfl)
private lemma auPull:Val (auCtx f t B H K d) (t.pull f.twist)
  (a:=λρ=>Test (ρ.1.1.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.1.1.2) (ρ.1.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.1.2).A) (λρ=>Test.pull ρ.1.1.1.1.2 (Slab.twist ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auY f t B H K d;exact auQ f t B H K d;exact prev (prev here2);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auX f t B H K d;exact auY f t B H K d;exact prev (prev (prev here2));rfl;rfl);rfl;rfl)
private lemma auPlay:Val (auCtx f t B H K d) ((t.pull f.twist).play)
  (a:=λρ=>Tape (ρ.1.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.1.2).c (ρ.1.1.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.1.1.2)) (λρ=>(ρ.1.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.1.2).play (Test.pull ρ.1.1.1.1.2 (Slab.twist ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auQ f t B H K d;exact auPull f t B H K d;rfl;rfl)
private lemma auMid:Val (auCtx f t B H K d) ((0:Song x v).play.prod (t.late (-d)).play)
  (a:=λρ=>Tape (ρ.1.1.1.1.1.1.1.2.c.prod (ρ.1.1.1.1.1.1.2.late (-ρ.2)).c) (ρ.1.1.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.1.1.2)) (λρ=>(ρ.1.1.1.1.1.1.1.2.play 0).prod ((ρ.1.1.1.1.1.1.2.late (-ρ.2)).play (ρ.1.1.1.1.2.shift (-ρ.2)))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auX f t B H K d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auL f t B H K d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auX f t B H K d;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auX f t B H K d;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auL f t B H K d;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auY f t B H K d;exact prev (prev here2);(apply mapV;exact here);rfl;rfl);rfl;rfl);rfl;rfl)
private lemma auTap:Val (auCtx f t B H K d) (f.mix.tap (cold z) d)
  (a:=λρ=>Tape (ρ.1.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.1.2).c (ρ.1.1.1.1.1.1.1.1.1.2.K.ports none)) (λρ=>Tape.tap (ρ.1.1.1.1.1.1.1.2.prod ρ.1.1.1.1.1.1.2).c ρ.2 (Slab.mix ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;(apply dataD;apply pushV;apply emptyV;exact auFrame f t B H K d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auQ f t B H K d;rfl;rfl);exact here;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auX f t B H K d;exact auY f t B H K d;exact prev (prev (prev here2));rfl;rfl);rfl;rfl)
end
private lemma augmentMerge {f:Link x y} {t:Song y v} {B H K d:fixed ℝ}
  (a:t.Clear) (t':f.Timely) (b:t.Bound B) (c:x.Clamp H) (k:y.Clamp K)
  (g:max K B + -d <= -H) :
  canMerge ((t.pull f.twist).play) (((0:Song x v).play.prod (t.late (-d)).play)) ((f.mix.tap (cold z) d)):=by
 (revert g;revert k;revert c;revert b;revert t';revert a;refine (askWire (auCtx f t B H K d) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auY f t B H K d;exact prev (prev here2));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auX f t B H K d;exact auY f t B H K d;exact prev (prev (prev here2)));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;exact auY f t B H K d;exact prev (prev here2);exact prev here2);(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auX f t B H K d;exact here2);(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auY f t B H K d;exact here1);(apply impV;(apply leAt;(apply mapV₂;(apply mapV₂;exact here1;exact prev here2);(apply mapV;exact here));(apply mapV;exact here2));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auV f t B H K d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auQ f t B H K d;rfl;rfl);exact auPlay f t B H K d;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;(apply dataD;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auX f t B H K d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auL f t B H K d;rfl;rfl);rfl;rfl);exact auMid f t B H K d;(apply dataD;apply pushV;apply emptyV;exact auFrame f t B H K d;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;exact auFrame f t B H K d;exact auQ f t B H K d;rfl;rfl);exact auTap f t B H K d))))))));intro ρ a t' b c k g)
 apply mergeable_of_stitch
 exact (Slab.push a.1 b c k t' g)
set_option synthInstance.maxSize 2048 in
lemma augment {f:Link x y} (s:f.Sink ω) {t:Song y v} (h:t.Good) :
  (t.pull f.twist).price ω<=t.price ω:=by
 obtain ⟨B,mb,b⟩:=h.bounded
 obtain ⟨H,mh,c⟩:=s.source.bounds
 obtain ⟨K,mk,k⟩:=s.target.bounds
 obtain ⟨d,l,md,g⟩:∃ d,0<=d/\z.G.Mod d/\max K B + -d <= -H :=
  ⟨max (max K B+H) 0,le_max_right ..,((mk.max mb).add mh).max z.G.mod_zero,by linarith only [le_max_left (max K B+H) 0]⟩
 have j:=s.source.prod s.target
 have a:=((h.pull f.twist j).record ω).stitch
  (((good_zero s.source v).record ω).prod ((h.late md.neg).record ω))
  (f.mix.scaled ω j.sound md l)
  (readMerge (augmentMerge h.clear s.timely b c k g))
 rw [gross_late ω h md.neg,Scale.res_neg] at a
 have b:=mul_le_mul_of_nonneg_left s.bound (show 0<=z.G.res d by simpa only [Scale.res_zero] using z.G.mod_zero.resLe md l)
 unfold price
 rw [gross_zero_prod ω s.source s.target]
 linarith only [a,b]
private lemma dataProcStd {P:Ports} {X Y:Type} [AddCommGroup X] [AddCommGroup Y]
  (f:X →+ Y) (t:Test P Y) (a:t.Additive) :
  t.pull f<=(t.pull (λp:X×Y=>p.2 - f p.1)).pull (λx=>(x,0)):=by
 rw [Test.pull_pull]
 have e:(λp:X×Y=>p.2 - f p.1) ∘ (λx=>(x,0)) = - (f:X->Y):=by
  funext p;exact zero_sub _
 rw [e]
 simpa only [neg_neg] using a.neg (le_refl (t.pull (- (f:X->Y))))
section
variable (f:Link x y) (t:Song y v)
private abbrev dpCtx:=(Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2))) f (typeV (pushV (pushV (pushV emptyV (prev here2)) here1) here))) t (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here1)))
private lemma dpF:Val (dpCtx f t) (z.f)
  (a:=λρ=>Frame) (λρ=>ρ.1.1.1.1.1.2):=by
 exact prev (prev (prev here2))
private lemma dpV:Val (dpCtx f t) (v)
  (a:=λρ=>Option ρ.1.1.1.1.1.2.K.V) (λρ=>ρ.1.1.1.1.2):=by
 exact prev (prev here2)
private lemma dpBase:Val (dpCtx f t) (t.pull f)
  (a:=λρ=>Test (ρ.1.1.1.1.1.2.K.ports ρ.1.1.1.1.2) ρ.1.1.1.2.A) (λρ=>Test.pull ρ.2 ρ.1.2):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact dpV f t;exact here2;exact prev here2;exact here;exact here1;rfl;rfl)
private lemma dpTwist:Val (dpCtx f t) (t.pull f.twist)
  (a:=λρ=>Test (ρ.1.1.1.1.1.2.K.ports ρ.1.1.1.1.2) (ρ.1.1.1.2.prod ρ.1.1.2).A) (λρ=>Test.pull ρ.2 (Slab.twist ρ.1.1.1.2 ρ.1.1.2 ρ.1.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact dpV f t;exact here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact prev here2;exact here2;rfl;rfl);exact here;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact prev here2;exact here2;exact here1;rfl;rfl);rfl;rfl)
private lemma dpFinal:Val (dpCtx f t) ((t.pull f.twist).pull (.inl x y))
  (a:=λρ=>Test (ρ.1.1.1.1.1.2.K.ports ρ.1.1.1.1.2) ρ.1.1.1.2.A) (λρ=>Test.pull (Test.pull ρ.2 (Slab.twist ρ.1.1.1.2 ρ.1.1.2 ρ.1.2)) (λa=>(a,0))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact dpV f t;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact prev here2;exact here2;rfl;rfl);exact prev here2;exact dpTwist f t;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact prev here2;exact prev here2;exact here2;(apply dataD;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact prev here2;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact prev here2;exact here2;rfl;rfl);rfl;rfl);rfl;rfl)
lemma dpLe (a:t.Clear):t.pull f<=(t.pull f.twist).pull (.inl x y):=by
 (revert a;refine (askWire (dpCtx f t) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact dpV f t;exact here2;exact here);(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact dpF f t;exact dpV f t;exact prev here2;exact dpBase f t;exact dpFinal f t)));intro ρ a)
 exact dataProcStd ρ.1.2 ρ.2 a.1
end
end OAI.NumberTheory.EllipticRank.Press.Song
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Little
open Scale
abbrev knobs (G:Scale):Knobs where
 Wire:=Wire G
 Arr:=Arr
 ar:=G.Small
 prodCore:=prod
 idCore:=id
 compCore:=MatZ.comp
 pairCore:=pair
 fstCore:=fst
 sndCore:=snd
 inlCore:=inl
 inrCore:=inr
 piCore:=pi
 tupleCore:=tuple
 evalCore:=eval
 diagCore:=diag
 singleCore:=single
 subtotalCore:=subtotal
local instance {I:NSA.Obj.{0}} [(knobs G).Ar I]:G.Small I :=
 Knobs.Ar.size (K:=knobs G)
set_option synthInstance.maxSize 2048 in
instance:(knobs G).Coherent where
 legal_zero:=show Legal (λA B:Wire G=>(0:Arr A B)) by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_zero J_1) (Plot.app (Wire.legal_ix J_1) ‹Plot x_1›)) (Plot.app (Wire.legal_ix J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof λi=>(x_1 i).small)) (plot_proof λi=>(x (ieval r i)).small)
 legal_hadd:=show Legal (λA B:Wire G=>λf g:Arr A B=>f+g) by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_add J_3) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof λi=>(x_1 (ieval r_1 (ieval r_2 i))).small)) (plot_proof λi=>(x (ieval r (ieval r_1 (ieval r_2 i)))).small)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›
 legal_neg:=show Legal (λA B:Wire G=>λf:Arr A B => -f) by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_neg J_2) (Plot.app (Wire.legal_ix J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Wire.legal_ix J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof λi=>(x_1 (ieval r_1 i)).small)) (plot_proof λi=>(x (ieval r (ieval r_1 i))).small)) ‹Plot x_2›
 legal_hsub:=show Legal (λA B:Wire G=>λf g:Arr A B=>f-g) by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_sub J_3) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof λi=>(x_1 (ieval r_1 (ieval r_2 i))).small)) (plot_proof λi=>(x (ieval r (ieval r_1 (ieval r_2 i)))).small)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›
 legal_comp:=show Legal (λA B D:Wire G =>
   λ(g:Arr B D) (f:Arr A B)=>g.comp f) by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>plot_fun λJ_4 r_3 x_4 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_comp J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (plot_proof λi=>(x_2 (ieval r_2 (ieval r_3 i))).small)) (plot_proof λi=>(x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).small)) (plot_proof λi=>(x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).small)) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›
 legal_prod:=legal_prod
 legal_id:=legal_id
 legal_pair:=legal_pair
 legal_fst:=legal_fst
 legal_snd:=legal_snd
 legal_inl:=legal_inl
 legal_inr:=legal_inr
 legal_pi:=show Legal (λI [(knobs G).Ar I] => @pi G I) by
  exact legal_fun λP I hI=>plot_fun λQ r m hm =>
   ((legal_pi Q).app (hI.reindex r)).app (plot_proof λj => @Knobs.Ar.size (knobs G) _ (m j))
 legal_eval:=show Legal (λI [(knobs G).Ar I] => @eval G I) by
  exact legal_fun λP I hI=>plot_fun λQ r m hm =>
   ((legal_eval Q).app (hI.reindex r)).app (plot_proof λj => @Knobs.Ar.size (knobs G) _ (m j))
 legal_diag:=show Legal (λI [(knobs G).Ar I] => @diag G I) by
  exact legal_fun λP I hI=>plot_fun λQ r m hm =>
   ((legal_diag Q).app (hI.reindex r)).app (plot_proof λj => @Knobs.Ar.size (knobs G) _ (m j))
 legal_single:=show Legal (λI [(knobs G).Ar I] => @single G I) by
  exact legal_fun λP I hI=>plot_fun λQ r m hm =>
   ((legal_single Q).app (hI.reindex r)).app (plot_proof λj => @Knobs.Ar.size (knobs G) _ (m j))
 legal_subtotal:=show Legal (λI [(knobs G).Ar I] => @subtotal G I) by
  exact legal_fun λP I hI=>plot_fun λQ r m hm =>
   ((legal_subtotal Q).app (hI.reindex r)).app (plot_proof λj => @Knobs.Ar.size (knobs G) _ (m j))
 legal_tuple:=show Legal (λA I [(knobs G).Ar I] => @tuple G I A) by
  exact legal_fun λP A hA=>plot_fun λQ t I hI=>plot_fun λR r m hm =>
   (((legal_tuple R).app (hI.reindex r)).app (plot_proof λj => @Knobs.Ar.size (knobs G) _ (m j))).app
    ((hA.reindex t).reindex r)
 fst_pair f g:=fst_pair f g
 snd_pair f g:=snd_pair f g
 fst_inl A B:=fst_pair (id A) 0
 fst_inr A B:=fst_pair 0 (id B)
 snd_inl A B:=snd_pair (id A) 0
 snd_inr A B:=snd_pair 0 (id B)
 sum_id A B:=sum_id A B
 eval_tuple h k:=eval_tuple h k
 eval_diag A i:=eval_tuple (i:=i) (W:=λ _=>A) (f:=λ _=>id A) (by exact λI=>plot_fun λJ r x a=>legal_auto A J) (by exact λI=>plot_fun λJ r x a=>legal_auto (id A) J)
 subtotal_empty:=subtotal_empty
 subtotal_plus A _ _ h:=subtotal_plus A h
 eval_single_self h:=eval_single_self h _
 eval_single_of_ne h hw:=eval_single_ne hw h
 codiag_single A i:=codiag_single A i
 comp_codiag f:=comp_codiag f
abbrev sig (G:Scale):Sig G where
 toKnobs:=knobs G
 arity:=⟨by assumption⟩
end Little
end OAI.NumberTheory.RankCircuits.HX
end
