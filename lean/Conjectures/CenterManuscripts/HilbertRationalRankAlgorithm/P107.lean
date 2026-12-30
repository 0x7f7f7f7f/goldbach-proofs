import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P104
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P106
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Cross.Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
def slide (M:(S.slot s).obj.Cut):r.Time->(S.slot s).obj.Cut :=
 r.mask s.val.width (R.quoteOn s) M
abbrev output (M:(S.slot s).obj.Cut) (i:Fin r.grid.n):(S.V d).obj.Cut :=
 r.path.output (r.slide M) i
def flag (M:(S.slot s).obj.Cut):F (S.V d).obj.Cut :=
 r.grid.flag (r.output M)
variable (M:(S.slot s).obj.Cut)
lemma anti_slide:Antitone (r.slide M) :=
 r.mask_anti _ _ _
lemma le_slide (j):M<=r.slide M j:=le_sup_left
lemma out (i:Fin r.grid.n) :
  r.path.out i M =
   (S.tape.digit q d _).map (r.X i.castSucc⊓(S.ev s _).comap M):=by
 change ((S.tape.digit _ _ _).comp (r.includeMap i.castSucc)).map
  (((S.ev s _).comp (r.includeMap i.castSucc)).comap M)=_
 rw [Hom.comp_map,Hom.comp_comap,Hom.map_comap,r.range]
lemma anti_out:Antitone (λi=>r.path.out i M):=by
 intro i j hij
 have h:r.time j.castSucc<=r.time i.castSucc:=r.anti hij
 dsimp only
 rw [r.out,r.out, <- S.tape.digit_prefix q d h,Hom.comp_map]
 apply Hom.map_mono
 rw [Hom.gc,Hom.comap_inf, <- Hom.comp_comap,S.ev_send_one _ h,X,X,FinSum.Dose.cutSec,
  FinSum.Dose.cutSec,S.tape.prefixClosed_sol R.hist h]
lemma anti_output:Antitone (r.output M) :=
 λ _ j hij=>(r.path.out_mono j
  (r.anti_slide M (Fin.succ_le_succ_iff.mpr hij))).trans (r.anti_out _ hij)
lemma data:r.Data (r.flag M) (r.output M) :=
 r.data_flag (r.anti_output M)
lemma simple:Simple (r.flag M):=(r.data M).supports.simple
abbrev Ok:Prop:=r.path.Schedule M (r.slide M)
lemma good (h:r.Ok M) (t):(S.V d).Good (cut (r.flag M) t):=by
  cases t using r.grid.cases with
  | lo k=>rw [(r.data M).supports.lo k];exact (S.V d).good_top
  | hi k=>rw [(r.data M).supports.hi k];exact (S.V d).good_bot
  | gap i a b =>
    rw [(r.data M).supports.gap i a b,(r.data M).cut_eq]
    exact h.good_output i
include r in
lemma tape_rate:rate (F (S.V d).obj.Cut)=d :=
 (rate_F _).trans ((S.V_vol _).trans (max_eq_left r.pos.le))
lemma mean [BasicPriceTheory] (h:r.Ok M) :
  len (r.flag M)=d*(len R.price - (s.val.width - len M)):=by
 rw [(r.data M).len_eq,r.tape_rate]
 have he : ∑ i,len (r.output M i)=(r.B 0).obj.vol - ((S.slot s).obj.vol - len M) :=
  h.sum_len_output
 rw [he,r.vol_zero,S.slot_vol]
 ring
end Cross.Run
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Cross.Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
variable [BasicPriceTheory]
include r in
lemma cap_price :
   InCap (s.val.width - r.T) 0 R.price:=by
 rw [InCap,anchor_le_iff,le_anchor_iff]
 constructor
 · apply Subtype.ext
   rw [R.cut_price,S.tape.hn_top (by linarith only [r.long])]
   rfl
 · intro a ha
   apply Subtype.ext
   rw [R.cut_price,S.tape.hn_bot _ (by linarith)]
   rfl
omit [TapeTheory] [FlagTheory] [BasicPriceTheory] in
lemma push_cap {X Y:Type*} [Flags X] [Flags Y] {f:Obj X->Obj Y} {c:ℝ}
   (h:Push c f) {x:X} {a b} (hx:InCap a b x):InCap a b (push f x:Y):=by
 constructor
 · rw [← h.push_anchor]
   exact h.push_mono hx.1
 · rw [← h.push_anchor]
   exact h.push_mono hx.2
lemma cap_quote:InCap (s.val.width - r.T) 0 (R.quoteOn s) :=
 push_cap (S.embed_realize s).toPush r.cap_price
def refCut (j:r.Time) :=
 S.tape.hn R.hist (r.time j - s.val.width)
omit [BasicPriceTheory] in
lemma fine_refCut (j):S.Fine (r.refCut j) :=
 (R.stored.nice_hn _).toFine
variable (M:(S.slot s).obj.Cut)
lemma slide_eq (j) :
  r.slide M j=M⊔S.view s (r.refCut j):=by
 rw [slide,Mesh.mask,R.cut_quoteOn,neg_sub,refCut]
lemma slide_zero:r.slide M 0 = ⊤ :=
 r.mask_zero r.cap_quote M
lemma slide_last:r.slide M (.last _)=M :=
 r.mask_last s.val.width_pos r.cap_quote M
lemma piece_le (j k) :
  r.piece (r.refCut k) j<=(r.path.ev j).comap (r.slide M k):=by
 rw [← Hom.gc]
 exact (r.ev_piece_le (r.fine_refCut k) j).trans (by rw [r.slide_eq];exact le_sup_right)
lemma hit (i:Fin r.grid.n) :
   (r.path.ev i.castSucc).map ((r.path.ev i.castSucc).comap (r.slide M i.castSucc)) ⊔
    r.slide M i.succ=r.slide M i.castSucc:=by
 apply le_antisymm
 · exact sup_le (((r.path.ev _).gc ..).mpr le_rfl)
    (r.anti_slide M Fin.castSucc_lt_succ.le)
 · let j:=i.castSucc
   have h:S.view s (r.refCut j)<=(r.path.ev j).map (r.piece (r.refCut j) j):=by
    rw [r.ev_piece]
    exact r.facts.reaches (sub_add_cancel (r.time j) _).le
   conv_lhs=>rw [r.slide_eq]
   exact sup_le ((r.le_slide M i.succ).trans le_sup_right)
    ((h.trans ((r.path.ev _).map_mono (r.piece_le M j j))).trans le_sup_left)
lemma lower_output (i:Fin r.grid.n) :
  S.tape.read q d (r.refCut i.succ)<=r.output M i:=by
 have ho:S.tape.Opt R.hist (r.time i.succ - s.val.width) (r.refCut i.succ) :=
  S.tape.opt_hn ..
 have hw:r.time i.succ - s.val.width+d<=r.time i.castSucc:=by
  rw [← r.step_eq]
  linarith [s.val.width_pos]
 rw [← ho.digit_sec r.away r.pos.le hw, <- r.digit_piece]
 exact (r.path.digit i).map_mono (r.piece_le M _ _)
omit [BasicPriceTheory] in
lemma upper_output (i:Fin r.grid.n) :
  r.output M i<=S.tape.read q d (S.tape.hn R.hist (r.time i.castSucc)):=by
 refine le_trans ?_ (r.digit_piece_le (S.tape.small_hn R.hist _) i)
 rw [r.piece_hn]
 exact (r.path.digit i).map_mono le_top
end Cross.Run
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Cross.Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
variable [BasicPriceTheory] (M:(S.slot s).obj.Cut)
lemma near:dist (r.flag M) (pushF (S.readout q d) R.price) ≤
   √d*(s.val.width+d):=by
 have hc:InCap (-r.T) 0 R.price:=⟨(anchor_mono (by linarith only [s.val.width_pos])).trans
   r.cap_price.1,r.cap_price.2⟩
 have cut_eq (a) :
    cut (pushF (S.readout q d) R.price) a=S.tape.read q d (S.tape.hn R.hist (-a)):=by
   rw [S.cut_push_readout q r.pos.le,FinSum.readout,R.cut_price]
 conv_rhs=>enter [1,1];rw [← r.tape_rate]
 refine (r.data M).dist_le (push_cap (S.grade_readout q r.pos.le).toPush hc)
   s.val.width_pos.le (λi => ?_) (λi => ?_)
 · rw [cut_eq,neg_sub]
   exact r.lower_output M i
 · rw [cut_eq,neg_neg]
   exact r.upper_output M i
lemma signal (hm:r.Ok M) {A:S.State} (hA:Lives S.cheapLattice A) (ha:len A=0) :
  d*((∑ v,v.weight*pair (R.Q v) A)+pair (indic M) (pushF (S.realize s) A)) ≤
   pair (r.flag M) (pushF (S.readout q d) A):=by
 refine R.signal_of_indic s r.pos.le M _ (r.mean M hm) (λZ hZ => ?_) hA ha
 have hM:r.path.Stable M:=hm.last ▸ hm.stable (.last _)
 have h:=r.path.test M hM (r.output M)
  (λi=>r.path.out_mono i (r.le_slide M i.succ))
  (r.piece Z) (λi=>(r.comap_piece Z i).le)
  (S.readout q d Z) (r.digit_piece_le hZ.nice.small)
  (S.realize s Z) (r.ev_piece_le hZ.nice.toFine 0)
 rw [r.len_piece,r.toMesh.time_zero] at h
 have k:=(sub_le_sub (S.tape.le_len_sec R.hist hZ.nice.small r.T) le_rfl).trans h
 rw [indic,(r.data M).pair_eq,(S.grade_readout q r.pos.le).len_eq]
 refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left k r.pos.le))
 rw [show len Z=len (Z:S.tape.Cut) from rfl]
 exact le_of_eq (by ring)
end Run
namespace Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
lemma ev_insert (i:Fin r.grid.n) :
  (r.path.ev i.castSucc).comp (r.path.insert i) =
   ((S.slot s).vert (D.pow q d)).comp (r.path.ev i.succ) :=
 Hom.ext λx=>DFunLike.congr_fun
  (S.ev_send s (D.good_pow q r.pos.le) (D.wc_pow _ r.pos.le (r.step_eq i).le))
  (r.includeMap i.succ x)
lemma stable_trace {M:(S.slot s).obj.Cut} (h:(S.slot s).Stable M)
  (u:FinEmb D.K p) {P:ℝ} (hP:0<=P) :
  (r.path.bar ⟨p,u⟩ hP).Stable (R.bar s u P M):=by
 refine r.path.stable_trace r.ev_insert (h q d) _ (λi => ?_) hP
 obtain ⟨t,ht⟩:=r.facts.unit r.ne d (r.time i.succ) (r.time i.castSucc) u
 obtain ⟨g,hg⟩:=r.facts.unit r.ne (-d) (r.time i.castSucc) (r.time i.succ) u
 exact ⟨_,t,g,ht,hg,(S.slot s).vert_pow_left q d⟩
structure Ready (M:(S.slot s).obj.Cut):Prop where
 cal (j):(S.slot s).Cal (r.slide M j)
 good (j):(S.slot s).Good (r.slide M j)
namespace Ready
variable [BasicPriceTheory] {r} {M:(S.slot s).obj.Cut}
lemma ok (h:r.Ready M):r.Ok M where
 anti:=r.anti_slide M
 zero:=r.slide_zero M
 last:=r.slide_last M
 stable j:=r.path.stable_of r.ev_insert ((h.cal j).stable q d)
  ((S.slot s).vert_pow_bijective q d).1
 good j k:=(WC.Bundle.good_modify ((S.slot s).can (r.time j))
  (h:=S.bases_fin R.hist s)).mpr ((h.good k).can _)
 hit i:=r.hit M i
lemma stable (h:r.Ready M):(S.slot s).Stable M :=
 (r.slide_last M) ▸ (h.cal _).stable
end Ready
end OAI.NumberTheory.RFS.Cross.Run
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
lemma credit_nonneg (f):0<=b.credit f :=
 sub_nonneg.mpr (b.valid.phi_mono b.sp b.fine_lo b.sp_lo b.opt_lo
  b.fine_hi b.sp_hi b.opt_hi b.le (le_add_of_nonneg_right b.δ_nonneg) f)
end FinSum.Bin
end RFS
namespace RFS.Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
namespace Trial
open WC
variable (T:Trial S)
abbrev rebate:ℝ:=S.tape.deg T.B ⊤
lemma mass_bound {W} (hw:0<=W+T.rebate) {ε:ℝ} (hε:0<ε) :
  ∀ᶠ s in T.low W,s.val.a*(T.charged s W).mass ≤
   (W+T.rebate+ε)*s.val.width:=by
 obtain ⟨C,_,upper⟩:=T.showData.upper
 have h:=(needle_t_sq T.showData.all W).const_mul C
 rw [mul_zero] at h
 filter_upwards [h.eventually (ge_mem_nhds hε)] with s hs
 rw [← mul_div_assoc,div_le_iff₀ s.val.width_pos] at hs
 have hν:s.val.a*s.val.nu <= s.val.width:=by
  have hr:=s.val.rate_le_inv_a
  rwa [OAI.NumberTheory.RankCircuits.Square.Stamp.rate,div_le_iff₀ s.val.width_pos,
   <- div_eq_inv_mul,le_div_iff₀' s.val.pos] at hr
 have hu:=mul_le_mul_of_nonneg_left (upper s W) s.val.pos.le
 rw [mul_add,mul_div_cancel₀ _ s.val.pos.ne'] at hu
 rw [T.ready.toCurrent.mass_charged]
 unfold rebate at *
 linarith only [hu,mul_le_mul_of_nonneg_left hν hw,hs]
lemma cap_cash {t} (ht:0<=t) (hc:T.B.cost<t)
  {ε:ℝ} (hε:0<ε) :
  ∀ᶠ W in atTop, ∀ᶠ s in T.low W, ∀ X,(T.charged s W).Good X →
   T.cash W t s X<=(t+T.rebate+ε)*s.val.width:=by
 filter_upwards [eventually_ge_atTop (t+T.mu),eventually_ge_atTop (-T.rebate)] with W hw hW
 filter_upwards [T.mass_bound (neg_le_iff_add_nonneg.mp hW) (half_pos hε),
  T.update ht hw (half_pos hε),
  (needle_width T.showData.all W).eventually (ge_mem_nhds (sub_pos.mpr hc))]
  with s hm hu hs X hx
 obtain ⟨Z,_,hz,k⟩:=hu X hx
 have htW:t<=W:=le_trans (le_add_of_nonneg_right T.test.val.width_pos.le) hw
 rw [T.pool_final htW _ (le_sub_iff_add_le.mp hs)] at hz
 apply k.trans
 rw [top_le_iff.mp hz,cash,Bundle.price_top,
  show len (⊤ : (S.slot s).obj.Cut)=s.val.width from S.slot_vol s]
 linarith only [hm]
lemma cap :
  ∀ᶠ t in atTop, ∀ x,T.Book t x->x<=t+T.rebate:=by
 filter_upwards [eventually_gt_atTop T.B.cost,eventually_ge_atTop 0] with t hc ht x h
 by_contra! hx
 obtain ⟨y,hy,hyx⟩:=exists_between hx
 obtain ⟨r,hr,hrx⟩:=exists_between hyx
 obtain ⟨W,hw,h₀,hc'⟩:=((eventually_ge_atTop 1).and ((h r hrx).and
  (T.cap_cash ht hc (sub_pos.mpr hy)))).exists
 obtain ⟨P,hP,hp⟩:=h₀
 obtain ⟨F,hF⟩:=exists_fleet T.showData.all W hw (hP.and hc')
 obtain ⟨X,hX,k⟩:=hp F (λi=>(hF i).1)
 have u:=k.trans (Finset.sum_le_sum (λi _=>(hF i).2 (X i) (hX i)))
 rw [add_sub_cancel, <- Finset.mul_sum,F.width,mul_le_mul_iff_left₀ (one_pos.trans_le hw)] at u
 exact hr.not_ge u
end Trial
end Area
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits
open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open OAI.NumberTheory.RankCircuits.Flow (Test Deck)
namespace Scenery
variable {z:Scenery} {T I:Type}
variable {s:z.nC T} {w:ℝ} {c d:z.E7}
 {x:c.Ω->T->z.Tape I} {y:d.Ω->T->z.Tape I}
lemma lQ (z:Scenery):0<=z.I2 :=
 mul_nonneg (mul_nonneg (by norm_num) z.depth_fit.1) (by positivity)
lemma zGf (s:z.nC T) (I:Type):0<=z.taper s I :=
 mul_nonneg (finsum_nonneg (λ _=>MeasureTheory.measureReal_nonneg)) (by positivity)
variable [Fintype T] [Finite I] [Laws z.theater.P]
open Real
lemma overlap (hw:0<=w)
  (hx:z.Focus s w c x) (hy:z.Focus s w d y) :
  (Deck.mk c 0 x+Deck.mk d 0 y).ent<=(w+3)*z.taper s I:=by
 rw [Deck.add_mk,Deck.ent_mk]
 let f (j:T) (a:(c.prod d).Ω):=x a.1 j+y a.2 j
 refine (subadd ..).trans ?_
 rw [mul_comm,taper,stopMass,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
  mul_assoc,Finset.sum_mul]
 refine Finset.sum_le_sum (λj _ => ?_)
 change (c.prod d).ent (f j)<=_
 have glow:Hue z.chart (rigSt (c.prod d)) (s j) (f j) :=
  (hue_prod ..).mpr <|
   ((hue_fst _ _ _ (λa=>x a j)).mpr (hx.paint j)).add
    ((hue_snd _ _ _ (λa=>y a j)).mpr (hy.paint j))
 rw [Kit.ent_eq]
 refine glow.capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
 rw [show w+3=(w+1)+2 by ring]
 refine Square.Tin.log_card_le (by positivity) Subtype.val_injective ?_
 rintro ⟨_,a,rfl⟩ i
 change |((x a.1 j i+y a.2 j i:ℤ):ℝ)| <= _
 rw [Int.cast_add,exp_add]
 apply (abs_add_le ..).trans
 exact (add_le_add (hx.box a.1 j i) (hy.box a.2 j i)).trans
  (by nlinarith [exp_pos w,add_one_le_exp 1])
variable {p:Nat.Primes} (A:z.Port p) (X:A.Land I) (v:FinEmb z.K p)
lemma qLV :
  (Deck.mk c 0 x).rank (some ⟨p,v⟩) (z.klaxon A X v z.I2 id) =
   z.R9 A X v c x:=by
 erw [Deck.rank_mk,yU]
 rfl
lemma compare_fee (hw:0<=w)
  (hx:z.Focus s w c x) (hy:z.Focus s w d y) :
  z.R9 A X v c x<=z.R9 A X v d y +
   z.I2*((w+3)*z.taper s I - d.ent y):=by
 rw [← qLV,← qLV]
 have fx:(Deck.mk c 0 x).FullAt 0:=⟨c,x,hx.inj,rfl⟩
 have fy:(Deck.mk d 0 y).FullAt 0:=⟨d,y,hy.inj,rfl⟩
 refine (Deck.dpi' (F:=z.theater.P.flow) (t:=z.klaxon A X v z.I2 id)
  (some ⟨p,v⟩) fy fx.startsGE
  (z.qLR (T:=T) A X v z.I2 (AddMonoidHom.id _))
  z.lQ (by rw [zero_add];exact z.qLS (T:=T) A X v _ id)).trans ?_
 rw [Deck.ent_mk]
 exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left
  (sub_le_sub (overlap hw hy hx) le_rfl) z.lQ
end Scenery
namespace Scenery
variable {z:Scenery} {T I:Type}
open Earshot
variable [Fintype T] [Fintype I] [Laws z.theater.P]
variable {p:Nat.Primes} {A:z.Port p} {X:A.Land I}
 {v:FinEmb z.K p} {c:z.E7}
set_option maxRecDepth 8900 in
lemma zkR {s:z.nC T} {x:c.Ω->T->z.Tape I}
   (h:A.sea I<=X)
   (box:∀ j,Baffled c v z.chart (s j) (λa=>x a j)) :
   z.R9 A X v c x<=z.stopMass s*z.charge A X (A.earth I) v ∧
   z.R9 A (A.sea I) v c x<=z.R9 A X v c x +
    z.stopMass s*z.charge A (A.sea I) (X⊓A.earth I) v:=by
 letI afLaws:OAI.NumberTheory.RankCircuits.Flow.Laws z.theater.P.flow:=Grading.laws (P:=z.theater.P)
 let M:=z.horn A v
 have fit:M.Fits z.I2:=A.fits v _
 simp only [R9,stopMass,finsum_eq_sum_of_fintype,Finset.sum_mul,Tf]
 constructor
 · have pay (j) :
     Pays c v 0 (M.scan z.I2 (λa=>x a j) (z.b4 A X v))
      ((s j).mass*z.charge A X (A.earth I) v):=by
    let y:=λa=>x a j
    obtain ⟨w,att⟩:=attest c v 0
    have ck := @Scanner.checks _ _ _ _ _ _ _ _ _ _ _ M _ _ _ _ z.theater.P c v afLaws fit y ⊤
    refine Pays.after_free (G:=z.theater.P) (ck.free att (M.reads_top fit w y)) ?_
    refine (tune (G:=z.theater.P) M rfl (box j) fit (z.oW A h v) le_top).relax (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (λi _ => ?_)
    rw [b4,Pi.top_apply,colength_flat,WPrism.len,(A.P v).rix_trace]
    rfl
   simpa only [add_zero,zero_add,rate,Flow.Ctx.Q_zero] using! Pays.sum pay Finset.univ 0
 · have le:z.b4 A (A.sea I) v<=z.b4 A X v :=
    λ _=>(flat_le _).mpr (λ _ m=>h _ m)
   let r:=λj=>M.scan z.I2 (λa=>x a j) (z.b4 A X v)
   have pay (j) :
     Pays c v (∑ j,r j) (M.scan z.I2 (λa=>x a j) (z.b4 A (A.sea I) v))
      ((s j).mass*z.charge A (A.sea I) (X⊓A.earth I) v):=by
    refine Pays.enlarge ?_ (Test.le_total r j)
    refine (tune (G:=z.theater.P) M rfl (box j) fit (z.oW A le_rfl v) le).relax (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (λi _ => ?_)
    rw [b4,b4,len_flat,WPrism.len,WPrism.trace,WPrism.trace,rix_comap,
     Submodule.map_comap_eq,WPrism.push_range,inf_comm]
    rfl
   have t:=Pays.sum pay Finset.univ 0
   rw [add_zero] at t
   exact (c.Q_mono _ _ Test.snd_le).trans t
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open Gate DeskTheory Frost
namespace Scenery
variable (z:Scenery) {r:Shard}
abbrev entrance (b:(z.Duo r).Label) (j):=z.album b (.inl j)
abbrev AT (b:(z.Duo r).Label):=z.album b (.inr 0)
end Scenery
namespace Flyer
variable {z:Scenery} {f:Flyer z} {r:Shard}
variable [PrismAPI]
lemma qxs {α} {d:Desk z.theater.P α} {b:α->(z.Duo r).Label}
  (h:(z.shade f.s).check d (f.flicker ∘ b)) (k:d.Vanish (z.entrance ∘ b)) :
  (z.shade f.s).check d (λu=>z.sing (z.AT (b u))):=by
 let m:=z.shade (r:=r) f.s
 have a:m.check d (λu => ∑ j,z.play (f.A j) (z.sing (z.entrance (b u) j))) :=
  m.vanish (k.comp λx => ∑ j,z.play (f.A j) (z.sing (x j)))
 exact sub_add_cancel (λu=>z.sing (z.AT (b u))) _ ▸ m.add h a
namespace Released
variable {p:z.kC r} (h:f.Released p)
include h
omit [PrismAPI] in
lemma whole :
   Function.Injective (λu=>(z.entrance (p.signal u),z.AT (p.signal u))):=by
 intro a b e
 apply p.inj
 apply z.qeH
 funext i
 rcases i with j|j
 · exact congrFun (congrArg Prod.fst e) j
 by_cases l:j=0
 · subst j;exact congrArg Prod.snd e
 · have c:f.span (.inr j)=0:=ite_eq_right l
   rw [h.zero c,h.zero c]
lemma shortfall [Spectrum.WAPI] [Laws z.theater.P]
   (curtain:z.Curtained) (t:f.s.t<=z.N) (y:f.y<=f.s.t*f.s.ell) :
   z.theater.Pe r p<=p.desk.2.H (z.entrance ∘ p.signal)/z.stage.E r+1/z.n:=by
 let b:=z.entrance ∘ p.signal
 let c:=z.AT ∘ p.signal
 obtain ⟨d,_,k,-⟩:=Grading.reveal p.desk.2 b
 change p.desk.2.e/z.stage.E r<=_
 rw [← sub_le_iff_le_add',← sub_div,← k.e]
 have a:d.e<=d.H b+d.H c :=
   (d.H_inj h.whole).symm.trans_le (d.ctx.ent_pair_le b c)
 rw [k.trivial,zero_add] at a
 apply (div_le_div_of_nonneg_right a (z.stage.E_pos _).le).trans
 refine (z.reach_one t).quiet curtain.height (λ _ => ?_) ?_
 · apply (z.zxp ..).mp
   exact qxs (f:=f)
    ((z.shade _).carry h.flicker (k.carry.comp (f.flicker ∘ p.signal))) k.vanish
 · intro u
   have g:=h.span (.inr 0) u
   rw [show f.span (.inr 0)=f.y by simp [Flyer.span,Scenery.format]] at g
   exact g.mono (mul_le_mul_of_nonneg_left (sub_le_sub_right y _) (by positivity))
variable [Laws z.theater.P]
omit [PrismAPI] in
lemma qeE {a} (nn:0<=f.span a) :
   p.desk.2.H (λu=>z.album (p.signal u) a)/z.stage.E r<=f.span a+2/z.n:=by
 have n:(z.n:ℝ)≠0:=z.stage.n_pos.ne'
 rw [← mul_div_cancel_left₀ (f.span a) n, <- add_div]
 exact (z.zIa h.tone a).cap (by positivity)
   λu=>(h.span a u).mono
    (mul_le_mul_of_nonneg_left (sub_le_self _ z.jJ.le) (by positivity))
lemma peak [Spectrum.WAPI]
  (curtain:z.Curtained) (t:f.s.t<=z.N) (y:f.y<=f.s.t*f.s.ell)
  (nn:∀ j,0<=f.x j) :
  z.theater.Pe r p<=((∑ j,f.x j)+z.pad*(2/z.n))+1/z.n:=by
 refine (h.shortfall curtain t y).trans (add_le_add ?_ le_rfl)
 apply (div_le_div_of_nonneg_right (subadd ..) (z.stage.E_pos _).le).trans
 rw [finsum_eq_sum_of_fintype,Finset.sum_div]
 apply (Finset.sum_le_sum (λj _=>h.qeE (a := .inl j) (nn j))).trans_eq
 simp [Flyer.span,Scenery.format,Finset.sum_add_distrib]
end Released
end Flyer
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits
open Scenery
lemma zBu [Spectrum.WAPI]:qcT:=by
 intro z laws E T I _ _ s w hw c x hx p A X h v
 let:=Fintype.ofFinite T
 let:=Fintype.ofFinite I
 obtain ⟨d,y,hy,vol,baffled⟩:=qfi (I:=I) E s w
 obtain ⟨upper,lower⟩:=zkR h (baffled v)
 constructor
 · refine (compare_fee A X v hw hx hy).trans (add_le_add upper ?_)
   exact mul_le_mul_of_nonneg_left (by linarith [zGf s I]) z.lQ
 · have t:=mul_le_mul_of_nonneg_left vol z.lQ
   have nn:=mul_nonneg z.lQ (zGf s I)
   linarith only [lower,t,nn,compare_fee A (A.sea I) v hw hx hy,
    compare_fee A X v hw hy hx]
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems
namespace Production
abbrev Shape (z:Production):=Gems.Shape (z.stage.g z.shard)
abbrev Rim (z:Production):=z.Raw z.shard
abbrev VH (z:Production):=z.Duo z.shard
abbrev Ore (z:Production):=Bundle z.frame.C
local instance supmod (z:Production) (S:z.Shape):Module (z.stage.g z.shard).𝕜 S.Sig:=S.mod
local instance rimmod (z:Production):Module (z.stage.g z.shard).𝕜 z.Rim.Sig:=z.Rim.mod
structure Panel (z:Production) (S:z.Shape) where
 T:Type
 [finite:Finite T]
 read:S.Sig ≃ₗ[(z.stage.g z.shard).𝕜] (T->z.Rim.Sig)
instance rinst9e5dddac:rankInstanceType (@Panel.finite) := @Panel.finite
abbrev zAZ (z:Production):z.Panel z.Rim where
 T:=Unit
 read:={
  toFun:=λa _=>a
  invFun:=λf=>f ()
  left_inv:=λ _=>rfl
  right_inv:=λ _=>rfl
  map_add':=λ _ _=>rfl
  map_smul':=λ _ _=>rfl }
abbrev zfb (z:Production) (T:Type) [Finite T] :
  z.Panel (Gems.Shape.pi (λ _:T=>z.Rim)) where
 T:=T
 read:=LinearEquiv.refl _ _
namespace Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
abbrev Line:=p.T->z.Song z.shard
def ear (i:p.T):S.Hom z.Rim :=
 (LinearMap.proj i).comp p.read.toLinearMap
lemma ext {a b} (h:∀ i,p.ear i a=p.ear i b):a=b :=
 p.read.injective (funext h)
def record:p.Line →+ S.Label where
 toFun s i:=p.read.symm (λj=>z.record (s j) i)
 map_zero':=by funext;apply p.read.injective;simp;rfl
 map_add' _ _:=by funext;apply p.read.injective;simp;rfl
@[simp] lemma Bm (j s i) :
  p.ear j (p.record s i)=z.record (s j) i :=
 congrFun (p.read.apply_symm_apply _) j
def replay (a:S.Label):p.Line :=
 λj=>z.replay (λi=>p.ear j (a i))
@[simp] lemma record_replay (a):p.record (p.replay a)=a:=by
 funext;apply p.ext;simp [replay]
def strut (m:z.Beam):S.Hom S :=
 p.read.symm.toLinearMap.comp
  (LinearMap.pi λj=>(z.strut z.shard m).comp (p.ear j))
@[simp] lemma zEN (m i a) :
  p.ear i (p.strut m a)=z.strut z.shard m (p.ear i a) :=
 congrFun (p.read.apply_symm_apply _) i
abbrev Sock:z.Shape:=Gems.Shape.pi λ _:p.T=>z.VH
abbrev pocket (j:p.T):p.Sock.Hom z.VH:=LinearMap.proj j
def spool (a:z.Path):p.Sock.Hom S :=
 p.read.symm.toLinearMap.comp (LinearMap.pi λj=>(z.channel a).comp (p.pocket j))
lemma BH (a j u) :
  p.ear j (p.spool a u)=z.channel a (p.pocket j u) :=
 congrFun (p.read.apply_symm_apply _) j
lemma IQ {c d} (h:∀ a,p.spool a c=p.spool a d):c=d:=by
 funext j
 apply z.Nw
 intro a
 have e:=congrArg (p.ear j) (h a)
 rw [BH,BH] at e
 exact e
def rewind (u:z.Path->S.Sig):p.Sock.Sig:=λj =>
 ((z.pack _).symm (λa=>p.ear j (u (.inl a))),
  (z.pack _).symm (λa=>p.ear j (u (.inr a))))
lemma zCS (a u):p.spool a (p.rewind u)=u a:=by
 apply p.ext
 intro j
 rw [BH]
 cases a <;> rfl
def tape:p.Sock.Sig ≃ₗ[(z.stage.g z.shard).𝕜] (z.Path->S.Sig) where
 toFun v a:=p.spool a v
 invFun:=p.rewind
 left_inv _:=p.IQ (λa=>p.zCS a _)
 right_inv _:=funext (λa=>p.zCS a _)
 map_add' _ _:=funext λ _=>map_add _ _ _
 map_smul' _ _:=funext λ _=>map_smul _ _ _
lemma zpE (a) (b:p.Sock.Label) (j) :
  p.replay (λi=>p.spool a (b i)) j =
   z.album (λi=>p.pocket j (b i)) a :=
 congrArg z.replay (funext λ _=>p.BH ..)
end Panel
end Production
end OAI.NumberTheory.EllipticRank.Casting
section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ DeskTheory
namespace Production
variable (z:Production)
def Cue {S:z.Shape} (x:z.Ore S) :=
 ∀ i,z.script.plain z.shard (.key (x.l.slot i))
lemma qqZ {S T:z.Shape} {x:z.Ore S} {y:z.Ore T} (h:z.Cue x) (g:z.Cue y) :
  z.Cue (x.prod y):=by
 rintro (i|j)
 · exact h i
 · exact g j
abbrev sample (k:z.U):z.kC z.shard :=
 z.cast.x.packet (.key (.mark (.mask (some k))))
abbrev masked (k:z.U):z.Ore z.VH :=
 Bundle.single z.frame.C (.mark (.mask (some k)))
lemma qqY (k:z.U):z.Cue (z.masked k):=by
 intro _;trivial
def Panel.lot {z} {S} (p:Panel z S) (k:z.U):z.Ore p.Sock :=
 letI:=Fintype.ofFinite p.T
 (SlotList.ofFamily (λ _:p.T=>Script.Key.mark (t:=z.script) (.mask (some k)))).wrap z.frame.C
lemma qqX {S} (p:Panel z S) (k):z.Cue (p.lot k):=λ _=>z.qqY k ()
variable {S T:z.Shape}
abbrev floor (x:z.Ore S):=z.cast.x.cues x.ctx
abbrev call (x:z.Ore S):(z.floor x).Ω->S.Label:=z.cast.x.messages x.ctx
abbrev hear (x:z.Ore S) (f:S.Hom T) (a:(z.floor x).Ω):T.Label :=
 λi=>f (z.call x a i)
lemma EF (x:z.Ore S):Function.Injective (z.call x):=by
 intro a b e
 have h:=congrArg x.ctx.symbols e
 simp only [call,Cast.messages,Equiv.apply_symm_apply] at h
 exact funext λi=>(z.cast.x.packet _).inj (congrFun h i)
private lemma heard (x:z.Ore S) (j:x.l.I) (k:z.frame.C.Key)
  (e:x.l.slot j=k) (a:(z.floor x).Ω) (i) :
  Eq.mp (congrArg (λk=>(z.frame.C.shape k).Sig) e) (x.coords (z.call x a i) j) =
   (z.cast.x.packet (.key k)).signal
    (Eq.mp (congrArg z.theater.P.flow.Sym (congrArg (λk=>(z.cast.x.packet (.key k)).desk) e))
     ((z.floor x).sym j a)) i:=by
 subst k
 have h:=x.ctx.symbols.apply_symm_apply
  (λj=>(z.cast.x.packet (x.ctx.slot j)).signal (a j))
 exact congrFun (congrFun h j) i
lemma zKp {x:z.Ore S} {k:z.U} {f:S.Hom z.VH}
  (m:Projects x (z.masked k) f) :
  ∃ (slot:(z.floor x).I) (g:z.theater.P.flow.Sym ((z.floor x).desk slot)->z.VH.Label)
   (h:Function.Injective g),
   z.theater.Tuned z.shard (z.item k) ⟨_,g,h⟩ ∧
   z.hear x f=λa=>g ((z.floor x).sym slot a):=by
 obtain ⟨j,e,r⟩:=m
 refine ⟨j (), ?_⟩
 have d:((z.floor x).desk (j ()))=(z.sample k).desk :=
  congrArg (λk=>(z.cast.x.packet (.key k)).desk) (e ())
 have match_sig (a):z.hear x f a=(z.sample k).signal
   (Eq.mp (congrArg z.theater.P.flow.Sym d) ((z.floor x).sym (j ()) a)):=by
  funext i
  exact (r _ ()).symm.trans (z.heard _ _ _ (e ()) a i)
 have tuned:z.theater.Tuned z.shard (z.item k) (z.sample k):=z.cast.quality.mask k
 generalize z.sample k=p at *
 cases p;cases d
 exact ⟨_,_,tuned,funext match_sig⟩
lemma Panel.Lk {z:Production} {S} (p:z.Panel S) (k j) :
  Projects (p.lot k) (z.masked k) (p.pocket j) :=
 ⟨⟨λ _=>j,λ _ _ _=>rfl⟩,λ _=>rfl,λ _ _=>rfl⟩
end Production
end Casting
namespace FQ
open Gems
variable {g:Grid} {C:Catalog g} {a b c:Shape g}
variable (x:Bundle C a) (y:Bundle C b)
lemma Projects.refl:Projects x x LinearMap.id :=
 ⟨.refl _,λ _=>rfl,λ _ _=>rfl⟩
lemma Projects.fst:Projects (x.prod y) x (LinearMap.fst ..) :=
 ⟨.inl,λ _=>rfl,λ _ _=>rfl⟩
lemma Projects.snd:Projects (x.prod y) y (LinearMap.snd ..) :=
 ⟨.inr,λ _=>rfl,λ _ _=>rfl⟩
lemma Projects.trans {x:Bundle C a} {y:Bundle C b} {z:Bundle C c}
  {f:a.Hom b} {h:b.Hom c}
  (u:Projects x y f) (v:Projects y z h):Projects x z (h.comp f):=by
 obtain ⟨i,e,r⟩:=u
 obtain ⟨j,d,s⟩:=v
 refine ⟨j.trans i,λl=>(e _).trans (d _),λa l => ?_⟩
 have eq:=s (f a) l
 rwa [←r,cast_cast] at eq
end OAI.NumberTheory.EllipticRank.FQ
end
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory Real
namespace Production.Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
def Box (w:ℝ) (x:p.Line) :=
 ∀ j,z.Range w (x j)
def Timbre (c:z.E7) (x:c.Ω->p.Line) :=
 ∀ j,z.Timbre c (λa=>x a j)
structure Blend (c:z.E7) (w:ℝ) (x:c.Ω->p.Line):Prop where
 range a:p.Box w (x a)
 timbre:p.Timbre c x
variable {p}
variable {u w:ℝ}
section
variable {x y:p.Line}
lemma Box.mono (h:p.Box u x) (e:u<=w):p.Box w x:=λj=>(h j).mono e
lemma Box.neg (h:p.Box u x):p.Box u (-x):=λj=>(h j).neg
lemma Box.add (hx:p.Box u x) (hy:p.Box w y):p.Box (max u w+1) (x+y) :=
 λj=>(hx j).add (hy j)
lemma Box.zero (h:p.Box u x) (e:u<0):x=0:=funext λj=>(h j).zero e
lemma Box.Dm (h:p.Box w x) (room:2*exp w<(2:ℝ)^z.dial.k) :
  p.replay (p.record x)=x:=by
 funext j v
 apply z.encode.injective
 funext i
 simp only [replay,Bm,z.Cm,z.Am]
 apply (ZMod.valMinAbs_spec ..).mpr
 have t:=abs_le.mp (h j v i)
 refine ⟨rfl, ?_, ?_⟩
 · exact_mod_cast (show -((2:ℝ)^z.dial.k)<(z.encode (x j v) i:ℝ)*2 by linarith)
 · exact_mod_cast (show (z.encode (x j v) i:ℝ)*2<=(2:ℝ)^z.dial.k by linarith)
lemma Box.qxW (hx:p.Box w x) (hy:p.Box w y)
 (room:2*exp w<(2:ℝ)^z.dial.k) (e:p.record x=p.record y) :
 x=y:=by rw [← hx.Dm room,e,hy.Dm room]
end
variable {c d:z.E7} {x y:c.Ω->p.Line}
lemma Blend.mono (h:p.Blend c u x) (e:u<=w):p.Blend c w x :=
 ⟨λa=>(h.range a).mono e,h.timbre⟩
lemma Blend.neg (h:p.Blend c u x):p.Blend c u (-x) :=
 ⟨λa=>(h.range a).neg,λj=>(h.timbre j).neg⟩
lemma Blend.add (hx:p.Blend c u x) (hy:p.Blend c w y) :
  p.Blend c (max u w+1) (x+y) :=
 ⟨λa=>(hx.range a).add (hy.range a),λj=>(hx.timbre j).add (hy.timbre j)⟩
lemma Blend.left (h:p.Blend c u x) :
  p.Blend (c.prod d) u (x ∘ Prod.fst) :=
 ⟨λa=>h.range a.1,λj=>(h.timbre j).left⟩
lemma Blend.right (h:p.Blend c u x) :
  p.Blend (d.prod c) u (x ∘ Prod.snd) :=
 ⟨λa=>h.range a.2,λj=>(h.timbre j).right⟩
variable [Laws z.theater.P]
lemma Blend.cap (h:p.Blend c w x) (pos:0<=w) :
  c.ent x/z.stage.E z.shard<=Nat.card p.T*((w+2)/z.n):=by
 rw [div_le_iff₀ (z.stage.E_pos _),mul_assoc,← Gate.FSum.const]
 exact (subadd c x).trans (Gate.FSum.le λj =>
  (div_le_iff₀ (z.stage.E_pos _)).mp ((h.timbre j).cap pos (λa=>h.range a j)))
lemma Blend.zoy (h:p.Blend c w x) (pos:0<=w) :
  c.ent (p.record ∘ x)/z.stage.E z.shard<=Nat.card p.T*((w+2)/z.n) :=
 (div_le_div_of_nonneg_right (c.ent_comp_le _ _) (z.stage.E_pos _).le).trans (h.cap pos)
end Panel
end Production
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
namespace Production
variable (P:Production) {R S:P.Shape} (x:P.Ore R) (y:P.Ore S)
lemma zjB {A:Type} (f:R.Label->S.Label->A) :
  (P.floor (x.prod y)).ent (λa =>
   f (λi=>(P.call (x.prod y) a i).1) (λi=>(P.call (x.prod y) a i).2)) =
   ((P.floor x).prod (P.floor y)).ent (λa=>f (P.call x a.1) (P.call y a.2)):=by
 let e:(P.floor (x.prod y)).Ω ≃ (P.floor x).Ω×(P.floor y).Ω :=
  Equiv.sumPiEquivProdPi
   (λi=>((P.floor (x.prod y)).desk i).1)
 have:Flow.Laws P.script.P.flow:=DeskTheory.Proof.Kit.flow_laws P.script.kit
 exact Flow.Laws.reindex (P.floor (x.prod y)) ((P.floor x).prod (P.floor y))
  (.refl _) e (by intro i;cases i <;> rfl) (by intro i;cases i <;> intro <;> rfl)
  none 0 (.exact 1 (λa=>f (P.call x a.1) (P.call y a.2)))
end Production
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ NSA Growth HX
namespace Production
variable (P:Production) {R T:P.Shape}
structure Plain (x:P.Ore R):Prop where
 cue:P.Cue x
 size:x.l.size<=P.frame.s.M^5
lemma fresh {x:P.Ore R} (h:P.Plain x) {w} (hw:P.frame.Good w)
  (v d t) :
  P.reader.fresh ⟨x.ctx,v,d,t⟩ w=P.cast.x.physical ⟨x.ctx,v,d,t⟩ :=
 (Cast.unwrap (m:=P.cast.meets) hw).1.plain _ h.size h.cue
open OAI.NumberTheory.RankCircuits.Flow (Test)
open DeskTheory DeskTheory.Proof
abbrev GC:=P.stage.E P.shard
lemma cold {x:P.Ore R} (h:P.Plain x) {w} (hw:P.frame.Good w)
    {A:Type} (f:R.Label->A) :
    P.reader.fresh ⟨x.ctx,none,0,.exact 1 f⟩ w =
      (P.floor x).ent (f ∘ P.call x)/P.GC:=by
  rw [P.fresh h hw]
  simp only [Cast.physical,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have e:=Kit.cold_scale (P.floor x) 0 (Test.exact 1 (f ∘ P.call x)) P.stage.n_pos.le
  calc
    _=(P.stage.n:ℝ)*(P.floor x).ent (f ∘ P.call x)/P.stage.Z P.shard :=
      congrArg (· / P.stage.Z P.shard) e
    _=_:=by
      rw [Stage.Z,GC]
      field_simp [P.stage.n_pos.ne']
def l8 (x:P.Ore R) (f:R.Hom T) :=
 (P.floor x).ent (P.hear x f)/P.GC
lemma qpg {x:P.Ore R} (h:P.Plain x) {w} (hw:P.frame.Good w)
  (f:R.Hom T):P.frame.feeMap x f w=P.l8 x f :=
 P.cold h hw (λz i=>f (z i))
end Production
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory Real
namespace Production.Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
open FQ
variable {R:z.Shape} {x:z.Ore R} {k:z.U} {g:R.Hom p.Sock}
 {f:Flyer z.toScenery}
lemma KB (m:Projects x (p.lot k) g)
  (print:f.Print (z.item k).sku z.tix) (cover:z.Curtained)
  (a:z.Path) :
  p.Blend (z.floor x) (z.n*(f.span a - z.fold))
   (p.replay ∘ z.hear x ((p.spool a).comp g)):=by
 let line:=p.replay ∘ z.hear x ((p.spool a).comp g)
 suffices h:∀ j,(∀ t,z.Range (z.n*(f.span a - z.fold)) (line t j))
   /\ z.Timbre (z.floor x) (λt=>line t j) from
  ⟨λt j=>(h j).1 t,λj=>(h j).2⟩
 intro j
 obtain ⟨i,h,k,t,e⟩:=z.zKp (m.trans (p.Lk _ j))
 have l:=Flyer.release cover print t
 have b (t):line t j=z.album (h ((z.floor x).sym i t)) a :=
  (p.zpE a _ j).trans (congrArg (z.album · a) (congrFun e t))
 simp only [b]
 exact ⟨λt=>l.span a _,Scenery.zIb
  (i:=i) (f:=λu=>z.album (h u) a) (z.qIR l.tone a)⟩
end Panel
namespace Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
variable {p}
variable {x y x' y':p.Line} {u w:ℝ} {m:ℕ}
lemma Iv (pos:0 < m) :
   p.Box (u+log m) (m•x)↔p.Box u x:=by
 simp only [Box,Scenery.Range,Pi.smul_apply,map_nsmul]
 apply forall_congr'
 intro j
 apply forall_congr'
 intro v
 apply forall_congr'
 intro i
 rw [nsmul_eq_mul,exp_add,exp_log (by positivity),
   Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos (show (0:ℝ) < m by positivity),
   mul_comm (exp u),mul_le_mul_iff_right₀ (show (0:ℝ) < m by positivity)]
lemma Box.pack {x y:p.Line} (hx:p.Box u x) (hy:p.Box w y) (pos:0 < m) :
  p.Box (max u (w+log m)+1) (x+m•y) :=
 hx.add ((Iv pos).mpr hy)
lemma separate (pos:0 < m) (lo:u+4<=log m)
  (hi:max u (w+log m)+4<=z.dial.k*log 2)
  (hx:p.Box u x) (hy:p.Box w y) (hx':p.Box u x') (hy':p.Box w y')
  (e:p.record (x+m•y)=p.record (x'+m•y')) :
  x=x'∧y=y':=by
 have l:=(hx.pack hy pos).qxW (hx'.pack hy' pos) (by
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),log_pow,
      log_mul (by norm_num) (by positivity),log_exp]
  linarith only [hi,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]) e
 have h:p.Box (u+1-log m) (y-y'):=by
  rw [← Iv pos,sub_add_cancel,smul_sub,show m•y = -x+(x'+m•y') by rw [← l];abel,
    <- add_assoc,add_sub_cancel_right]
  simpa using hx.neg.add hx'
 obtain rfl:=sub_eq_zero.mp (h.zero (by linarith))
 exact ⟨add_right_cancel l,rfl⟩
end Panel
end Production
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
open DeskTheory
namespace Production.Panel
variable {P:Production} {S:P.Shape} (F:P.Panel S)
 {B:P.Shape} (x:P.Ore B)
abbrev l5 (f:B.Hom S):(P.floor x).Ω->F.Line :=
 F.replay ∘ P.hear x f
lemma PL (f:B.Hom S) (a) :
  F.record (F.l5 x f a)=P.hear x f a :=
 F.record_replay _
variable {x}
lemma active {k} {g:B.Hom F.Sock} {l:Flyer P.toScenery}
  (m:Projects x (F.lot k) g)
  (stamp:l.Print (P.item k).sku P.tix) (cover:P.Curtained)
  (j:F.T) :
  ∃ (i:(P.floor x).I)
   (s:P.theater.P.flow.Sym ((P.floor x).desk i)->P.VH.Label)
   (h:Function.Injective s),
   l.Released (r:=P.shard) ⟨_,s,h⟩ ∧
   ∀ a t,F.l5 x ((F.spool a).comp g) t j =
    P.album (s ((P.floor x).sym i t)) a:=by
 obtain ⟨i,s,h,d,e⟩:=P.zKp (m.trans (F.Lk _ j))
 exact ⟨i,s,h,Flyer.release cover stamp d,λa t =>
  (F.zpE a _ j).trans (congrArg (P.album · a) (congrFun e t))⟩
end Production.Panel
namespace Flyer
variable {z:Scenery} {r:Shard} {l:Flyer z}
 {p:z.kC r}
lemma Released.linear (h:l.Released p) (i)
   (span:∀ j≠i,l.span (.inl j)=0) (u) :
   l.flicker (p.signal u) =
    z.sing (z.album (p.signal u) (.inr 0)) -
    z.play (l.A i) (z.sing (z.album (p.signal u) (.inl i))):=by
 unfold Flyer.flicker
 erw [ Finset.sum_eq_single i]
 · intro j _ ne
   rw [h.zero (span j ne),map_zero,map_zero]
 · simp
end Flyer
namespace Production
variable (P:Production) {B:P.Shape} (x:P.Ore B)
abbrev Row:=Desk P.theater.P (P.floor x).Ω
def YL (d:P.Row x) :=
 ∀ i,((P.floor x).desk i).2.Carries id d ((P.floor x).sym i)
namespace Panel
variable {P} {S:P.Shape} (F:P.Panel S)
abbrev Swab:=F.T->(P.floor x).Ω->P.Chord P.shard
def dye (f:B.Hom S):F.Swab x :=
 λj t=>P.sing (F.l5 x f t j)
variable {x}
def belt (A:P.Col) (c:F.Swab x):F.Swab x :=
 λj t=>P.play A (c j t)
variable [PrismAPI]
def wash (d:P.Row x) (s:Stamp):AddSubgroup (F.Swab x):={
  carrier:={c | ∀ j,(P.shade s).check d (c j)}
  zero_mem' _:=(P.shade s).zero
  , add_mem' ha hb _:=(P.shade s).add (ha _) (hb _)
  neg_mem' ha _:=(P.shade s).neg (ha _)
}
lemma zM8 (d:P.Row x) {s t} (h:t <= s):F.wash d s<=F.wash d t :=
 λ _ a j=>P.zxk h (a j)
lemma Gu {d:P.Row x} {s c} (h:c∈F.wash d s) (A) :
  F.belt A c∈F.wash d s :=
 λj=>P.zxn s A (h j)
lemma Qc {d:P.Row x} {f:B.Hom S} (h:d.Vanish (P.hear x f)) (s) :
  F.dye x f∈F.wash d s :=
 λj=>(P.shade s).vanish (h.comp λy=>P.sing (F.replay y j))
set_option synthInstance.maxSize 2048 in
lemma paints {k} {g:B.Hom F.Sock} {l:Flyer P.toScenery}
  (m:Projects x (F.lot k) g)
  (stamp:l.Print (P.item k).sku P.tix) (cover:P.Curtained)
  {d} (ready:P.YL x d) :
  F.dye x ((F.spool (.inr 0)).comp g) -
   ∑ i,F.belt (l.A i) (F.dye x ((F.spool (.inl i)).comp g)) ∈
    F.wash d l.s:=by
 intro j
 obtain ⟨i,s,h,u,b⟩:=F.active m stamp cover j
 convert (P.shade l.s).carry u.flicker ((ready i).comp (λa=>l.flicker (s a))) using 1
 funext t
 simp only [dye,belt,Pi.sub_apply,Finset.sum_apply,b]
 rfl
set_option synthInstance.maxSize 2048 in
lemma zcj {k} {g:B.Hom F.Sock} {l:Flyer P.toScenery}
  (m:Projects x (F.lot k) g)
  (stamp:l.Print (P.item k).sku P.tix) (cover:P.Curtained)
  {d} (ready:P.YL x d)
  (i) (other:∀ j≠i,F.dye x ((F.spool (.inl j)).comp g)∈F.wash d l.s) :
  F.dye x ((F.spool (.inr 0)).comp g) -
   F.belt (l.A i) (F.dye x ((F.spool (.inl i)).comp g))∈F.wash d l.s:=by
 classical
 have h:=F.paints m stamp cover ready
 rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),sub_add_eq_sub_sub] at h
 have step {a b} (h:a-b∈F.wash d l.s) (k:b∈F.wash d l.s) :
   a∈F.wash d l.s:=by simpa using (F.wash d l.s).add_mem h k
 apply step h
 exact (F.wash d l.s).sum_mem λj hj=>F.Gu (other j (Finset.mem_erase.mp hj).1) _
end Panel
end Production
namespace Production
variable (P:Production) {R S T:P.Shape} (x:P.Ore R)
structure StepsTo (f:R.Hom S) (d:P.Row x):Prop where
 attends:P.YL x d
 off:d.Vanish (P.hear x f)
 pays:d.H (P.hear x f)=0
 dom:d.ctx.Dom id (P.floor x) id
 eq:d.e+(P.floor x).ent (P.hear x f)=(P.floor x).ent id
lemma steps [Laws P.theater.P] (f:R.Hom S) :
  ∃ d,P.StepsTo x f d:=by
 have:Grading P.script.P:=(‹Laws P.theater.P›).toGrading
 obtain ⟨a,h⟩:=Grading.merge (P.floor x)
 obtain ⟨k,_,t,_⟩:=Grading.reveal a (P.hear x f)
 refine ⟨k,λi => ?_,t.vanish,t.trivial,
  t.dom.trans (h.dom id), ?_⟩
 · exact (h.carry i).trans (t.carry.comp ((P.floor x).sym i))
 · rw [t.e, <-h.H, <-h.H,sub_add_cancel]
def XM :=
 ((P.floor x).prod (P.floor x)).ent (λa=>P.call x a.1+P.call x a.2)/P.stage.E P.shard
def tOh (d:P.Row x) (g:R.Hom T) :=
 d.H (P.hear x g)/P.stage.E P.shard
variable {P x} [Laws P.theater.P] {f:R.Hom S} {d:P.Row x}
local instance supmod2 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
set_option maxHeartbeats 362000 in
lemma StepsTo.bounds (h:P.StepsTo x f d) (g:R.Hom T) :
   P.l8 x LinearMap.id +
    P.l8 x (show R.Hom (Gems.Shape.prod S T) from f.prod g)
    <= P.l8 x f+P.XM x+P.tOh x d g:=by
 have:Flow.Laws P.script.P.flow:=DeskTheory.Proof.Kit.flow_laws P.script.kit
 simp only [l8,XM,tOh,←add_div]
 apply div_le_div_of_nonneg_right _ (P.stage.E_pos _).le
 change (P.floor x).ent (P.call x)+_<=_
 rw [show (P.floor x).ent (P.call x)=(P.floor x).ent id
    from (P.floor x).ent_comp_eq (P.EF x) id,
    <-h.eq,add_comm (Desk.e d),add_assoc,add_assoc]
 apply add_le_add le_rfl
 have low:=Flow.Deck.ent_change
   (Flow.Deck.mk d.ctx 0 (P.call x))
   (Flow.Deck.mk (P.floor x) 0 (P.call x))
   (show R.Label →+ (Gems.Shape.prod S T).Label from {
    toFun a i:=f.prod g (a i)
    map_zero':=by funext;simp
    map_add' _ _:=by funext;simp })
 simp only [Flow.Deck.map_mk,Flow.Deck.add_mk,Flow.Deck.ent_mk] at low
 rw [show d.e=d.ctx.ent (P.call x)
    from (d.ctx.ent_comp_eq (P.EF x) id).symm]
 apply low.trans
 apply add_le_add
 · exact h.dom.2 _ (λa b=>P.call x a+P.call x b)
 · apply (d.ctx.ent_comp_le (λc:S.Label×T.Label=>λi=>(c.1 i,c.2 i))
    (λa=>(P.hear x f a,P.hear x g a))).trans
   simpa only [show d.ctx.ent (P.hear x f)=0 from h.pays,zero_add]
    using d.ctx.ent_pair_le (P.hear x f) (P.hear x g)
end Production
end Casting
end EllipticRank
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.Pin21.extend-> GB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
section
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.Tropic OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)(g:GridAction z.toSheets)(h:b.Grid g)
def grid (g:GridAction z.toSheets) (h:b.Grid g):GridAction b.sheets where
 strut:=g.strut
 legal_strut:=g.legal_strut
 strut_one:=g.strut_one
 strut_add:=g.strut_add
 strut_mul:=g.strut_mul
 strut_track:=g.strut_track
 den_img M:=(h M).1
 image_strut {M x y u} cheap hx hy cov:=by
  rw [(b.ax (b.slim hx)).hi,(b.ax (b.slim hy)).hi,z.zPo,z.zPo]
  intro _ _ t
  obtain ⟨_,s,rfl⟩:=Zone.mem_image.mp t
  obtain ⟨_,i,_,d,rfl⟩:=Zone.mem_sup.mp s
  obtain ⟨j,k⟩:=Zone.mem_inf.mp i
  erw [act_add]
  exact Zone.mem_sup.mpr ⟨_,Zone.mem_inf.mpr
   ⟨(h M).2 (dce _ j),
    g.image_strut cheap (b.width hx) (b.width hy) (b.qYO cov) (dce _ k)⟩,
   _,(h M).1 (dce _ d),rfl⟩
lemma bounded {W} (l:RadixSync g W b.L) (u:RadixSync g W b.U) :
  Bounded b.paper (b.grid g h) W b.U where
 v_le _:=sup_le inf_le_left b.le
 zero:=u.ht
 den_track:=l.track
 top_track:=u.track
 top_strut:=u.strut
 dimension:=by
  change _ - b.L.dim=b.amount*z.G.res W
  erw [u.dim,l.dim,amount, <- mul_sub,WU]
section
variable{T}(s:Sync z T)(l:b.L<=T)(u:T<=b.U)
include l u
lemma zPt {x} (hx:b.paper.Width x) :
  (b.paper.restrict T x).zone=(z.restrict T x).zone⊔b.L:=by
 rw [b.paper.zPp l]
 change T⊓b.sheets.v x=_
 rw [(b.ax (b.slim hx)).hi,z.zPo,z.zPo]
 change T⊓(b.U⊓z.v x⊔b.L)=_
 rw[← inf_sup_assoc_of_le _ l,← inf_assoc,inf_eq_left.mpr u]
lemma stripe {x} (hx:b.paper.Width x) :
  b.paper.restrict T x=(b.rx x).down (z.restrict T x):=by
 apply db1
 rw [b.zPt l u hx]
 exact ((b.ax (b.slim hx)).down_zone _).trans (by
  rw[inf_eq_right.mpr (Sub.zone_le.mpr (z.zqe u x))];rfl) |>.symm
lemma zEH {x} (hx:b.paper.Width x) :
  (b.paper.restrict T x).dim=(z.restrict T x).dim - (z.restrict b.L x).dim:=by
 rw [b.stripe l u hx]
 exact ((b.fx (b.slim hx)).dim_down _).trans (by
  rw[inf_eq_left.mpr (z.zqe u x),inf_eq_right.mpr (z.zqe l x)])
lemma zEI:b.paper.mass T=z.mass T - z.mass b.L :=
 b.zEH l u (show b.paper.Width 1 from ⟨XZ,b.paper.d.mod_one⟩)
include s
lemma stripe₂ {x p} (hx:b.paper.Width x) (hp:z.Has p) :
  b.paper.onDouble p (b.paper.restrict T x)=(b.rf₂ x p).down (z.bind₂ T p x):=by
 have fl:z.height (z.restrict T x).zone=0:=by
  rw [z.zPo]
  exact z.Q.ht_zero_inf s.ht (z.ht_v x)
 apply db1
 rw [b.paper.zPi,b.zPt l u hx]
 exact (z.Q.red_sup fl b.syncL.ht hp).trans <| Eq.symm <|
  ((b.af₂ (b.slim hx) hp).down_zone _).trans (by
   rw [inf_eq_right.mpr (Sub.zone_le.mpr (z.bind₂_mono u p x)),
    Plates.bind₂,z.zPi];rfl)
lemma zEM {x p} (hx:b.paper.Width x) (hp:z.Has p) :
  b.paper.onMiddle p (b.paper.restrict T x)=(b.rf x p).down (z.bind T p x):=by
 rw [Plates.onMiddle,b.stripe₂ s l u hx hp]
 exact (b.slice (b.slim hx) hp).2.drip_down (b.ff₂ (b.slim hx) hp)
  (z.bind₂_mono l p x) (z.bind₂_mono u p x)
end
private lemma zlT {G:TD} {κ:Sig G} {C:HX G κ} {X:C.Obj}
 {A B D:X.Sub} (h:A<=B) (k:B<=D):A<=D:=h.trans k
lemma cuts {W T} (s:RadixSync g W T) (l:b.L<=T) (u:T<=b.U) :
  GoodCut b.paper (b.grid g h) T where
 den_le:=l
 ht:=s.ht
 track:=s.track
 strut:=s.strut
 dim_restrict hx:=by
  rw [b.zEH l u hx,b.zEI l u,s.dim_restrict (b.width hx),
   b.syncL.dim_restrict (b.width hx),← sub_mul]
  rfl
 ev hs hx:=by
  rw [b.stripe l u hx,b.stripe l u hs.mu]
  exact zlT ((b.W7 hs hx).down_le _) (down_mono _ (s.ev hs (b.width hx)))
 br hs a:=by
  rw [b.stripe l u hs.mu]
  exact zlT ((b.O6 hs a).down_le _) (down_mono _ (s.br hs (b.qnr a)))
 ey_image_dim {t p x} hs hp hx:=by
  have live:z.Live t:=hs
  have good:z.Has p:=hp
  have wide:=b.wide hx
  erw [b.zEI l u,b.zEM s.toSync l u hx.width hp,
   (b.X7 hs hp hx.width).image_down (b.ff (b.slim hx.width) hp) (z.qiR u p x),
   s.qzD live good wide.width (W5 ((z.qzV live good).trans wide.2))]
  exact ((b.fy hs hp .canon).dim_down _).trans (by
   rw [inf_eq_left.mpr (z.knot_mono u ..),inf_eq_right.mpr (z.knot_mono l ..),
    (s.qDg live good _).dim,(b.syncL.qDg live good _).dim,← mul_sub,← sub_mul];rfl)
end OAI.NumberTheory.RankCircuits.Square.Span
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current
def OX (I U:SB.{0}) (S:HFinset U) :
  Arr (ProdObj (Tape U I) (ProdObj (Tape U I) (Tape U I))) (ProdObj (Tape U I) (Tape U I)):=by
 classical
 refine (im (ad (ad (ad start I) U) S) _).pick ?_
 exact λρ z=>(λr i=>if i∈ρ.2 then z.1 r i else z.2.1 r i,z.2.2)
abbrev splice(S:Mask):=OX Row Col S
open scoped Classical
lemma zBv (S):Balanced (splice S):=by
 refine (ask (ad (ad (ad start Row) Col) S) _).use ?_
 rintro ⟨⟨⟨_,I⟩,U⟩,S⟩
 refine ⟨_,( Function.Involutive.toPerm (λz:(_->_->Bool)×(_->_->Bool)×(_->_->Bool) =>
  ((λr i=>if i∈S then z.2.1 r i else z.1 r i),
   (λr i=>if i∈S then z.1 r i else z.2.1 r i,z.2.2))) (by
    intro;ext r i <;> by_cases m:i∈S <;> simp[m])).trans (Equiv.prodComm ..),by intro;rfl⟩
abbrev Cube(V:C.Obj):=Mask->Vertex->V.Flag
def x7 (Y:Run V) (S:Mask) (i:Time) (w b) :=
 Y (hval i) w (S ∪ U1 (hval i+1) w b)
set_option synthInstance.maxSize 2048 in
lemma Kg:LD (@x7 G κ C):=by
 refine T4 λ _ _ hv=>A4 λ _ v _ hy=>A4 λ _ u _ hs =>
  A4 λ _ r _ hi=>A4 λ _ w _ hw=>A4 λQ b _ hb => ?_
 have i:=legal_hval.map ((hi.reindex w).reindex b)
 have j:=G2 (λa b:ℕ=>a+b) i (C4 1 Q)
 have y:=(((hy.reindex u).reindex r).reindex w).reindex b
 have x:=((qE.map j).app (hw.reindex b)).app hb
 exact ((y.app i).app (hw.reindex b)).app
  ((legal_union.map (((hs.reindex r).reindex w).reindex b)).app x)
def compatible (p:HPerm Vertex) :=
 ∀ x z,splice deck (ipair (p x) z)=act p (splice deck (ipair x z))
structure Print (Y:Run V) (r:G.R) (W:C.Obj) (Z:Cube W):Prop where
 stack:Stack V W
 big:1<=W.dim
 mass:ledgerD.Mod W.dim.val
 legal:LD Z
 unit:∀ S x,(Z S x).Within 0 1
 reads:∀ S x x',(∀ r i,i∈S->x r i=x' r i)->Z S x=Z S x'
 pair (S T) (p:HPerm Vertex) (c:compatible p) :
  |d2 (Z S) (λx=>Z T (p x))/W.dim -
   ravg (λi=>ravg λw=>ravg λb =>
    d2 (x7 Y S i w b) (λz=>x7 Y T i w b (act p z)))| <= dust r
lemma zCn {I U:SB.{0}} (S:HFinset U)
  (z:ProdObj (Tape U I) (ProdObj (Tape U I) (Tape U I))) (r:I) (i:U) :
  i∈S->ifst (OX I U S z) r i=ifst z r i:=by
 refine (ask (ad (ad (ad (ad (ad (ad start I) U) S) z) r) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,U⟩,S⟩,z⟩,r⟩,i⟩ m
 exact if_pos m
lemma zCm {I U:SB.{0}} (S:HFinset U)
  (z:ProdObj (Tape U I) (ProdObj (Tape U I) (Tape U I))) (r:I) (i:U) :
  i∉S->ifst (OX I U S z) r i=ifst (isnd z) r i:=by
 refine (ask (ad (ad (ad (ad (ad (ad start I) U) S) z) r) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,U⟩,S⟩,z⟩,r⟩,i⟩ m
 exact if_neg m
lemma PX (S:Mask) (x:Vertex) (z:World) (r:Row) (i:Col) (m:i∈S) :
  ifst (splice S (ipair x z)) r i=x r i:=by
 unfold splice;rw[zCn (I:=Row) S (ipair x z) r i m,ifst_ipair]
lemma QX (S:Mask) (x:Vertex) (z:World) (r:Row) (i:Col) (m:i∉S) :
  ifst (splice S (ipair x z)) r i=ifst z r i:=by
 unfold splice;rw[zCm (I:=Row) S (ipair x z) r i m,isnd_ipair]
lemma Vo (S:Mask) (x:Vertex) (z:World) :
  isnd (splice S (ipair x z))=isnd z:=by
 refine (ask (ad (ad (ad (ad (ad start Row) Col) S) x) z) _).use ?_
 rintro⟨⟨⟨⟨⟨_,I⟩,U⟩,S⟩,x⟩,z⟩;rfl
namespace Good
variable{f:File}{X:Vertex->V.Flag}{r:G.R}{Y:Run V}(h:Good f X r Y)
include h
lemma vp (S x x') (c:∀ r i,i∈S->x r i=x' r i)
  (j:Time) (w b z) :
  x7 Y S j w b (splice deck (ipair x z)) =
  x7 Y S j w b (splice deck (ipair x' z)):=by
 let u y:=ifst (splice deck (ipair y z))
 have e y:splice deck (ipair y z)=ipair (u y) (isnd z):=by
  unfold u;rw [← Vo deck y z,ipair_eta]
 rw [e,e]
 apply h.reads
 intro row i m
 have k:i∈deck->x row i=x' row i:=by
  intro d;apply c
  rcases HFinset.mem_union.mp (m d) with a|a
  · exact a
  · exact ((DS (by (refine (ask (ad (ad MB rounds) j) _).use ?_;rintro ⟨⟨_,cap0⟩,j⟩);exact j.isLt) a).1 d).elim
 unfold u
 by_cases n:i∈deck
 · rw [PX _ _ _ _ _ n,PX _ _ _ _ _ n,k n]
 ·rw[QX _ _ _ _ _ n,QX _ _ _ _ _ n]
abbrev Take:=(ProdObj Time ((ProdObj N8 mF)))
set_option synthInstance.maxSize 2048 in
lemma render:∃ W Z,Print Y r W Z:=by
 have ly:LD Y:=h.legal
 let read (t:Take) S:=x7 Y S (ifst t) (ifst (isnd t)) (isnd (isnd t))
 let F (a:(ProdObj Mask Vertex)) (z:(ProdObj Take World)) :=
   read (ifst z) (ifst a) (splice deck (ipair (isnd a) (isnd z)))
 have lr:LD read:=by
   refine T4 λ _ _ ht=>A4 λQ u _ hs => ?_
   have ha:=ht.reindex u
   have hb:=legal_isnd.map ha
   exact (((((Kg.map (C4 V Q)).app (ly Q)).app hs).app
     (legal_ifst.map ha)).app (legal_ifst.map hb)).app (legal_isnd.map hb)
 have lf:LD F:=by
   refine T4 λ _ _ ha=>A4 λQ u _ hz => ?_
   have hy:=ha.reindex u
   exact ((lr.map (legal_ifst.map hz)).app (legal_ifst.map hy)).app
     ((G4 (splice deck)).map
      ((legal_ipair.map (legal_isnd.map hy)).app (legal_isnd.map hz)))
 have m:ledgerD.Mod (dust r).val⁻¹:=by
   have p:=h.charge.pays;have c:=h.charge.coarse
   unfold dust
   have md:ledgerD.Mod (G.res cols).val :=
     ((A1 (colsMod.mono h.K3)).symm.shrink c).bounded (colsMod.mono root_le_ledger)
   rw [E3,Scale.R.val_pow,inv_div]
   exact Grow.divBound (md.pow 8) (dah p)
 obtain ⟨W,Z,w,n,u,lz,z,k,d⟩ :=
   freeze h.charge.coarse h.charge.dim F lf (λ _ _=>h.unit ..) (dust r) h.dust_pos m
 refine ⟨W,λS x=>Z (ipair S x),w,n,u,T4 λ _ _ hs=>A4 λQ u _ hx =>
   lz.map ((legal_ipair.map (hs.reindex u)).app hx),λ _ _=>z _, ?_, ?_⟩
 · intro S x y c;apply k
   funext z;unfold F read;simpa using
     h.vp S x y c (ifst (ifst z)) (ifst (isnd (ifst z))) (isnd (isnd (ifst z))) (isnd z)
 intro S T p c
 unfold d2
 let f (t:Take) z:=e (read t S z) (read t T (act p z))
 have lf':LD f:=by
   refine T4 λ _ _ ht=>A4 λQ u _ hz => ?_
   have l:=lr.map (ht.reindex u)
   exact ((legal_e.map (C4 V Q)).app ((l.app (C4 S Q)).app hz)).app
     ((l.app (C4 T Q)).app ((permAt.map (C4 (act p) Q)).app hz))
 have pl:LD (λx=>p x):=T4 λQ _ hx =>
   (permAt.map (C4 p Q)).app hx
 have zleg:=legE (V:=W) (x:=λx=>Z (ipair S x)) (y:= λx=>Z (ipair T (p x)))
   (T4 λQ _ hx=>lz.map ((legal_ipair.map (C4 S Q)).app hx))
   (T4 λQ _ hx=>lz.map ((legal_ipair.map (C4 T Q)).app (pl.map hx)))
 have pleg:LD (λx z=>e (F (ipair S x) z) (F (ipair T (p x)) z)):=by
   refine T4 λ _ _ hx=>A4 λQ u _ hz => ?_
   have t:=hx.reindex u
   exact ((legal_e.map (C4 V Q)).app
     ((lf.map ((legal_ipair.map (C4 S Q)).app t)).app hz)).app
     ((lf.map ((legal_ipair.map (C4 T Q)).app (pl.map t))).app hz)
 have eq:ravg (λx=>ravg λz =>
     e (F (ipair S x) z) (F (ipair T (p x)) z)) =
     ravg λi=>ravg λw=>ravg λb =>
     ravg λz=>e (x7 Y S i w b z) (x7 Y T i w b (act p z)):=by
   trans ravg (λx=>ravg λt=>ravg λz=>f t (splice deck (ipair x z)))
   · congr 1;funext x;rw [ravg_pair _ (pleg.app (C4 x))]
     unfold F f;unfold compatible at c;simp [c]
   trans ravg (λt=>ravg (f t))
   · have v:LD (λx t z=>f t (splice deck (ipair x z))) :=
      T4 λ _ _ hx=>A4 λ _ u _ ht=>A4 λ _ w _ hz =>
       (lf'.map (ht.reindex w)).app ((dal (splice deck)).map
        ((legal_ipair.map ((hx.reindex u).reindex w)).app hz))
     rw [ravg_swap _ (H7 v)]
     congr 1;funext t;exact ((zBv deck).into (f t) (lf'.app (C4 t))).symm
   have v:=curAvgLeg lf'
   rw [ravg_pair _ v];congr 1;funext i
   rw [ravg_pair _ (T4 λQ _ hw=>v.map ((legal_ipair.map (C4 i Q)).app hw))]
   simp [f,read]
 rw [← eq,ddj]
 constructor
 · refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.sub _ (Sums.div _ _ (Sums.self _ _ (zleg))) (Sums.self _ _ (curAvgLeg pleg))) True.intro ?_;intro;exact (abs_le.mp (d _ _)).1
 ·refine Sums.pointwise _ _ false (Sums.sub _ (Sums.div _ _ (Sums.self _ _ (zleg))) (Sums.self _ _ (curAvgLeg pleg))) (Display.probability _ _ _ rfl) True.intro ?_;intro;exact(abs_le.mp (d _ _)).2
end OAI.NumberTheory.RankCircuits.XTR.Kayak.Good
end
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj Housing NSA.Lift
open scoped Classical
variable{G:TD}{kx:Sig G}{C:HX G kx}
namespace Console
variable{p:(ND Stage)}{V:C.Obj}(a:Console p V)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma shared {I J:SB.{0}} [G.Small I] [ZF J] [Nonempty J]
    (f:J->I->G.R) (c:G.R) (h:∀ i,(ravg λj=>f j i)<=c)
    (nn:∀ j i,0<=f j i) (lf:LD f) :
    ∃ j, ∀ i,f j i<=G.res (hcard I)*c:=by
  cases isEmpty_or_nonempty I
  · exact ⟨Classical.arbitrary _,isEmptyElim⟩
  have:ZF I:=E2 G _
  have lav:=(show LD (λj=>ravg (f j)) from by exact λI_1=>A4 λJ_1 r x a=>B1 (B1 (B1 (B1 (B1 (legal_ravg J_1) (C4 I J_1)) (E5 λi=>this)) (E5 λi=>Testable.finite)) (E5 λi => ‹Nonempty (UB I)›)) (B1 (lf J_1) ‹AD x›))
  obtain ⟨j,m⟩:=lav.exists_min
  have e:ravg (f j)<=c :=
    calc
      _=ravg (λ _:J=>ravg (f j)):=(ravg_const _).symm
      _<=ravg (λj=>ravg (f j)):=ravg_mono (by exact λI_1=>A4 λJ_1 r x a=>C4 (ravg (f j)) J_1) lav m
      _<=c:=by
        rw [SAM.ravg_swap _ lf]
        exact (ravg_mono (by exact λI_1=>A4 λJ_1 r x a=>B1 (B1 (B1 (B1 (B1 (legal_ravg J_1) (C4 J J_1)) (E5 λi => ‹ZF J›)) (E5 λi=>Testable.finite)) (E5 λi => ‹Nonempty (UB J)›)) (A4 λJ_2 r x_1 a=>B1 (B1 (lf J_2) ‹AD x_1›) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (XX J_2))))) (by exact λI_1=>A4 λJ r x a=>C4 c J) h).trans_eq (ravg_const _)
  refine ⟨j,λi=>(Scale.single_le_sum (by exact λI_1=>B1 (lf I_1) (C4 j I_1)) (nn j) i).trans ?_⟩
  rw [SAM.sum_eq_mul_ravg _ (lf.app (C4 j))]
  exact MX e (by
    rw [←G.res_zero,J3 G.mod_zero (G.small_mod I)]
    exact W5 (U5 _))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def loss(r:F3 p) (f:Steps p):=(a.head f⊓(a.run r f).ker).dim
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma legal_loss:LD a.loss:=by unfold loss head;exact λI=>A4 λJ r x a_1=>A4 λJ_1 r x_1 a_2=>B1 (B1 (Sub.legal_dim J_1) (C4 V J_1)) (B1 (B1 (B1 (Sub.legal_inf J_1) (C4 V J_1)) (B1 (legal_view a J_1) (M1 ((ρ:(_:PUnit.{1})×Stage)×Step ρ.2) (λρ=>Slot ρ.1.2->Prop) (λρ=>Seat (Step.head ρ.2)) (X1 ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) (C4 (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (ND Stage) Transfer.Prog.empty p) J_1) ‹AD x_1›)))) (B1 (B1 (B1 (Hom.legal_ker J_1) (C4 V J_1)) (C4 V J_1)) (B1 (B1 (legal_run a J_1) (B1 (T3 ‹AD x› J_1) (B1 (G4 r J_1) (XX J_1)))) ‹AD x_1›)))
private lemma qNQ {n:ND ℕ} (r:F3 p) :
  LD (ZG (n:=n) r):=by
 unfold ZG
 refine T4 λ _ x hx=>A4 λJ e y hy => ?_
 let E:=ad (ad (ad start p) r) n
 have he₁:=X1
  ((_:(ρ:(_:Unit)×Stage)×Recipe ρ.2)×ℕ)
  (λρ=>Fin ρ.2) (A:=λ _=>HFin n) (C4 E.e J) (hx.reindex e)
 have he₂:=X1
  ((ρ:(_:(ρ:(_:Unit)×Stage)×Recipe ρ.2)×ℕ)×Fin ρ.2)
  (λρ=>Fin ρ.1.2) (A:=λ _=>HFin n) he₁ hy
 exact M1
   ((ρ:(ρ:(_:(ρ:(_:Unit)×Stage)×Recipe ρ.2)×ℕ)×Fin ρ.2)×Fin ρ.1.2)
   (λρ=>Recipe ρ.1.1.1.1.2)
   (λρ=>Recipe.tint ρ.1.1.1.2 (λi=>(ρ.1.2.val:ℤ) *
    ((Fintype.equivFin (Step ρ.1.1.1.1.2) i).val:ℤ)+(ρ.2.val:ℤ) *
    ((Fintype.equivFin (Step ρ.1.1.1.1.2) i).val:ℤ)^2))
   he₂
private lemma qNI {n:ND ℕ} (r:F3 p) :
  LD (λz:ProdObj (HFin n) (HFin n)=>ZG r (ifst z) (isnd z)) :=
 T4 λ _ _ hz=>B1 ((qNQ r).map (legal_ifst.map hz)) (legal_isnd.map hz)
private lemma qNH {n:ND ℕ} (r:F3 p) (f:Steps p) :
  LD (λx y:HFin n=>(a.head f).dim - a.loss (ZG r x y) f) :=
 T4 λ _ _ hx=>A4 λJ e _ hy =>
  B1 (B1 (Scale.legal_sub J) (C4 _ J))
   (B1 (a.legal_loss.map (B1 ((qNQ r).map (hx.reindex e)) hy)) (C4 f J))
private lemma qNO (r:F3 p) (f:Steps p) :
  LD (λj=>a.run (xE r j) f) :=
 T4 λJ _ hx =>
  B1 (a.legal_run.map (M1 _ _ _
   (X1 _ _ (C4 _ J) hx))) (C4 f J)
variable[track:Track p G]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qVB (r:F3 p) (f:Steps p)
   (h:a.loss (xE r f) f<=gap p G 25) :
   (ravg λz:((ProdObj ((meter p G).Time) ((meter p G).Time)))=>a.loss (ZG r (ifst z) (isnd z)) f)<=gap p G 24:=by
 have:ZF (meter p G).Time:=E2 G _
 have b:=SAM.synchrony (meter p G) C a.beat a.beat (num p)
   (λj=>a.run (xE r j) f) (a.head f)
   qZH qZJ (a.qNO r f)
   (λ _=>a.run_lock _ _)
   (a.oR (P:=front f) (by (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.zrJ))
   (M4 (a.head f).dim_nonneg ((a.head f).dim_le.trans_eq a.length)) f
 have img (r):((a.run r f).image (a.head f)).dim=(a.head f).dim - a.loss r f :=
   eq_sub_of_add_eq' ((a.run r f).dim_inf_ker_add_image _)
 simp_rw [← a.zlC,img] at b
 rw [SAM.ravg_pair' _ (a.qNH r f)] at b
 rw [ravg_sub (by exact λI=>A4 λJ r x a_1=>C4 (Sub.dim (head a f)) J) (by
   exact T4 λJ _ hz =>
    B1 (a.legal_loss.map ((qNI r).map hz)) (C4 f J)),ravg_const] at b
 exact Track.qgw p G b h
variable[(meter p G).Fast]
include a in
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma menu (s:SAM.Sampling (meter p G) V) (h:SAM.Port (meter p G) V)
   (k:ℕ) (n:(ND ℕ)) [G.Small (HFin n)] (e:n=(meter p G).q^k) :
   ∃ M:SAM.Menu (L8 p) (Tests p) n,M.Solves V (meter p G) (reso p) (gap p G 50):=by
 subst n
 refine s h (by rw [a.length];exact Q6 _) _ _
   (by simpa only [L8,ZW] using Track.bands_dyadic p)
   (by simpa only [Tests,ZW] using Track.tests_dyadic p)
   ?_ ?_ _ ?_ ?_ _ ?_ ?_ k
 · rw [L8,ZW,Track.bands_rule]
   exact (Track.qYu p G).powOne 200
 · rw [Tests,ZW,Track.tests_rule]
   exact (Track.nZ p G).powOne 400
 · rw [Track.reso_rule]
   exact le_trans (le_trans (by norm_num) (Track.GY p))
     (le_self_pow₀ (Track.WL p) (by decide))
 · rw [Track.reso_rule]
   exact (Track.nZ p G).powOne 4000
 · exact Track.gap_pos p G _
 ·exact Track.qEq p G _
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zFS (s:SAM.Sampling (meter p G) V) (h:SAM.Port (meter p G) V) :
  ∃ r:F3 p, ∀ f,a.loss r f<=gap p G 19:=by
 obtain ⟨M,m⟩:=a.menu s h _ (Rows p) (Track.rows_pow p G)
 obtain ⟨t,b⟩:=a.select m
 have b' (f):a.loss (xE (VX t) f) f<=gap p G 25:=by
  rw [loss,a.diagonal];exact b f
 have:ZF (meter p G).Time:=E2 G _
 obtain ⟨z,q⟩:=shared
  (λz:(ProdObj ((meter p G).Time) ((meter p G).Time)) =>
   a.loss (ZG (VX t) (ifst z) (isnd z)))
  (gap p G 24) (λf=>a.qVB _ f (b' f)) (λ _ _=>Sub.dim_nonneg _)
  (T4 λ _ _ hz=>a.legal_loss.map ((qNI (VX t)).map hz))
 exact⟨_,λf=>(q f).trans (Track.qlF p G)⟩
end OAI.NumberTheory.EllipticRank.Geo.Console
end
section
open OAI.NumberTheory.RankCircuits.NSA Pin21 OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input)
lemma qEP {a} (ha:z.Valid a) :
   (z.line m (z.gate a)).IsGraph ⊤ := by
 apply Chime.isGraph
 · rw [← Sub.dim_zone,gN]
   have:=z.Ec m (z.gate a)
   rw [zlQ] at this
   exact Scale.R.le_iff.mpr (this.symm.le.trans (A1 z.quS.2.2.2).le)
 · rw [gN,Jr]
   apply m.qMV (z.qAL _)
   intro w hw
   have:z.volume<=z.input.feeMap (z.note (z.gate a)) (Chime.fst (V:=z.hall m)) w+z.s:=by
    change z.volume<=z.input.feeMap (z.note (z.gate a)) (@Knobs.fst z.input.knobs z.padWire z.padWire) w+z.s
    (revert hw;revert ha;refine (askSt (adB1 (adB1 (adB1 start z.p) w) a) _).use ?_;rintro ⟨⟨⟨_,P⟩,w⟩,a⟩ ha hw)
    exact ((P.voice hw).graph a ha).2
   refine (A1 z.quS.2.2.2).symm.le.trans ?_
   exact(C5 z.zs2.2).le.balance (by linarith only[this])
open scoped Classical
def play (a:z.Table):(WD (z.hall m) (z.hall m)) :=
 if h:z.Valid a then (z.line m (z.gate a)).toHom (z.qEP m h) else 0
lemma legal_play:LD (z.play m):=by
 unfold play
 refine T4 λP a h => ?_
 refine plot_dite ?_ ?_ ?_
 · apply Transfer.Prog.plot_readProp
   exact X1 _ _ (C4 _ P) h
 · refine A4 λQ r q _ => ?_
   have h':=h.reindex r
   exact B1 (B1 (B1 (B1 (HX.Obj.Sub.legal_toHom Q)
    (C4 (z.hall m) Q)) (C4 (z.hall m) Q))
    ((z.legal_line m).map (by
     unfold gate
     apply M1
     exact X1 _ _ (C4 _ Q) h'))) (E5 _)
 ·exact A4 λQ _ _ _=>C4 _ Q
lemma oG {a} (ha:z.Valid a) :
 (z.play m a).graph=z.line m (z.gate a):=by simp[play,ha]
lemma Vj{a} (ha:¬ z.Valid a):z.play m a=0:=dite_eq_right ha
lemma zgk {a tol} (h:z.Ready tol a) (nn:0<=tol) (mod:z.G.Mod tol) :
  (z.play m a).ker.dim<=z.G.res tol*(z.hall m).dim:=by
 apply Chime.active
 rw [z.oG m (z.znS h),Jr,gN]
 rw [← sub_le_iff_le_add]
 apply m.qMV (z.qAL _)
 intro w hw
 have:z.volume<=z.input.feeMap (z.note (z.gate a)) (Chime.snd (V:=z.hall m)) w +
   (tol*z.volume+z.s):=by
  change z.volume<=z.input.feeMap (z.note (z.gate a)) (@Knobs.snd z.input.knobs z.padWire z.padWire) w+_
  (revert h nn hw;refine (askSt (adB1 (adB1 (adB1 (adB1 start z.p) tol) a) w) _).use ?_;rintro ⟨⟨⟨⟨_,P⟩,tol⟩,a⟩,w⟩ h nn hw)
  exact (P.voice hw).active a tol nn h
 rw [← L3 mod (by (exact (quS z).right.right.right))]
 have d:=z.quS.2.2.2
 refine ((A1 d).sub (A1 (mod.mul d))).symm.le.trans ?_
 exact(C5 z.zs2.2).le.balance (by linarith only[this])
def b5 (s:z.Scalar):(WD (z.hall m) (z.hall m)) :=
 if z.Admits s then (z.hall m).byMap (z.hall m) (z.slot s) else 0
lemma qOi:LD (z.b5 m):=by
 unfold b5
 refine T4 λP a h => ?_
 refine plot_ite ?_ ?_ (C4 _ P)
 · apply Transfer.Prog.plot_readProp
   exact X1 _ _ (C4 _ P) h
 · exact B1 (B1 (B1 (B1 (B1 (HX.Obj.legal_byMap P)
     (C4 (z.hall m) P)) (C4 (z.hall m) P))
     (E5 _)) (E5 _)) (by
    unfold slot
    apply M1
    exact X1 _ _ (C4 _ P) h)
lemma V9 {s} (hs:z.Admits s) :
 z.b5 m s=(z.hall m).byMap (z.hall m) (z.slot s):=SJ hs
lemma Pv{s} (hs:¬ z.Admits s):z.b5 m s=0:=BJ hs
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
section
variable{Γ:Type}{E:Context Γ}{X Y Z:Obj}
def readPair (A:Image E X) (B:Image E Y) (D:Image E Z)
  (f:∀ t,A.ty t->B.ty t->D.ty t) (x:X) (y:Y):Z :=
 let T:=extend (extend E x A.val) y (KF B.val)
 let R:Image T Z:=⟨λt=>D.ty t.1.1,KF (KF D.val)⟩
 R.pick λt=>f t.1.1 t.1.2 t.2
lemma qNK (A:Image E X) (B:Image E Y) (D:Image E Z)
  (f:∀ t,A.ty t->B.ty t->D.ty t):LD (readPair A B D f):=by
 refine T4 λ _ _ hx=>A4 λJ e _ hy => ?_
 have h₁:=X1 Γ A.ty (A:=λ _=>X) (C4 E.e J) (hx.reindex e)
 have h₂:=X1 (Sigma A.ty) (λt=>B.ty t.1) (A:=λ _=>Y) h₁ hy
 exact M1 ((t:Sigma A.ty)×B.ty t.1)
  (λt=>D.ty t.1.1) (λt=>f t.1.1 t.1.2 t.2) h₂
end
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
def abc(z:Input):AlphabetH:=(by refine(im (GB MB z.2 C2) _).pick ?_;exact(λρ=>letters ρ.2))
variable{z:Input}
section
variable{Γ:Type*}{R:Γ->Frame}
lemma u0 {C:Context Γ} (z:Input) (a:Val C z.f R) :
  Val C (abc z) (a:=λ _=>Alphabet) (λi=>letters (R i)):=by
 apply K1;apply Y1;apply W1;exact a;rfl;rfl
abbrev fgG (z:Input) (C:Context Γ) (g:Guard (abc z)) (a:Val C z.f R) :=
 adB1 C g (by constructor;apply Q2;apply Y1;apply W1;apply Q2;apply Y1;apply W1;exact u0 z a)
abbrev fgK (z:Input) (C:Context Γ) (g:Key (abc z)) (a:Val C z.f R) :=
 adB1 C g (by constructor;apply Q2;apply Y1;apply W1;exact u0 z a)
abbrev fgT (z:Input) (C:Context Γ) (g:Tag (abc z)) (a:Val C z.f R) :=
 adB1 C g (by constructor;apply Q2;apply Y1;apply W1;exact u0 z a)
abbrev fgA (z:Input) (C:Context Γ) (g:Target (abc z)) (a:Val C z.f R) :=
 adB1 C g (by constructor;apply Q2;apply Y1;apply W1;exact u0 z a)
abbrev fgI (z:Input) (C:Context Γ) (g:Socket (abc z)) (a:Val C z.f R) :=
 adB1 C g (by constructor;apply Q2;apply Y1;apply W1;exact u0 z a)
abbrev fgU (z:Input) (C:Context Γ) (g:Region (abc z)) (a:Val C z.f R) :=
 adB1 C g (by constructor;apply Q2;apply Y1;apply W1;exact u0 z a)
abbrev fgS (z:Input) (C:Context Γ) (g:HFinset (keys (abc z))) (a:Val C z.f R) :=
 adB1 C g (by constructor;apply Q2;apply Y1;apply W1;apply Q2;apply Y1;apply W1;exact u0 z a)
end
def Gl(k:Tag (abc z)):z.shapes:=(by refine(im (fgT z (GB MB z.2 C2) k UF) _).pick ?_;exact(λρ=>ρ.2.a))
def raw(k:Tag (abc z)) (d:(ND ℝ)):Bed z:=(by refine(im (GB (fgT z (GB MB z.2 C2) k UF) d C2) _).pick ?_;exact(λρ=>seed ρ.1.2 ρ.2))
def WX(a:Target (abc z)):z.shapes:=(by refine(im (fgA z (GB MB z.2 C2) a UF) _).pick ?_;exact(λρ=>ρ.2.a))
def Safe{a:Target (abc z)} (s:Sensor a):=(pred (adB1 (fgA z (GB MB z.2 C2) a UF) s (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;exact u0 z L2;exact UF))) (λρ=>SensorOk ρ.2))
abbrev stock (z:Input):Budget z.G (abc z) where
 source k:=z.Active (Gl k) /\ ∀ ω d,z.G.Mod d->(raw k d).Mirror ω
 sense {a} s:=z.Active (WX a)/\Safe s
 pool _ _:=⊤
 closed _ _ _:=trivial
def socket (a:z.Reg):Target (abc z) :=
 (by refine(im (GB (GB MB z.2 C2) a.1 (Q2 (Y1 W1 UF))) _).pick ?_;exact(λρ=>port ρ.1.2 ρ.2))
def seeAll (a:z.Reg):Sensor (socket a) :=
 (by refine(im (GB (GB MB z.2 C2) a.1 (Q2 (Y1 W1 UF))) _).pick ?_;exact(λρ=>eye ρ.1.2 ρ.2))
def patch {a b:z.Reg} (f:z.Map a b):WireMap (socket a) (socket b) :=
 (by refine(im (GB (GB (GB (GB MB z.2 C2) a.1 (Q2 (Y1 W1 UF))) b.1 (Q2 (Y1 W1 L2))) f (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) _).pick ?_;exact(λρ=>route ρ.1.1.1.2 (have this:=ρ.2;this)))
private lemma zE {Γ:Type*} {C:Context Γ} {z:Input} {k:Tag (abc z)}
  {A B:z.Reg} {f:z.Map A B} {v:Coef k (socket A)}
  {F:Γ->Frame} {K:∀ t,(letters (F t)).Tag} {a b:∀ t,Shape (F t).g}
  {g:∀ t,(a t).Hom (b t)} {u:∀ t,(letters (F t)).Coef (K t) (port (F t) (a t))}
  (hF:Val C z.f F) (hK:Val C k K) (hA:Val C A.val a) (hB:Val C B.val b)
  (hf:Val C f g) (hv:Val C v u) :
  Val C ((patch f).mapCoef v) (a:=λt=>(letters (F t)).Coef (K t) (port (F t) (b t)))
   (λt=>route (F t) (g t) (K t) (u t)):=by
 apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1
 · exact u0 z hF
 · exact hK
 · apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hA;rfl;rfl
 · apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hB;rfl;rfl
 · apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hA;exact hB;exact hf;rfl;rfl
 · exact hv
 · rfl
 ·rfl
private lemma qNP(z:Input):LD (@socket z):=by exact λ _=>A4 λJ _ _ h=>M1 _ _ _ (X1 _ _ (C4 _ J) (plot_val h))
private lemma qNN(z:Input):LD (@seeAll z):=by exact λ _=>A4 λJ _ _ h=>M1 _ _ _ (X1 _ _ (C4 _ J) (plot_val h))
private lemma qNJ(z:Input):LD (@patch z):=by exact λ _=>A4 λ _ _ _ h=>A4 λ _ r _ p=>A4 λJ s _ q=>M1 _ _ _ (X1 _ _ (X1 _ _ (X1 _ _ (C4 _ J) (plot_val ((h.reindex r).reindex s))) (plot_val (p.reindex s))) q)
private lemma zd1 (z:Input):∀ {A:z.knobs.Wire} {k} (v:Coef k (socket A)),
 (patch (HX.Knobs.id A)).mapCoef v=v:=by intro A k v;(refine(askWire (adB1 (fgT z (GB (GB MB z.f C2) A.val (Q2 (Y1 W1 UF))) k L2) v (by constructor;(apply Q2;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z C3;exact UF;(apply K1;apply Y1;apply Y1;apply W1;exact C3;exact L2;rfl;rfl)))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply zE;exact KF C3;exact L2;exact C3;exact C3;(apply K1;apply Y1;apply Y1;apply W1;exact KF C3;exact C3;rfl;rfl);exact UF);exact UF));intro ρ);rfl
private lemma zdZ (F:Frame) (A D E:Shape F.g) (g:D.Hom E) (f:A.Hom D)
  (k:(letters F).Tag) (v:(letters F).Coef k (port F A)) :
  route F (g.comp f) k v=route F g k (route F f k v):=by
 exact Prod.ext (LinearMap.ext λ _=>rfl) (AddMonoidHom.ext λ _=>funext λ _=>rfl)
private lemma zdY {Γ:Type*} {C:Context Γ} {z:Input} {k:Tag (abc z)}
  {A D E:z.Reg} {g:z.Map D E} {f:z.Map A D} {v:Coef k (socket A)}
  {F:Γ->Frame} {K:∀ t,(letters (F t)).Tag} {a d e:∀ t,Shape (F t).g}
  {r:∀ t,(d t).Hom (e t)} {s:∀ t,(a t).Hom (d t)}
  {u:∀ t,(letters (F t)).Coef (K t) (port (F t) (a t))}
  (hF:Val C z.f F) (hK:Val C k K) (hA:Val C A.val a) (hD:Val C D.val d)
  (hE:Val C E.val e) (hg:Val C g r) (hf:Val C f s) (hv:Val C v u) :
  (patch (@HX.Knobs.Arr.comp z.knobs A D E g f)).mapCoef v=(patch g).mapCoef ((patch f).mapCoef v):=by
 have r0:Val C (@HX.Knobs.Arr.comp z.knobs A D E g f) (a:=λt=>(a t).Hom (e t))
   (λt=>(r t).comp (s t)):=by
  apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1
  exact hF;exact hA;exact hD;exact hE;exact hg;exact hf;rfl;rfl
 refine (askWire C _ ⟨_,eqV (zE (z:=z) (A:=A) (B:=E) hF hK hA hE r0 hv)
  (zE (z:=z) (A:=D) (B:=E) hF hK hD hE hg (zE (z:=z) (A:=A) (B:=D) hF hK hA hD hf hv))⟩).use ?_
 exact λt=>zdZ (F t) (a t) (d t) (e t) (r t) (s t) (K t) (u t)
private lemma zdX (z:Input):∀ {A D E:z.knobs.Wire} (g:z.knobs.Arr D E) (f:z.knobs.Arr A D) {k} (v:Coef k (socket A)),
  (patch (g.comp f)).mapCoef v=(patch g).mapCoef ((patch f).mapCoef v):=by
 intro A D E g f k v
 let C:=(adB1 (fgT z (GB (GB (GB (GB (GB (GB MB z.f C2) A.val (Q2 (Y1 W1 UF))) D.val (Q2 (Y1 W1 L2))) E.val (Q2 (Y1 W1 C3))) g (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) L2) UF))) f (Q2 (Y1 (Y1 (Y1 W1 (KF (KF C3))) (KF C3)) C3))) k (KF (KF (KF C3)))) v (by constructor;(apply Q2;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF C3))));exact UF;(apply K1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF (KF C3));rfl;rfl))))
 exact zdY (C:=C) (z:=z) (k:=k) (f:=f) (g:=g) (v:=v) (A:=A) (D:=D) (E:=E) (KF (KF (KF (KF (KF C3))))) L2 (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 UF
private lemma zdW (F:Frame) (A D:Shape F.g) (f g:A.Hom D)
  (k:(letters F).Tag) (v:(letters F).Coef k (port F A)) :
  route F (f+g) k v=route F f k v+route F g k v:=by
 exact Prod.ext (LinearMap.ext λ _=>rfl) (AddMonoidHom.ext λ _=>funext λ _=>rfl)
private lemma zdV {Γ:Type*} {C:Context Γ} {z:Input} {k:Tag (abc z)}
  {A D:z.Reg} {f g:z.Map A D} {v:Coef k (socket A)}
  {F:Γ->Frame} {K:∀ t,(letters (F t)).Tag} {a d:∀ t,Shape (F t).g}
  {r s:∀ t,(a t).Hom (d t)}
  {u:∀ t,(letters (F t)).Coef (K t) (port (F t) (a t))}
  (hF:Val C z.f F) (hK:Val C k K) (hA:Val C A.val a) (hD:Val C D.val d)
  (hg:Val C g r) (hf:Val C f s) (hv:Val C v u) :
  (patch (f+g)).mapCoef v=(patch f).mapCoef v+(patch g).mapCoef v:=by
 have r0:Val C (f+g) (a:=λt=>(a t).Hom (d t)) (λt=>s t+r t):=by
  apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1
  exact hF;exact hA;exact hD;exact hf;exact hg;rfl;rfl
 have r1:Val C ((patch f).mapCoef v+(patch g).mapCoef v)
   (a:=λt=>(letters (F t)).Coef (K t) (port (F t) (d t)))
   (λt=>route (F t) (s t) (K t) (u t)+route (F t) (r t) (K t) (u t)):=by
  apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1
  exact u0 z hF;exact hK
  · apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hD;rfl;rfl
  · exact zE (z:=z) (A:=A) (B:=D) hF hK hA hD hf hv
  · exact zE (z:=z) (A:=A) (B:=D) hF hK hA hD hg hv
  · rfl
  · rfl
 refine (askWire C _ ⟨_,eqV (zE (z:=z) (A:=A) (B:=D) hF hK hA hD r0 hv) r1⟩).use ?_
 exact λt=>zdW (F t) (a t) (d t) (s t) (r t) (K t) (u t)
private lemma zdU (z:Input):∀ {A D:z.knobs.Wire} (f g:z.knobs.Arr A D) {k} (v:Coef k (socket A)),
  (patch (f+g)).mapCoef v=(patch f).mapCoef v+(patch g).mapCoef v:=by
 intro A D f g k v
 let C:=(adB1 (fgT z (GB (GB (GB (GB (GB MB z.f C2) A.val (Q2 (Y1 W1 UF))) D.val (Q2 (Y1 W1 L2))) f (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) g (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) C3) L2))) k (KF (KF C3))) v (by constructor;(apply Q2;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF (KF C3)));exact UF;(apply K1;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));exact KF (KF C3);rfl;rfl))))
 exact zdV (C:=C) (z:=z) (k:=k) (f:=f) (g:=g) (v:=v) (A:=A) (D:=D) (KF (KF (KF (KF C3)))) L2 (KF (KF (KF C3))) (KF (KF C3)) C3 (KF C3) UF
private def qyA (F:Frame) (I:Type) (w:I->Shape F.g) (B:Shape F.g)
  (k:(letters F).Tag) (v:(letters F).Coef k (port F B)) (i:I) :=
 route F (Input.want (B.Hom (w i)) (LinearMap.proj (R:=F.g.𝕜) (φ:=λj=>(w j).Sig) i)) k v=0
private lemma qzU (F:Frame) (I:Type) (w:I->Shape F.g) (B:Shape F.g)
 (k:(letters F).Tag) (v:(letters F).Coef k (port F B))
 (pack:∃ fin:Finite I,B=Shape.pi w)
 (h:∀ i,route F (Input.want (B.Hom (w i)) (LinearMap.proj (R:=F.g.𝕜) (φ:=λj=>(w j).Sig) i)) k v=0) :
 v=0:=by
 obtain ⟨_,rfl⟩:=pack
 simp at h
 refine Prod.ext (LinearMap.ext λu=>funext λi => ?_)
  (AddMonoidHom.ext λu=>funext λj=>funext λi => ?_)
 · exact DFunLike.congr_fun (HY Prod.fst (h i)) u
 ·exact congrFun (DFunLike.congr_fun (HY Prod.snd (h i)) u) j
private lemma qzT {z:Input} {I:SB.{0}} [z.G.Small I] {w:Arr I z.shapes}
  {t:∀ i,z.Active (w i)} (hw:LD (z.reg w t))
  {k:Tag (abc z)} {v:Coef k (socket (z.many (z.reg w t)))}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {L:Γ->Type}
  {W:∀ r,L r->Shape (F r).g} {B:∀ r,Shape (F r).g}
  {K:∀ r,(letters (F r)).Tag}
  {V0:∀ r,(letters (F r)).Coef (K r) (port (F r) (B r))}
  (hF:Val C z.f F) (hI:Val C I L) (hW:Val C w W) (hB:Val C (z.many (z.reg w t)).val B)
  (hK:Val C k K) (hV:Val C v V0) :
  (∀ i,(patch (z.eval (z.reg w t) i)).mapCoef v=0)->v=0:=by
 have sk:z.skeleton (z.reg w t)=w:=opack_arr w
 have hs:Val C (z.skeleton (z.reg w t)) W:=by rw [sk];exact hW
 have pack:=z.packs (z.reg w t) hw
 (revert pack;refine (askWire C _ (d := ?_)).use ?_;(constructor;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hI;exact hF;exact hB;exact hs);(apply impV;(apply everyV;(case h=>exact hI);(case q=>exact λρ=>qyA (F ρ.1) (L ρ.1) (W ρ.1) (B ρ.1) (K ρ.1) (V0 ρ.1) ρ.2);(case k=>intro;apply laterV;(apply eqV;(apply zE;exact KF hF;exact KF hK;exact KF hB;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF hI;(apply Q2;apply Y1;apply W1;exact KF hF);exact KF hW;exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF hF;exact KF hB;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF hI;(apply Q2;apply Y1;apply W1;exact KF hF);exact KF hW;exact UF;rfl;rfl);exact KF hI;exact KF hs;exact UF;rfl;rfl);exact KF hV);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z (KF hF);exact KF hK;(apply K1;apply Y1;apply Y1;apply W1;exact KF hF;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF hI;(apply Q2;apply Y1;apply W1;exact KF hF);exact KF hW;exact UF;rfl;rfl);rfl;rfl);rfl;rfl));rfl));(apply eqV;exact hV;(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z (hF);exact hK;(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hB;rfl;rfl);rfl;rfl)))));intro r)
 exact qzU (F r) (L r) (W r) (B r) (K r) (V0 r)
private lemma zd0 (z:Input):∀ {I:SB.{0}} [z.G.Small I] {W:I->z.knobs.Wire},
 LD W -> ∀ {k} (v:Coef k (socket (HX.Knobs.pi W))),
 (∀ i,(patch (HX.Knobs.eval W i)).mapCoef v=0)->v=0:=by
 intro I sm w hw k v h
 letI:ZF I:=E2 z.G I
 obtain ⟨w,t,rfl⟩:=z.unpack hw
 change Coef k (socket (z.many (z.reg w t))) at v
 change ∀ i,(patch (z.eval (z.reg w t) i)).mapCoef v=0 at h
 change v=(0:Coef k (socket (z.many (z.reg w t))))
 let C:=(GB (GB (GB (GB (GB (GB MB z.f C2) I C2) w (Q2 (Y1 (Y1 W1 UF) (Q2 (Y1 W1 L2))))) (z.many (z.reg w t)).val (Q2 (Y1 W1 C3))) k (by apply Q2;apply Y1;apply W1;apply K1;apply Y1;apply W1;exact KF C3;rfl;rfl)) v (by apply Q2;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF C3));exact UF;(apply K1;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact L2;rfl;rfl)))
 exact qzT (z:=z) (I:=I) (k:=k) (v:=v) (w:=w) (t:=t) hw (C:=C) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF h
abbrev layout (z:Input):Layout (stock z) z.sig where
 port:=socket
 eye:=seeAll
 sense_eye a:=by
  constructor
  · rw [show WX (socket a)=a.val from by (refine (askWire (GB (GB MB z.f C2) a.val (Q2 (Y1 W1 UF))) _).use ?_;rintro ⟨⟨_,F⟩,A⟩);rfl]
    exact a.property
  · (refine (askWire (GB (GB MB z.f C2) a.val (Q2 (Y1 W1 UF))) _).use ?_;rintro ⟨⟨_,F⟩,A⟩);exact ok_eye
 route:=patch
 safe_route _ _ _ _:=trivial
 qPP:=qNP z
 qOT:=qNN z
 legal_route:=qNJ z
 route_id:=zd1 z
 route_comp:=zdX z
 route_add:=zdU z
 route_faithful:=zd0 z
end OAI.NumberTheory.EllipticRank.Forge
end
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine Classical
variable{z:Input}
def gap(v:Mode z) (d:(ND ℝ)):(ND ℝ):=(by refine(im (GB (GB (GB MB z.2 C2) v (Q2 (Y1 W1 UF))) d C2) _).pick ?_;exact(λρ=>DFunLike.coe (δ ρ.1.2) ρ.2))
def bar(v:Mode z):(ND ℝ):=(by refine(im (GB (GB MB z.2 C2) v (Q2 (Y1 W1 UF))) _).pick ?_;exact(λρ=>hurdle ρ.1.2 ρ.2))
lemma qEj (v:Mode z) (d:(ND ℝ)) :
 |gap v d| <= |d| :=by rw[internal_abs,internal_abs];(refine(askWire (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) d C2) _ (d := ?_)).use ?_;(constructor;(apply leAt;(apply mapV;(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact C3;exact L2;exact UF;rfl;rfl));(apply mapV;exact UF)));rintro⟨⟨⟨_,cap0⟩,v⟩,d⟩);cases v <;> simp[δ]
lemma cO (v:Mode z) {d} (h:z.G.Mod d):z.G.Mod (gap v d) :=
 (ddf (qEj v d)).trans h
lemma bar_mod (v:Mode z):z.G.Mod (bar v):=by
  rcases show bar v=1\/bar v=z.D from by
    (refine (ask (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) _).use ?_;rintro ⟨⟨_,cap0⟩,v⟩);cases v <;> simp [hurdle]
    with h|h <;> rw[h] <;> (first | exact Grow.rfl | (apply dcL ((dbR z).2.2.2.2) <;> first | positivity | linarith only[(dcW z).2.2.1,(dcW z).2.2.2,(dbR z).2.2.2.1,(dcW z).2.1]))
def fuel(v:Mode z) (j:Key (abc z)):Bed z:=(by refine(im (fgK z (GB (GB MB z.2 C2) v (Q2 (Y1 W1 UF))) j L2) _).pick ?_;exact(λρ=>temper ρ.1.2 ρ.2))
lemma uB (ω:Oracle.Eye) (v) {j} (h:(stock z).N9 j) :
  (fuel v j).Mirror ω:=by
 rw [show fuel v j=raw j.tag (gap v j.time) from by (refine (ask (fgK z (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) j L2) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,v⟩,j⟩);rfl]
 exact h.1.2 _ _ (cO _ h.2)
def root(g:Guard (abc z)):HFinset (keys (abc z)):=(by refine(im (fgG z (GB MB z.2 C2) g UF) _).pick ?_;exact(λρ=>roots ρ.2))
lemma qA5 {g} (h:(stock z).Ok g):(stock z).Fits (root g):=by
 rw [show root g=splice g (opack λc=>(Claim.expr c).support) from by (refine (askWire (fgG z (GB MB z.f C2) g UF) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply K1;apply Y1;apply Y1;apply W1;exact L2;exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z L2);(apply Q2;apply Y1;apply W1;exact u0 z L2);exact UF;(apply packInterD;(case hi=>(apply Q2;apply Y1;apply W1;exact u0 z L2));(case hj=>(apply Q2;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z L2)));(case k=>exact λρ=>ρ.2.expr.support);(case hf=>intro;(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z C3;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z C3;exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z C3;exact UF;rfl;rfl);rfl;apply heq_of_eq;funext t;ext j;simp));rfl;rfl);rfl;rfl)));rintro ⟨⟨_,cap0⟩,g⟩);ext;simp [roots]]
 refine (stock z).fits_splice _ _ h.1 λc m => ?_
 rw [show (opack λc=>(Claim.expr c).support) c=(Claim.expr c).support
  from by (refine (askWire (adB1 (GB MB z.f C2) c (by constructor;(apply Q2;apply Y1;apply W1;exact u0 z UF))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z L2);(apply Q2;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z L2));(apply packInterD;(case hi=>(apply Q2;apply Y1;apply W1;exact u0 z L2));(case hj=>(apply Q2;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z L2)));(case k=>exact λρ=>ρ.2.expr.support);(case hf=>intro;(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z C3;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z C3;exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z C3;exact UF;rfl;rfl);rfl;apply heq_of_eq;funext t;ext j;simp));rfl;rfl);exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact u0 z L2;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z L2;exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z L2;exact UF;rfl;rfl);rfl;rfl)));rintro ⟨⟨_,cap0⟩,c⟩);ext;simp]
 exact(h.2 c m).2.2.1
def qAS(x:Bed z):Obj.{1}:=(obj (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) (λρ=>Assign ρ.2))
abbrev Firing(x:Bed z):Type 1:=qAS x
namespace Firing
variable{x y:Bed z}(p:Firing x)(v:Mode z)
def send(j:Key (abc z)):Link x (fuel v j):=(by refine(im (fgK z (GB (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) v (Q2 (Y1 W1 C3))) j (KF C3)) _).pick ?_;exact(λρ=>ρ.1.1.2 ρ.2))
def panel(g:Guard (abc z)):Song x v:=(by refine(im (fgG z (GB (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) v (Q2 (Y1 W1 C3))) g (KF C3)) _).pick ?_;exact(λρ=>Assign.panel ρ.1.1.2 ρ.1.2 ρ.2))
def pre(f:Link y x):Firing y:=(by refine(im (GB (GB (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) y (Q2 (Y1 W1 L2))) p (Q2 (Y1 (Y1 W1 C3) L2))) f (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) L2) C3))) _).pick ?_;exact(λρ=>Assign.pre ρ.1.2 ρ.2))
lemma panel_pre (g) (f:Link y x) :
 (p.pre f).panel v g=(p.panel v g).pull f:=by (refine(ask (fgG z (GB (GB (GB (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) y (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) p (Q2 (Y1 (Y1 W1 (KF C3)) UF))) f (Q2 (Y1 (Y1 (Y1 W1 (KF (KF C3))) C3) L2))) g (KF (KF (KF C3)))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF C3);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF C3;exact KF (KF C3);exact C3;exact L2;rfl;rfl);exact KF (KF (KF C3));exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF (KF C3));exact KF C3;exact KF (KF C3);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF C3;exact C3;exact KF (KF (KF C3));exact UF;rfl;rfl);exact L2;rfl;rfl)));intro ρ);simp
def span(v:Mode z) (c:Claim (abc z)):=bar v+gap v c.offset
lemma n3 (hx:x.Ready) {g} (hg:(stock z).Ok g) :
   (p.panel v g).Good:=by
 have h:∀ c∈g,Safe (Claim.sensor c):=λc m=>(hg.2 c m).1.2
 refine ⟨hx,?_,?_⟩
 · (revert h;refine (askWire (GB (GB (GB (fgG z (GB MB z.f C2) g UF) v (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) p (Q2 (Y1 (Y1 W1 (KF C3)) UF))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF C3))));(case q=>exact λρ=>ρ.2∈ρ.1.1.1.1.2->SensorOk ρ.2.sensor);(case k=>intro;apply laterV;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF C3))));exact KF (KF C3);exact UF);(apply W4;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF (KF C3)));exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF (KF C3)));exact UF;rfl;rfl)));rfl));(apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact C3;exact L2;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact L2;exact UF;exact C3;exact KF C3;rfl;rfl))));intro ρ h)
   exact ⟨Test.additive_sum (λc m=>((h c m).additive ρ.1.1.2).pull _),
     Qualified.sum (λc m=>((h c m).qualified ρ.1.1.2).pull)⟩
 obtain ⟨H,m,l⟩:∃ H,z.G.Mod H /\ ∀ c∈g,span v c<=H:=by
   by_cases h:∃ c,c∈g
   · obtain ⟨c,m,l⟩:∃ c∈g, ∀ i∈g,span v i <= span v c:=by
      (revert h;refine (askWire (GB (fgG z (GB MB z.f C2) g UF) v (Q2 (Y1 W1 L2))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply someV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z C3));(case k=>intro;apply laterV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF C3));exact C3;exact UF);rfl));(apply someV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z C3));(case k=>intro;apply laterV;(apply andV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF C3));exact C3;exact UF);(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (KF C3)));(case k=>intro;apply laterV;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF C3)));exact KF C3;exact UF);(apply leAt;(apply mapV₂;(apply K1;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact C3;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact C3;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF C3));exact UF;rfl;rfl);rfl;rfl));(apply mapV₂;(apply K1;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact C3;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact C3;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF C3));exact L2;rfl;rfl);rfl;rfl))));rfl)));rfl))));rintro ⟨⟨⟨_,cap0⟩,g⟩,v⟩ h);exact Finset.exists_max_image g (λc:(letters cap0).Claim=>hurdle cap0 v+δ v c.offset) h
     exact ⟨_,(bar_mod v).add (cO _ (hg.2 c m).2.1),l⟩
   · exact ⟨0,z.G.mod_zero,by grind⟩
 refine ⟨H,m,?_⟩
 (revert h l;refine (askWire (GB (GB (GB (GB (fgG z (GB MB z.f C2) g UF) v (Q2 (Y1 W1 L2))) H C2) x (Q2 (Y1 W1 (KF C3)))) p (Q2 (Y1 (Y1 W1 (KF (KF C3))) UF))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF C3)))));(case q=>exact λρ=>ρ.2∈ρ.1.1.1.1.1.2->SensorOk ρ.2.sensor);(case k=>intro;apply laterV;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF C3)))));exact KF (KF (KF C3));exact UF);(apply W4;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF C3))));exact UF;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF C3))));exact UF;rfl;rfl)));rfl));(apply impV;(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF C3)))));(case q=>exact λρ=>ρ.2∈ρ.1.1.1.1.1.2->hurdle ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.2+δ ρ.1.1.1.1.2 ρ.2.offset<=ρ.1.1.1.2);(case k=>intro;apply laterV;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF C3)))));exact KF (KF (KF C3));exact UF);(apply leAt;(apply mapV₂;(apply K1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF C3);rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF C3);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF C3))));exact UF;rfl;rfl);rfl;rfl));exact KF C3));rfl));(apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));exact KF C3;exact L2;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));exact L2;exact UF;exact KF C3;exact KF (KF C3);rfl;rfl);exact C3))));intro ρ h l)
 exact Test.bounded_sum.mpr λc j =>
   Test.bounded_pull.mpr (((h c j).bounded ρ.1.1.1.2).mono (l c j))
def Agree (s:HFinset (keys (abc z))) (p q:Firing x) :=
 (show Prop from by refine pred (GB (GB (GB (fgS z (GB MB z.2 C2) s UF) x (Q2 (Y1 W1 L2))) p (Q2 (Y1 (Y1 W1 C3) UF))) q (Q2 (Y1 (Y1 W1 (KF C3)) L2))) ?_;exact(λρ=>∀ j∈ρ.1.1.1.2,ρ.1.2 j=ρ.2 j))
lemma panel_agree {s} {p q:Firing x} (h:Agree s p q) {g}
  (l:root g <= s):p.panel v g=q.panel v g:=by
 (revert h l;refine(ask (GB (fgG z (GB (GB (GB (fgS z (GB MB z.f C2) s UF) x (Q2 (Y1 W1 L2))) p (Q2 (Y1 (Y1 W1 C3) UF))) q (Q2 (Y1 (Y1 W1 (KF C3)) L2))) g (KF (KF C3))) v (Q2 (Y1 W1 (KF (KF (KF C3)))))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF (KF C3));exact KF (KF C3);exact KF C3;exact C3);(apply impV;(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF C3))))));(case k=>intro;apply laterV;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF (KF C3))))));(apply K1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF (KF C3))));exact C3;rfl;rfl);exact UF);(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF (KF (KF C3))))));exact KF (KF (KF (KF C3)));exact UF));rfl));(apply eqV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF C3);exact KF C3;exact UF;exact L2;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF (KF C3)));exact KF (KF C3);exact C3;exact UF;exact L2;rfl;rfl)))));intro ρ h l);exact Assign.panel_agree _ _ _ _ λj m=>h j (l j m)
def Ok (ω:Oracle.Eye) (v:Mode z) (p:Firing x) :=
 x.Ready /\ ∀ j,(stock z).N9 j->(p.send v j).Sink ω
structure Free (ω:Oracle.Eye) (v:Mode z) (s:HFinset (keys (abc z)))
  (p:Firing x):Prop where
 mirror:x.Mirror ω
 ok:p.Ok ω v
 lifts {y:Bed z} (q:Firing y):q.Ok ω v -> ∃ f:Link y x,f.Sink ω/\Agree s (p.pre f) q
end OAI.NumberTheory.EllipticRank.Forge.Firing
end
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
section
open FiniteEnum Classical
section
variable{α β:Type*}{γ:β->Type*}[∀ i,Zero (γ i)](j:α ↪ β)(f:∀ i,γ (j i))
def scatter (b:β):γ b :=
 if h:b∈Set.range j then h.choose_spec ▸ f h.choose else 0
@[simp] theorem Nn (i):scatter j f (j i)=f i:=by
 have h:j i∈Set.range j:=⟨_,rfl⟩
 simp [scatter,h]
 have (a) (e:j a=j i):(e ▸ f a:γ (j i))=f i:=by
  cases j.injective e;rfl
 exact this _ _
lemma Mn(b) (h:b∉Set.range j):scatter j f b=0:=by simp[scatter,h]
end
section
variable{F:Frame}(v:V F)(s:Finset (letters F).Key)
abbrev tray:=λi=>temper v (emb s i)
abbrev stockroom:=(Bed.basket (tray v s)).1
def racked:Assign (stockroom v s) :=
 scatter (emb s) (Bed.basket (tray v s)).2
@[simp] theorem racked_at (i) :
  racked v s (emb s i)=(Bed.basket (tray v s)).2 i :=
 Nn _ _ _
lemma racked_off {j} (h:j∉s):racked v s j=0 :=
 Mn _ _ _ (by rintro⟨i,rfl⟩;exact h (emb_mem ..))
private lemma zle (i:Seq s) :
  temper v (emb s i)=tray v s i/\racked v s (emb s i) ≍ (Bed.basket (tray v s)).2 i :=
 ⟨rfl,heq_of_eq (racked_at v s i)⟩
private def FK {y:Material F} (q:Assign y) (f:y.Hom (stockroom v s)) (i:Seq s) :=
 tray v s i=temper v (emb s i)/\((Bed.basket (tray v s)).2 i).comp f ≍ q (emb s i)
private lemma zk6 {y:Material F} (q:Assign y) :
   ∃ f:y.Hom (stockroom v s), ∀ i,FK v s q f i:=by
 have hh:Finite (Seq s):=inferInstance
 let P (b:Σ u:Material F, ∀ i,u.Hom (tray v s i)) :=
   ∃ f:y.Hom b.1, ∀ i,tray v s i=temper v (emb s i)/\(b.2 i).comp f ≍ q (emb s i)
 change P (Bed.basket (tray v s))
 unfold Bed.basket
 split
 · unfold P
   refine ⟨AddMonoidHom.pi λi=>q (emb s i),?_⟩
   exact λi=>⟨rfl,HEq.rfl⟩
 ·contradiction
private lemma zla {y:Material F} (q:Assign y) (f:y.Hom (stockroom v s))
  (hs:∀ i,FK v s q f i):∀ j∈s,((racked v s).pre f) j=q j:=by
 intro j p
 obtain ⟨i,rfl⟩:=hits s p
 unfold Assign.pre
 rw [racked_at]
 exact eq_of_heq (hs i).2
end
variable{z:Input}{ω:Oracle.Eye}{x y u:Bed z}
def oF (f:Link x y) (g:Link x u) :=
 (pred (GB (GB (GB (GB (GB (GB MB z.2 C2) y (Q2 (Y1 W1 UF))) u (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) f (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) UF) C3))) g (Q2 (Y1 (Y1 (Y1 W1 (KF (KF C3))) L2) C3))) (λρ=>ρ.1.1.1.1.2=ρ.1.1.1.2/\ρ.1.2 ≍ ρ.2))
lemma ztH {f:Link x y} {g:Link x u} (e:oF f g) :
  f.Sink ω↔g.Sink ω:=by
 obtain rfl:y=u:=by (revert e;refine (ask (GB (GB (GB (GB (GB (GB MB z.f C2) y (Q2 (Y1 W1 UF))) u (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) f (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) UF) C3))) g (Q2 (Y1 (Y1 (Y1 W1 (KF (KF C3))) L2) C3))) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,y⟩,u⟩,x⟩,f⟩,g⟩ e);exact e.1
 rw[show f=g from by (revert e;refine(ask (GB (GB (GB (GB (GB MB z.f C2) y (Q2 (Y1 W1 UF))) x (Q2 (Y1 W1 L2))) f (Q2 (Y1 (Y1 (Y1 W1 C3) UF) L2))) g (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) L2) C3))) _).use ?_;rintro⟨⟨⟨⟨⟨_,cap0⟩,y⟩,x⟩,f⟩,g⟩ e);exact eq_of_heq e.2]
variable(ω)(v:Mode z)(s:HFinset (keys (abc z)))
def shelf:(Arr (idx s) (beds z)):=(by refine(im (fgS z (GB (GB MB z.2 C2) v (Q2 (Y1 W1 UF))) s L2) _).pick ?_;exact(λρ=>tray ρ.1.2 ρ.2))
def room:=Bed.pi (shelf v s)
def rack:Firing (room v s):=(by refine(im (fgS z (GB (GB MB z.2 C2) v (Q2 (Y1 W1 UF))) s L2) _).pick ?_;exact(λρ=>racked ρ.1.2 ρ.2))
section
variable {Γ:Type*} {C:Context Γ} {F:Γ->Frame}
 {S:∀ t,Finset (letters (F t)).Key} {V0:∀ t,V (F t)}
 {I:∀ t,Seq (S t)} {v s} {i:idx s}
private lemma ME (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) :
  Val C (room v s) (a:=λt=>Material (F t)) (λt=>stockroom (V0 t) (S t)):=by
 (apply K1;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS);exact hF;(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hV;exact hS;rfl;rfl);rfl;rfl)
private lemma Al (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) :
  Val C (rack v s) (a:=λt=>Assign (stockroom (V0 t) (S t))) (λt=>racked (V0 t) (S t)):=by
 (apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hV;exact hS;rfl;rfl)
private lemma Nt (hF:Val C z.f F) (hS:Val C s S) (hi:Val C i I) :
  Val C (atIdx s i) (a:=λt=>(letters (F t)).Key) (λt=>emb (S t) (I t)):=by
 (apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS);(apply Q2;apply Y1;apply W1;exact u0 z hF);(apply K1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS;rfl;rfl);exact hi;rfl;rfl)
private lemma wX (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) (hi:Val C i I) :
  Val C (shelf v s i) (a:=λt=>Material (F t)) (λt=>tray (V0 t) (S t) (I t)):=by
 (apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS);(apply Q2;apply Y1;apply W1;exact hF);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hV;exact hS;rfl;rfl);exact hi;rfl;rfl)
private lemma zjH (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) (hi:Val C i I) :
  Val C (Link.proj (shelf v s) i) (a:=λt=>Slab.Hom (stockroom (V0 t) (S t)) (tray (V0 t) (S t) (I t))) (λt=>(Bed.basket (tray (V0 t) (S t))).2 (I t)):=by
 (apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS);exact hF;(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hV;exact hS;rfl;rfl);exact hi;rfl;rfl)
private lemma Zd (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) (hi:Val C i I) :
  Val C (fuel v (atIdx s i)) (a:=λt=>Material (F t)) (λt=>temper (V0 t) (emb (S t) (I t))):=by
 (apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS);(apply Q2;apply Y1;apply W1;exact u0 z hF);(apply K1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS;rfl;rfl);exact hi;rfl;rfl);rfl;rfl)
private lemma zk9 {Y:∀ t,Material (F t)} {q:Firing y} {f:Link y (room v s)}
  {Q:∀ t,Assign (Y t)} {X:∀ t,Slab.Hom (Y t) (stockroom (V0 t) (S t))}
  (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) (hY:Val C y Y)
  (hQ:Val C q Q) (hX:Val C f X) (hi:Val C i I) :
  Pin21.Rel C (oF ((Link.proj (shelf v s) i).comp f) (q.send v (atIdx s i)))
   (λt=>FK (V0 t) (S t) (Q t) (X t) (I t)):=by
 apply laterV
 · (apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact wX (z:=z) hF hS hV hi;exact Zd (z:=z) hF hS hV hi;exact hY;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hY;exact ME (z:=z) hF hS hV;exact wX (z:=z) hF hS hV hi;exact zjH (z:=z) hF hS hV hi;exact hX;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hY;exact hQ;exact hV;exact Nt (z:=z) hF hS hi;rfl;rfl))
 ·rfl
private lemma zlf (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) (hi:Val C i I) :
  oF ((rack v s).send v (atIdx s i)) (Link.proj (shelf v s) i):=by
 (refine (askWire C _ (d := ?_)).use ?_;(constructor;(apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact Zd (z:=z) hF hS hV hi;exact wX (z:=z) hF hS hV hi;exact ME (z:=z) hF hS hV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact ME (z:=z) hF hS hV;exact Al (z:=z) hF hS hV;exact hV;exact Nt (z:=z) hF hS hi;rfl;rfl);exact zjH (z:=z) hF hS hV hi));intro t)
 exact zle (V0 t) (S t) (I t)
private lemma zk8 {j:Key (abc z)} {J:∀ t,(letters (F t)).Key}
  (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) (hJ:Val C j J) :
  j∉s->(rack v s).send v j=0:=by
 (refine (askWire C _ (d := ?_)).use ?_;(constructor;(apply impV;(apply negV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS;exact hJ));(apply eqV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact ME (z:=z) hF hS hV;exact Al (z:=z) hF hS hV;exact hV;exact hJ;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact ME (z:=z) hF hS hV;(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hV;exact hJ;rfl;rfl);rfl;rfl))));intro t p)
 exact racked_off (V0 t) (S t) p
variable {Y:∀ t,Material (F t)} {q:Firing y} {f:Link y (room v s)}
 {Q:∀ t,Assign (Y t)} {X:∀ t,Slab.Hom (Y t) (stockroom (V0 t) (S t))}
 (hF:Val C z.f F) (hS:Val C s S) (hV:Val C v V0) (hY:Val C y Y)
 (hQ:Val C q Q) (hX:Val C f X)
include hF hS hV hY hQ
include hX in
private lemma zld :
   Pin21.Rel C (∀ i,oF ((Link.proj (shelf v s) i).comp f) (q.send v (atIdx s i)))
    (λt=>∀ i,FK (V0 t) (S t) (Q t) (X t) i):=by
 apply laterV
 · apply everyV
   case h=>apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);exact hS
   case q=>exact λt=>FK (V0 t.1) (S t.1) (Q t.1) (X t.1) t.2
   case k =>
    intro i
    exact zk9 (z:=z) (s:=s) (v:=v) (y:=y) (q:=q) (f:=f) (i:=i) (KF hF) (KF hS) (KF hV) (KF hY) (KF hQ) (KF hX) UF
 ·rfl
private lemma zk7 :
   ∃ f:Link y (room v s), ∀ i,oF ((Link.proj (shelf v s) i).comp f) (q.send v (atIdx s i)):=by
 refine (askWire C _ (d := ?_)).use ?_
 · constructor
   apply someV
   case h=>apply Q2;apply Y1;apply Y1;apply Y1;apply W1;exact hF;exact hY;exact ME (z:=z) hF hS hV
   case q=>exact λt=>∀ i,FK (V0 t.1) (S t.1) (Q t.1) t.2 i
   case k =>
    intro f
    exact zld (z:=z) (s:=s) (v:=v) (y:=y) (q:=q) (f:=f) (KF hF) (KF hS) (KF hV) (KF hY) (KF hQ) UF
 ·exact λt=>zk6 (V0 t) (S t) (Q t)
include hX in
private lemma zlb :
   (∀ i,oF ((Link.proj (shelf v s) i).comp f) (q.send v (atIdx s i))) →
   Firing.Agree s ((rack v s).pre f) q:=by
 refine (askWire C _ (d := ?_)).use ?_
 · constructor
   apply impV
   · exact zld (z:=z) hF hS hV hY hQ hX
   · apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1
     exact hF;exact hS;exact hY
     · apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1
       exact hF;exact ME (z:=z) hF hS hV;exact hY;exact Al (z:=z) hF hS hV;exact hX;rfl;rfl
     · exact hQ
 ·exact λt=>zla (V0 t) (S t) (Q t) (X t)
end
lemma zxL (i:idx s) :
 shelf v s i=fuel v (atIdx s i):=by (refine(ask (adB1 (GB (fgS z (GB MB z.f C2) s UF) v (Q2 (Y1 W1 L2))) i (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z C3);exact L2))) _ (d := ?_)).use ?_;(constructor;(apply eqV;exact wX (z:=z) (KF C3) C3 L2 UF;exact Zd (z:=z) (KF C3) C3 L2 UF));rintro⟨⟨⟨⟨_,cap0⟩,s⟩,v⟩,i⟩);rfl
private abbrev zk5(q:Firing y):=(GB (GB (GB (fgS z (GB MB z.f C2) s UF) v (Q2 (Y1 W1 L2))) y (Q2 (Y1 W1 C3))) q (Q2 (Y1 (Y1 W1 (KF C3)) UF)))
private abbrev zlg (q:Firing y) (f:Link y (room v s)) :=
 GB (zk5 v s q) f
  (Q2 (Y1 (Y1 (Y1 W1 (KF (KF C3))) L2)
   (ME (z:=z) (KF (KF C3)) (KF C3) C3)))
lemma Xd (h:(stock z).Fits s):(rack v s).Free ω v s:=by
 have:=h.1
 have t (i):Bed.Mirror ω (shelf v s i):=by
   rw [zxL];exact uB ω v (h.2 _ (mem ..))
 have m:(room v s).Mirror ω := .pi t
 refine ⟨m,⟨m.ready,?_⟩,?_⟩
 · intro j hj
   by_cases p:j∈s
   · obtain ⟨i,rfl⟩:=cover s p
     refine (ztH ?_).mpr ((t i).face m.ready (Link.face_proj _ i))
     exact zlf (z:=z) (s:=s) (v:=v) (i:=i) (C:=(adB1 (fgS z (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) s L2) i (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z C3);exact UF)))) (KF C3) L2 C3 UF
   · rw [zk8 (z:=z) (s:=s) (v:=v) (j:=j) (C:=(fgK z (GB (fgS z (GB MB z.f C2) s UF) v (Q2 (Y1 W1 L2))) j C3)) (KF C3) C3 L2 UF p]
     exact Link.sink_zero m.ready (uB ω v hj).ready
 · intro y q hq
   obtain ⟨f,hs⟩:∃ f:Link y (room v s), ∀ i,
      oF ((Link.proj (shelf v s) i).comp f) (q.send v (atIdx s i)):=by
     exact zk7 (z:=z) (s:=s) (v:=v) (y:=y) (q:=q) (C:=zk5 v s q) (KF (KF C3)) (KF C3) C3 L2 UF
   refine ⟨f,Link.sink_pi hq.1 (λi=>(ztH (hs i)).mpr (hq.2 _ (h.2 _ (mem s i)))),?_⟩
   exact zlb (z:=z) (s:=s) (v:=v) (y:=y) (q:=q) (f:=f) (C:=zlg v s q f) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF hs
end
variable{z:Input}{x y:Bed z}(ω:Oracle.Eye)(v:Mode z){s:HFinset (keys (abc z))}{g h:Guard (abc z)}
namespace Firing
def back(g:Guard (abc z)):=rack v (root g)
lemma j8 (hg:(stock z).Ok g):(back v g).Free ω v (root g) :=
 Xd ω _ _ (qA5 hg)
def charge (g:Guard (abc z)) :=
 ((back v g).panel v g).price ω
def invoice (g:Guard (abc z)) :=
 ((back v g).panel v g).reader
lemma reads (hg:(stock z).Ok g):Reads z ω (invoice v g) (charge ω v g) :=
 (n3 _ _ (j8 ω v hg).ok.1 hg).reads _
variable{ω v}{p:Firing x}{q:Firing y}
lemma Free.max (hp:p.Free ω v s) (hq:q.Ok ω v)
  (hg:(stock z).Ok g) (hs:root g <= s) :
  (q.panel v g).price ω<=(p.panel v g).price ω:=by
 obtain ⟨f,d,e⟩:=hp.lifts q hq
 rw [← panel_agree v e hs,panel_pre]
 exact Song.dpi ω d (p.n3 v hp.ok.1 hg)
lemma Ok.le (hp:p.Ok ω v) (hg:(stock z).Ok g) :
  (p.panel v g).price ω<=charge ω v g :=
 (j8 ω v hg).max hp hg AY
lemma Free.IF (hp:p.Free ω v s) (hg:(stock z).Ok g)
  (hs:root g <= s) :
  charge ω v g=(p.panel v g).price ω :=
 UJ (hp.max (j8 ω v hg).ok hg hs) (hp.ok.le hg)
variable(ω v)
lemma compare (hg:(stock z).Ok g) (hh:(stock z).Ok h)
  (e:∀ (x:Bed z) (p:Firing x),p.panel v g<=p.panel v h) :
  charge ω v g<=charge ω v h :=
 have hp:=(j8 ω v hg).ok
 ((n3 _ _ hp.1 hg).mono ω (n3 _ _ hp.1 hh) (e _ (back v g))).trans
  (hp.le hh)
private lemma zcX (x:Bed z) (p:Firing x) (v:Mode z):p.panel v ⊥ = 0:=by
 (refine(askWire (GB (GB (GB (GB MB z.f C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) v (Q2 (Y1 W1 C3))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF C3;exact C3;exact L2;exact UF;(apply K1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF C3));rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply W1;exact KF C3;exact UF;exact C3;rfl;rfl)));intro ρ);simp
lemma empty:charge ω v ⊥ = 0:=by
 unfold charge
 rw[zcX,Song.price_zero]
lemma mono (hh:(stock z).Ok h) (l:g<=h) :
  charge ω v g<=charge ω v h:=by
 apply compare _ _ (hh.down l) hh
 (revert l;refine(ask (GB (fgG z (fgG z (GB MB z.f C2) g UF) h L2) v (Q2 (Y1 W1 C3))) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (KF C3)));(case q=>exact λρ=>ρ.2∈ρ.1.1.1.2->ρ.2∈ρ.1.1.2);(case k=>intro;apply laterV;(apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF C3)));exact KF C3;exact UF);(apply W4;apply Y1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF C3)));exact C3;exact UF));rfl));(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact KF C3));(case q=>exact λρ=>∀ p:Assign ρ.2,p.panel ρ.1.2 ρ.1.1.1.2<=p.panel ρ.1.2 ρ.1.1.2);(case k=>intro;apply laterV;(apply everyV;(case h=>(apply Q2;apply Y1;apply Y1;apply W1;exact KF (KF C3);exact UF));(case q=>exact λρ=>ρ.2.panel ρ.1.1.2 ρ.1.1.1.1.2<=ρ.2.panel ρ.1.1.2 ρ.1.1.1.2);(case k=>intro;apply laterV;(apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));exact C3;exact L2;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));exact L2;exact UF;exact C3;exact KF (KF C3);rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));exact L2;exact UF;exact C3;exact KF C3;rfl;rfl));rfl));rfl))));intro ρ l);intros;exact Assign.zc5 _ _ _ _ (fun ⦃j⦄ m=>l j m)
end Firing
def P2{v:Mode z} (t u:Song x v):=(pred (GB (GB (GB (GB (GB MB z.2 C2) v (Q2 (Y1 W1 UF))) x (Q2 (Y1 W1 L2))) t (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) u (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) C3) L2))) (λρ=>Ties ρ.1.2 ρ.2))
variable{v}
lemma price_eq {t u:Song x v} (ht:t.Good) (hu:u.Good) (e:P2 t u) :
   t.price ω=u.price ω :=
 UJ (ht.mono ω hu (by (revert e;refine (ask (GB (GB (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) x (Q2 (Y1 W1 L2))) t (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) u (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) C3) L2))) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,v⟩,x⟩,t⟩,u⟩ e);exact e.le))
   (hu.mono ω ht (by (revert e;refine(ask (GB (GB (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) x (Q2 (Y1 W1 L2))) t (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) u (Q2 (Y1 (Y1 (Y1 W1 (KF C3)) C3) L2))) _).use ?_;rintro⟨⟨⟨⟨⟨_,cap0⟩,v⟩,x⟩,t⟩,u⟩ e);exact e.ge))
end EllipticRank.Forge
namespace RankCircuits.XTR.Kayak
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current
open scoped Classical
variable{U:SB.{0}}
def Focus (g:HPerm (Packet U)) (S:HFinset U) :=
 Preserves g S /\ ∀ x i,i∉S->g x i=x i
lemma Focus.pure {g:HPerm (Packet U)} {S} (m:Focus g S):Pure g S :=
 ⟨m.1,.inr m.2⟩
lemma Focus.mono {g:HPerm (Packet U)} {S T} (m:Focus g S) (n:S ⊆ T):Focus g T:=by
 obtain ⟨p,h⟩:=m
 refine ⟨λx y=>⟨λa i it => ?_,λa i it => ?_⟩,
   λ _ _ e=>h _ _ (λu=>e (n u))⟩
 · by_cases e:i∈S
   · exact (p x y).mp (λ _ j=>a _ (n j)) i e
   · rw [← h x i e, <- h y i e];exact a i it
 · by_cases e:i∈S
   · exact (p x y).mpr (λ _ j=>a _ (n j)) i e
   ·rw[h x i e,h y i e];exact a i it
def Local(p:HPerm U) (S:HFinset U):=∀ i,i∉S->p i=i
lemma Local.zxa {p:HPerm U} {S} (m:Local p S):Focus (sew p) S:=by
 unfold Local at m;unfold Focus Preserves
 have ev (x:Packet U) (i:U):sew p x (p i)=x i:=by
   refine (ask (ad (ad (ad (ad start U) p) x) i) _).use ?_
   rintro ⟨⟨⟨⟨_,U⟩,p⟩,x⟩,i⟩
   change x (p.symm (p i))=x i
   rw [p.symm_apply_apply]
 have inside (i:U) (hi:i∈S):p i∈S:=by
   by_contra n
   have e:p i=i:=((HEquiv.equiv p).injective (m (p i) n))
   apply n;rwa [e]
 refine ⟨λx y=>⟨λh i k => ?_,λh i k => ?_⟩,λx i h => ?_⟩
 · have e:=h (p i) (inside i k)
   rwa [ev,ev] at e
 · obtain ⟨j,rfl⟩:∃ j,p j=i:=(HEquiv.equiv p).surjective i
   have a:j∈S:=by
    by_contra n;rw [m j n] at k;exact n k
   rw [ev,ev,h _ a]
 ·have e:=ev x i;rwa[m i h] at e
private lemma qWB (g:HPerm Vertex) (z:World) :
  ifst (act g z)=g (ifst z)/\isnd (act g z)=isnd z:=by
 refine (ask (ad (ad (ad (ad (ad start chunks) height) cols) g) z) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,j⟩,h⟩,n⟩,g⟩,z⟩
 exact⟨rfl,rfl⟩
lemma fK {U R:SB.{0}} (g:HPerm (Packet U)) (x:Tape U R) (r:R) :
  align g x r=g (x r):=by
 refine (ask (ad (ad (ad (ad (ad start R) U) g) x) r) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,R⟩,U⟩,g⟩,x⟩,r⟩
 rfl
lemma Focus.compatible {g} (m:Focus g deck):compatible (align g):=by
 intro x z
 apply (show ∀ a b:World,ifst a=ifst b->isnd a=isnd b->a=b from by
   intro a b e f;rw [← ipair_eta a,← ipair_eta b,e,f])
 · rw [(qWB _ _).1]
   apply arr_ext;intro r;apply arr_ext;intro i
   rw [fK]
   by_cases h:i∈deck
   · rw [PX _ _ _ _ _ h,fK]
     exact (m.1 _ _).mpr (λk hk=>(PX _ _ _ _ _ hk).symm) i h
   · rw [m.2 _ _ h,QX _ _ _ _ _ h,QX _ _ _ _ _ h]
 ·rw[Vo,(qWB _ _).2,Vo]
end OAI.NumberTheory.RankCircuits.XTR.Kayak
section
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current
def pA(r:G.R):=r/G.res Current.base^37
lemma Pc {r:G.R} (u:root<=G) (hr:0<r) :
    r/G.res Current.base^38+6*dust r <= pA r:=by
  have w:=LC u
  have d:dust r<=r/G.res Current.base^38:=by
    unfold dust
    rw [fU u, <- pow_mul]
    exact ddU hr.le (pow_pos w _) (pow_le_pow_right₀ (KC u) (by decide))
  have l:(7:G.R)<=G.res Current.base:=(by norm_num:(7:G.R)<=2^128).trans (uG u)
  calc
    _<=7*(r/G.res Current.base^38):=by linarith only [d]
    _<=G.res Current.base*(r/G.res Current.base^38) :=
      GX l (by positivity)
    _=_:=by unfold pA;field_simp
structure Raw (f:File) (Z:Cube V) (r:G.R):Prop where
 mass:ledgerD.Mod V.dim.val
 big:1<=V.dim
 pos:0<r
 pays:¬ ledgerD.Tiny r.val
 legal:LD Z
 unit:∀ S x,(Z S x).Within 0 1
 reads:∀ S x x',(∀ r i,i∈S->x r i=x' r i)->Z S x=Z S x'
 signal:∀ i∈deck,r/1000000<=d2 (Z {i}) (Z ∅)/V.dim
 growth:∀ S,S ⊆ deck->d2 (Z S) (Z ∅)/V.dim ≤
  2^100*r*(cap G S+1)
 gate:∀ S,S ⊆ deck -> ∀ c,Focus (f c) S →
  cost (Z S) (align (f c))/V.dim <= pA r
 perm:∀ S,S ⊆ deck -> ∀ p,Local p deck →
  d2 (Z S) (λx=>Z (himage p S) (ren p x))/V.dim <= pA r
 rect:∀ a b c d,a ⊆ deck->b ⊆ deck->c ⊆ deck->d ⊆ deck →
  Rect a b c d->gap (Z a) (Z b) (Z c) (Z d)/V.dim<=pA r
namespace Good
variable{f:File}{X:Vertex->V.Flag}{r:G.R}{Y:Run V}(h:Good f X r Y)
include h
variable{W:C.Obj}{Z:Cube W}(p:Print Y r W Z)
include p
omit h p in
set_option synthInstance.maxSize 2048 in
private lemma i5 (ly:LD Y) (S T:Mask) :
  LD (λi w b=>d2 (x7 Y S i w b) (x7 Y T i w b)):=by
 refine T4 λ _ _ hi=>A4 λ _ u _ hw=>A4 λQ v _ hb => ?_
 have t:=(Kg.map (C4 V Q)).app (ly Q)
 have a:=((t.app (C4 S Q)).app ((hi.reindex u).reindex v)).app (hw.reindex v)
 have b:=((t.app (C4 T Q)).app ((hi.reindex u).reindex v)).app (hw.reindex v)
 exact(Oc.map (a.app hb)).app (b.app hb)
omit h p in
set_option synthInstance.maxSize 2048 in
private lemma zjh (ly:LD Y) (S T:Mask) (q:HPerm World) :
  LD (λi w b=>d2 (x7 Y S i w b) (λz=>x7 Y T i w b (q z))):=by
 refine T4 λ _ _ hi=>A4 λ _ u _ hw=>A4 λQ v _ hb => ?_
 have t:=(Kg.map (C4 V Q)).app (ly Q)
 have a:=((t.app (C4 S Q)).app ((hi.reindex u).reindex v)).app (hw.reindex v)
 have b:=((t.app (C4 T Q)).app ((hi.reindex u).reindex v)).app (hw.reindex v)
 exact (Oc.map (a.app hb)).app (A4 λD r _ hz =>
  ((b.app hb).reindex r).app ((permAt.map (C4 q D)).app hz))
def readPair (Y:Run V) (S T) :=
 ravg (λi=>ravg λw=>ravg λb =>
  d2 (x7 Y S i w b) (x7 Y T i w b))
omit h in
lemma Hk (S T) :
  |d2 (Z S) (Z T)/W.dim - readPair Y S T| <= dust r:=by
 have a z:act (1:HPerm Vertex) z=z:=by (refine (ask (ad (ad (ad (ad MB chunks) height) cols) z) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,z⟩);rfl
 simpa[a,readPair] using p.pair S T 1 (by intro;simp[a])
lemma zjn (i:Col) (m:i∈deck) :
  r/1000000<=d2 (Z {i}) (Z ∅)/W.dim:=by
 have ly:LD Y:=h.legal
 have v:r/100000<=readPair Y {i} ∅ := by
  unfold readPair
  have lq:=i5 ly {i} ∅
  refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (curAvgLeg (H7 lq))) True.intro ?_;intro t;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (curAvgLeg (lq.app (C4 t)))) True.intro ?_;intro w;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ ((lq.app (C4 t)).app (C4 w))) True.intro ?_;intro b
  apply h.signal (by (refine (ask (ad (ad MB rounds) t) _).use ?_;rintro ⟨⟨_,cap0⟩,t⟩);exact t.isLt.le) w _ i m
  · simp
  · rw [HFinset.mem_union];rintro (a|a)
    · (revert a;refine (ask (ad (ad MB cols) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩ a);simp at a
    exact (DS (by (refine (ask (ad (ad MB rounds) t) _).use ?_;rintro ⟨⟨_,cap0⟩,t⟩);exact t.isLt) a).1 m
  · exact λ _ k=>HFinset.mem_union.mpr (.inr (qkB k))
 have e:=Hk p {i} ∅
 unfold dust at e
 have k:=WF h.K3 h.charge.pos
 unfold dust at k
 linarith only[(abs_le.mp e).1,v,k,h.charge.pos]
lemma zjj (S) :
  d2 (Z S) (Z ∅)/W.dim<=2^100*r*(cap G S+1):=by
 have ly:LD Y:=h.legal
 have v:readPair Y S ∅ <= 12*dust r+32*(cap G S*(2^80*r)):=by
  have lq:=i5 ly S ∅
  unfold readPair;refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (H7 lq))) (Display.probability _ _ _ rfl) True.intro ?_;intro i;refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (lq.app (C4 i)))) (Display.probability _ _ _ rfl) True.intro ?_;intro w;refine Sums.pointwise _ _ false (Sums.self _ _ ((lq.app (C4 i)).app (C4 w))) (Display.probability _ _ _ rfl) True.intro ?_;intro b
  exact h.xj (by (refine (ask (ad (ad MB rounds) i) _).use ?_;rintro ⟨⟨_,rounds⟩,i⟩);exact i.isLt.le) _ _ _ _
    (by intro;exact id) (by (refine (ask (ad (ad MB cols) S) _).use ?_;rintro ⟨⟨_,cap0⟩,S⟩);simp)
 have d:dust r<=r:=by linarith only [WF h.K3 h.charge.pos,h.charge.pos]
 have n:0<=cap G S:=qlk h.K3 S
 linarith only [(abs_le.mp (Hk p S ∅)).2,v,d,h.charge.pos,
  TZ n h.charge.pos.le]
lemma zji {S} (s:S ⊆ deck) (c) (m:Focus (f c) S) :
  cost (Z S) (align (f c))/W.dim <= pA r:=by
 have ly:LD Y:=h.legal
 refine le_trans (b:=dust r+2*dust r) ?_
  (by linarith only [Pc h.K3 h.charge.pos,h.dust_pos,
    HK h.charge.pos.le (deK (LC h.K3).le 38)])
 exact (sub_le_iff_le_add.mp (abs_le.mp
  (p.pair S S _ (m.mono s).compatible)).2).trans
    (add_le_add_right (by
     have lq:=zjh ly S S (act (align (f c)))
     refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (H7 lq))) (Display.probability _ _ _ rfl) True.intro ?_;intro i;refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (lq.app (C4 i)))) (Display.probability _ _ _ rfl) True.intro ?_;intro w;refine Sums.pointwise _ _ false (Sums.self _ _ ((lq.app (C4 i)).app (C4 w))) (Display.probability _ _ _ rfl) True.intro ?_;intro b
     apply h.gated (by (refine (ask (ad (ad MB rounds) i) _).use ?_;rintro ⟨⟨_,rounds⟩,i⟩);exact i.isLt.le)
     exact λ _ _=>(m.mono (by intro i;simp;tauto)).pure) _)
omit h p in
lemma qHO {I:SB.{0}} {q:HPerm I} {S}
  (u:∀ i∈S,q i=i):himage q S=S:=by
 (revert u;refine (ask (ad (ad (ad MB I) S) q) _).use ?_;rintro ⟨⟨⟨_,I⟩,S⟩,q⟩ u)
 apply Finset.eq_of_subset_of_card_le _ (by simp)
 intro i m;obtain ⟨j,k,rfl⟩:=Finset.mem_map.mp m
 simpa[u j k] using k
lemma zjl (S q) (m:Local q deck) :
   d2 (Z S) (λx=>Z (himage q S) (ren q x))/W.dim <= pA r:=by
 have ly:LD Y:=h.legal
 refine le_trans (b:=dust r+3*dust r) ?_
   (by linarith only [Pc h.K3 h.charge.pos,h.dust_pos,
     HK h.charge.pos.le (deK (LC h.K3).le 38)])
 refine (sub_le_iff_le_add.mp (abs_le.mp
   (p.pair S (himage q S) (ren q) m.zxa.compatible)).2).trans
     (add_le_add_right ?_ _)
 have lq:=zjh ly S (himage q S) (act (ren q))
 refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (H7 lq))) (Display.probability _ _ _ rfl) True.intro ?_;intro i;refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (lq.app (C4 i)))) (Display.probability _ _ _ rfl) True.intro ?_;intro w;refine Sums.pointwise _ _ false (Sums.self _ _ ((lq.app (C4 i)).app (C4 w))) (Display.probability _ _ _ rfl) True.intro ?_;intro b
 have a:=h.GW (by (refine (ask (ad (ad MB rounds) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt.le:hval i<=rounds) w
   (S ∪ U1 (hval i+1) w b) q (λj k=>m j (λd=>RF d _ k))
 rw [mO,qHO (q:=q) (S:=U1 (hval i+1) w b)
   (λj k=>m j (DS (by (refine (ask (ad (ad MB rounds) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt) k).1)] at a
 exact a
omit h p in
lemma qfJ {a b c d:Mask}
  (ad:a ⊆ deck) (bd:b ⊆ deck) (dd:d ⊆ deck)
  (r:Rect a b c d) :
  ∃ S T A B,a=S ∪ A/\b=T ∪ A/\c=T ∪ B/\d=S ∪ B/\Shape S T A B:=by
 refine ⟨a \ (a \ d),b \ (a \ d),a \ d,d \ a,
  HFinset.ext ?_,HFinset.ext ?_,HFinset.ext ?_,HFinset.ext ?_,
  λ _ h=>ad (HFinset.mem_sdiff.mp h).1,
  λ _ h=>bd (HFinset.mem_sdiff.mp h).1,
  λ _ h=>ad (HFinset.mem_sdiff.mp h).1,
  λ _ h=>dd (HFinset.mem_sdiff.mp h).1,?_,?_,?_⟩
 all_goals intro i;specialize r i;simp;tauto
set_option synthInstance.maxSize 2048 in
lemma zjm {S T A B} (e:Shape S T A B) :
  gap (Z (S∪A)) (Z (T∪A)) (Z (T∪B)) (Z (S∪B))/W.dim <= pA r:=by
 have ly:LD Y:=h.legal
 let a:=S∪A
 let b:=T∪A
 let c:=T∪B
 let d:=S∪B
 let g:=readPair Y
 have v:g a b+g b c+g c d+g d a - g a c - g b d<=r/G.res Current.base^38:=by
  refine le_trans ?_ (h.qpj e)
  unfold g readPair
  have la:LD (λi:Time=>λw b =>
    bill Y i w (U1 (hval i+1) w b) S T A B):=by
   refine T4 λ _ _ hi=>A4 λ _ u _ hw=>A4 λQ v _ hb => ?_
   have j:=(hi.reindex u).reindex v
   have m:=G2 (λa b:ℕ=>a+b) (legal_hval.map j) (C4 1 Q)
   have x:=((qE.map m).app (hw.reindex v)).app hb
   exact ((((((((legal_bill.map (C4 V Q)).app (ly Q)).app j).app (hw.reindex v)).app
     x).app (C4 S Q)).app (C4 T Q)).app (C4 A Q)).app (C4 B Q)
  refine Sums.pointwise _ _ false (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (curAvgLeg (H7 (i5 ly a b)))) (Sums.self _ _ (curAvgLeg (H7 (i5 ly b c))))) (Sums.self _ _ (curAvgLeg (H7 (i5 ly c d))))) (Sums.self _ _ (curAvgLeg (H7 (i5 ly d a))))) (Sums.self _ _ (curAvgLeg (H7 (i5 ly a c))))) (Sums.self _ _ (curAvgLeg (H7 (i5 ly b d))))) (Sums.self _ _ (curAvgLeg (H7 la))) True.intro ?_;intro i;refine Sums.pointwise _ _ false (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (curAvgLeg ((i5 ly a b).app (C4 i)))) (Sums.self _ _ (curAvgLeg ((i5 ly b c).app (C4 i))))) (Sums.self _ _ (curAvgLeg ((i5 ly c d).app (C4 i))))) (Sums.self _ _ (curAvgLeg ((i5 ly d a).app (C4 i))))) (Sums.self _ _ (curAvgLeg ((i5 ly a c).app (C4 i))))) (Sums.self _ _ (curAvgLeg ((i5 ly b d).app (C4 i))))) (Sums.self _ _ (curAvgLeg (la.app (C4 i)))) True.intro ?_;intro w;refine Sums.pointwise _ _ false (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (((i5 ly a b).app (C4 i)).app (C4 w))) (Sums.self _ _ (((i5 ly b c).app (C4 i)).app (C4 w)))) (Sums.self _ _ (((i5 ly c d).app (C4 i)).app (C4 w)))) (Sums.self _ _ (((i5 ly d a).app (C4 i)).app (C4 w)))) (Sums.self _ _ (((i5 ly a c).app (C4 i)).app (C4 w)))) (Sums.self _ _ (((i5 ly b d).app (C4 i)).app (C4 w)))) (Sums.self _ _ ((la.app (C4 i)).app (C4 w))) True.intro ?_;intro z
  have uc (S A):S ∪ A ∪ U1 (hval i+1) w z=S ∪ U1 (hval i+1) w z ∪ A :=
   HFinset.ext (by intro;simp;tauto)
  simp only [x7,a,b,c,d]
  rw [uc S A,uc S B,uc T A,uc T B]
  exact AY
 have k s t:=abs_le.mp (Hk p s t)
 change gap (Z a) (Z b) (Z c) (Z d)/_<=_
 unfold gap;simp only [sub_div,add_div]
 have d6:r/G.res Current.base^38+6*dust r <= pA r:=by
  exact Pc h.K3 h.charge.pos
 unfold g at v
 linarith only[k a b,k b c,k c d,k d a,k a c,k b d,v,d6]
lemma printed:Raw f Z r:=by
 exact ⟨p.mass,p.big,h.charge.pos,h.charge.pays,p.legal,p.unit,p.reads,
  h.zjn p,λS _=>h.zjj p S,λ _=>h.zji p,
  λS _=>h.zjl p S,λa b c d ad bd _ dd m=>by
   obtain ⟨S,T,A,B,rfl,rfl,rfl,rfl,e⟩:=qfJ ad bd dd m
   exact h.zjm p e⟩
end Good
lemma raw (coarse:ledgerD<=G) (go:Gossip V) (np:NoPort V)
  (f:File) :
  ∃ (W:C.Obj) (Z:Cube W) (r:G.R),Stack V W/\Raw f Z r:=by
 obtain ⟨X,r,h⟩:=charge coarse go np f
 obtain ⟨Y,g⟩:=play h go
 obtain ⟨W,Z,p⟩:=g.render
 exact⟨W,Z,r,p.stack,g.printed p⟩
end OAI.NumberTheory.RankCircuits.XTR.Kayak
end
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq
def Two(V:C.Obj):=(Hom.id V+Hom.id V).Injective
namespace Two
variable{W:C.Obj}
lemma mono (h:Two V) {f:(WD W V)} (k:f.Injective):Two W:=by
 intro s x y e;apply k;apply h;simpa using HY (λz=>f z) e
lemma epi (h:Two V) {f:(WD V W)} (k:f.Surjective):Two W:=by
 unfold Two at h
 have sur:(Hom.id W+Hom.id W).Surjective:=by
  intro s y;obtain ⟨x,rfl⟩:=k y
  obtain ⟨z,rfl⟩:=(h.bijective AY).2 x
  exact ⟨f z,by simp⟩
 exact(sur.bijective AY).1
lemma stack (h:Two V) (t:Stack V W):Two W:=by
  obtain ⟨I,a,b,s,⟨e⟩⟩:=t
  have p:Two ((HX.Obj.pi (λ _:I=>V))):=by
    rw [Two,Hom.injective_iff_top];intro x y g;apply El.pi_ext;intro i;apply h
    simpa (disch:=(first | assumption | exact J1 _)) using HY (λz=>z.eval i) g
  exact((p.mono s.hi.inc_injective).epi s.proj_surjective).epi e.surjective
lemma half (h:Two V) (a:V.Sub) {x:V.El ⊤} (e:((a).contains (x+x))):((a).contains x):=by
 have p:a.proj x=a.proj (0:V.El ⊤):=by
  apply h.epi a.proj_surjective
  simpa using (show a.proj (x+x)=0 from by rwa [Sub.proj_eq_zero])
 simpa using p
end Two
def QH {L:Type*} [Lattice L] (X A B D:L) :=
 X⊓(A⊔B⊔D) ≤
  (X⊔A)⊓(B⊔D) ⊔
  (X⊔B)⊓(D⊔A) ⊔
  (X⊔D)⊓(A⊔B)
lemma Two.fano (h:Two V) (X A B D:V.Sub):QH X A B D:=by
 apply Sub.le_iff.mpr;intro x hx
 obtain ⟨s,m⟩:=Sub.mem_inf.mp hx
 obtain ⟨z,n,d,r,k⟩:=Sub.mem_sup.mp m
 obtain ⟨a,p,b,q,l⟩:=Sub.mem_sup.mp n
 subst z;subst x
 refine h.half _ (Sub.mem_sup.mpr ⟨_,Sub.mem_sup.mpr ⟨b+d,?_,d+a,?_,rfl⟩,a+b,?_,by abel⟩)
 · exact Sub.mem_inf.mpr
    ⟨Sub.mem_sup.mpr ⟨_,s,_,A.neg_mem p,by abel⟩,Sub.mem_sup.mpr ⟨_,q,_,r,rfl⟩⟩
 · exact Sub.mem_inf.mpr
    ⟨Sub.mem_sup.mpr ⟨_,s,_,B.neg_mem q,by abel⟩,Sub.mem_sup.mpr ⟨_,r,_,p,rfl⟩⟩
 · exact Sub.mem_inf.mpr
    ⟨Sub.mem_sup.mpr ⟨_,s,_,D.neg_mem r,by abel⟩,n⟩
lemma Two.dual (h:Two V) (X A B D:V.Sub) :
   QH (L:=V.Subᵒᵈ) X A B D:=by
 change (X⊓A⊔B⊓D)⊓(X⊓B⊔D⊓A)⊓(X⊓D⊔A⊓B)
   <= X⊔A⊓B⊓D
 apply Sub.le_iff.mpr;intro x hx
 simp only [Sub.mem_inf,Sub.mem_sup] at hx
 obtain ⟨⟨⟨a,⟨ax,aa⟩,v,⟨vb,vd⟩,p⟩,⟨b,⟨bx,bb⟩,w,⟨wd,wa⟩,q⟩⟩,
   d,⟨dx,dd⟩,z,⟨za,zb⟩,r⟩:=hx
 refine h.half _ (Sub.mem_sup.mpr ⟨_,X.add_mem (X.add_mem ax bx) dx,
   x+x-(a+b+d),Sub.mem_inf.mpr ⟨Sub.mem_inf.mpr ⟨?_,?_⟩,?_⟩,by abel⟩)
 · rw [show x+x-(a+b+d)=(x-b)+(x-d)-a by abel,
     show x-b=w by rw [← q];abel,show x-d=z by rw [←r];abel]
   exact A.sub_mem (A.add_mem wa za) aa
 · convert B.sub_mem (B.add_mem vb zb) bb using 1
   linear_combination (norm:=abel) -p-r
 · convert D.sub_mem (D.add_mem vd wd) dd using 1
   linear_combination (norm:=abel) -p-q
end OAI.NumberTheory.RankCircuits.XTR.Reef
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> WD
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank
namespace Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input)
def identity:z.Scalar:=Housing.Stencil.Identity z.env z.stock
def mul(u v:z.Scalar):z.Scalar:=Housing.Stencil.Mul z.env z.stock u v
def plus(u v:z.Scalar):z.Scalar:=Housing.Stencil.Plus z.env z.stock u v
lemma qkL :
  z.b5 m z.identity = .id _:=by
 have:z.Admits z.identity:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact Housing.Scalar.identity
 have e:z.slot z.identity=Knobs.id _:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact P.stage.slotMul_identity _
 rw [z.V9 m this,e]
 exact byMap_id _
lemma qkO {u v} (hu:z.Admits u) (hv:z.Admits v) :
  z.b5 m (z.mul u v)=(z.b5 m u).comp (z.b5 m v):=by
 have h:z.Admits (z.mul u v):=by (revert hu hv;refine (askSt (adB1 (adB1 (adB1 start z.p) u) v) _).use ?_;rintro ⟨⟨⟨_,P⟩,u⟩,v⟩ hu hv);exact hu.mul hv
 have e:z.slot (z.mul u v)=(z.slot u).comp (z.slot v):=by
  (revert hu hv h;refine (askSt (adB1 (adB1 (adB1 start z.p) u) v) _).use ?_;rintro ⟨⟨⟨_,P⟩,u⟩,v⟩ hu hv h);exact P.stage.slotMul_mul _ hu hv h
 rw [z.V9 m h,z.V9 m hu,z.V9 m hv,e]
 exact byMap_comp (z.hall m) (z.hall m) (z.hall m) (z.slot v) (z.slot u)
lemma qkJ {u v} (hu:z.Admits u) (hv:z.Admits v)
  (h:z.Admits (z.plus u v)) :
  z.b5 m (z.plus u v)=z.b5 m u+z.b5 m v:=by
 have e:z.slot (z.plus u v)=z.slot u+z.slot v:=by
  (refine (askSt (adB1 (adB1 (adB1 start z.p) u) v) _).use ?_;rintro ⟨⟨⟨_,P⟩,u⟩,v⟩);exact P.stage.slotMul_add ..
 rw [z.V9 m h,z.V9 m hu,z.V9 m hv,e]
 exact byMap_add (z.hall m) (z.hall m) (z.slot u) (z.slot v)
abbrev channel (a:z.Lane):(WD (z.hall m) (z.hall m)) :=
 (z.hall m).byMap _ (z.lane a)
lemma button_lane (u a) :
   (z.channel m a).comp (z.b5 m u)=(z.b5 m u).comp (z.channel m a):=by
 by_cases hu:z.Admits u
 · have e:(z.slot u).comp (z.lane a)=(z.lane a).comp (z.slot u):=by
    (refine (askSt (adB1 (adB1 (adB1 start z.p) u) a) _).use ?_;rintro ⟨⟨⟨_,P⟩,u⟩,a⟩);exact P.stage.slot_lane_comm ..
   erw [z.V9 m hu,channel, <- byMap_comp, <- byMap_comp,e] <;> rfl
 ·apply Hom.ext;intro x;simp[z.Pv m hu]
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RankCircuits.Square
section
open NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
lemma dT {x} (hx:z.Slim x) :
  (b.paper.V x).dim=b.amount*z.G.res x:=by
 have w:=z.zzS hx
 exact(b.fx hx).dim.trans (by rw[b.syncU.dim_restrict w,b.syncL.dim_restrict w,amount,sub_mul])
instance sections:SectionPage b.paper where
 unit_nonneg:=b.qfa
 dim_V_mass hx:=b.dT (b.slim hx)
 dim_V_bound_mass x:=by
  let y:=min z.ledge (max 0 x)
  have s:z.Slim y :=
    ⟨le_min (zero_lt_one.trans z.qNn.1).le (KJ _ _),dcB _ _⟩
  have d:b.paper.v x=b.paper.v y:=by
    change b.U⊓z.v y⊔b.L=b.U⊓z.v (min z.ledge (max 0 y))⊔b.L
    rw [max_eq_right s.1,min_eq_right s.2]
  have e:(b.paper.V x).dim=(b.paper.V y).dim:=by
    let dL:b.paper.G.R:=b.L.dim
    change (b.paper.v x).dim - dL=(b.paper.v y).dim - dL
    rw [d]
  rw [e,b.dT s]
  have h:=MX (show z.G.res y<=z.B by linarith only [z.bar29 (z.zzS s).2,z.B_pos]) b.qfa
  exact h
 ht_v x:=z.Q.ht_zero_sup (z.Q.ht_zero_inf b.syncU.ht (z.ht_v _)) b.syncL.ht
 ht_den:=b.syncL.ht
 vx_desc h:=by
  obtain ⟨d,k⟩:=z.vx_desc (b.pass h)
  have e:=b.uQ h
  rw [k] at e
  have r:=b.ax (b.slim h.left)
  have s:=b.ax (b.slim h.right)
  obtain ⟨a,i⟩:=r.sends_wire s d (b.syncL.track _) (e.high r.frames s.frames)
  exact ⟨a,e.eq i rfl⟩
 vy₂_desc hp h:=by
  obtain ⟨d,k⟩:=z.vy₂_desc hp (b.pass h)
  have e:=b.sends_vy₂ hp h
  rw [k] at e
  have r:=b.af₂ (b.slim h.left) hp
  have s:=b.af₂ (b.slim h.right) hp
  obtain ⟨a,i⟩:=r.sends_wire s d (z.Q.red_carries _ _ _ _ (b.syncL.track _))
    (e.high r.frames s.frames)
  exact ⟨a,e.eq i rfl⟩
 slice_vy hp h:=(b.slice (b.slim h.left) hp).2.mount
  (b.slice (b.slim h.right) hp).2 (b.sends_vy₂ hp h) (b.wH hp h) (z.qXP hp (b.pass h))
 vx_radix {x y w m} hx hy hw p e l:=by
  have d:=b.qYL e
  have i:=b.width hx
  have j:=b.width hy
  have k:=b.width hw
  have dim {U} (h:Sync z U) :
      ((z.restrict U x).prod (z.restrict U y)).dim=(z.restrict U w).dim:=by
    rw [Sub.dim_prod,h.dim_restrict i,h.dim_restrict j,h.dim_restrict k,← MV]
    congr 1
    have mx:=i.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
    have my:=j.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
    rw [← ddt mx my]
    exact (Scale.res_eq_iff (mx.add my) (k.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))).mpr
      (Scale.Tiny.mono d z.sharp_ge)
  exact ((b.uQ ⟨hx,hw,b.paper.ok_one,by (apply AlmostLE.balance (AlmostEq.le e);linarith only [Params.ht_one b.paper.toParams,j.1])⟩).copair
    (b.uQ ⟨hy,hw,b.paper.ok_natMat m,by (apply AlmostLE.absorb (AlmostEq.le l) (AlmostEq.le e);linarith only [Params.ht_natMat b.paper.toParams m])⟩)).bij
    ((b.fx (b.slim hx)).prod (b.fx (b.slim hy))) (b.fx (b.slim hw))
    (z.vx_radix i j k p d (b.qYL l)).1 (dim b.syncL) (dim b.syncU)
end Span
end
end RankCircuits.Square
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory
namespace EllipticRank.Low
open RankCircuits.NSA.Pin21 RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
lemma EV {u:ND ℝ} (r:Scope z.toParams) (h:z.d.Mod u):r.L.Mod u:=by
 have dr:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2 (X3 z.on_r.2 l)
 exact h.mono (dr.trans (z.on_h.2.trans r.bigger)).le
include F
variable[Pages z]
end Render
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth ScaleSeq
namespace Playhouse
variable(z:Playhouse)
def coupon (s:Slot) (p:HPrime) (r:(ND ℝ)):Prop:=
 ∃ m:(ND ℕ),(pred (adLand (adLand (adLand (adLand (adLand start z.1) s) p) m) r) (λ (ρ:(_:(_:(_:(_:(_:Unit)×Production)×Stamp)×Nat.Primes)×ℕ)×ℝ)=>Scenery.sale ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)) ∧
  m<=z.high.booking ∧
  m*p.log<=z.n*z.high.floorWide
def M9:=
 ∀ s,z.high.Live s->z.high.Dyad s →
  ∃ save:(Arr hPrimes ((ND ℝ))),
   (∀ p,z.high.Has p->z.coupon s p (save p)) ∧
    (AlmostLE Ceiling.v (s.t*s.nu*(z.k.rd/2)) (hsumOn z.primes (λ p=>save p)))
end EllipticRank.Casting.Playhouse
end OAI.NumberTheory
end
