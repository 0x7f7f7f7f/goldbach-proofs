import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P119
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P121
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P124
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
variable {D:Script} {S:FinSum D} {p:Nat.Primes}
lemma qqI:CrossTheory where
 report R s _ hne _ _ hd hP:=by
  obtain ⟨m,hm⟩:=Cross.Mesh.exists_long hd (R.hist.cost+s.val.width)
  let r:Cross.Run R s _ _:=⟨m,hne,hm,facts R s⟩
  exact ⟨{
   flag:=r.flag
   penalty M u:=r.path.charge M (r.slide M) ⟨_,u⟩ hP.le
   simple _:=r.simple _
   good h:=r.good _ (r.ready h).ok
   near _:=r.near _
   mean h:=r.mean _ (r.ready h).ok
   signal h:=r.signal _ (r.ready h).ok
   nonneg _ _:=r.path.charge_nonneg ..
   budget h:=r.budget (r.ready h) hP.le
   comparison h h' _ hk u:=r.comparison (r.ready h) (r.ready h') hk u hP.le
  }⟩
end OAI.NumberTheory.RFS
noncomputable section
namespace OAI
namespace NumberTheory
namespace RFS
namespace Model
namespace Spin
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:Model D} {e:ℕ ↪ ℕ} {p q:Nat.Primes}
variable [PriceTheory]
 {Q:VPlace D.K q->S.State} {H:S.states}
 (s:S.Spin e p Q H)
namespace Duo
variable {s} {M:Menu} (d:s.Duo M) (i:Bool)
lemma mix {Y} (h:s.Mask Y) {a} (ha:S.meter.Level (Set.range e) a) :
   len ((d.g i a).val⊓d.lift i Y)=len (d.g i a)*len (d.lift i Y):=by
 have hy:=h.lower.toInside
 have hx:s.Inside (s.flat a):=s.inside _
 rw [d.len_level i ha,mul_comm]
 change len (d.lift i (s.flat a)⊓_)=_
 apply mul_left_cancel₀ (s.pos i).ne'
 rw [← d.lift_inf i hx hy, <- mul_assoc]
 refine tendsto_nhds_unique (d.len_lift i (hx.inf hy))
   (((d.len_lift i hy).mul_const (len a)).congr (λn => ?_))
 rw [Finset.sum_mul]
 refine Finset.sum_congr rfl (λj _ => ?_)
 rw [Pi.inf_apply,Pi.inf_apply]
 rcases h n j with l|r
 · rw [l,inf_eq_right.mpr (hx.lo n j),sub_self,zero_mul]
 · rw [r,inf_eq_left.mpr (hx.hi n j)]
   have k:=(s.t n).mass_level j ha
   rw [Paving.mass,Paving.mass,Paving.gr_top] at k
   exact k.symm
lemma stable:d.grading.Stable M (S.price Q) H where
 menu j:=(d.menu j).ge
 fees:=d.fees
 split:=d.split
 mask j r:=by
  obtain ⟨x,Y,t,h,inf,sup⟩:=s.masks r
  refine ⟨⟨_,(d.nice_lift j h.lower).mem_states⟩, ?_,d.cheap_lift j h.lower,
    λ _ ha=>d.mix j h ha⟩
  refine ⟨disjoint_iff.mpr (Subtype.ext ?_),codisjoint_iff.mpr (Subtype.ext ?_)⟩
  · change (d.g j _).val⊓d.lift j Y = ⊥
    rw [← d.qRL j t, <- d.lift_inf j (s.inside x) h.lower.toInside,inf,d.lift_lo]
  · change (d.g j _).val⊔d.lift j Y = ⊤
    rw [← d.qRL j t, <- d.lift_sup j (s.inside x) h.lower.toInside,sup,d.lift_hi]
end Duo
end Spin
namespace Spin
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:Model D} {e:ℕ ↪ ℕ} {p q:Nat.Primes}
variable [PriceTheory]
 {Q:VPlace D.K q->S.State} {H:S.states}
 (s:S.Spin e p Q H)
section
variable (F:S.Fresh e p) (i:Bool)
def second (x:ℕ->S.states) (n) (j) :=
 (s.t n).score j ((s.t n).after F j) (s.seq x n j)
def charge:(s.pack i).Hist :=
 F.g.rounds λv k=>s.restrict i (s.flat (cut (F.Q v) (F.g k.succ)))
lemma valid (hp:Unram D.K p):(s.pack i).Valid (s.charge F i) :=
 valid_rounds hp _ (λv _=>(s.qT6 (F.level v _)).bounded i)
lemma run (k:(s.pack i).I) :
  (s.pack i).run (s.charge F i) k=((s.t k.1).after F k.2.val:S.tape.Hist):=by
 rw [Pack.run,charge,Levels.instCut_rounds]
 exact (Levels.instCut_moves F.g F.Q (λW=>((s.t k.1).gr k.2.val W).val)).symm
lemma score (x n):(s.pack i).score (s.charge F i) (s.restrict i (s.seq x)) n =
  ∑ j∈s.sel i n,s.second F x n j:=by
 rw [Pack.score, <- s.zFf]
 refine Finset.sum_congr rfl λj _ => ?_
 rw [run];rfl
end
namespace Duo
variable {s} {M:Menu} (d:s.Duo M) (hp:Unram D.K p) (F:S.Fresh e p)
lemma qRI (i) :
  (s.charge F i).instCut (d.r i).lift =
   (d.out i).charges F.g (d.grading.G i ∘ F.Q):=by
 refine (d.r i).lift_rounds _ _ (λv k => ?_)
 exact congrArg Subtype.val (d.grading.cut_G i (F.Q v) (F.g k.succ)).symm
include hp
lemma qTb (i) {x a b} (tx:Tendsto x atTop (𝓝 a)) (h:s.Lower (s.seq x) b) :
   ∃ c,Tendsto (λn => ∑ j∈s.sel i n,s.second F x n j) ultra (𝓝 (s.m i*c)) ∧
    c<=pair (d.grading.localY F.Q i) (d.grading.G i (indic a)) -
     F.g.hi*len (d.g i a):=by
 obtain ⟨v,t,le⟩:=(d.r i).deg (h.bounded i) (s.valid F i hp)
 refine ⟨(s.m i)⁻¹*v, ?_, ?_⟩
 · rw [mul_inv_cancel_left₀ (s.pos i).ne']
   exact t.congr (s.score F i x)
 have e:(d.r i).lift (s.restrict i (s.seq x))=(d.g i a).val:=d.qRL i tx
 rw [d.qRI,e] at le
 refine ((inv_mul_le_iff₀ (s.pos i)).mpr le).trans ?_
 have su v:F.g.Supports ((d.grading.G i ∘ F.Q) v) :=
   (F.supports v).push (d.grading.g_push i)
 rw [d.grading.G_indic]
 apply le_sub_iff_add_le.mpr
 exact ((d.out i).bid_eq su ((d.out i).adm (d.g i a))).symm.trans_le
   ((d.out i).bid_le hp (λv=>(su v).simple) (e ▸ d.nice_lift i h))
lemma transfer {x a} (tx:Tendsto x atTop (𝓝 a))
  (nice:∀ n,S.Nice ((x n:S.states).val))
  {A b} (t:Tendsto A atTop (𝓝 b))
  (test:∀ n,A n <= ∑ j,s.second F x n j) :
  b<=pair (d.grading.Y F.Q) (d.grading.allG (indic a)) - F.g.hi*len a:=by
 have h:s.Lower (s.seq x) b :=
  ⟨s.inside _,λn j=>(s.t n).nice_gr (nice n) j,A,t,λn =>
   (test n).trans (Finset.sum_le_sum λj _ =>
    (s.t n).score_le j _ ((s.inside x).lo n j))⟩
 choose c tc le using λi=>d.qTb hp F i tx h
 refine (le_of_tendsto_of_tendsto' (t.mono_left ultra_le) (s.combine tc) test).trans ?_
 rw [d.grading.rhs, <- d.grading.len_eq a,Finset.mul_sum, <- Finset.sum_sub_distrib]
 refine Finset.sum_le_sum λi _ => ?_
 rw [mul_left_comm F.g.hi, <- mul_sub]
 exact mul_le_mul_of_nonneg_left (le i) (s.wt_pos i).le
lemma mixed:d.grading.MixedTest p Q:=by
 intro f r
 let a:S.states:=cut (S.price f.Q) r
 have nice:S.Nice a:=S.nice_cut_price_simple hp f.simple r
 dsimp only
 rw [← S.bid_cut_price hp f.simple]
 apply sub_le_iff_le_add.mp
 apply sub_le_sub_iff_right (f.g.hi*len a) |>.mp
 exact d.transfer hp f tendsto_const_nhds (λ _=>nice)
  (((tendsto_const_nhds.add (s.zGy _)).sub (s.upper.pair tendsto_const_nhds)).sub
   tendsto_const_nhds) (λn=>(s.t n).second_lower f nice)
lemma qLd {Q:VPlace D.K p->S.State} {s:S.Spin e p Q H} (d:s.Duo M) :
  d.grading.JointTest Q:=by
 intro f r
 have cp:=S.continuous_price hp
 have c:Continuous (λR=>S.joint R f.Q) :=
  cp.comp (continuous_pi λv=>(continuous_apply v).cadd continuous_const)
 have t:=(c.tendsto _).comp s.approx
 obtain ⟨v,tv⟩:=exists_tendsto_cut t r
 have simple n w:=((s.t n).simple w).cadd (f.simple w)
 have nice n:=S.nice_cut_price_simple hp (simple n) (v n)
 have u:=(continuous_ind.tendsto _).comp tv
 apply sub_le_iff_le_add.mp
 exact (sub_le_sub_iff_right _).mp (d.transfer hp f tv nice
  (((t.pair u).sub (s.upper.pair u)).sub (tv.len.const_mul _)) (λn=>by
   have h:=(s.t n).second_joint f (nice n)
   rw [S.bid_cut_price hp (simple n)] at h
   exact h))
end Duo
end OAI.NumberTheory.RFS.Model.Spin
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
abbrev cabinets (i:P.I):=(P.resp i).rack.qkX
abbrev Portal (S:Square D):=CabinetPortal P.scale P.cabinets S
lemma qjS {f C} (h:∀ᶠ n in ultra,P.credits f n<=C) :
  P.scale.Bound (λi=>(P.cabinets i).fee f):=by
 refine P.bound_of_upper (P.reads_mesh.bound.neg.const_mul f.slot.nu) ?_
  (h.mono λn hn=>le_trans (Finset.sum_le_sum λj _ =>
   (P.resp ⟨n,j⟩).rack.qAc f) hn)
 intro i
 refine le_trans ?_ ((P.resp i).rack.qAb f)
 exact le_of_eq (by ring)
variable {P} {M:Menu} {S:Square D}
lemma Fits.cabinets (h:P.Fits M):ScoreScale.FitsCabinet P.scale P.cabinets M where
 sub i:=h.sub i.1
 reads_V w:=by
  rw [← P.count_nil w]
  exact (P.valid_nil.reads_hi w).congr λi=>((P.b i).vol_stock w).symm
 reads_slot t:=by
  refine mul_one t.val.width ▸ (P.reads_mass.const_mul t.val.width).congr ?_
  exact λi=>((P.b i).span_vol ⟨_,h.sub i.1 t.prop⟩).symm
 fee_bound t:=by
  obtain ⟨_,k⟩:=h.bound t
  refine (P.qjS k).congr λi => ?_
  exact (P.cabinets i).fee_ordinary ⟨_,h.sub i.1 t.prop⟩
 surj t :=
  ⟨t.val.width+1,(P.fine_mesh one_pos).mono λi hi =>
   (P.b i).surj _ (add_le_add le_rfl hi)⟩
lemma Portal.budget (T:P.Portal S) {f:Fee D} (h:f.Valid S.menu) (ε) (hε:0<ε) :
  ∀ᶠ n in ultra,P.m*S.fee f<=P.credits f n+ε:=by
 by_contra h'
 have k:∀ᶠ n in ultra,P.credits f n<=P.m*S.fee f - ε:=by
  have he:∀ᶠ n in ultra, ¬ P.m*S.fee f<=P.credits f n+ε :=
   (hyperfilter ℕ).compl_mem_iff_notMem.mpr h'
  refine he.mono λn hn => ?_
  exact le_sub_iff_add_le.mpr (not_le.mp hn).le
 have b:=(P.qjS k).reads
 have it:=le_of_tendsto ((P.reads ..).mp b)
  (k.mono λn hn=>le_trans (Finset.sum_le_sum λj _ =>
   (P.resp ⟨n,j⟩).rack.qAc f) hn)
 exact (sub_lt_self _ hε).not_ge ((mul_le_mul_of_nonneg_left (T.fee_le h b) P.pos.le).trans it)
end Pack
end OAI.NumberTheory.RFS
end
namespace OAI.NumberTheory.RFS
lemma zaX [FlagTheory.{1}] [TapeTheory] [RebuildTheory]:OpsTheory:=by
 let:=priceTheory
 refine { space := ?_ }
 intro D p hp M hc
 refine ⟨Ops.Compact.compact hp hc, ?_, ?_⟩
 · intro m e d hd r
   obtain ⟨s⟩:=m.val.spin_main e hp d hd r
   obtain ⟨a⟩:=s.duo m.property
   exact ⟨a.stable.requested,a.stable.comp hp,
    a.stable.main hp hd (a.mixed hp) (a.qLd hp)⟩
 · intro m e x hx r
   obtain ⟨s⟩:=m.val.spin_auxiliary e hp hx r
   obtain ⟨a⟩:=s.duo m.property
   exact ⟨a.stable.requested,a.stable.comp hp,a.stable.auxiliary hp s.active (a.mixed hp)⟩
end OAI.NumberTheory.RFS
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack.Portal
open StagePortal
variable {P:Pack D} {S:Square D} (T:P.Portal S)
variable {X Y:P.Cuts}
variable (s:S.menu)
abbrev stamp (i):=requestAt T.sub s i
def view (X:P.Cuts):(S.slot s).obj.Cut :=
 (T.sLink s).cut λi=>(P.b i).view (T.stamp s i) (X i)
lemma view_lo:T.view s P.lo = ⊥ := by
 rw [view,← (T.sLink s).cut_bot]
 exact congrArg _ (funext λi=>(P.b i).view_lo (T.stamp s i))
lemma view_hi:T.view s P.hi = ⊤ := by
 rw [view,← (T.sLink s).cut_top]
 exact congrArg _ (funext λi=>(P.b i).view_hi (T.stamp s i))
lemma view_grade (hx:P.Good X) (hy:P.Good Y) {f:D.R} (hf:f.Good D.n) :
  T.view s (P.ker f X Y)=T.view s X⊓((S.slot s).vert f).comap (T.view s Y) ∧
  T.view s (P.img f X Y)=((S.slot s).vert f).map (T.view s X)⊔T.view s Y:=by
 unfold view BAction.vert
 rw [← T.map_act,← Link.cut_comap,← Link.cut_map,← Link.cut_inf,← Link.cut_sup]
 have g i:=(P.resp i).view_grade (T.stamp s i) (hx i) (hy i) hf.rat
 exact ⟨congrArg _ (funext λi=>(g i).1),congrArg _ (funext λi=>(g i).2)⟩
lemma qkk (σ) (X) :
  (S.slot s).branch σ (T.view s X)=(T.sLink s).cut (λi =>
   ((P.resp i).slot (T.stamp s i)).branch σ ((P.b i).view (T.stamp s i) (X i))):=by
 rw [BAction.branch,BAction.pr,view,← T.map_act,← Link.cut_map]
 rfl
lemma split_view (hx:P.Good X):(S.slot s).Split (T.view s X):=by
 intro σ
 rw [T.qkk]
 exact Link.cut_mono _ λi=>(P.resp i).split_view (T.stamp s i) (hx i) σ
lemma cal_branch (σ) (hx:P.Good X) :
  (S.slot s).Cal ((S.slot s).branch σ (T.view s X)):=by
 rw [T.qkk]
 apply T.cal
 exact Eventually.of_forall λi=>(P.resp i).cal_branch (T.stamp s i) σ (hx i)
lemma len_branch (σ) (hx:P.Good X) :
  len ((S.slot s).branch σ (T.view s X))=s.val.width/D.g*P.length X:=by
 rw [T.qkk]
 apply ((T.sLink s).reads_len _).unique
 exact (hx.rank.const_mul _).congr λi=>((P.resp i).len_branch (T.stamp s i) σ (hx i)).symm
end Pack.Portal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack.Portal
open StagePortal
variable {P:Pack D} {S:Square D} (T:P.Portal S)
variable {X Y:P.Cuts}
def sect (B:P.Hist) (X:P.Cuts):S.Sections:=λw =>
 (T.vLink w).cut λi=>(P.b i).sect (P.run B i) (X i) w
variable {B:P.Hist} {f:D.R}
lemma count (k:P.Valid B) (hx:P.Bounded X) (w) :
  len (T.sect B X w)=P.count B X w :=
 ((T.vLink w).reads_len _).unique ((k.reads hx.good w).congr λi =>
  ((k.run i).len_sect (hx.fine i) w).symm)
lemma neutral_sect (k:P.Valid B) (hx:P.Bounded X):S.Neutral (T.sect B X) :=
 λw=>T.neutral w _ (Eventually.of_forall λi =>
  (k.run i).neutral_sect (hx.fine i) w)
lemma inside (B) (hx:P.Good X):T.sect B X<=T.sect B P.hi :=
 λw=>Link.cut_mono _ λi=>(P.b i).sect_mono _ (hx i).hi w
lemma ev (k:P.Valid B) (hx:P.Bounded X) (s w) :
  (S.ev s w).map (T.sect B X w)<=T.view s X:=by
 rw [← T.map_ev,sect,← Link.cut_map]
 exact Link.cut_mono _ λi=>(k.run i).ev_sect (T.stamp s i) (hx.fine i) w
lemma kernel (k:P.Valid B) (hx:P.Bounded X) (s w) :
  len (T.sect B X w⊓(S.ev s w).ker)=len (T.sect B X (w - s.val.width)):=by
 unfold sect
 rw [← T.map_ev,← Link.cut_ker,← Link.cut_inf]
 refine ((T.vLink w).reads_len _).unique ((Link.reads_len ..).congr ?_)
 exact λi=>((k.run i).kernel (T.stamp s i) (hx.fine i) w).symm
lemma send_scalar (hs:f.Scalar) (v w) :
  S.send f v w=(T.vLink v).map (T.vLink w) (λi=>(P.b i).send f v w):=by
 rw [← T.map_send]
 apply congrArg
 funext i
 change (P.b i).send (Op.rename P.e f) v w=_
 rw [Op.rename_pure P.e hs.pure]
lemma modules (k:P.Valid B) (hx:P.Bounded X):S.Module (T.sect B X):=by
 intro f hf hs v w hw
 unfold sect
 rw [T.send_scalar hs,← Link.cut_map]
 exact Link.cut_mono _ λi=>(k.run i).scalar (hx.fine i) hf hs hw
lemma closed (k:P.Valid B) (hx:P.Bounded X):S.PrefixClosed (T.sect B X):=by
 intro v w hw
 unfold sect
 rw [T.send_scalar Op.scalar_one',← Link.cut_comap]
 exact congrArg _ (funext λi=>(k.run i).closed (hx.fine i) hw)
lemma reflect (k:P.Valid B) (hx:P.Bounded X) (hf:f.Good D.n) (hs:f.Scalar)
  (hne:f≠0) {v w} (hw:v+f.cost D.n<=w) :
  T.sect B P.hi v⊓(S.send f v w).comap (T.sect B X w)=T.sect B X v:=by
 unfold sect
 rw [T.send_scalar hs,← Link.cut_comap,← Link.cut_inf]
 exact congrArg _ (funext λi=>(k.run i).reflect (hx.fine i) hf hs hne hw)
variable {m:Move D.K P.Cuts}
lemma anchor (k:P.Valid (m :: B)):T.sect B m.X<=T.sect (m :: B) P.hi :=
 λw=>Link.cut_mono _ λi=>(k.run i).anchor w
lemma clear (k:P.Valid (m :: B)) (hf:D.Clears m.v m.d f) (w) :
  (S.send f (w - m.cost) w).map (T.sect B P.hi (w - m.cost))<=T.sect (m :: B) P.hi w:=by
 unfold sect
 rw [T.send_scalar hf.scalar,← Link.cut_map]
 exact Link.cut_mono _ λi=>(k.run i).clear hf (sub_add_cancel w m.cost).le
def image:P.Image S where
 slot:=T.view
 lower:=T.view_lo
 upper:=T.view_hi
 grade s:=T.view_grade s
 split s:=T.split_view s
 branch s σ:=T.len_branch s σ
 cal s σ _ hx:=T.cal_branch s σ hx.good
 sect:=T.sect
 count k:=T.count k
 modules k:=T.modules k
 neutral k:=T.neutral_sect k
 inside _ _ hx:=T.inside _ hx.good
 ev k:=T.ev k
 kernel k:=T.kernel k P.bounded_hi
 closed k:=T.closed k P.bounded_hi
 reflect k _ hx:=T.reflect k hx
 anchor:=T.anchor
 clear k:=T.clear k
end Pack.Portal
end OAI.NumberTheory.RFS
end
namespace OAI.NumberTheory.RFS
lemma zor [TapeTheory] [CabinetPortalTheory]:RebuildTheory where
 rebuild P _ h:=by
  obtain ⟨S,rfl,⟨T⟩⟩:=CabinetPortalTheory.create P.free h.cabinets
  exact (Pack.Portal.image T).finish (λ _ hf=>Pack.Portal.budget T hf)
end OAI.NumberTheory.RFS
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Legal-> LD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
def Reads {A I:SB.{0}} (X:HFinset A->Tape A I->V.Flag) :=
 ∀ S x y,(∀ r i,i∈S->x r i=y r i)->X S x=X S y
lemma qEQ {A I:SB.{0}} [ZF (Tape A I)]
   {X:HFinset A->Tape A I->V.Flag} (h:Reads X) {S g T} {m:G.R} (p:Pure g S)
   (a:Focus g S->Small T m (cost (X S) (align g))):
   Small T m (cost (X S) (align g)):=by
 rcases p with ⟨p,u | u⟩
 · have e x:X S (align g x)=X S x:=by
     apply h;intro r i hi;rw [gO];exact u _ _ hi
   rw [show cost (X S) (align g)=0 from by simp [cost,e]]
   unfold Small;rw [zero_div,T1];exact ddX _
 ·exact a ⟨p,u⟩
namespace Grid
variable{A K B R I:SB.{0}}(w:Grid A K B R I)(X:HFinset B->Tape B R->V.Flag)
def drag(S) (x):=X (block w S) (write w x)
lemma qi9:LD (block w):=by
 refine T4 λQ _ hs => ?_
 let A:=(ρ:(_:(_:(_:(_:(_:Unit)×Type)×Type)×Type)×Type)×Type)×Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
 let B:=(ρ:A)×(Finset ρ.1.1.1.1.1.2)
 exact M1 B (λρ=>Finset ρ.1.1.1.1.2)
  (λρ=>Finset.map ρ.1.2.s (ρ.1.2.c ×ˢ ρ.2))
  (X1 A (λρ=>Finset ρ.1.1.1.1.1.2)
   (C4 _ Q) hs)
lemma zOA:LD (write w):=by
 classical
 refine T4 λQ _ hx => ?_
 let A:=(ρ:(_:(_:(_:(_:(_:Unit)×Type)×Type)×Type)×Type)×Type)×Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
 let B:=(ρ:A)×(ρ.1.2->ρ.1.1.1.1.1.2->Bool)
 exact M1 B (λρ=>ρ.1.1.1.2->ρ.1.1.1.1.2->Bool)
  (λρ=>Wire.write ρ.1.2.s ρ.1.2.e ρ.2 λ _ _=>false)
  (X1 A (λρ=>ρ.1.2->ρ.1.1.1.1.1.2->Bool)
   (C4 _ Q) hx)
lemma jT (lx:LD X):LD (drag w X) :=
 T4 λ _ _ hs=>A4 λ _ u _ hx =>
  (lx.map ((qi9 w).map (hs.reindex u))).app ((zOA w).map hx)
variable{X}(h:Reads X)
include h
lemma Nc:Reads (drag w X):=by
 intro S x y a;apply h
 intro r j m;obtain ⟨k,_,i,n,rfl⟩:=(mem w ..).mp m
 simpa using a (row w r k) i n
lemma mT (S x):drag w X S (read w x)=X (block w S) x:=by
 apply h;intro r j m;obtain⟨k,_,i,_,rfl⟩:=(mem w ..).mp m;simp
variable[ZF (Tape B R)][ZF (Tape A I)](lx:LD X)
include lx
lemma kT (S r):
  ex (drag w X S) (drag w X ∅) r=ex (X (block w S)) (X ∅) r:=by
 have l:=jT w X lx
 unfold ex;rw[← (balanced w).reindex _ (D5 (l.app (C4 S)) (l.app (C4 ∅)) r)];simp[mT w h]
lemma Mc (S T):
  d2 (drag w X S) (drag w X T)=d2 (X (block w S)) (X (block w T)):=by
 have l:=jT w X lx
 unfold d2;rw[← (balanced w).reindex _ (legE (l.app (C4 S)) (l.app (C4 T)))];simp[mT w h]
lemma qvS (a b c d):
  gap (drag w X a) (drag w X b) (drag w X c) (drag w X d) =
  gap (X (block w a)) (X (block w b)) (X (block w c)) (X (block w d)):=by
 simp only[Kayak.gap,Mc w h lx]
omit h lx in
private lemma ze2 {J:SB.{0}} {a b:J->V.Flag} (la:LD a) (lb:LD b) (q:HPerm J):
  LD (λx=>e (a x) (b (q x))):=by
 have lq:LD (λx:J=>q x):=(Current.permAt (I:=J)).app (C4 q)
 exact T4 λQ _ hx =>
  ((legal_e.map (C4 V Q)).app (la.map hx)).app (lb.map (lq.map hx))
set_option maxHeartbeats 550000 in
lemma qvV (S p):
  d2 (drag w X S) (λx=>drag w X (himage p S) (align (sew p) x)) =
  d2 (X (block w S)) (λx=>X (himage (move w p) (block w S))
   (align (sew (move w p)) x)):=by
 have l:=jT w X lx
 have e:=ze2 (l.app (C4 S)) (l.app (C4 (himage p S))) (align (R:=I) (sew p))
 unfold d2;rw [← (balanced w).reindex _ e]
 simp only[← zr1,mT w h,qXU]
set_option maxHeartbeats 550000 in
lemma qvT (S g):
  cost (drag w X S) (align g)=cost (X (block w S)) (align (push w g)):=by
 have l:=jT w X lx
 have e:=ze2 (l.app (C4 S)) (l.app (C4 S)) (align (R:=I) g)
 unfold cost;rw [← (balanced w).reindex _ e]
 have d x:drag w X S (align g (read w x)) =
   X (block w S) (align (push w g) x):=by
  apply h
  intro r j m;obtain ⟨k,u,i,_,rfl⟩:=(mem w ..).mp m
  simpa using (zr0 w g x r k i u).symm
 simp[d,mT w h]
end RankCircuits.XTR.Reef.Grid
end
namespace RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u
variable{Γ:Type u}{C:Context Γ}
lemma znE {f:Oracle.Read} {a:Γ->Oracle.Reader}
  (h:Val C f (a:=λ _=>Oracle.Reader) a):
  Val C (Oracle.asReader f) (a:=λ _=>Oracle.Reader) a :=
 ⟨λw=>Oracle.repr_reader (h.get w)⟩
end RankCircuits.NSA.Pin21
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth ScaleSeq DeskTheory
private lemma fits (z:Params) {s:Slot} {p} (hp:z.Has p) (hs:z.Live s):
   z.sepBill s p<=z.booking/\z.sepBill s p*p.log<=z.n*z.floorWide:=by
 have l:=z.sepBill_le s p
 rw[Params.fare,hintCast_hnatCast] at l
 have e:1<=(z.n:Hy ℝ):=by
   have n:=z.n_pos
   refine (show (1:Hy ℝ)<=z.n from ?_)
   rw[← QW,dbJ]
   revert n
   refine (askMass (adLand start z.n) _).use ?_
   rintro ⟨_,n⟩ npos
   exact npos
 let g:=z.u.mid (z.u.mid z.basic)
 have eg:z.u<=g:=
   (show z.u<g from (Scale.mid_gap (Scale.mid_gap z.gaps_basic.1).1).1).le
 have a:g.Mod s.t:=C1 (show g.Mod g.v from J6 _) s.t_pos.le hs.2.2
 have b:g.Mod (1/(z.n:Hy ℝ)):=
   C1 g.mod_one (HK XZ z.on_n.1.le) (div_le_self XZ e)
 have c:=((z.mod_diff p).mono eg).add ((z.log_mod p hp).mono eg)
 have y:g.Mod ((z.sepBill s p:Hy ℝ)*p.log/z.n):=
   C1 (((show g.Mod 2 from Z5 _).mul (a.add b)).mul c)
    (HK (TZ l.1 p.log_pos.le) z.on_n.1.le) l.2
 have u:g.Mod ((z.sepBill s p:Hy ℝ)/z.n):=by
   rw[mul_div_right_comm] at y
   exact B29.fareUndo p.log_bounds.1 y
 have down {x:Hy ℝ} (hx:g.Mod (x/z.n)):x<=z.floorWide*z.n:=
   (UK z.on_n.1).mp (z.gaps_slotCap.2.2.leftDrop hx (daS.trans z.gaps_floorWide.1))
 constructor
 · have e:(z.sepBill s p:(ND ℝ))<=z.floorWide*z.n:=down u
   (revert e;refine (askMass (adLand (adLand (adLand (adLand (adLand start s) z.n) z.k) p) (Params.floorWide z)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,s⟩,cap1⟩,cap2⟩,p⟩,cap4⟩ e)
   exact_mod_cast e.trans (Nat.le_ceil _)
 · rw[WU (z.n:Hy ℝ)]
   exact down y
open NumberField WPrism
private lemma zPP (z:Params) (a:ND ℝ):Native (λ p=>a*z.k.diff p/2):=by
 let C:=adLand (adLand start z.k) a
 let F:=imLand C (Arr hPrimes (ND ℝ))
 refine ⟨F.pick (λ t p=>t.2*diffLog t.1.2.K p/2), ?_⟩
 intro p
 refine (askMass (adLand C p) _).use ?_
 intro t
 rfl
private lemma zPR [PrismAPI] (z:Params) (s:Slot):Native (z.lint s):=by
 unfold Params.lint Params.sepBill
 generalize 2*s.m z.n=a
 generalize z.k.dg*hexp _=b
 refine (askMass (adLand (adLand (adLand (adLand (adLand start a) z.k) z.n) z.bar) b) _).use ?_
 intro t
 exact ⟨λ p=>(((t.1.1.1.1.2 * ⌈diffLog t.1.1.1.2.K p/Real.log ↑↑p⌉₊ : ℕ):ℤ):ℝ) /
  t.1.1.2*(Real.log ↑↑p*(2*t.1.2)+1/t.1.1.2)*t.2,λ _=>rfl⟩
open NSA.ShelfModel NSA.Transfer
private lemma zPS {Γ:Type*} (C:Context Γ)
  {f:HPrime->ND ℝ} {F:((_:Γ)×Nat.Primes)->ℝ}
  (hf:∀ x:HPrime,Val (extend C x C2) (f x) (a:=λ _=>ℝ) F):
  Native f:=by
 obtain ⟨j,t,h⟩:=C.ok
 obtain ⟨e,he⟩:=(TQ (rep_std j Nat.Primes) (rep_std j ℝ)).exists_represented
  (λ i x=>F ⟨t i,x⟩)
 refine ⟨e,λ x=> ?_⟩
 obtain ⟨r,y,hx⟩:=(rep_std j Nat.Primes).exists_rep x
 exact ((hf x).get (s:=λ i=>⟨t (r i),y i⟩) ⟨C.ext h r,hx⟩).unique
  (P8 (rep_std _ Nat.Primes) (rep_std _ ℝ) (he.reidx r) hx)
set_option maxHeartbeats 440000 in
private lemma zPQ [PrismAPI] (z:Params) {p:HPrime}
   {Γ:Type*} {D:Context Γ} {g:Γ->Params.Rod.InkHub} {i:Γ->Type}
   {X Y:z.Land p z.L} {x y:∀ t,(Params.Rod.InkChart (g t)).Land (i t)} {v:Γ->ℝ}
   (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hx:Val D X (a:=λ t=>(Params.Rod.InkChart (g t)).Land (i t)) x)
   (hy:Val D Y (a:=λ t=>(Params.Rod.InkChart (g t)).Land (i t)) y)
   (ha:Val D z.area (a:=λ _=>ℝ) v):
   Val D (z.inkVol X Y) (a:=λ _=>ℝ) (λ t=>Atlas.volume (x t) (y t) (v t)):=by
 apply K1
 · apply Y1
   · apply Y1
     · apply Y1
       · apply dab
         · exact hg
         · exact hi
       · exact hx
     · exact hy
   · exact ha
 all_goals rfl
set_option maxHeartbeats 540000 in
private lemma zPT [PrismAPI] (z:Params) (s:Slot):
  Native (λ p=>z.vol (z.plain (p:=p) s) (z.berth s .sep)):=by
 let C:=adLand (adLand (adLand (adLand (adLand (adLand (adLand start z.k) z.n) z.bar) z.maps) z.L) s) z.area
 have he:(λ p=>z.vol (z.plain (p:=p) s) (z.berth s .sep)) =
   λ p=>z.inkVol (z.plain (p:=p) s) (z.berth s .sep):=funext λ p=>z.inkVol_eq _ _
 rw[he]
 refine zPS C (F:=λ t=>
  let A:=Params.Rod.InkChart ⟨⟨⟨⟨⟨(),t.1.1.1.1.1.1.1.2⟩,t.2⟩,t.1.1.1.1.1.1.2⟩,
   t.1.1.1.1.1.2⟩,t.1.1.1.1.2⟩
  Atlas.volume (A.berth (I:=t.1.1.1.2) t.1.1.2 ⟨0,0⟩)
   (A.berth (I:=t.1.1.1.2) t.1.1.2 ⟨1,0⟩) t.1.2) ?_
 intro p
 let D:=extend C p C2
 have hk:Val D z.k (a:=λ _=>StationField) (λ t=>t.1.1.1.1.1.1.1.2):=⟨λ h=>h.1.1.1.1.1.1.1.2⟩
 have hp:Val D p (a:=λ _=>Nat.Primes) (λ t=>t.2):=⟨λ h=>h.2⟩
 have hn:Val D z.n (a:=λ _=>ℕ) (λ t=>t.1.1.1.1.1.1.2):=⟨λ h=>h.1.1.1.1.1.1.2⟩
 have hb:Val D z.bar (a:=λ _=>ℝ) (λ t=>t.1.1.1.1.1.2):=⟨λ h=>h.1.1.1.1.1.2⟩
 have hm:Val D z.maps (a:=λ t=> (p:Nat.Primes)->Atlas t.1.1.1.1.1.1.1.2 p t.1.1.1.1.1.1.2 t.1.1.1.1.1.2)
  (λ t=> t.1.1.1.1.2):=⟨λ h=>h.1.1.1.1.2⟩
 have hi:Val D z.L (a:=λ _=>Type) (λ t=>t.1.1.1.2):=⟨λ h=>h.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λ t=>t.1.1.2):=⟨λ h=>h.1.1.2⟩
 have ha:Val D z.area (a:=λ _=>ℝ) (λ t=>t.1.2):=⟨λ h=>h.1.2⟩
 have hg:Model D (z.landSpace p).e (λ t=>⟨⟨⟨⟨⟨(),t.1.1.1.1.1.1.1.2⟩,t.2⟩,t.1.1.1.1.1.1.2⟩,
   t.1.1.1.1.1.2⟩,t.1.1.1.1.2⟩):=Y1 (Y1 (Y1 (Y1 (Y1 W1 hk) hp) hn) hb) hm
 have hx:=z.berthVal hg hi hs (C2 (x:=(⟨0,0⟩:Gauge)))
 have hy:=z.berthVal hg hi hs (C2 (x:=(⟨1,0⟩:Gauge)))
 have h:=zPQ z hg hi hx hy ha
 exact h
private lemma zPU [PrismAPI] (z:Params) (s:Slot):Native (z.voucher s):=by
 obtain ⟨F,e⟩:=(zPT z s).unpack
 obtain ⟨G,q⟩:=(zPR z s).unpack
 have h:z.voucher s=λ i=>F i - G i:=by
  funext i
  exact congrArg₂ (· - ·) (congrFun e i) (congrFun q i)
 rw[h]
 refine (askMass (adLand (adLand start F) G) _).use ?_
 intro t
 exact⟨λ i=>t.1.2 i - t.2 i,λ _=>rfl⟩
private lemma refund [PrismAPI] (z:Params) {s:Slot} (hs:z.Live s):
   (AlmostLE z.G.v (s.t*s.nu*(z.k.rd/2)) (hsumOn z.primes (z.voucher s))):=by
 have e:s.t*s.nu*(z.k.rd/2) =
    hsumOn z.primes (λ p=>s.t*s.nu*z.k.diff p/2):=by
   rw[← z.sum_diff]
   (refine (askMass (adLand (adLand (adLand start s) z.primes) z.k) _).use ?_;rintro ⟨⟨⟨_,s⟩,cap1⟩,cap2⟩)
   have h (S:Finset Nat.Primes) (a:ℝ) (F:Nat.Primes->ℝ):
     a*((FMeasure.count S).eval F/2)=(FMeasure.count S).eval (λ p=>a*F p/2):=by
    rw[ddO,ddO,← Finset.sum_div,← dew]
    ring
   exact h cap1 _ (λ p=>diffLog cap2.K p)
 rw[e]
 apply AlmostEq.le
 refine eval_aeqNative (HMeasure.count z.primes) ?_ (zPP z (s.t*s.nu)) (zPU z s) ?_
 · rw[HMeasure.mass_count]
   exact z.G.light_mod _
 · intro p hp
   rw[HMeasure.supp_count] at hp
   exact(z.voucher_est hp hs).symm
set_option maxHeartbeats 560000 in
lemma Playhouse.qY2 (z:Playhouse) [z.OffBook] [PrismAPI]:z.M9:=by
 intro s hs _
 obtain ⟨save,h⟩:=zPU z.high s
 refine ⟨save,?_⟩
 rw[← funext h]
 refine ⟨λ p hp=>⟨_,?_,fits z.high hp hs⟩,refund z.high hs⟩
 have b:=z.high.sale_voucher hp hs
 have a:=z.score
 let D:=adLand (adLand (adLand (adLand (adLand start z.p) s) p)
   (z.high.sepBill s p)) (z.high.voucher s p)
 let Ω:=(_:(_:(_:(_:(_:Unit)×Production)×Stamp)×Nat.Primes)×ℕ)×ℝ
 let P:=λ t:Ω=>t.1.1.1.1.2
 have hp₀:Val D z.p (a:=λ _=>Production) P:=⟨λ h=>h.1.1.1.1.2⟩
 have hs₀:Val D s (a:=λ _=>Stamp) (λ t=>t.1.1.1.2):=⟨λ h=>h.1.1.1.2⟩
 have hi:Val D p (a:=λ _=>Nat.Primes) (λ t=>t.1.1.2):=⟨λ h=>h.1.1.2⟩
 have hm:Val D (z.high.sepBill s p) (a:=λ _=>ℕ) (λ t=>t.1.2):=⟨λ h=>h.1.2⟩
 have hr:Val D (z.high.voucher s p) (a:=λ _=>ℝ) (λ t=>t.2):=⟨λ h=>h.2⟩
 have hc:Val D (pH z.p) (a:=λ _=>Scenery) (λ t=>(P t).toScenery):=by
   apply K1
   · exact Y1 W1 hp₀
   all_goals rfl
 have hk:Val D z.high.k (a:=λ _=>StationField) (λ t=>(P t).toStationField):=by
   apply K1
   · exact Y1 W1 hc
   all_goals rfl
 have ht:Val D z.high.kit (a:=λ t=>Kit (P t).K) (λ t=>(P t).kit):=by
   apply K1
   · exact Y1 W1 hc
   all_goals rfl
 have hl:Val D z.high.L (a:=λ _=>Type) (λ t=>(P t).L):=by
   exact Q2 (A:=λ (u:(_:Unit)×Scenery)=>u.2.L) (Y1 W1 hc)
 have hn:Val D z.high.n (a:=λ _=>ℕ) (λ t=>(P t).n):=by
   apply K1
   · exact Y1 W1 hc
   all_goals rfl
 have hb:Val D z.high.bar (a:=λ _=>ℝ) (λ t=>(P t).bar):=by
   apply K1
   · exact Y1 W1 hc
   all_goals rfl
 have hcard₀:Val D (hcard z.high.L) (a:=λ _=>ℕ) (λ t=>Nat.card (P t).L):=by
   apply K1
   · exact Y1 W1 hl
   all_goals rfl
 have hd:=mapV (u:=λ k:StationField=>(Module.finrank ℚ k.K:ℝ)) hk
 have ha:=mapV (u:=λ n:ℕ=>(n:ℝ)) hn
 have hc':=mapV (u:=λ n:ℕ=>(n:ℝ)) hcard₀
 have hw:=mapV₂ (u:=λ x y:ℝ=>x*y) hr
   (mapV₂ (u:=λ x y:ℝ=>x*y) (mapV₂ (u:=λ x y:ℝ=>x*y)
     (mapV₂ (u:=λ x y:ℝ=>x*y) hd hc') ha) ha)
 have hf:Held D (HFinite z.high.L) (λ t=>Finite (P t).L):=⟨λ t=>(P t).finite⟩
 revert a;revert b
 refine Claim.use (C:=D) ?_ ?_
 · constructor
   apply impV
   · apply W4
     refine heldModel (p:=HFinite z.high.L) (x:=z.high.finite)
       (s:=λ t:Ω=>⟨⟨⟨⟨⟨⟨⟨⟨⟨(),(P t).toStationField⟩,(P t).kit⟩,(P t).L⟩,(P t).n⟩,(P t).bar⟩,
         t.1.1.1.2⟩,t.1.1.2⟩,t.1.2⟩,t.2*((Module.finrank ℚ (P t).K:ℝ)*Nat.card (P t).L*(P t).n*(P t).n)⟩) ?_ ?_
     · apply Y1
       · apply dab
         · apply dab
           · apply dab
             · apply dab
               · apply dab
                 · apply dab
                   · apply dab
                     · exact dab dac hk
                     · exact ht
                   · exact hl
                 · exact hn
               · exact hb
             · exact hs₀
           · exact hi
         · exact hm
       · exact hw
     · exact hf
   · apply impV
     · apply W4
       exact Y1 W1 hp₀
     · apply W4
       exact Y1 (Y1 (Y1 (Y1 (Y1 W1 hp₀) hs₀) hi) hm) hr
 intro t b a
 exact b _ _ a.laws
end EllipticRank.Casting
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.fixed-> nF,NSA.Pin21.extend-> pT,NSA.ShelfModel.Stage-> QEM,NSA.Transfer.Prog.tr_readProp-> V8x,NSA.Arr-> Z7
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
section
open RankCircuits.NSA.Pin21 RankCircuits.NSA RankCircuits
namespace Run
variable(z:Run)
open Filter NSA.Tiny NSA.Transfer NSA.ShelfModel NSA.HFinset
namespace Bench
private lemma X28{j:QEM}{P:Sample->Production}(h:rR j z.p P){I:qx}[hf:wg I]{J:Sample->Type}(hi:rR j I J)(fi:∀i,Finite<|J i){s:Z7 I (nF Stamp)}{S:∀i,J i->Stamp}(hs:rR j s S){u:Hy ℝ}{U:Sample->ℝ}(hu:rR j u U)(sm:(hcard I:Hy ℝ)<=z.F1)(th:∀i,(Slot.t<|s i)<=z.F1)(sep:∀i k,i≠k->(Slot.Apart<|s i) (s k))(reach:u<=hsum (λi=>Slot.mu<|s i)):∀ᶠ i in NSA.base j,letI:=fi i;letI:=vl<|J i;(P i).Reach (S i) (U i):=by
  have V:=(show rR j z.F1 _ from zr (zm zk h));have B:=(ple (phnat (α:=ℝ)<|rep_hcard hi) V).mp sm
  have T:=(tr_all I _ (λx=>(Slot.t<|s x)<=z.F1) (λi x=>(S i x).t<=(P i).N) hi (by
      intro x r y hy;have Y:=db2 (hi.reidx r) (zs Stamp) (hs.reidx r) hy
      exact ple (Lift.rep_map Stamp.t Y)<|V.reidx r)).mp th
  have A:=(tr_all I _ (λx=>∀y,x=y\/(Slot.Apart<|s x) (s y)) (λi x=>∀y,x=y\/(S i x).b<=(S i y).a\/(S i y).b<=(S i x).a) hi (by
      intro x r X hx;have a:=db2 (hi.reidx r) (zs Stamp) (hs.reidx r) hx;refine tr_all I _ _ _ (hi.reidx r) ?_;intro y t Y hy;have c:=db2 ((hi.reidx r).reidx t) (zs Stamp) ((hs.reidx r).reidx t) hy
      exact zo (ze (hx.reidx t) hy)<|zo (ple (Lift.rep_map Band.b<|Lift.rep_map Stamp.toBand<|a.reidx t)<|Lift.rep_map Band.a<|Lift.rep_map Stamp.toBand c)<|ple (Lift.rep_map Band.b<|Lift.rep_map Stamp.toBand c)<|Lift.rep_map Band.a<|Lift.rep_map Stamp.toBand<|a.reidx t)).mp (λx y=>or_iff_not_imp_left.mpr<|sep x y)
  have D:=rep_heval hi (HMeasure.rep_count hi<|rep_allS hi hf.out fi)
      (λx=>Slot.mu<|s x) (λi x=>(S i x).t*(S i x).ell) (by
        intro x r y hy;have Y:=db2 (hi.reidx r) (zs Stamp) (hs.reidx r) hy
        exact pm (Lift.rep_map Stamp.t Y)<|Lift.rep_map Band.ell<|Lift.rep_map Stamp.toBand Y)
  filter_upwards [B,T,A,(ple hu D).mp reach] with i b t a d
  letI:=fi i;letI:=vl<|J i
  exact⟨b,t,λx y ne=>(a x y).resolve_left ne,by simpa only[ddO] using! d⟩
variable{z}(b:z.Bench)
set_option maxHeartbeats 570000 in
private lemma X2w{Γ:Type _}{C:Context Γ}{P:Γ->Production}{R:∀t,(P t).Shape}{X:∀t,(P t).Ore<|R t}(h:Val C z.p P)(r:Val C b.R.val R)(x:Val C b.x X):Val C b.GD (λt=>(P t).Row<|X t):=by
 constructor;intro j q m
 refine zt (Γ:=(ρ:(ρ:(_:Unit)×Production)×ρ.2.Shape)×ρ.1.2.Ore ρ.2)
  (s:=λi=>⟨⟨⟨(),P<|q i⟩,R<|q i⟩,X<|q i⟩) ?_
 exact zm (zm (zm zk<|h.get m)<|r.get m)<|x.get m
lemma X0f:Val b.X00 b.GD (λt=>t.1.1.1.1.2.Row t.2) :=b.X2w (pR<|pR vJ) vI here
end Bench
variable[PrismAPI][Spectrum.WAPI][z.qr.OffBook]{I:qx}[wc z.G I][wg I]{s:I->Slot}
namespace Bench
variable{z}(b:z.Bench)
private lemma X2x{Γ:Type _}{C:Context Γ}{J:Γ->Type}(r:Val C I J):Val C (Z7 I<|nF Stamp) (λt=>J t->Stamp) :=⟨λm=>dcR (r.get m)<|zs Stamp⟩
private lemma X1c{j:QEM}{q:Sample->X0V b.X00}(m:b.X00.valid j q){J:Sample->Type}(hi:rR j I J){s:Z7 I (nF Stamp)}{S:∀i,J i->Stamp}(hs:rR j s S){d:b.GD}{y:∀i,(q i).1.1.1.1.2.Row (q i).2}(hd:rR j d y){f:z.Via b.R z.B0}{v:∀i,(q i).1.2.Hom (q i).1.1.1.2}(hf:rR j f v)(w:∀i,b.wash d (s i)<|b.dye f):∀ᶠ i in NSA.base j, ∀x:J i,(q i).1.1.2.dye (q i).2 (v i)∈(q i).1.1.2.wash (y i) (S i x):=by
 refine(tr_all I _ (λx=>b.wash d (s x)<|b.dye f) _ hi ?_).mp w;intro x r t g
 exact b.X0N (q:=λi=>q<|r i) (b.X00.ext m r) (hd.reidx r)
  (db2 (hi.reidx r) (zs Stamp) (hs.reidx r) g)<|(b.X0F m hf).reidx r
set_option maxHeartbeats 950000 in
lemma zNd{u d f}(ls:lL s)(spot:∀i,z.Spot<|s i)(sep:∀i j,i≠j->(s i).Apart (s j))(reach:u<=hsum (λi=>(s i).mu))(h:b.Tight (z.n*(u-z.fold)) f)(w:∀i,b.wash d (s i)<|b.dye f):b.listen d f<=z.Z0*(1/z.n):=by
  have c:=z.curtain;have t:=z.score;have p i:=(spot i).1.trans z.qVc
  have y:(hcard I:(nF ℝ))<=z.F1:=by
    have n:=z.JC.shrink<|dcc.mp z.v.range.2
    exact n.leftDrop (show z.G.Mod (hcard I) from Scale.Small.mod)
      (zero_lt_two.trans_le z.E6)
  letI:=dby z.G I
  obtain⟨s,rfl⟩:=ls.internal;have o:wg I:=inferInstance
  refine X0v (C:=pT b.X00 I vM) (X2x (I:=I) here)
    (vM (x:=ℝ)) (pR b.X0f) (pR b.X0d) s u d f ?_
  intro j q m S U D F hs hu hd hv;obtain⟨r,_,k⟩:=reindex_of_eventually<|(rep_finite m.2).mp o.out;let a:=λi=>(q<|r i).1;have g:b.X00.valid r.stage a:=b.X00.ext m.1 r;have P:=g.1.1.1.1.2;have H:=X28 z P (m.2.reidx r) k (hs.reidx r) (hu.reidx r) y p sep reach;have A:=(V8x _ _ _ _<|zm zk P).mp c;have T:=(V8x _ _ _ _<|zm zk P).mp t;have W:=b.X1c (q:=a) g (m.2.reidx r) (hs.reidx r) (hd.reidx r) (hv.reidx r) w;have N:=z.X3C P;have Q:=(show rR r.stage z.fold _ from zr (zm zk P));have L:=(b.X0I (q:=a) g (pm N<|ps (hu.reidx r) Q)<|hv.reidx r).mp h
  have M:=(show rR r.stage (b.listen d f) _ from zr (zm (zm (zm (zm (zm (zm zk P) g.1.2) g.1.1.1.2) g.2)<|hd.reidx r)<|hv.reidx r));have V:=(show rR r.stage z.Voices _ from zt (zm (zm (zm zk P) g.1.1.1.2) g.1.1.2));refine(ple M<|pm (phnat (α:=ℝ)<|rep_hcard V)<|pd (zs (1:ℝ)) N).mpr ?_
  filter_upwards [H,A,T,W,L] with i h c e w l
  letI:=k i;letI:=vl (q<|r i).2;letI:=e.laws;exact(a i).1.1.2.zNf h c l w
lemma qLQ{u g}(hu:z.Size u)(ls:lL s)(spot:∀i,z.Spot<|s i)(sep:∀i j,i≠j->(s i).Apart (s j))(reach:u<=hsum (λi=>(s i).mu))(pr:z.Projects b.x (z.lot<|z.N3 u) g)(wash:∀ᶠ d in b.rows, ∀i,b.wash d (s i)<|b.dye<|z.pull.comp g):z.C.act (z.pull.comp g) b.a=0:=by
 obtain⟨d,l,w⟩:=(b.late.and wash).exists
 suffices away:b.listen d (z.pull.comp g)<=z.Z0*(1/z.n) from
  b.reflect l _ (by
   have n:=z.nv.shrink<|dcc.mp z.v.range.2;refine(vz away).trans ?_;rw[one_div, <- daU]
   exact(daW<|n.divTiny z.O2.2.2).le)
 refine b.zNd ls spot sep reach ?_ w;have h:=z.XA hu;have e:=z.AC u;rw[←e];exact b.X0w pr h z.here
end Bench
lemma detect{t}{a:z.Note}(spot:z.Spot t)(ha:((z.axis t.mu).contains a))(quiet:∀ᶠ b:z.Bench in atTop,b.echo t a=0):a=0:=by
 have k:=z.VB spot;obtain⟨b,⟨g,u,rfl⟩,q⟩:=((z.pM ha).and quiet).exists;rw[b.CC _<|b.mild<|b.SB k u,b.paint_zero,b.tL] at q;apply b.qLQ k (s:=λ _:nF Unit=>t) (λJ=>vB λM _ _ _=>v2 _ M) (λ _=>spot) _ _ u
 ·exact q.mono (λ _ h _=>h)
 · intro i j h
   refine(h ?_).elim;obtain⟨l,q,g⟩:=(pT (pT pS i vM) j vM).ok;exact(ze g.1.2 g.2).mpr (Eventually.of_forall λ _=>dcw _ _)
 · obtain⟨j,q,g⟩:=(pT pS t.mu vM).ok
   have I:wg (nF Unit):=inferInstance
   have S:=rep_heval (zs Unit) (HMeasure.rep_count (zs Unit)<|rep_allS (zs Unit) I.out (λ _=>inferInstance))
    (λ _=>t.mu) (λi _=>(q i).2) (λ _ r _ _=>g.2.reidx r)
   refine(ple g.2 S).mpr (Eventually.of_forall ?_);intro i;simp[ddO]
lemma qtT{t}{a a':z.Note}(spot:z.Spot t)(ha:((z.axis t.mu).contains a))(ha':((z.axis t.mu).contains a'))(quiet:∀ᶠ b:z.Bench in atTop,b.echo t a=b.echo t a'):a=a':=by
 apply sub_eq_zero.mp;apply z.detect spot<|Zone.sub_mem _ ha ha'
 filter_upwards [quiet,z.Ut t (z.VB spot) ha ha'] with b e h
 exact h.trans<|sub_eq_zero.mpr e
end Run
end
section
open RankCircuits
namespace Run
variable(z:Run)
open Filter NSA.Tiny NSA.Transfer NSA.Pin21 NSA.ShelfModel
namespace Bench
variable{z}(b:z.Bench)
lemma X26:Val b.X00 z.Tickets (λt=>t.1.1.1.1.2.U) :=vC<|w3<|pR<|pR vJ
end Bench
variable[PrismAPI][z.qr.OffBook]
open Bench NSA.Tiny NSA.Transfer NSA.Pin21
private abbrev X2o(s:Slot)(u v:nF ℝ)(b:z.Bench):=pT (pT (pT b.X00 s vM) u vM) v vM
set_option maxHeartbeats 750000 in
private lemma X3I(s:Slot)(u v:nF ℝ)(A:z.Col)(b:z.Bench){d}(l:b.Late d){K:z.Ticket}{g:z.Via b.R z.Sock}(pr:z.Projects b.x (z.lot K) g)(t:(z.card s u v A).Print K):b.wash d s (b.dye (z.push.comp g)-b.belt A (b.dye<|z.pull.comp g)):=by
 refine X0v (C:=z.X2o s u v b) (D:=z.Tickets)
  (pR<|pR<|pR<|X0Z (z:=z) (C:=b.X00)<|pR<|pR vJ)
  (pR<|pR<|pR b.X1S)
  (pR<|pR<|pR b.X26)
  (pR<|pR<|pR b.X0f) A g K d ?_
 intro j q n a G k y ha hg hk hd;let r:=λi=>(q i).1.1.1;have m:=n.1.1.1;have P:=m.1.1.1.1.2;have S:=m.1.1.1.2;have M:=(show rR j z.feed.f _ from zr (zm zk P));have T:=(show rR j z.Sock.val _ from zr (zm (zm (zm zk P) S) m.1.1.2));have L:=(show rR j (z.lot K) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) hk));have h:=(qhb (z:=z) (R:=b.R) (S:=z.Sock) M m.1.2 T m.2 L hg).mp pr
 have C:=(show rR j (z.card s u v A) _ from zr (zm (zm (zm (zm (zm zk P) n.1.1.2) n.1.2) n.2) ha));have e:=(V8x _ _ _ _<|zm (zm (zm zk P) C) hk).mp t;have w:=(V8x _ _ _ _<|zm zk P).mp z.curtain;have H:=(V8x _ _ _ _<|zm (zm (zm (zm zk P) m.1.2) m.2) hd).mp<|b.carries l;have O:=(show rR j (0:z.Pod) _ from zr (zm zk P));have Y:=(show rR j (z.spool z.there) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) (show rR j z.there _ from zr (zm (zm zk P) O))));have X:=(show rR j (z.spool z.here) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) (show rR j z.here _ from zr (zm (zm zk P) O))))
 have B:=b.X0D (q:=r) m ha<|b.X0F (q:=r) m<|qdj (t:=z.feed) (a:=b.R) (b:=z.Sock) (c:=z.B0) M m.1.2 T S X hg
 have F:=b.X0F (q:=r) m
  (qdj (t:=z.feed) (a:=b.R) (b:=z.Sock) (c:=z.B0) M m.1.2 T S Y hg)
 refine(b.X0N (q:=r) m hd n.1.1.2<|Wire.rep_wsub (b.X05.get (s:=r) m) F B).mpr ?_
 filter_upwards [h,e,w,H] with i h e w H
 exact(r i).1.1.2.qF8 _ h e w H
structure yk(s:Slot)(x y:(nF ℝ))(A:z.Col):Prop where
 stamp:z.Spot s
 left:z.Size x
 right:z.Size y
 player:z.K2 A
namespace yk
variable{z}{s u v A}(k:z.yk s u v A)
lemma code(k:z.yk s u v A):(z.card s u v A).Print (z.Z6 s u v A) :=(z.BM z.v k.stamp k.left k.right k.player).stamp
variable{b:z.Bench}{g:z.Via b.R z.Sock}
 (pr:z.Projects b.x (z.lot<|z.Z6 s u v A) g)
include k pr
lemma Co:b.Short (z.pull.comp g) :=b.yX pr k.code (by simpa using k.left)
lemma zyq:b.Short (z.push.comp g) :=b.yX pr k.code (by simpa using k.right)
open Bench
lemma wash{d}(l:b.Late d):b.wash d s (b.dye (z.push.comp g)-b.belt A (b.dye<|z.pull.comp g)):=z.X3I s u v A b l pr k.code
lemma echo :b.echo s (z.C.act z.push<|z.C.act g b.a) = b.tint s A (b.echo s<|z.C.act z.pull<|z.C.act g b.a):=by rw[←HX.act_comp, <-HX.act_comp,b.CC _<|b.mild<|k.zyq pr,b.CC _<|b.mild<|k.Co pr,KEH,xK,tL];exact b.late.mono (λ _=>k.wash pr)
omit pr in
lemma zgu{p:z.C.Pin ⊤ _}(m:((z.l7 s u v A).contains p)):∀ᶠ b:z.Bench in atTop,b.echo s p.snd=b.tint s A (b.echo s p.fst):=by
 obtain⟨a,h,rfl⟩:=db6.mp m;simp only[both,des,dc9,ddr]
 filter_upwards [Bench.lot h] with b t
 obtain⟨g,j,rfl⟩:=t;exact k.echo j
end Run.yk
end
section
open RankCircuits.NSA RankCircuits
namespace Run
variable(z:Run)
open Filter
variable[PrismAPI][z.qr.OffBook]
namespace Bench
variable{z}(b:z.Bench)
omit [z.qr.OffBook] in
lemma b2{d f}(h:b.Off d f)(s):b.wash d s (b.dye f):=by refine X25 (C:=b.X00) b.X0f b.X0d vM d f s ?_;intro j q m y u a D F S;exact b.X1m (q:=q) m D S F h
omit [z.qr.OffBook] in
lemma b1(d s){c p}(h:b.wash d s c)(k:b.wash d s p):b.wash d s (c-p):=by rw[dcT];exact b.bg _ _ _ _ h<|b.be _ _ _ k
lemma zNc{u v s g d f}(l:b.Late d)(k:z.yk s u v 1)(pr:z.Projects b.x (z.lot<|z.Z6 s u v 1) g)(out:b.Off d (z.push.comp g))(diff:b.Off d (z.pull.comp g-f))(short:b.Short f):b.wash d s (b.dye f):=by have h:=k.wash pr l;rw[show b.belt 1 (b.dye<|z.pull.comp g)=_ from b.Hu _] at h;have a:=b.b1 _ _ (b.b2 out _) h;rw[sub_sub_cancel] at a;have c:=b.b2 diff s;rw[(b.KTQ z.KWU (k.Co pr) short).2] at c;simpa using b.b1 _ _ a c
end Bench
variable[Spectrum.WAPI]
private lemma X1e{J:Probe}{A B:qx}{x:J->Arr A B}{a:J->A}(hx:Plot x)(ha:Plot a):Plot (λj=>x j<|a j) :=((wb (wb (legal_ieval J) A) B).app hx).app ha
lemma X1d{J:Probe}{s:J->Slot}{x:J->nF ℝ}{a:J->z.Col}(hs:Plot s)(hx:Plot x)(ha:Plot a):Plot (λj=>z.Z6 (s j) (x j) (s j).mu<|a j):=by obtain⟨t,h⟩:=z.qr.a6;simp only[←h.card];exact X1e (X1e ((vf t.card).map hs) hx) ha
lemma qtS{I:qx}[wc z.G I][wg I]{s:I->Slot}(ls:lL s)(spot:∀i,z.Spot<|s i)(sep:∀i j,i≠j->(s i).Apart (s j)){x u}(hx:z.Size x)(hu:z.Size u)(reach:x<=hsum (λi=>(s i).mu)){a:z.Note}(ha:((z.axis x).contains a))(ker:∀i,((z.l7 (s i) u (s i).mu 1).contains<|a.pair 0)):a=0:=by
 obtain⟨b,⟨m,c,e⟩,g,y,p⟩ :=((z.pM ha).and<|Bench.pairs (k:=λi=>z.Z6 (s i) u (s i).mu 1) (vD λJ _ h=>z.X1d (ls.map h) (v2 u J)<|v2 (1:z.Col) J) a 0 ker).exists;rw[←e];apply b.qLQ hx ls spot sep reach c;letI:=z.feed.sig.coherent
 have q(r:z.Via z.Sock z.B0):lL (λi=>r.comp<|g i):=by
  refine vD λJ _ h => ?_
  exact((((wb (Knobs.Coherent.legal_comp (K:=z.feed.knobs) J) b.R).app<|v2 z.Sock J).app<|wR z.B0).app<|wR r).app (y.map h)
 have w:lL (λi=>z.pull.comp (g i)-z.pull.comp m):=by
  refine vD λJ _ h => ?_
  exact(((wb (Knobs.Coherent.legal_hsub (K:=z.feed.knobs) J) b.R).app<|v2 z.B0 J).app<|(q z.pull).map h).app (wR<|z.pull.comp m)
 have v:=b.Mi _ (q z.push) (λi=>(p i).2.2)
 have t:=b.Mi (λi=>z.pull.comp (g i)-z.pull.comp m) w
  (λi=>by rw[Bench.Q9,HX.act_sub_map,e,(p i).2.1,sub_self])
 filter_upwards [v,t,b.late] with d h k l i
 exact b.zNc l ⟨spot i,hu,z.VB<|spot i,z.CJ⟩ (p i).1
  (h i) (k i)<|b.SB hx c
end Run
end
open RankCircuits
namespace Run
variable(z:Run)
open Filter HX.Obj
variable[PrismAPI][z.qr.OffBook]{s t:Slot}{x y:(nF ℝ)}{A:z.Col}
omit [PrismAPI] [z.qr.OffBook] in
lemma fits(h:z.cfg.Strip x):z.Size x :=z.j6 h
abbrev V:=z.sheets.V
abbrev X:=z.sheets.X
def note(p:(z.V x).El ⊤):z.Note :=(z.sheets.v x).val p
lemma pK(p:(z.V x).El ⊤)(h:z.cfg.Strip x):((z.axis x).contains<|z.note p):=by rw[←z.A6 h];exact(z.sheets.v x).val_mem p
@[simp] lemma note_zero:z.note (0:(z.V x).El ⊤)=0:=rfl
@[simp] lemma qZB (p q:(z.V x).El ⊤):z.note (p+q)=z.note p+z.note q :=Zone.val_add ..
lemma fa:Function.Injective (z.note (x:=x)) :=λ _ _ h=>(z.sheets.v x).val_inj.mp h
@[simp] lemma qZF (a:z.Note) (h:(((z.V x).num).contains a)) :z.note ((z.V x).view a h)=a:=rfl
lemma Aj{R:((HX.Obj.prod (z.V x)<|z.V y)).Sub}{p:(z.V x).El ⊤}{q:(z.V y).El ⊤}:((R).contains<|p.pair q)↔((R.zone).contains<|(z.note p).pair<|z.note q):=by
 induction p using El.ind;induction q using El.ind
 exact Sub.view_mem
namespace Bench
variable{z}(b:z.Bench)
abbrev mark(s)(p:(z.V x).El ⊤):=b.echo s<|z.note p
@[simp] lemma aR (s):b.mark s (0:(z.V x).El ⊤)=0:=b.qwN s
end Bench
lemma qUt(s)(p q:(z.V x).El ⊤)(h:z.cfg.Strip x):∀ᶠ b:z.Bench in atTop,b.mark s (p+q)=b.mark s p+b.mark s q:=by unfold Bench.mark;rw[z.qZB p q];exact z.qgB s (z.fits h) (z.pK p h)<|z.pK q h
lemma qB[Spectrum.WAPI](hs:z.wv s){p q:(z.X s).El ⊤}(h:∀ᶠ b:z.Bench in atTop,b.mark s p=b.mark s q):p=q :=z.fa<|z.qtT hs.1 (z.pK p hs.mu) (z.pK q hs.mu) h
lemma KG8[z.Starry](h:z.cfg.Strip x):(z.V x).dim=z.base.unit*z.G.res x:=by change(z.sheets.v x).obj.dim=_;rw[Zone.dim_obj,z.A6 h,z.dims<|z.fits h]
end OAI.NumberTheory.EllipticRank.Casting.Run
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,HX.Hom-> hH,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Hom.id-> vZ,NSA.Scale.sum-> va,HX.Knobs.prod-> vq,HX.Knobs.id-> q2,HX.Obj.pi-> q0,NSA.Obj-> oI,Square.Params.Land.Holds-> sH,NSA.Rep-> rR,NSA.ShelfModel.Stage-> QEM,NSA.ShelfModel.Sample-> QEN,NSA.Transfer.Prog.tr_readProp-> V8x,PrismAPI-> R1,Spectrum.WAPI-> R2,HPrime-> R3,NSA.Pin21.Context-> R4
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
section

namespace Run
section
open Params NSA.Transfer NSA.Tiny DeskTheory
variable[R1](z:Run){p:R3}{R:z.feed.sig.Wire}{x:z.Pool R}
section
open Filter NSA.ShelfModel NSA.HFinset
variable{r:z.Horn R}
set_option maxHeartbeats 560000 in
lemma X2E{D:z.jh p x}{j:QEM}{q:Sample->X08}(m:(z.xe D).valid j q){W:∀i,Voice (q i).1.1.2}{f:z.LD R}{F:∀i,X0J<|q i}(hw:rR j r W)(hf:rR j f F)(hp:z.cfg.Has p)(h:z.Sees D (z.feed.tap r f)):Params.Land.Holds z.cfg.sea (z.wave D f):=by
 have K:=z.X2g (D:=D) (q:=q) (r:=r) (f:=f) (W:=W) (F:=F) m hw hf
 have L:=(z.X0r (D:=D) (q:=q) (r:=r) (a:=z.feed.tap r f) (W:=W) (A:=λi=>(uL<|q i).frame.tap (W i)<|F i) m hw K).mp h;have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;have S:=(show rR j (pH z.p) _ from zr (zm zk P));have Z:=(show rR j z.cfg.primes _ from zr (zm zk S));have B:=(rep_mem (zs Nat.Primes) Z m.1.1.1.1.2).mp hp;refine z.X1g (D:=D) (q:=q) (f:=f) (F:=F) m hf ?_
 filter_upwards [B,L] with i b l
 exact(X01<|q i).cY (r:=W i) (f:=F i) (q i).2 b l
lemma cY(hp:z.cfg.Has p)(D:z.jh p x)(f:z.LD R)(h:z.Sees D (z.feed.tap r f)):Params.Land.Holds z.cfg.sea (z.wave D f):=by obtain⟨j,t,o⟩:=(pT (z.X0H D r) f<|pR<|z.X0G D).ok;let q:=λi=>(t i).1.1;let W:=λi=>(t i).1.2;let F:=λi=>(t i).2;have m:(z.xe D).valid j q:=o.1.1;exact z.X2E (D:=D) (q:=q) (r:=r) (W:=W) (f:=f) (F:=F) m o.1.2 o.2 hp h

private lemma X1i(D:z.jh p x){U:z.Reg}{B:∀i:X08,(uL i).Shape}(h:Val (z.xe D) U.val B):Val (z.xe D) (z.feed.Map R U) (λi=>i.1.1.2.Hom<|B i):=by
 constructor;intro j t b;have P:rR j z.p (λi=>uL<|t i):=b.1.1.1.1.1.1.1.2;have F:=(show rR j z.feed.f _ from zr (zm zk P))
 refine zt (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)×Gems.Shape ρ.1.2.g)
  (s:=λi=>⟨⟨⟨(),(uL<|t i).frame⟩,(t i).1.1.2⟩,B<|t i⟩) ?_
 exact zm (zm (zm zk F) b.1.1.2)<|h.get b
private lemma X0T(D:z.jh p x):Val (z.xe D) z.Sock.val (λi=>(X01 i).Sock):=by constructor;intro j q m;exact zr<|z.X04.sound (s:=λi=>(q i).1.1.1.1.1) m.1.1.1.1.1
section
variable{D:z.jh p x}{j:QEM}{q:Sample->X08}
 (m:(z.xe D).valid j q)
include m
private lemma X1L:rR j z.pull (λi=>(X01<|q i).spool (.inl 0)):=by have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;have h:rR j (0:z.view.Pad) _:=zr<|zm zk P;have a:rR j z.here _:=zr<|zm (zm zk P) h;exact zr<|zm (z.X04.sound (s:=λi=>(q i).1.1.1.1.1) m.1.1.1.1.1) a
end
lemma zft(D:z.jh p x)(g:z.Via R z.Sock):z.pigment D g z.yx=z.wave D (z.pull.comp g):=by
 obtain⟨j,t,b⟩:=(pT (z.xe D) g<|z.X1i D<|z.X0T D).ok;let q:=λi=>(t i).1;have m:(z.xe D).valid j q:=b.1;have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;have N:=z.X04.sound (s:=λi=>(q i).1.1.1.1.1) m.1.1.1.1.1;have T:=(show rR j z.feed.f _ from zr (zm zk P));have V:=(z.X0T D).get (s:=q) m;have U:=(show rR j z.gq _ from zr N);have B:=(show rR j z.yx _ from zr N);have L:=z.X0q (D:=D) (q:=q) m
 have h:=z.X0j (D:=D) (q:=q) (g:=g) (f:=z.yx) (s:=z.gq) (U:=z.Sock)
  m L V U b.2 B
 have e:=z.X1L (D:=D) (q:=q) m
 have E:=qdj (t:=z.feed) (a:=R) (b:=z.Sock) (c:=z.B0) (f:=g) (g:=z.pull)
  T m.1.1.2 V m.1.1.1.1.1.1.2 e b.2
 refine(ze h<|z.X06 (D:=D) (q:=q) (f:=z.pull.comp g) m E).mpr ?_;exact Eventually.of_forall λi=>(X01<|q i).zNm (q i).2 (t i).2 _
abbrev Flash:=vq (K:=z.feed.knobs) z.Sock z.Sock
abbrev zhZ:=Knobs.fst (K:=z.feed.knobs) z.Sock z.Sock
abbrev zDA:=Knobs.snd (K:=z.feed.knobs) z.Sock z.Sock
private lemma X0u(D:z.jh p x):Val (z.xe D) z.Flash.val (λi=>(X01 i).Sock.prod (X01 i).Sock):=by constructor;intro j q m;have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;exact qdo (t:=z.feed) (a:=z.Sock) (zr<|zm zk P)<|(z.X0T D).get (s:=q) m
private lemma X2i{D:z.jh p x}{j:QEM}{q:Sample->X08}{f g:z.LD R}{F G:∀i,X0J<|q i}(m:(z.xe D).valid j q)(e:rR j f F)(d:rR j g G):rR j (z.cfg.zip (z.wave D f)<|z.wave D g) (λi=>Atlas.zip ((X01<|q i).wave (q i).2<|F i)<|(X01<|q i).wave (q i).2<|G i):=by have I:=z.X0q (D:=D) (q:=q) m;have A:=(z.X09 p).get (s:=λi=>(q i).1.1.1) m.1.1.1;have M:=zm (α:=λ _=>Type) (I:=nF Type) (x:=z.cfg.L) (y:=λi=>(uL<|q i).L) A I;have C:=(show rR j (z.cell D) _ from zr ((z.xe D).sound (s:=q) m));have Y:=z.X06 (D:=D) (q:=q) (F:=F) (f:=f) m e;have Z:=z.X06 (D:=D) (q:=q) (F:=G) (f:=g) m d;exact zr<|zm (zm (zm M C) Y) Z
set_option maxHeartbeats 330000 in
private lemma X2F{j:QEM}{q:Sample->X08}{D:z.jh p x}(m:(z.xe D).valid j q):rR j z.Ov (λi=>(X01<|q i).zKF):=by
 have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;have N:=z.X04.sound (s:=λi=>(q i).1.1.1.1.1) m.1.1.1.1.1;have T:=(show rR j z.feed.f _ from zr (zm zk P));have V:=(z.X0T D).get (s:=q) m;have U:=(show rR j z.gq _ from zr N)
 refine zr (Γ:= (ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Gems.Shape ρ.2.g) × Gems.Shape ρ.1.2.g)×FQ.Voice ρ.1.2)×FQ.Voice ρ.1.2)
   (s:=λi=>let a:=X01<|q i;⟨⟨⟨⟨⟨(),(uL<|q i).frame⟩,a.Sock⟩,a.Sock⟩,a.gq⟩,a.gq⟩) ?_
 exact zm (zm (zm (zm (zm zk T) V) V) U) U
set_option maxHeartbeats 410000 in
lemma zfs(D:z.jh p x)(g:z.Via R z.Flash):z.pigment D g z.gi = z.cfg.zip (z.wave D<|z.pull.comp<|z.zhZ.comp g) (z.wave D<|z.pull.comp<|z.zDA.comp g):=by
 obtain⟨j,t,b⟩:=(pT (z.xe D) g<|z.X1i D<|z.X0u D).ok;let q:=λi=>(t i).1;have m:(z.xe D).valid j q:=b.1;have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;have N:=z.X04.sound (s:=λi=>(q i).1.1.1.1.1) m.1.1.1.1.1;have T:=(show rR j z.feed.f _ from zr (zm zk P));have V:=(z.X0T D).get (s:=q) m;have B:=(show rR j z.gi (λi=>(X01<|q i).gi (.inl 0)) from zr N);have L:=z.X0q (D:=D) (q:=q) m;have l:=(show rR j z.cfg.twin (λi=>(uL<|q i).twins) from zt (zm zk L));have u:=z.X2F (D:=D) (q:=q) m;have k:=(z.X0u D).get (s:=q) m
 have h:=z.X0j (D:=D) (q:=q) (R:=R) (x:=x) (U:=vq (K:=z.feed.knobs) z.Sock z.Sock)
  (I:=z.cfg.twin) (s:=z.Ov) (g:=g) (f:=z.gi)
  m l k u b.2 B
 have e:=z.X1L (D:=D) (q:=q) m;have a:=(show rR j z.zhZ _ from zr (zm (zm (zm zk T) V) V));have d:=(show rR j z.zDA _ from zr (zm (zm (zm zk T) V) V))
 have r:=qdj (t:=z.feed) (a:=R) (b:=z.Flash) (c:=z.Sock) (f:=g) (g:=z.zhZ)
  T m.1.1.2 k V a b.2
 have s:=qdj (t:=z.feed) (a:=R) (b:=z.Flash) (c:=z.Sock) (f:=g) (g:=z.zDA)
  T m.1.1.2 k V d b.2
 have v:=qdj (t:=z.feed) (a:=R) (b:=z.Sock) (c:=z.B0) (f:=z.zhZ.comp g) (g:=z.pull)
  T m.1.1.2 V m.1.1.1.1.1.1.2 e r
 have w:=qdj (t:=z.feed) (a:=R) (b:=z.Sock) (c:=z.B0) (f:=z.zDA.comp g) (g:=z.pull)
  T m.1.1.2 V m.1.1.1.1.1.1.2 e s
 have Z:=z.X2i (D:=D) (q:=q) (f:=z.pull.comp<|z.zhZ.comp g) (g:=z.pull.comp<|z.zDA.comp g) m v w;refine(ze h Z).mpr ?_;exact Eventually.of_forall λi=>(X01<|q i).zNj (q i).2 (t i).2 _
end
open NSA.ShelfModel NSA.HFinset Filter
abbrev X2T(t:X0Y):=t.2 t.1.2
abbrev X3M:={t:X0Y // t.1.2∈(X0O t).primes}
abbrev X0E(hp:z.cfg.Has p):R4 X3M:=hold (z.grain p) hp ⟨_,z.X13 p⟩
lemma X1Y(hp:z.cfg.Has p):Val (z.X0E hp) (z.cfg.chip p) (λt=>(X2T t.1).Chip) :=⟨fun {j q} m=>(z.X30 p).get (s:=λi=>(q i).1) m⟩
lemma X0y(hp:z.cfg.Has p):Val (z.X0E hp) z.feed.loc (λt=>(X0O t.1).frame.K.V):=by have P:Val (z.X0E hp) z.p (λt=>X0O t.1):=⟨λm=>m.1.1.1.1.2⟩;have F:Val (z.X0E hp) z.feed.f (λt=>(X0O t.1).frame):=wi<|w3 P;exact vC<|w3 F
def uE(hp:z.cfg.Has p)(c:z.cfg.Cell p):z.feed.loc :=(im (pT (z.X0E hp) c<|z.X1Y hp) _ ⟨_,pR<|z.X0y hp⟩).pick (λt=>(X0O t.1.1).emb t.1.2 t.2.v)
variable(hp:z.cfg.Has p)
lemma X3V:Val (z.X0E hp) z.cfg.k (λt=>(X0O t.1).toStationField):=by have P:Val (z.X0E hp) z.p (λt=>X0O t.1):=⟨λm=>m.1.1.1.1.2⟩;have F:Val (z.X0E hp) (pH z.p) (λt=>(X0O t.1).toScenery):=wi<|w3 P;exact wi<|w3 F
lemma qXE(f:IPred (z.cfg.k.fin p)):∃m:z.Mask,∀c,c∈z.cfg.placeFlag f↔z.uE hp c∈m:=by
 obtain⟨j,q,m⟩:=(z.X0E hp).ok;have K:=(z.X3V hp).get (s:=q) m;have L:=(z.X0y hp).get (s:=q) m;have C:=(z.X1Y hp).get (s:=q) m;have T:=(z.X09 p).get (s:=λi=>(q i).1) m;have M:=(z.X0E hp).sound (s:=q) m;have F:=dcR (NF.rep_fin K m.1.2)<|zs Prop;obtain⟨r,Y,l⟩:=F.exists_rep f;have E:=(show rR r.stage (z.cfg.placeFlag f) _ from zr (zm (T.reidx r) l));let A:=λi=>X2T (q<|r i).1;let P:=λi=>X0O (q<|r i).1
 refine(tr_ex z.Mask (λi=>(P i).frame.K.V->Prop) _ (λi w=>∀c:(A i).Chip,Y i c.v↔w ((P i).emb (q<|r i).2 c.v)) (dcR (L.reidx r)<|zs Prop) ?_).mpr ?_
 · intro w d W hW
   refine tr_all (z.cfg.chip p) _ _ _ ((C.reidx r).reidx d) ?_;intro c u B hB;have D:=(show rR u.stage (z.uE hp c) _ from zr (zm (((M.reidx r).reidx d).reidx u) hB))
   exact tr_iff _ _ _ _
    (rep_truth<|db2 (((C.reidx r).reidx d).reidx u) (zs Prop) ((E.reidx d).reidx u) hB)
    (rep_truth<|db2 (((L.reidx r).reidx d).reidx u) (zs Prop) (hW.reidx u) D)
 · refine Eventually.of_forall λi=>⟨λb=>∃v,Y i v/\(P i).emb (q<|r i).2 v=b,λc=>?_⟩
   refine⟨λh=>⟨_,h,rfl⟩,?_⟩;rintro⟨v,h,e⟩;exact((P i).emb (q<|r i).2).injective e ▸ h
end
section
open Filter
section
variable[R1](z:Run)
abbrev Bit(o:Obs z.G):=z.H.Pin o z.B0
variable{R U:z.feed.sig.Wire}{r:z.Horn R}{x:z.Pool R}{p:R3}
namespace Session
variable{z}{o:Obs z.G}(b:z.Session p o)
abbrev KM4(f:z.LD b.port):z.Bit o:=z.H.act f b.pin
lemma wave_zero(hp:z.cfg.Has p){f}(e:b.KM4 f=0):∀ᶠ D in b.filter,(sH z.cfg.sea<|z.wave D f):=by
 have s:b.Silent (z.feed.tap b.horn f):=by
  rw[Silent,z.mute_tap p b.x8];exact Zone.mem_ker.mpr ⟨b.mem,e⟩
 exact(b.ao (FQ.Input.valid_tap f) s).mono (λD=>z.cY hp D f)
end Session
end
variable[R1](z:Run)
 {R U:z.feed.sig.Wire} {p:R3} {x:z.Pool R} {r:z.Horn R}
open NSA.Tiny NSA.Transfer DeskTheory
variable{I:qx}{s:z.Horn U}
open NSA.ShelfModel
abbrev blind(u:z.Horn U)(m:z.Mask):=z.feed.blind u m
abbrev X3P:=(t:X2y)×(uL t.1).Shape
abbrev X31:=(t:X3P)×Voice t.2
abbrev X3O:={t:X31 // X0c t.1.1.1∈(uL t.1.1.1).primes}
section
variable(D:z.jh p x)(r:z.Horn R)(u:z.Horn U)
lemma X1K:Val (z.X0H D r) z.feed.f (λt=>(uL t.1).frame) :=wi<|w3 (show Val (z.X0H D r) z.p (λt=>uL t.1) from ⟨λm=>m.1.1.1.1.1.1.1.1.2⟩)
abbrev X3X(U:z.feed.sig.Wire):=pT (z.X0H D r) U.val<|vC<|w3<|z.X1K D r
abbrev X2a :=pT (z.X3X D r U) u<|vC<|w4 (pR<|z.X1K D r) here
lemma X3H:Rel (z.X2a D r u) (z.cfg.Has p) (λt=>X0c t.1.1.1∈(uL t.1.1.1).primes) :=⟨fun {j q} o=>(z.X13 p).get (s:=λi=>(q i).1.1.1.1.1.1) o.1.1.1.1.1.1⟩
variable(hp:z.cfg.Has p)
abbrev X1b:=hold (z.X2a D r u) hp ⟨_,z.X3H D r u⟩
abbrev X0W(t:X3O):=t.1.1.1.1
lemma X1A:Val (z.X1b D r u hp) (z.feed.Map R U) (λt=>(X0W t).1.1.2.Hom t.1.1.2):=by
 constructor;intro j q m
 exact z.X1R (R:=R) (U:=U) (P:=λi=>uL<|X0W<|q i)
  (B:=λi=>(X0W<|q i).1.1.2) (C:=λi=>(q i).1.1.2)
  m.1.1.1.1.1.1.1.1.1.1.2 m.1.1.1.1.1.2 m.1.2
lemma mF:Val (z.X1b D r u hp) (z.feed.Map U z.B0) (λt=>t.1.1.2.Hom (X0W t).1.1.1.1.1.1.2):=by
 constructor;intro j q m
 exact z.X1R (R:=U) (U:=z.B0) (P:=λi=>uL<|X0W<|q i)
  (B:=λi=>(q i).1.1.2) (C:=λi=>(X0W<|q i).1.1.1.1.1.1.2)
  m.1.1.1.1.1.1.1.1.1.1.2 m.1.2 m.1.1.1.1.1.1.1.1.1.2
lemma mA:Val (z.X1b D r u hp) (z.Call r) (λt=>(uL<|X0W t).frame.Cmd t.1.1.1.2) :=by
  constructor;intro j q m
  exact z.X17 (R:=R) (r:=r) (P:=λi=>uL<|X0W<|q i)
   (S:=λi=>(X0W<|q i).1.1.2) (T:=λi=>(q i).1.1.1.2)
   m.1.1.1.1.1.1.1.1.1.1.2 m.1.1.1.1.1.2 m.1.1.2
lemma mM:Val (z.X1b D r u hp) z.Mask (λt=>(uL<|X0W t).frame.K.V->Prop):=by constructor;intro j q m;have L:=(z.X0y hp).get (s:=λi=>⟨(X0W<|q i).1.1.1,(q i).2⟩) m.1.1.1.1.1.1;exact dcR L<|zs Prop
end
variable(hp:z.cfg.Has p)
lemma X2U{D:z.jh p x}{j:QEM}{q:Sample->X08}(m:(z.xe D).valid j q)(h:∀i,X0c (q i)∈(uL<|q i).primes){k:z.Mask}{K:∀i,(uL<|q i).frame.K.V->Prop}(hk:rR j k K):Tr j (z.uE hp (z.cell D)∈k) (λi=>K i<|(uL<|q i).emb (h i) (q i).2.c.v):=by let t:Sample->X3M:=λi=>⟨(q i).1.1.1,h i⟩;have a:(z.X0E hp).valid j t:=m.1.1.1;have L:=(z.X0y hp).get (s:=t) a;have C:=(show rR j (z.cell D) _ from zr ((z.xe D).sound (s:=q) m));have E:=(show rR j (z.uE hp<|z.cell D) _ from zr (zm ((z.X0E hp).sound (s:=t) a) C));exact rep_truth<|db2 L (zs Prop) hk E
lemma X1s{j:QEM}{P:Sample->Production}{B:∀i,(P i).Shape}{S:∀i,Voice<|B i}{M:∀i,(P i).frame.K.V->Prop}{m:z.Mask}{u:z.Horn U}(h:rR j z.p P)(b:rR j U.val B)(v:rR j u S)(k:rR j m M):rR j (z.blind u m) (λi=>(P i).frame.blind (S i)<|M i):=by
 have F:=(show rR j z.feed.f _ from zr (zm zk h))
 refine zr (Γ:=(ρ:(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)×Voice ρ.2)×(ρ.1.1.2.K.V->Prop))
  (s:=λi=>⟨⟨⟨⟨(),(P i).frame⟩,B i⟩,S i⟩,M i⟩) ?_
 exact zm (zm (zm (zm zk F) b) v) k
lemma maskStep(D:z.jh p x){u:z.Horn U}{g:z.Via R U}{m:z.Mask}{a:z.Call r}(e:z.Relay g a (z.blind u m))(s:z.Sees D a)(h:z.uE hp (z.cell D)∈m)(f:z.LD U){j:QEM}{t:Sample->X08}(n:(z.xe D).valid j t)(h0:∀i,X0c (t i)∈(uL<|t i).primes){B:∀i,(uL<|t i).Shape}{W:∀i,Voice (t i).1.1.2}{V:∀i,Voice<|B i}{G:∀i,(t i).1.1.2.Hom<|B i}{F:∀i,(B i).Hom (t i).1.1.1.1.1.1.2}{A:∀i,(uL<|t i).frame.Cmd<|W i}{M:∀i,(uL<|t i).frame.K.V->Prop}(b0:rR j U.val B)(rwU:rR j r W)(rvU:rR j u V)(hg:rR j g G)(hf:rR j f F)(ha:rR j a A)(hm:rR j m M):Params.Land.Holds z.cfg.sea (z.wave D<|f.comp g):=by
 let P:=λi=>uL<|t i;have v:rR j z.p P:=n.1.1.1.1.1.1.1.2;have d:=(show rR j z.feed.f _ from zr (zm zk v));have y:=z.X1s (P:=P) (B:=B) (S:=V) (M:=M) (m:=m) (u:=u) v b0 rvU hm
 have E:=(X0t (z:=z) (R:=R) (S:=U) (r:=r) (s:=u) (f:=g) (a:=a) (b:=z.blind u m) (P:=P) (A:=λi=>(t i).1.1.2) (B:=B) (V:=W) (W:=V) (M:=G) (X:=A) (Y:=λi=>(P i).frame.blind (V i)<|M i) v n.1.1.2 b0 rwU rvU hg ha y).mp e;have S:=(z.X0r (D:=D) (q:=t) (a:=a) (r:=r) (W:=W) (A:=A) n rwU ha).mp s;have H:=(z.X2U hp (D:=D) (q:=t) n h0 (K:=M) (k:=m) hm).mp h
 have T:=qdj (t:=z.feed) (a:=R) (b:=U) (c:=z.B0)
  (P:=λi=>(P i).frame) (A:=λi=>(t i).1.1.2) (B:=B) (C:=λi=>(t i).1.1.1.1.1.1.2)
  (g:=f) (f:=g) (G:=F) (F:=G) d n.1.1.2 b0 n.1.1.1.1.1.1.2 hf hg
 refine z.X1g (D:=D) (q:=t) (f:=f.comp g) (F:=λi=>(F i).comp<|G i) n T ?_
 filter_upwards [E,S,H] with i l w b
 exact(X01<|t i).c1 (r:=W i) (u:=V i) (g:=G i) (mask:=M i) (a:=A i)
  (t i).2 (h0 i) l w b<|F i
set_option maxHeartbeats 710000 in
lemma c1(D:z.jh p x){u:z.Horn U}{g:z.Via R U}{m:z.Mask}{a:z.Call r}(e:z.Relay g a (z.blind u m))(s:z.Sees D a)(h:z.uE hp (z.cell D)∈m)(f:z.LD U):Params.Land.Holds z.cfg.sea (z.wave D<|f.comp g):=by
 refine Bench.X0v (C:=z.X1b D r u hp) (z.X1A D r u hp) (z.mF D r u hp)
  (z.mA D r u hp) (z.mM D r u hp) g f a m ?_
 intro j q o G F A M hg hf ha hm;let t:=λi=>X0W<|q i;let B:=λi=>(q i).1.1.2;let W:=λi=>(q i).1.1.1.2;let V:=λi=>(q i).1.2;have n:(z.xe D).valid j t:=o.1.1.1
 exact z.maskStep hp D (u:=u) (r:=r) (m:=m) (g:=g) (a:=a) e s h f (t:=t) n (λi=>(q i).2)
  (B:=B) (W:=W) (V:=V) (G:=G) (F:=F) (A:=A) (M:=M) o.1.2 o.1.1.2 o.2 hg hf ha hm

variable{z}{o:Obs z.G}
lemma Session.Access.blind{b d:z.Session p o}{g}(k:b.Access d g){m}(h:d.Silent (z.blind d.horn m))(f:z.LD d.port):∀ᶠ D in b.filter,z.uE hp (z.cell D)∈m -> (sH z.cfg.sea<|z.wave D<|f.comp g):=by
 obtain⟨a,v,e,s⟩:=k.listen<|FQ.Input.valid_blind m
 exact(b.ao v<|s.mpr h).mono λD saw seen =>z.c1 hp D e saw seen f
end
namespace Bench
variable[R1]{z:Run}{p:R3}
 (b:z.Bench) (D:z.jh p b.x)
open NSA.Tiny NSA.ShelfModel NSA.Transfer NSA.HFinset Params
universe uHue vHue wHue
private lemma X1E{Γ:Type _}{C:R4 Γ}{A:oI.{uHue}}{B:oI.{vHue}}{D:oI.{wHue}}{a:Γ->Type uHue}{b:Γ->Type vHue}{d:Γ->Type wHue}(ta:Val C A a)(tb:Val C B b)(td:Val C D d){P:Prop}(u:A)(v:B)(w:D)(f:∀{j:QEM} {q:QEN->Γ},C.valid j q -> ∀{U:∀i,a<|q i} {V:∀i,b<|q i} {W:∀i,d<|q i},rR j u U->rR j v V->rR j w W->P):P:=by obtain⟨j,q,r⟩:=(pT (pT (pT C u ta) v<|pR tb) w<|pR<|pR td).ok;exact f (q:=λi=>(q i).1.1.1) r.1.1.1 r.1.1.2 r.1.2 r.2
private lemma X2P:Val (z.xe D) z.cfg.mat (λt=>Matrix (uL t).L (uL t).L (uL t).K):=by have h:Val (z.xe D) z.p (λt=>uL t):=⟨λm=>m.1.1.1.1.1.1.1.2⟩;have s:=(show Val (z.xe D) (pH z.p) _ from wi (w3 h));have k:=(show Val (z.xe D) z.k _ from wi (w3 s));have r:=(show Val (z.xe D) z.high.L _ from vC (w3 s));exact vC<|v0 (w4 k r) r
open Classical in
private def X11{k:StationField}{p:Nat.Primes}{n:ℕ}{w:ℝ}(A:Atlas k p n w){I:Type}(M:Matrix I I k.K):A.Rod I I :=if h:Finite I then letI := @vl I h;Atlas.nib A M else Atlas.Rod.zero
private lemma X1X{k:StationField}{p:Nat.Primes}{n:ℕ}{w:ℝ}(A:Atlas k p n w){I:Type}[f:Fintype I](M:Matrix I I k.K):X11 A M=Atlas.nib A M:=by unfold X11;rw[dif_pos (inferInstance:Finite I)];rw[show vl I=f from dcw _ _]
set_option maxHeartbeats 630000 in
lemma gu{f g h}(e:b.dye h=b.dye f-b.dye g):z.wave D h=z.wave D f-z.wave D g:=by
 refine X1E (C:=z.xe D) (z.X0G D) (z.X0G D) (z.X0G D) f g h ?_;intro j q m F G H hf hg hh;let r:Sample->X0x b.X00:=λi=>let t:=q i;⟨⟨t.1.1.1.1.1,t.1.1.2⟩,t.1.2⟩;have s:b.X00.valid j r:=⟨⟨m.1.1.1.1.1,m.1.1.2⟩,m.1.2⟩
 have E:=(ze (b.X0F (q:=r) s hh)<|Wire.rep_wsub (b.X05.get (s:=r) s) (b.X0F (q:=r) s hf)<|b.X0F (q:=r) s hg).mp e;have C:=(z.xe D).sound (s:=q) m;have J:=(show rR j (z.cell D) _ from zr C);have X:=z.X06 (D:=D) (q:=q) (F:=F) (f:=f) m hf;have Y:=z.X06 (D:=D) (q:=q) (F:=G) (f:=g) m hg;have Z:=z.X06 (D:=D) (q:=q) (F:=H) (f:=h) m hh;have I:=z.X0q (D:=D) (q:=q) m;have U:=(z.X09 p).get (s:=λi=>(q i).1.1.1) m.1.1.1
 have A:=zm (α:=λ _=>Type) (I:=nF Type) (x:=z.cfg.L)
  (y:=λi=>(uL<|q i).L) U I
 have B:=(show rR j (z.wave D f-z.wave D g) _ from zr (zm (zm (zm A J) X) Y));exact(ze Z B).mpr (E.mono λi hi=>(q i).1.1.1.1.1.2.gu (q i).2 hi)
set_option maxHeartbeats 1800000 in
lemma ca{M:z.cfg.mat}{f g}(e:b.dye g=b.belt (z.cfg.vert M) (b.dye f)):z.wave D g=(z.cfg.nib M).hit (z.wave D f):=by
 refine X1E (C:=z.xe D) (z.X0G D) (z.X0G D) (b.X2P D) f g M ?_;intro j q m F G L hf hg hm;let r:Sample->X0x b.X00:=λi=>let t:=q i;⟨⟨t.1.1.1.1.1,t.1.1.2⟩,t.1.2⟩;have s:b.X00.valid j r:=⟨⟨m.1.1.1.1.1,m.1.1.2⟩,m.1.2⟩;have P:=m.1.1.1.1.1.1.1.2;have S:=(show rR j (pH z.p) _ from zr (zm zk P));have K:=(show rR j z.cfg.k _ from zr (zm zk S));have I:=(show rR j z.cfg.L _ from zt (zm zk S));have v:=rep_iconst (NF.rep_Gal K) (NF.rep_mat K I I) hm;have B:=b.X0D (q:=r) s v<|b.X0F (q:=r) s hf;have E:=(ze (b.X0F (q:=r) s hg) B).mp e;have C:=(z.xe D).sound (s:=q) m;have J:=(show rR j (z.cell D) _ from zr C);have X:=z.X06 (D:=D) (q:=q) (F:=F) (f:=f) m hf;have Y:=z.X06 (D:=D) (q:=q) (F:=G) (f:=g) m hg;have U:=(z.X09 p).get (s:=λi=>(q i).1.1.1) m.1.1.1
 have A:=zm (α:=λ _=>Type) (I:=nF Type) (x:=z.cfg.L)
  (y:=λi=>(uL<|q i).L) U I
 have N:=(show rR j (z.cfg.nib (p:=p) M) (λi=>X11 ((q i).1.1.1.2 (q i).1.1.1.1.2)<|L i) from zr (zm A hm));have Z:=(show rR j ((z.cfg.nib M).hit<|z.wave D f) _ from zr (zm (zm (zm (zm A I) N) J) X));refine(ze Y Z).mpr (E.mono ?_);intro i hi;dsimp only;rw[X1X];exact(q i).1.1.1.1.1.2.ca (q i).2 hi
end Bench
namespace Session
open Filter
variable{z:Run}{p:R3}{o:Obs z.G}(b:z.Session p o)
abbrev bench:z.Bench :=⟨b.port,b.load,b.x8.toFeed,0,Zone.zero_mem _⟩
open Classical in
def Uv(x:z.Bit o):z.LD b.port :=if h:∃f,b.bench.Mild f/\b.KM4 f=x then h.choose else 0
variable[R1]
def color(D:z.jh p b.load)(x:z.Bit o):z.cfg.yarn (z.cell D) :=z.wave D<|b.Uv x
lemma color_earth(D)(x):(sH z.cfg.earth<|b.color D x) :=z.xc ..
variable[z.qr.OffBook](hp:z.cfg.Has p)
include hp
lemma qVp{f g}(h:b.bench.Mild f)(k:b.bench.Mild g)(e:b.KM4 f=b.KM4 g):∀ᶠ D in b.filter,(sH z.cfg.sea (z.wave D f-z.wave D g)):=by
 have j:b.KM4 (f-g)=0:=by rw[KM4,HX.act_sub_map];exact sub_eq_zero.mpr e
 filter_upwards [b.wave_zero hp j] with D hd
 rwa [← b.bench.gu D (b.bench.KTQ vF h k).2]
lemma spec{f}(h:b.bench.Mild f):∀ᶠ D in b.filter,Same z.cfg.sea (b.color D<|b.KM4 f) (z.wave D f):=by have a:∃g,b.bench.Mild g/\b.KM4 g=b.KM4 f:=⟨f,h,rfl⟩;simp only[color,Uv,dite_eq_left a];exact b.qVp hp a.choose_spec.1 h a.choose_spec.2
lemma zB0{f g}(h:b.bench.Short f)(k:b.bench.Short g):∀ᶠ D in b.filter,Same z.cfg.sea (b.color D (b.KM4 f-b.KM4 g)) (b.color D (b.KM4 f)-b.color D (b.KM4 g)):=by
 obtain⟨d,e⟩:=b.bench.KTQ z.KWU h k
 filter_upwards [b.spec hp<|b.bench.KUQ z.qTN d,b.spec hp<|b.bench.mild h,b.spec hp<|b.bench.mild k]
  with D l s t
 rw[b.bench.gu D e,KM4,HX.act_sub_map] at l;exact l.trans (s.sub t).symm
lemma zB3{u v A}(ok:z.cfg.Pass u v A){f}(h:b.bench.Short f):∀ᶠ D in b.filter,Same z.cfg.sea ((z.cfg.nib A).hit<|b.color D<|b.KM4 f) (b.color D<|z.H.act (z.base.track A)<|b.KM4 f):=by
 obtain⟨d,e⟩:=b.bench.gv ok h
 filter_upwards [b.spec hp d,b.spec hp<|b.bench.mild h] with D l s
 rw[b.bench.ca D e,KM4,HX.act_comp] at l;exact(s.hit<|z.cfg.nib_sea ok.ok).trans l.symm
end Session
open Filter
section
variable[R1](z:Run)
abbrev Dot:=Pixel z.base
variable{p:R3}{o:Obs z.G}
abbrev dot(b:z.Session p o)(D:z.jh p b.load):z.Dot p o :=⟨_,b.color D,b.color_earth D⟩
def KQ6(p o):Filter (z.Dot p o) :=atTop.bind λb:z.Session p o=>b.filter.map<|z.dot b
lemma KKX(P:z.Dot p o->Prop):(∀ᶠ ω in z.KQ6 p o,P ω) ↔ ∀ᶠ b:z.Session p o in atTop, ∀ᶠ D in b.filter,P (z.dot b D):=Iff.rfl
variable{R:z.feed.sig.Wire}{r:z.Horn R}{x:z.Pool R}{m:z.H.Pin o R}
 (q:z.Cued x r) (mem:((z.flood p x).contains m))
omit [R1] in
abbrev session:z.Session p o :=⟨_,_,_,q,_,mem⟩
include q mem
omit [R1] in
lemma reached :∀ᶠ b in atTop, ∃g,Session.Access b (z.session q mem) g :=Session.reaches _
lemma mo{P:z.Dot p o->Prop}(k:∀(b:z.Session p o) g,b.Access (z.session q mem) g -> ∀ᶠ D in b.filter,P<|z.dot b D):∀ᶠ ω in z.KQ6 p o,P ω :=(z.KKX _).mpr ((z.reached q mem).mono (by
  rintro b ⟨g,h⟩;exact k b g h))
variable[z.qr.OffBook](hp:z.cfg.Has p)
include hp
lemma mw{I:qx}[wg I](f:z.z6 I r){X:z.cfg.Land p I}(h:z.cfg.sea<=X){color:∀ω:z.Dot p o,z.cfg.vec ω.cell I}(spec:∀(b:z.Session p o) (g:z.Via b.port R),b.Access (z.session q mem) g -> ∀ᶠ D in b.filter,Same z.cfg.sea (color<|z.dot b D)<|z.pigment D g f):((z.lock x f X).contains m)↔∀ᶠ ω in z.KQ6 p o,(sH X<|color ω):=by
 let:Nonempty (z.Session p o):=⟨z.session q mem⟩;rw[KKX];refine eventually_const.symm.trans (eventually_congr ?_)
 filter_upwards [z.reached q mem] with b hg
 obtain⟨g,k⟩:=hg;refine(k.IH hp h f).trans (eventually_congr ?_)
 filter_upwards [spec b g k] with D e
 exact(e.mono h).holds.symm
lemma reading{b:z.Session p o}{g:z.Via b.port R}(k:b.Access (z.session q mem) g){f:z.LD R}(hf:b.bench.Short (f.comp g)):∀ᶠ D in b.filter,Same z.cfg.sea (b.color D<|z.H.act f m) (z.wave D<|f.comp g):=by have h:=b.spec hp<|b.bench.mild hf;rw[Session.KM4,HX.act_comp,show z.H.act g b.pin=m from k.pin] at h;exact h
end
variable[R1](z:Run)[z.qr.OffBook]
 {p:R3} {o:Obs z.G} (hp:z.cfg.Has p)
include hp
lemma ml{x}(hx:z.Size x){m:z.H.Pin o z.Sock}(hm:((z.flood p<|z.sail x).contains m)){X:z.cfg.soil p}(h:z.cfg.sea<=X):((z.lock (z.sail x) z.yx X).contains m) ↔ ∀ᶠ ω in z.KQ6 p o,(sH X<|ω.color<|z.H.act z.pull m):=by
 apply z.mw (z.Pb hx) hm hp _ h (color:=λω=>ω.color<|z.H.act z.pull m);intro b g k
 simp_rw [z.zft]
 exact z.reading _ hm hp k<|b.bench.SB hx k.projects
variable[z.Starry]{i j:z.Bit o}
lemma ms(m:((z.b3 p).contains i)){X:z.cfg.soil p}(h:z.cfg.sea<=X):((z.O4 X).contains i) ↔ ∀ᶠ ω in z.KQ6 p o,(sH X<|ω.color i):=by obtain⟨a,j,rfl⟩:=(z.anchor p).lift m;rw[O4,(z.anchor p).mem (z.PC z.KG4 ..) j];exact z.ml hp z.u9 j h
lemma Q1l(m:((z.b3 p).contains i))(n:((z.b3 p).contains j)){X:z.cfg.ground p}(h:z.cfg.sea<=X):((z.Q08 X).contains<|i.pair j) ↔ ∀ᶠ ω in z.KQ6 p o,(sH X<|z.cfg.zip (ω.color i)<|ω.color j):=by
 obtain⟨a,t,rfl⟩:=(z.anchor p).lift m;obtain⟨c,q,rfl⟩:=(z.anchor p).lift n
 have s:(z.flood p z.QC).contains (a.pair c):=by
  rw[QC,z.Sd p z.KG4.toFeed z.KG4.toFeed];simpa using And.intro t q
 have e:z.H.act z.nT (a.pair c)=(z.H.act z.pull a).pair (z.H.act z.pull c):=by
  simp[nT,HX.act_prod]
 rw[← e];refine((z.KCZ p).mem (z.PC z.together z.gi X) s).trans ?_
 refine z.mw z.together s hp _ h (color:=λω=>z.cfg.zip (ω.color<|z.H.act z.pull a)<|ω.color<|z.H.act z.pull c) ?_;intro b g k
 have l:=b.bench.SB z.u9
  (k.projects.trans<|z.Kk z.mast z.mast)
 have r:=b.bench.SB z.u9
  (k.projects.trans<|z.Mk z.mast z.mast)
 filter_upwards [b.spec hp<|b.bench.mild l,b.spec hp<|b.bench.mild r] with D u v
 rw[Session.KM4,HX.act_comp,HX.act_comp,
  show z.H.act g b.pin=a.pair c from k.pin] at u v
 rw[zfs];rw[HX.act_fst,dc9] at u;rw[HX.act_snd,ddr] at v;exact u.zip v
omit hp in
lemma Do(m:((z.b3 p).contains i)):∀ᶠ b:z.Session p o in atTop, ∃f,b.bench.Short f/\b.KM4 f=i:=by
 obtain⟨a,h,rfl⟩:=(z.anchor p).lift m
 filter_upwards [z.reached z.KG4 h] with b e
 obtain⟨g,k⟩:=e;refine⟨_,b.bench.SB z.u9 k.projects,?_⟩;rw[Session.KM4,HX.act_comp,show z.H.act g b.pin=a from k.pin]
lemma zBo(m:((z.b3 p).contains i)){u v A}(ok:z.cfg.Pass u v A):∀ᶠ ω in z.KQ6 p o,Same z.cfg.sea ((z.cfg.nib A).hit<|ω.color i) (ω.color<|z.H.act (z.base.track A) i):=by
 rw[KKX]
 filter_upwards [z.Do m] with b e
 obtain⟨_,h,rfl⟩:=e;exact b.zB3 hp ok h
lemma zBh(m:((z.b3 p).contains i))(n:((z.b3 p).contains j)):∀ᶠ ω in z.KQ6 p o,Same z.cfg.sea (ω.color (i-j)) (ω.color i-ω.color j):=by
 rw[KKX]
 filter_upwards [z.Do m,z.Do n] with b a c
 obtain⟨_,h,rfl⟩:=a;obtain⟨_,k,rfl⟩:=c;exact b.zB0 hp h k
lemma Ro(m:((z.b3 p).contains i))(n:((z.b3 p).contains j)):∀ᶠ ω in z.KQ6 p o,Same z.cfg.sea (ω.color (i+j)) (ω.color i+ω.color j):=by
 filter_upwards [z.zBh hp (Zone.add_mem _ m n) n] with ω e
 rw[dcd] at e;rw[Same,dcJ<|ω.color i,← sub_sub];exact e.symm.diff
end Run
end
section

namespace Run
open Filter
variable[R1](z:Run)[z.qr.OffBook]
 {p:R3} {o:Obs z.G} (hp:z.cfg.Has p)
include hp
abbrev kU(p:R3)(m:z.Mask):=z.mute p z.mast<|z.blind z.gq m
lemma So{a:z.H.Pin o z.Sock}{m}(ha:((z.flood p z.mast).contains a))(h:((z.kU p m).contains a)):∀ᶠ ω in z.KQ6 p o,z.uE hp ω.cell∈m -> (sH z.cfg.sea<|ω.color<|z.H.act z.pull a):=by
 refine z.mo z.KG4 ha (λb g k => ?_)
 filter_upwards [k.blind hp (m:=m) h z.pull,z.reading z.KG4 ha hp k<|b.bench.SB z.u9 k.projects] with D l e
 exact λhm=>e.holds.mpr<|l hm
omit hp [R1] [z.qr.OffBook] in
private lemma flip(m:z.Mask)(l:z.feed.loc)(h:l∉m):l∈z.feed.flip m:=by
 have e:l∈z.feed.flip m ↔ ¬ l∈m:=by
  refine(w7 (aB (aB (aB pS z.feed.f) m) l) _) ?_;intro;rfl
 exact e.mpr h
lemma zBk[z.Starry]{U:z.H.Zone z.B0}{i:z.Bit o}(l:U<=z.b3 p)(hi:((U).contains i))(f:IPred (z.cfg.k.fin p)):∃j,(U).contains j/\∀ᶠ ω in z.KQ6 p o,Same z.cfg.sea ((z.cfg.prune<|z.cfg.placeFlag f).hit<|ω.color i) (ω.color j):=by
 obtain⟨m,e⟩:=z.qXE hp f;obtain⟨x,u,rfl⟩:=(z.anchor p).lift<|l hi;let W:=(z.flood p z.mast).whereIn z.pull U
 have t:(W⊓z.kU p m)⊔(W⊓z.kU p (z.feed.flip m))=W :=z.press.mute_split _ z.KG4.listen m W (by intro _ _ h;exact(ddT.mp h).1)
 have h:((W).contains x):=ddT.mpr ⟨u,hi⟩;rw[← t,Zone.mem_sup] at h;obtain ⟨a,r,b,s,rfl⟩:=h;rw[Zone.mem_inf,ddT] at r s;rw[HX.act_add];refine⟨_,s.1.2,?_⟩
 filter_upwards [z.Ro hp (l r.1.2)<|l s.1.2,z.So hp r.1.1 r.2,z.So hp s.1.1 s.2]
   with ω add pa pb
 by_cases k:ω.cell∈z.cfg.placeFlag f
 · rw[z.cfg.prune_on k]
   apply add.trans;rw[Same,dcd];exact pa<|(e _).mp k
 · rw[z.cfg.prune_off k]
   apply Same.symm;rw[Same,sub_zero];rw[e] at k;exact pb<|z.flip _ _ k
end Run
end

namespace Run
variable[R1](z:Run)[z.qr.OffBook][z.Starry]
 {p:R3} (hp:z.cfg.Has p)
include hp
lemma Ww{x}(hx:z.Size x){j:(nF ℕ)}(hj:j<=z.cfg.countMaster p)(l:x<=z.cfg.fare p j):z.base.red₂ p (z.axis x)⊓z.O4 (z.cfg.crates (p:=p) j)=⊥ := by
 have low:z.cfg.sea<=(z.cfg.crates j:z.cfg.soil p):=by
  rw[← z.cfg.wall_8];exact z.cfg.sea_wall hj vF
 refine bot_unique ?_;intro o i h;obtain⟨m,n⟩:=Zone.mem_inf.mp h;rw[z.ms hp (z.oZ p hx m) low] at n;obtain⟨a,k,rfl⟩:=(z.lD p hx).lift m
 have b:z.rangeLog x+2<=z.n*z.cfg.fare p j:=by
  apply le_trans _<|dae l (by(linarith only[(ddZ z.high.toSettings).1]));rw[rangeLog,mul_sub];linarith only[z.Vd]
 rw[← z.ml hp hx k low,z.ac hp (z.Pb hx) (z.qCk hx) hj b,Zone.mem_bot] at n;simp[n]
lemma clears{x}(hx:z.Size x){j:(nF ℕ)}(hj:j<=z.cfg.countMaster p)(l:(lE z.G.v x<|z.cfg.fare p j)):z.base.red₂ p (z.axis x)⊓z.O4 (z.cfg.crates (p:=p) j)=⊥ := by
 rcases le_total x (z.cfg.fare p j) with h|h
 ·exact z.Ww hp hx hj h
 have s:z.Size (z.cfg.fare p j):=⟨z.cfg.fare_nonneg p j,h.trans hx.2⟩
 exact bot_unique<|(inf_le_inf (z.base.Q.red_mono p<|z.widen hx s l) vF).trans (z.Ww hp s hj vF).le
end OAI.NumberTheory.EllipticRank.Casting.Run
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
section

namespace Run
variable(z:Run)
open Filter
section
open NSA.Tiny NSA.Transfer NSA.ShelfModel
namespace Bench
variable{z}(b:z.Bench)
open DeskTheory
private lemma X3F:Val b.X00 z.qad (λt=>Flyer t.1.1.1.1.2.toScenery) :=vC<|w3<|pR<|pR vJ
end Bench
variable[R1][z.qr.OffBook]
open NSA.Transfer.Prog
namespace Bench
variable{z}(b:z.Bench)
omit [R1] in
private lemma X2d{A:qx}{J:Probe}{j:J->A}(hj:Plot j)(i:A):
  Plot (λk=>j k=i):=by
 have e(x:A):(x=i)↔Pin21.pred (pT (pT (pT pS A vM) x here) i vI)
   (λt=>t.1.2=t.2):=by
  refine(ask (pT (pT (pT pS A vM) x here) i vI) _
   ⟨_,iffV (eqV vI here)<|dde<|v0 (w4 vJ vI) here⟩).use ?_
  intro;rfl
 conv=>arg 1;ext k;rw[e]
 exact plot_readProp _ _<|plot_push _ _ (plot_push _ _ (v2 _ J) hj)<|v2 i J
omit [R1] [z.qr.OffBook] in
lemma zyL(i:z.Pod)(g:z.Via b.R z.Sock)(mute:∀j,j≠i->z.C.act (z.spool<|z.stepIn j) (z.C.act g b.a)=0):∀ᶠ d in b.rows, ∀j,j≠i->b.Off d ((z.spool<|z.stepIn j).comp g):=by
 have:=z.pod_small z.v
 classical
 let f(j:z.Pod):z.Via b.R z.B0:=if j=i then 0 else (z.spool<|z.stepIn j).comp g;have e j (hne:j≠i):f j=(z.spool<|z.stepIn j).comp g:=if_neg hne
 have k:=b.Mi f (by
  letI:=z.feed.sig.coherent;unfold f;refine vD λJ j hj=>?_
  have l:Plot (λn=>z.spool<|z.stepIn<|j n):=by
    unfold spool Playhouse.stepIn;exact plot_read _ _ _<|plot_push _ _ (v2 _ J)<|plot_read _ _ _<|plot_push _ _ (v2 _ J) hj
  have f:=((((wb (Knobs.Coherent.legal_comp (K:=z.feed.knobs) J) b.R).app<|v2 z.Sock J).app<|wR z.B0).app l).app<|wR g
  exact plot_ite (X2d hj i) (v2 _ J) f) λj=>by
  by_cases ne:j=i
  · rw[ne,show f i=0 from if_pos rfl]
    exact HX.act_zero_map _
  ·rw[e j ne,Q9,HX.act_comp,mute _ ne]
 exact k.mono (λ _ h j ne=>by rw[←e j ne];exact h j)
private abbrev X1j{g:Grid}{A B C:Shape g}(f:B.Hom C)(u:A.Hom B):=f.comp u
set_option maxHeartbeats 590000 in
private lemma X2f{j:QEM}{r:Sample->X0V b.X00}(m:b.X00.valid j r){d:b.GD}{Y:∀u,(r u).1.1.1.1.2.Row (r u).2}(hd:rR j d Y){f:z.Via b.R z.B0}{u:∀i,(r i).1.2.Hom (r i).1.1.1.2}(v:rR j f u):Tr j (b.Off d f) (λi=>(Y i).Vanish<|(r i).1.1.1.1.2.hear (r i).2<|u i):=by
 refine tr_readProp
  ((w:(w:(w:(w:(w:(_:Unit)×Production)×w.2.Shape)×w.1.2.Shape)×w.1.1.2.Ore w.1.2) × w.1.1.1.2.Row w.2)×w.1.1.1.2.Hom w.1.1.2)
  (λt=>t.1.2.Vanish<|t.1.1.1.1.1.2.hear t.1.1.2 t.2) _
  (λi=>⟨⟨⟨⟨⟨⟨(),(r i).1.1.1.1.2⟩,(r i).1.2⟩,(r i).1.1.1.2⟩,(r i).2⟩,Y i⟩,u i⟩) ?_
 exact(zm (zm (zm (zm (zm (zm zk m.1.1.1.1.2) m.1.2) m.1.1.1.2) m.2) hd) v)
set_option maxHeartbeats 1650000 in
private lemma X2L{j:QEM}{r:QEN->X0V b.X00}(m:b.X00.valid j r){i:z.Pod}{a:∀u,(r u).1.1.1.1.2.toScenery.Pad}(n:rR j i a){d:b.GD}{Y:∀u,(r u).1.1.1.1.2.Row (r u).2}(hd:rR j d Y){g:z.Via b.R z.Sock}{G:∀u,(r u).1.2.Hom (r u).1.1.2.Sock}(hg:rR j g G)(side:∀w,w≠i->b.Off d ((z.spool<|z.stepIn w).comp g)):∀ᶠ u in NSA.base j, ∀w,w=a u\/(Y u).Vanish ((r u).1.1.1.1.2.hear (r u).2<|X1j ((r u).1.1.2.spool (.inl w))<|G u):=by
 have P:=m.1.1.1.1.2;have S:=m.1.1.1.2;have M:=(show rR j z.feed.f _ from zr (zm zk P));have T:=(show rR j z.Sock.val _ from zr (zm (zm (zm zk P) S) m.1.1.2));have W:=(show rR j z.Pod _ from zt (zm zk P))
 have h:∀a,a=i\/b.Off d ((z.spool<|z.stepIn a).comp g) :=λa=>or_iff_not_imp_left.mpr<|side a
 refine(tr_all z.Pod _ (λv=>v=i\/b.Off d ((z.spool<|z.stepIn v).comp g)) (λu w=>w=a u\/(Y u).Vanish ((r u).1.1.1.1.2.hear (r u).2<|X1j ((r u).1.1.2.spool (.inl w))<|G u)) W ?_).mp h;intro a b' y hy;have D:=(show rR b'.stage (z.stepIn a) _ from zr (zm (zm zk<|P.reidx b') hy))
 have k:=(show rR b'.stage (z.spool<|z.stepIn a) _ from zr (zm (zm (zm (zm zk<|P.reidx b')<|S.reidx b')<|m.1.1.2.reidx b') D))
 have Q:=qdj (t:=z.feed) (a:=b.R) (b:=z.Sock) (c:=z.B0)
  (M.reidx b') (m.1.2.reidx b') (T.reidx b') (S.reidx b') k<|hg.reidx b'
 refine zo (ze hy<|n.reidx b') ?_;exact b.X2f (r:=λi=>r<|b' i) (b.X00.ext (s:=r) m b') (hd.reidx b') Q
set_option maxHeartbeats 960000 in
lemma zA8{k g}(pr:z.Projects b.x (z.lot k) g){f:Advert z.qr}(stamp:f.Print k)(i:z.Pod){d}(l:b.Late d)(side:∀j,j≠i->b.Off d ((z.spool<|z.stepIn j).comp g)):b.wash d f.s (b.dye (z.push.comp g) - b.belt (f.A i) (b.dye<|(z.spool<|z.stepIn i).comp g)):=by
 refine X0v (C:=pT b.X00 i<|vC<|w3<|pR<|pR vJ)
  (D:=z.qad) (pR b.X1S) (pR b.X26)
  (pR b.X3F) (pR b.X0f) g k f d ?_
 intro j q n G K F Y hg hk hf hd;let r:=λu=>(q u).1;have m:=n.1;have P:=m.1.1.1.1.2;have S:=m.1.1.1.2;have M:=(show rR j z.feed.f _ from zr (zm zk P));have T:=(show rR j z.Sock.val _ from zr (zm (zm (zm zk P) S) m.1.1.2));have L:=(show rR j (z.lot k) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) hk));have h:=(qhb (z:=z) (R:=b.R) (S:=z.Sock) M m.1.2 T m.2 L hg).mp pr;have e:=(tr_readProp _ _ _ _<|zm (zm (zm zk P) hf) hk).mp stamp
 have w:=(tr_readProp _ _ _ _<|zm zk P).mp z.curtain;have H:=(tr_readProp _ _ _ _<|zm (zm (zm (zm zk P) m.1.2) m.2) hd).mp<|b.carries l;have W:=(show rR j z.Pod _ from zt (zm zk P));have C:=(X0Z (z:=z) (C:=b.X00)<|pR<|pR vJ).get (s:=r) m;have O:=(show rR j (0:z.Pod) _ from zr (zm zk P));have E:=(show rR j z.there _ from zr (zm (zm zk P) O));have A:=(show rR j f.A _ from zr (zm (zm zk P) hf));have U:=(show rR j f.s _ from zr (zm (zm zk P) hf));have B:=db2 W C A n.2;have R:=(show rR j (z.spool z.there) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) E));have J:=(show rR j (z.stepIn i) _ from zr (zm (zm zk P) n.2));have X:=(show rR j (z.spool<|z.stepIn i) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) J))
 have V:=b.X0D (q:=r) m B<|b.X0F (q:=r) m<|qdj (t:=z.feed) (a:=b.R) (b:=z.Sock) (c:=z.B0) M m.1.2 T S X hg
 have Z:=b.X0F (q:=r) m
  (qdj (t:=z.feed) (a:=b.R) (b:=z.Sock) (c:=z.B0) M m.1.2 T S R hg)
 have o:=b.X2L (r:=r) m n.2 hd hg side;refine(b.X0N (q:=r) m hd U<|Wire.rep_wsub (b.X05.get (s:=r) m) Z V).mpr ?_
 filter_upwards [h,e,w,H,o] with u h e w H o
 exact(r u).1.1.2.zcj h e w H _ λv ne=>(r u).1.1.2.Qc ((o v).resolve_left ne) _
lemma zA2{k g}(pr:z.Projects b.x (z.lot k) g){f:Advert z.qr}(stamp:f.Print k)(fit:f.Fit)(i:z.Pod)(mute:∀j,j≠i->z.C.act (z.spool<|z.stepIn j) (z.C.act g b.a)=0):b.echo f.s (z.C.act z.push<|z.C.act g b.a) = b.tint f.s (f.A i) (b.echo f.s<|z.C.act (z.spool<|z.stepIn i)<|z.C.act g b.a):=by
 have h a:=b.CC f.s<|b.mild<|b.yX pr stamp<|fit.qV a
 rw[←HX.act_comp, <-HX.act_comp,show z.push=z.spool z.there from rfl,h z.there,h<|z.stepIn i,KEH,xK,tL]
 filter_upwards [b.late,b.zyL i g mute] with d l side
 exact b.zA8 pr stamp i l side
end Bench
lemma ql1(sale:z.M9){c:Quote}{f:z.cfg.Cart}(hc:z.cfg.Client c)(hf:z.cfg.Filled c f){p:z.C.Pin ⊤ _}(m:((z.wC c f).contains p))(i:Quota)(mute:∀j,j≠i->p.fst.eval j=0):∀ᶠ b:z.Bench in atTop,b.echo c.s p.snd = b.tint c.s (f i) (b.echo c.s<|p.fst.eval i):=by
 obtain⟨a,h,rfl⟩:=db6.mp m
 have k j:(z.C.act z.wheel a).fst.eval j=z.C.act (z.spool<|z.stepIn<|z.seat j) a:=by
  rw[wheel,des,dc9,Pin.eval_act_tuple]
  ·exact vD λJ _ _=>v2 _ J
  · refine vD λJ j hj=>?_
    unfold spool Playhouse.stepIn
    exact plot_read _ _ _<|plot_push _ _ (v2 _ J)<|plot_read _ _ _<|plot_push _ _ (v2 _ J)<|(vf z.seat).map hj
 simp only[k] at mute ⊢;simp only[wheel,des,ddr]
 filter_upwards [Bench.lot h] with b q
 obtain⟨g,l,rfl⟩:=q;rw[←z.GF c f]
 simpa only[Playhouse.qeT,Playhouse.zHG] using
  b.zA2 l (z.Oa sale hc hf) (z.CM hc hf) (z.seat i)
    (λj ne=>by
     rw[←z.Wn j];apply mute
     exact λe=>ne (by rw[←e,Playhouse.Wn]))
end
open HX.Obj
variable[R1][z.qr.OffBook]{s t:Slot}{x y:(nF ℝ)}{A:z.Col}
section
omit [R1]
variable{G':sC}{kx:HX.Sig G'}{C':HX G' kx}{X Y:C'.Obj}
lemma hull_eq(h:X.den=⊥){R:C'.Zone X.wire}(le:R<=X.num):(X.hull R).zone=R:=by change(R⊓X.num)⊔X.den=R;rw[h,sup_bot_eq,inf_eq_left.mpr le]
lemma Hz(h:X.den=⊥)(k:Y.den=⊥):((HX.Obj.prod X Y)).den=⊥ := by
 rw[←ddp];change(X.den.prod Y.den).dim=_;rw[Zone.dim_prod,h,k];simp
end
def ribbon(s:Slot)(x y:(nF ℝ))(A:z.Col):((HX.Obj.prod (z.V x)<|z.V y)).Sub :=((HX.Obj.prod (z.V x)<|z.V y)).hull<|z.l7 s x y A
section
open NSA.Transfer.Prog
private lemma X1u{J:Probe}{s:J->Slot}(h:Plot s):Plot (λi=>(s i).mu) :=dbu (λl r:ℝ=>l*r) (dbk Stamp.t h)<|dbk Band.ell<|dbk Stamp.toBand h
private lemma X0k{J:Probe}{x y:J->nF ℝ}(h:Plot x)(k:Plot y):Plot (λj=>x j<=y j) :=legal_truth.map<|dbu (λa b:ℝ=>a<=b) h k
private lemma X2j{J:Probe}{s:J->Slot}{x:J->nF ℝ}{a:J->z.Col}(hs:Plot s)(hx:Plot x)(ha:Plot a):Plot (λi=>z.wv (s i)/\z.cfg.Strip (x i)/\z.K2 (a i)):=by
 have t:=dbk Stamp.t hs;have b:=dbk Stamp.toBand hs;have u:=v2 z.master J;have k:=v2 z.bar J;have h:Plot (λi=>NF.total<|a i):=plot_read _ _ _<|plot_push _ _ (v2 _ J) ha
 exact(legal_and.map<|(legal_and.map<|(legal_and.map<|X0k t u).app<|(legal_and.map<|X0k (dbk Band.b b) u).app<|X0k (dbk (λr:ℝ=>r⁻¹)<|dbk Band.a b) u).app<|X0k t k).app
  ((legal_and.map<|(legal_and.map<|X0k (v2 (0:nF ℝ) J) hx).app<|X0k hx k).app<|X0k (dbu (λl r:ℝ=>l/r) h<|v2 (z.high.n:Hy ℝ) J) u)
private lemma X1v[R2]{J:Probe}{s:J->Slot}{x:J->nF ℝ}{a:J->z.Col}(hs:Plot s)(hx:Plot x)(ha:Plot a):Plot (λi=>z.ribbon (s i) (x i) (s i).mu<|a i):=by
 refine(HX.Obj.legal_hull.map<|(HX.Obj.legal_prod.map<|z.sheets.legal_V.map hx).app<|z.sheets.legal_X.map hs).app ?_
 exact ((((Zone.legal_image (C:=z.C) J).app (legal_auto z.Sock J)).app (legal_auto (vq (K:=z.feed.knobs) z.B0 z.B0) J)).app (z.qOj.map (z.X1d hs hx ha))).app (legal_auto z.both J)
lemma Pz(x y):((HX.Obj.prod (z.V x)<|z.V y)).den=⊥ :=Hz rfl rfl
variable[z.Starry](hs:z.wv s)(hx:z.cfg.Strip x)(hy:z.cfg.Strip y)(ha:z.K2 A)
include hs hx hy ha
lemma KQW:(z.ribbon s x y A).zone=z.l7 s x y A:=by refine hull_eq (z.Pz ..) ?_;change _<=(z.sheets.v x).prod (z.sheets.v y);rw[z.A6 hx,z.A6 hy];exact z.zcy hs.1 (z.fits hx) (z.fits hy) ha
lemma lR :(z.V x).dim+(z.V y).dim-(z.X s).dim<=(z.ribbon s x y A).dim:=by rw[z.KG8 hx,z.KG8 hy,z.KG8 hs.mu,←dch,←mul_sub,Sub.dim,z.KQW hs hx hy ha,z.Pz,Zone.dim_bot,sub_zero];exact z.zcx hs.1 (z.fits hx) (z.fits hy) ha
lemma Nm{p:(z.V x).El ⊤}{q:(z.V y).El ⊤}(m:((z.ribbon s x y A).contains<|p.pair q)):∀ᶠ b:z.Bench in atTop,b.mark s q=b.tint s A (b.mark s p):=by
 rw[z.Aj,z.KQW hs hx hy ha] at m
 simpa only[dc9,ddr] using
  yk.zgu ⟨hs.1,z.fits hx,z.fits hy,ha⟩ m
omit hy in
lemma zqt[R2]:(z.ribbon s x s.mu A).IsGraph ⊤ := by
 let R:=z.ribbon s x s.mu A
 have vert:R.vert=⊥ := by
  apply eq_bot_iff.mpr;rw[Sub.le_iff];intro q m;rw[Sub.mem_bot];apply z.qB hs
  filter_upwards [z.Nm hs hx hs.mu ha<|Sub.mem_vert.mp m] with b e
  rw[e,Bench.aR,map_zero,Bench.aR]
 have dom:R.dom=⊤ := by
  have d:=z.lR hs hx hs.mu ha;change _<=R.dim at d;rw[←R.dim_vert_add_dom,vert,Sub.dim_bot,zero_add,dcd] at d;exact Sub.eq_of_le_of_dim_ge le_top d
 rw[Sub.isGraph_iff,dom,vert];exact⟨λ _ h=>h,λ _ h=>h⟩
end
variable[z.Starry][R2]
open scoped Classical in
def AI(s:Slot)(x:(nF ℝ))(A:z.Col):(hH (z.V x)<|z.X s) :=if h:z.wv s/\z.cfg.Strip x/\z.K2 A then (z.ribbon s x s.mu A).toHom (z.zqt h.1 h.2.1 h.2.2) else 0
lemma X0a:lL z.AI:=by
 classical
 unfold AI;refine vD λJ s hs=>vB λK r x hx=>vB λL q a ha=>?_;have h:=(hs.reindex r).reindex q;have k:=hx.reindex q;refine plot_dite (z.X2j h k ha) ?_ ?_
 · refine vB λT f _ _=>?_
   exact((((Sub.legal_toHom T).app<|z.sheets.legal_V.map<|k.reindex f).app<|z.sheets.legal_X.map<|h.reindex f).app<|z.X1v (h.reindex f) (k.reindex f)<|ha.reindex f).app (vd _)
 · exact vB λT f _ _=>((Hom.legal_zero T).app<|z.sheets.legal_V.map<|k.reindex f).app
    (z.sheets.legal_X.map<|h.reindex f)
lemma Dw(hs:z.wv s)(hx:z.cfg.Strip x)(ha:z.K2 A):(z.AI s x A).graph=z.ribbon s x s.mu A:=by rw[AI,dite_eq_left ⟨hs,hx,ha⟩,Sub.graph_toHom]
lemma Sa(hs:z.wv s)(hx:z.cfg.Strip x)(ha:z.K2 A):(z.AI s x A).graph.zone=z.l7 s x s.mu A:=by rw[z.Dw hs hx ha,z.KQW hs hx hs.mu ha]
lemma Ew(hs:z.wv s)(hx:z.cfg.Strip x)(ha:z.K2 A)(p:(z.V x).El ⊤):∀ᶠ b:z.Bench in atTop,b.mark s (z.AI s x A p)=b.tint s A (b.mark s p):=by apply z.Nm hs hx hs.mu ha;rw[←z.Dw hs hx ha];exact Hom.pair_mem_graph.mpr rfl
abbrev ev(s:Slot)(x:(nF ℝ)):(hH (z.V x)<|z.X s):=z.AI s x 1
abbrev br(s:Slot)(A:z.Col):(hH (z.X s)<|z.X s):=z.AI s s.mu A
abbrev res(s t:Slot):(hH (z.X s)<|z.X t):=z.ev t s.mu
lemma legal_ev:lL (z.ev) :=vD λJ s hs=>vB λK r x hx=>(((z.X0a).map<|hs.reindex r).app hx).app<|wR (1:z.Col)
lemma legal_br:lL (z.br) :=vD λJ s hs=>vB λK r a ha=>(((z.X0a).map<|hs.reindex r).app<|X1u<|hs.reindex r).app ha
lemma legal_res:lL (z.res) :=vD λJ s hs=>vB λK r t ht=>((z.legal_ev).map ht).app<|X1u<|hs.reindex r
lemma fB(hs:z.wv s)(hx:z.cfg.Strip x)(p:(z.V x).El ⊤):∀ᶠ b:z.Bench in atTop,b.mark s (z.ev s x p)=b.mark s p :=(z.Ew hs hx z.CJ p).mono (λb h=>h.trans (b.dq ..))
lemma KP8(hs:z.wv s)(ha:z.K2 A)(p:(z.X s).El ⊤):∀ᶠ b:z.Bench in atTop,b.mark s (z.br s A p)=b.tint s A (b.mark s p) :=z.Ew hs hs.mu ha p
lemma Hm(hs:z.wv s)(le:t<=s)(p:(z.X s).El ⊤):∀ᶠ b:z.Bench in atTop,b.mark t (z.res s t p)=b.mark t p :=z.fB (hs.mono le) hs.mu p
lemma ev_self(hs:z.wv s):z.ev s s.mu=vZ _:=by apply Hom.ext;intro p;rw[ddH];exact z.qB hs<|z.fB hs hs.mu p
end Run
end
section

section

namespace Run
variable(z:Run)
local instance:wg z.high.L:=z.qr.fin
open NSA.Tiny NSA.Transfer
private lemma X2R{A:z.Col}(full:∀σ,z.cfg.Full<|A σ):∃B:z.Col,B*A=1:=by
 classical
 let D:=pT pS z.p vM;have c:=Bench.X0Z (z:=z) (C:=D) here;obtain⟨j,q,m⟩:=(pT D A c).ok;have P:=m.1.2;have T:=(show rR j (pH z.p) _ from zr (zm zk P));have K:=(show rR j z.k _ from zr (zm zk T));have G:=(show rR j z.k.Gal _ from zt (zm zk K));have I:=(show rR j z.high.L _ from zt (zm zk T));have U:=NF.rep_mat K I I
 have ok:∀ᶠ i in NSA.base j, ∀σ,letI:=vl (q i).1.2.L;
   Function.Injective ((q i).2 σ).mulVec:=by
  refine(tr_all z.k.Gal _ (λσ=>z.cfg.Full<|A σ) _ G ?_).mp full;intro σ r y h
  exact NF.rep_fullCore (K.reidx r) (I.reidx r) (db2 (G.reidx r) (U.reidx r) (m.2.reidx r) h)
   z.qr.fin.out (λi=>inferInstance)
 let l(i:QEN):(q i).1.2.toScenery.Col :=letI:=vl (q i).1.2.L
  λσ=>if h:IsUnit ((q i).2 σ) then ↑(h.unit⁻¹) else 0
 obtain⟨B,s⟩:=(dcR G U).exists_represented l
 have e:=(show rR j (NF.brMul z.k z.k.Gal z.high.L B A z.qr.fin.out) _ from zr (zv (y:=λi=>by infer_instance)<|zm (zm (zm (zm (zm zk K) G) I) s) m.2))
 refine⟨B,(e.eq_iff<|rep_iconst G U<|NF.rep_matrixOne K I).mpr ?_⟩
 filter_upwards [ok] with i h
 letI:=vl (q i).1.2.L
 funext σ;have g:=Matrix.mulVec_injective_iff_isUnit.mp<|h σ;exact(show l i σ*(q i).2 σ=1 by unfold l;rw[dif_pos g];exact g.unit.inv_mul)
open Filter HX.Obj
variable[R1][z.qr.OffBook]{s t:Slot}{x y:(nF ℝ)}{A:z.Col}[z.Starry][R2]
lemma res_ev(hs:z.wv s)(le:t<=s)(hx:z.cfg.Strip x):(z.res s t).comp (z.ev s x)=z.ev t x:=by
 have j:=hs.mono le;apply Hom.ext;intro p;rw[vS];apply z.qB j
 filter_upwards [z.fB hs hx p,z.fB j hx p,z.Hm hs le<|z.ev s x p]
  with b h k e
 rw[e,k];exact b.qwI le h
lemma res_br(hs:z.wv s)(le:t<=s)(ha:z.K2 A):(z.res s t).comp (z.br s A)=(z.br t A).comp (z.res s t):=by
 have j:=hs.mono le;apply Hom.ext;intro p;rw[vS,vS];apply z.qB j
 filter_upwards [z.KP8 hs ha p,z.KP8 j ha<|z.res s t p,z.Hm hs le<|z.br s A p,z.Hm hs le p] with b h k e l
 rw[e,k,l];exact b.qwM le h
lemma br_one(hs:z.wv s):z.br s 1=vZ _ :=z.ev_self hs
lemma br_add{B}(hs:z.wv s)(ha:z.K2 A)(hb:z.K2 B)(hc:z.K2 (A+B)):z.br s (A+B)=z.br s A+z.br s B:=by
 apply Hom.ext;intro p;rw[Hom.add_apply];apply z.qB hs
 filter_upwards [z.KP8 hs ha p,z.KP8 hs hb p,z.KP8 hs hc p,z.qUt s (z.br s A p) (z.br s B p) hs.mu] with b h k e l
 rw[l,e,h,k,b.zIi]
lemma br_mul{B}(hs:z.wv s)(ha:z.K2 A)(hb:z.K2 B)(hc:z.K2 (A*B)):z.br s (A*B)=(z.br s A).comp (z.br s B):=by
 apply Hom.ext;intro p;rw[vS];apply z.qB hs
 filter_upwards [z.KP8 hs ha<|z.br s B p,z.KP8 hs hb p,z.KP8 hs hc p]
  with b h k e
 rw[e,h,k,b.Zp]
lemma br_full(hs:z.wv s)(ha:z.K2 A)(full:∀σ,z.cfg.Full<|A σ):(z.br s A).Bijective:=by
 obtain⟨B,e⟩:=z.X2R full;refine Hom.Injective.bijective (Hom.injective_iff_top.mpr ?_) vF;intro p q h;apply z.qB hs
 filter_upwards [z.KP8 hs ha p,z.KP8 hs ha q] with b k l
 rw[h] at k;have j:=vW (b.tint s B)<|k.symm.trans l;rwa[←b.Zp,←b.Zp,e,b.dq,b.dq] at j
end Run
end
namespace Run
variable(z:Run)
open Filter HX.Obj
variable[R1][z.qr.OffBook]{s t:Slot}{x y:(nF ℝ)}{A:z.Col}[z.Starry][R2]
section
variable(hx:z.cfg.Strip x)(hy:z.cfg.Strip y)(le:x<=y)
include hx hy le
omit [R2] in
def PO(hx:z.cfg.Strip x)(hy:z.cfg.Strip y)(le:x<=y):(hH (z.V x)<|z.V y) :=(z.sheets.v x).map (z.sheets.v y) (q2 _) (by
  rw[dcx,z.A6 hx,z.A6 hy]
  exact z.widen (z.fits hx) (z.fits hy)<|vz le)
omit [R2] in
lemma qTV(p:(z.V x).El ⊤):z.note (z.PO hx hy le p)=z.note p:=by erw [PO,note,Zone.val_map,HX.act_id];rfl
lemma Ad(hs:z.wv s)(p:(z.V x).El ⊤):z.ev s y (z.PO hx hy le p)=z.ev s x p:=by
 apply z.qB hs
 filter_upwards [z.fB hs hy<|z.PO hx hy le p,z.fB hs hx p] with b h k
 rw[h,k];exact vW (b.echo s)<|z.qTV hx hy le p
end
lemma k9(hs:z.wv s)(hy:z.cfg.Strip y)(le:s.mu<=y):(z.ev s y).Surjective:=by refine Hom.surjective_iff.mpr λp=>⟨_,(z.Ad hs.mu hy le hs p).trans ?_⟩;rw[z.ev_self hs,ddH]
omit [z.Starry] [R2] in
lemma qtE{f}(d:Descends (z.V x) (z.V y) f)(p:(z.V x).El ⊤):z.note (d.hom p)=z.C.act f (z.note p):=by
 induction p using El.ind
 rw[Descends.hom_view];rfl
lemma ev_vx(hs:z.wv s){B}(ok:z.cfg.Pass x y B)(d:Descends (z.V x) (z.V y) (z.base.track B)):(z.ev s y).comp d.hom=(z.br s<|z.cfg.vert B).comp (z.ev s x):=by
 have a:z.K2 (z.cfg.vert B) :=z.B6 z.v<|(z.cfg.cheapB_vert B).mpr ok.cheap;apply Hom.ext;intro p;rw[vS,vS];apply z.qB hs
 filter_upwards [z.fB hs ok.right.strip<|d.hom p,z.KP8 hs a<|z.ev s x p,z.fB hs ok.left.strip p,z.xk s ok<|z.pK p ok.left.strip] with b h k e l
 rw[h,k,e];exact(vW (b.echo s)<|z.qtE d p).trans l
end Run
end
section

namespace Run
variable(z:Run)
open Filter HX.Obj NSA.Tiny NSA.Transfer NSA.ShelfModel
private lemma X1q{j:QEM}{s:Slot}{S:Sample->Stamp}(hs:rR j s S):rR j s.mu (λi=>(S i).t*(S i).toBand.ell) :=Lift.rep_map₂ (λa b:ℝ=>a*b) (Lift.rep_map Stamp.t hs)<|Lift.rep_map Band.ell<|Lift.rep_map Stamp.toBand hs
private lemma X2p(s t:Slot):let u(i:nF Bool):Slot:=(by refine(w9 (ad (ad (ad pS i) s) t) _) ?_;exact(λρ=>if ρ.1.1.2=true then ρ.1.2 else ρ.2))
  hsum (λi=>(u i).mu)=s.mu+t.mu:=by
 intro u;obtain⟨j,q,m⟩:=(pT (pT pS s vM) t vM).ok;let U:=λ(i:Sample) (b:Bool)=>if b=true then (q i).1.2 else (q i).2;have h:=rep_std j Bool
 have v:=rep_heval h (HMeasure.rep_count h<|HFinset.rep_allS h (inferInstance:wg (nF Bool)).out (λ _=>inferInstance))
  (λi=>(u i).mu) (λi b=>(U i b).t*(U i b).toBand.ell) (by
  intro k r y e;refine X1q (S:=λi=>U (r i)<|y i) ?_
  exact zr<|zm (zm (zm zk e)<|m.1.2.reidx r)<|m.2.reidx r)
 refine(v.eq_iff<|Lift.rep_map₂ (λa b:ℝ=>a+b) (X1q m.1.2)<|X1q m.2).mpr ?_;apply Eventually.of_forall;intro i;rw[ddO]
 have h:∀f:Fintype Bool, @Finset.univ _ f = {true,false}:=by
  intro f;ext i;cases i <;> simp
 rw[h];simp[U]
variable[R1][z.qr.OffBook]
private lemma X0P{I:qx}{u:I->Slot}(lu:lL u):lL (λi=>(u i).mu) :=vD λJ j k=>X1u (s:=λi=>u<|j i)<|lu.map k
private lemma X2b(G:sC){I:qx}[wg I][wc G I]{u:I->Slot}(lu:lL u):0<=hsum (λi=>(u i).mu):=by
 let m:=HMeasure.count<|HFinset.univ I;have:HMeasure.SlimSupport m:=G.count_slim<|HFinset.univ I
 exact(heval_zero m).symm.le.trans (heval_mono m (vD λJ _ _=>v2 (0:nF ℝ) J) (X0P lu) (λi=>(u i).mu_pos.le))
set_option maxHeartbeats 820000 in
private lemma X3J{s t:Slot}(apart:s.Apart t):∃u:nF Bool->Slot,lL u/\(∀i,u i=s\/u i=t) /\ (∀i j,i≠j->(u i).Apart (u j))/\hsum (λi=>(u i).mu)=s.mu+t.mu:=by
 let u(i:nF Bool):Slot:=(by refine(w9 (ad (ad (ad pS i) s) t) _) ?_;exact(λρ=>if ρ.1.1.2=true then ρ.1.2 else ρ.2))
 have v i:u i=s\/u i=t:=by(refine(w5 (ad (ad (ad pS i) s) t) _) ?_;rintro⟨⟨⟨_,i⟩,s⟩,t⟩);cases i <;> simp
 have p(i j) (ne:i≠j):(u i).Apart (u j):=by
  have h:=Or.symm apart
  (revert ne apart h;refine(w5 (ad (ad (ad (ad pS i) j) s) t) _) ?_;rintro⟨⟨⟨⟨_,i⟩,j⟩,s⟩,t⟩ apart ne h)
  cases i <;> cases j
  ·exact(ne rfl).elim
  ·exact h
  ·exact apart
  ·exact(ne rfl).elim
 refine⟨u,?_,v,p,X2p s t⟩;obtain⟨j,q,m⟩:=(pT (pT pS s vM) t vM).ok;let U:=λ(i:Sample) (b:Bool)=>if b=true then (q i).1.2 else (q i).2;obtain⟨f,w⟩:=(dcR (rep_std j Bool)<|rep_std j Stamp).exists_represented U
 have e:u=λi=>f i:=by
  funext i;obtain⟨r,y,k⟩:=(rep_std j Bool).exists_rep i
  have g:rR r.stage (u i) (λl=>U (r l)<|y l) :=zr<|zm (zm (zm zk k)<|m.1.2.reidx r)<|m.2.reidx r
  exact(g.eq_iff<|db2 (rep_std r.stage Bool) (rep_std r.stage Stamp) (w.reidx r) k).mpr
   (Eventually.of_forall λ _=>rfl)
 rw[e];exact vf f
variable{s t:Slot}{x y:(nF ℝ)}{A:z.Col}[z.Starry][R2]{I:qx}[wc z.G I]{u:I->Slot}
omit [R2] in
set_option maxHeartbeats 500000 in
lemma zOC(lu:lL u)(h:∀i,z.wv<|u i):((q0 (λi=>z.X<|u i))).dim=z.base.unit*va (λi=>z.G.res (u i).mu):=by
 have X:lL (λi=>z.X<|u i):=vD λ _ _ k=>z.sheets.legal_X.map<|lu.map k
 rw[HX.Obj.dim_pi (λi=>z.X<|u i) X, <-dcy _ (Scale.legal_res_of_mod (X0P lu) (λi=>z.H8<|z.VB (h i).1))];exact vW va (funext λi=>z.KG8 (h i).mu)
variable(lu:lL u)(h:∀i,z.wv (u i))
 (sep:∀i j,i≠j->(u i).Apart (u j))
 (hx:z.cfg.Strip x)
include lu h sep hx
lemma sb[wg I](reach:x<=hsum (λi=>(u i).mu))(p:(z.V x).El ⊤)(kill:∀i,z.ev (u i) x p=0):p=0:=by
 apply z.fa;rw[note_zero]
 apply z.qtS lu (λi=>(h i).1) sep (z.fits hx) (z.fits hx)
  reach<|z.pK p hx
 intro i;have m:=Hom.pair_mem_graph.mpr<|kill i;rw[ev,z.Aj,z.Sa (h i) hx z.CJ,note_zero] at m;exact m
lemma sa[wg I](hy:z.cfg.Strip y)(le:x<=y)(reach:x<=hsum (λi=>(u i).mu)):z.base.unit*z.G.res x<=(Hom.pi (λi=>z.ev (u i) y)).rank:=by
 let f:=Hom.pi (λi=>z.ev (u i) y);let g:=z.PO hx hy le
 have k:(f.comp g).Injective:=by
  rw[ddE];intro p e;apply z.sb lu h sep hx reach;intro i
  rw[←z.Ad hx hy le (h i), <-Hom.eval_pi (f:=λi=>z.ev (u i) y),←vS,e,El.eval_zero]
  ·exact vD λ _ _ k=>z.sheets.legal_X.map<|lu.map k
  ·exact vD λJ _ k=>(z.legal_ev.map<|lu.map k).app<|wR y
 rw[←z.KG8 hx,←k.rank,Hom.rank,Hom.range,vc];exact Sub.dim_mono<|f.image_mono le_top
set_option maxHeartbeats 560000 in
lemma concert :(Hom.pi (λi=>z.ev (u i) x)).range.dim = z.base.unit*min (z.G.res x) (va (λi=>z.G.res (u i).mu)):=by
 rw[mul_min_of_nonneg _ _ z.unit_pos.le];apply vt
 · rw[←z.KG8 hx,←z.zOC lu h]
   exact le_min (Hom.rank_le_left _)<|Hom.rank_le_right _
 let j:=z.G.small_hFinite I
 rcases le_total x (hsum (λi=>(u i).mu)) with a|a
 ·exact(dcB ..).trans (z.sa lu h sep hx hx vF a)
 apply(dck ..).trans;rw[Scale.sum_res (X0P lu) (λi=>z.H8<|z.VB (h i).1)];refine z.sa lu h sep ⟨?_,a.trans hx.2⟩ hx a vF;exact X2b z.G lu
omit lu h sep in
set_option maxHeartbeats 720000 in
lemma zCB(hs:z.wv s)(ht:z.wv t)(apart:s.Apart t)(e:x=s.mu+t.mu):((z.ev s x).pair<|z.ev t x).Bijective:=by
 refine Hom.Injective.bijective ?_ (le_of_eq ?_)
 · rw[ddE]
   intro p eq;rw[Hom.pair_apply,El.ext_iff] at eq;simp only[El.fst_pair,El.snd_pair,El.fst_zero,El.snd_zero] at eq;obtain⟨u,k,j,l,r⟩:=X3J apart
   apply z.sb (u:=u) k
    (λi=>(j i).elim (λh=>h.symm ▸ hs) (λh=>h.symm ▸ ht))
    l hx (by rw[e,r])
   intro i
   rcases j i with h|h
   ·rw[h];exact eq.1
   ·rw[h];exact eq.2
 · rw[HX.Obj.dim_prod,z.KG8 hs.mu,z.KG8 ht.mu,z.KG8 hx,e,
    ddt (z.H8<|z.VB hs.1)<|z.H8<|z.VB ht.1,dch]
end Run
end
section

namespace Run
variable(z:Run)
open Filter HX.Obj
variable[R1][z.qr.OffBook]{s t:Slot}{x y:(nF ℝ)}{A:z.Col}[z.Starry][R2]
lemma OH:Frost.Wise z.cfg (X:=z.X) z.res where
 legal_X:=z.sheets.legal_X
 legal_r:=z.legal_res
 self hs:=z.ev_self<|z.x4 hs
 trans hs e p:=z.res_ev ((z.x4 hs).mono e) p (z.x4 hs).mu
 split hs h :=
  let k:=z.x4 hs
  z.zCB k.mu (k.mono (Frost.Wise.fore_le ..)) (k.mono (Frost.Wise.aft_le ..))
   h.apart h.sum
def Kf(p:Printing z.sheets):Printing z.sheets:={p with ev:=z.ev,br:=z.br,res:=z.res,rad:=z.OH.dial,legal_ev:=z.legal_ev,legal_br:=z.legal_br,legal_res:=z.legal_res,legal_rad:=z.OH.dial_legal}
abbrev xC(p:Printing z.sheets):=z.plates<|z.Kf p
variable(p:Printing z.sheets)(sec:SectionPage (z.plates p))
include sec
lemma qLF:SectionPage (z.xC p):=by
 cases sec
 constructor <;> assumption
lemma Jx(hs:z.wv s){B}(ok:z.cfg.Pass x y B):(z.ev s y).comp ((z.xC p).vx x y B) = (z.br s<|z.cfg.vert B).comp (z.ev s x):=by let:=z.qLF p sec;obtain⟨d,e⟩:=(z.xC p).vx_desc ok;rw[e];exact z.ev_vx hs ok d
lemma qoz:ColdPage (z.xC p) where
 ev_self hs:=z.ev_self<|z.x4 hs
 ev_pi_dim_mass hx lu h sep :=
  z.concert lu (λi=>z.x4<|h i) sep hx.strip
 br_one hs:=z.br_one<|z.x4 hs
 br_add hs a b:=z.br_add (z.x4 hs)
  (z.B6 z.v a) (z.B6 z.v b)<|z.B6 z.v<|a.add b
 br_mul hs a b:=z.br_mul (z.x4 hs)
  (z.B6 z.v a) (z.B6 z.v b)<|z.B6 z.v<|a.mul b
 br_full hs a f:=z.br_full (z.x4 hs) (z.B6 z.v a) f
 ev_vx hs ok:=z.Jx p sec (z.x4 hs) ok
 res_ev hs e hx:=z.res_ev (z.x4 hs) e hx.strip
 res_br hs e a:=z.res_br (z.x4 hs) e<|z.B6 z.v a
 rad_on hs:=z.OH.dial_on hs
 rad_rank_mass hs c:=z.OH.dial_rank hs _
  (λ _ e=>z.KG8 ((z.x4 hs).mono e).mu) c
 res_rad hs e:=z.OH.dial_res hs e
 rad_br {_ A} hs a:=z.OH.dial_map z.OH hs (λt=>z.br t A)
  (λ _ e=>z.res_br (z.x4 hs) e<|z.B6 z.v a)
lemma qoB:PlusPage (z.xC p) where
 plus_ev_self hs:=z.ev_self<|z.KAU hs
 plus_res hs e hx:=z.res_ev (z.KAU hs) e hx.strip
 plus_ev_one hs ok:=by
  have k:=z.KAU hs;simpa only[z.cfg.vert_one,z.br_one k,Hom.id_comp] using! z.Jx p sec k ok
end Run
end

namespace Run
variable(z:Run)
section
open Filter HX.Obj
variable[R1][z.qr.OffBook]{s t:Slot}{x y:(nF ℝ)}{A:z.Col}[z.Starry][R2]
abbrev UF(s:Slot)(x y:(nF ℝ))(A:z.Col):((HX.Obj.prod (z.V x)<|z.V y)).Sub :=((z.ev s x).prod<|z.ev s y).preimage (z.br s A).graph
lemma cV{a:(z.V x).El ⊤}{b:(z.V y).El ⊤}:((z.UF s x y A).contains<|a.pair b)↔z.br s A (z.ev s x a)=z.ev s y b:=by simp[UF]
section
variable(hs:z.wv s)(hx:z.cfg.Strip x)(hy:z.cfg.Strip y)(ha:z.K2 A)
include hs hx hy ha
lemma k5{a:(z.V x).El ⊤}{c:(z.V y).El ⊤}(play:∀ᶠ b:z.Bench in atTop,b.mark s c=b.tint s A (b.mark s a)):z.br s A (z.ev s x a)=z.ev s y c:=by
 apply z.qB hs
 filter_upwards [play,z.fB hs hx a,z.fB hs hy c,z.KP8 hs ha<|z.ev s x a]
  with b e x y t
 rw[t,x,y,e]
lemma zAU(le:s.mu<=y):z.ribbon s x y A=z.UF s x y A:=by
 refine sold_out (sample:=λ _=>True) trivial
   (λU all=>top_unique<|Sub.le_iff.mpr (λ _ _=>all _ trivial)) ?_ ?_
 ·exact λ _ m=>z.cV.mpr<|z.k5 hs hx hy ha<|z.Nm hs hx hy ha m
 · apply mask_fee _ (z.k9 hs hy le) _ (z.lR hs hx hy ha)
   apply Sub.ext;intro;rw[Sub.mem_vert,z.cV,Hom.mem_ker,dc8,dc8,eq_comm]
omit hs hx ha in
lemma qwd{w}(hs:z.wv s)(hw:z.cfg.Strip w)(le:y<=w):(z.UF s x y A).zone<=(z.UF s x w A).zone:=by
 let R:=z.UF s x y A
 have step{v:((HX.Obj.prod (z.V x)<|z.V y)).El ⊤} (m:((R).contains v)) :(((z.UF s x w A).zone).contains<|(z.note v.fst).pair<|z.note v.snd):=by
  rw[←z.qTV hy hw le v.snd, <-z.Aj,z.cV,z.Ad hy hw le hs, <-z.cV,El.eta];exact m
 rw[dd7];intro p m;have h:=step (v:=((HX.Obj.prod (z.V x)<|z.V y)).view p<|R.hi m)<|Sub.view_mem.mpr m;rw[←Pin.eta (z:=p)];exact h
lemma qWK(p:Printing z.sheets):(z.xC p).MM s x y A<=z.l7 s x (max y s.mu) A:=by have h:z.cfg.Strip (max y s.mu) :=⟨hy.1.trans (q8 ..),deG hy.2 hs.mu.2⟩;rw[←z.KQW hs hx h ha,z.zAU hs hx h ha (dbO ..)];exact z.qwd hy hs h (q8 ..)
end
section
local instance:(⊤ : Obs z.G).q.Small Quota:=inferInstanceAs<|wc z.G Quota
abbrev KW9(x:(nF ℝ)):=q0 (λ _:Quota=>z.V x)
omit [R2] [z.Starry] in
private lemma X0e(x:nF ℝ):lL (λ _:Quota=>z.V x) :=vD λJ _ _=>v2 _ J
def uS(c:Quote)(f:z.cfg.Cart):((HX.Obj.prod (z.KW9 c.x)<|z.V c.y)).Sub :=((HX.Obj.prod (z.KW9 c.x)<|z.V c.y)).hull<|z.wC c f
omit [R2] [z.Starry] in
lemma Gz(x y):((HX.Obj.prod (z.KW9 x)<|z.V y)).den=⊥ := by
 apply Hz _ rfl;exact Zone.pi_bot
omit [R2] in
lemma qj1(h:z.cfg.Strip x):(z.KW9 x).dim = z.G.res (hcard Quota)*(z.base.unit*z.G.res x):=by rw[KW9,HX.Obj.dim_pi (λ _:Quota=>z.V x)<|z.X0e x,q5,z.KG8 h]
variable(sale:z.M9){c:Quote}{f:z.cfg.Cart}
 (hc:z.cfg.Client c) (hf:z.cfg.Filled c f)
include sale hc hf
omit [R2] in
lemma Pa:(z.uS c f).zone=z.wC c f:=by
 obtain⟨x,y⟩:=hc.wide rfl;apply hull_eq (z.Gz ..)
 have h:(z.KW9 c.x).num=Zone.pi (λ _:Quota=>z.sheets.v c.x) :=HX.Obj.pi_num<|z.X0e c.x;refine(z.qma sale hc hf).trans (le_of_eq ?_)
 exact(congrArg₂ Zone.prod (h.trans (by rw[z.iI x.1]))<|z.iI y.1).symm
omit [R2] in
lemma qmj :(z.KW9 c.x).dim+(z.V c.y).dim-(z.X c.s).dim<=(z.uS c f).dim:=by
 obtain⟨x,y⟩:=hc.wide rfl
 rw[z.qj1 x.1.strip,z.KG8 y.1.strip,z.KG8 (z.x4 hc.live).mu,mul_left_comm, <-dch,←mul_sub,Sub.dim,z.Pa sale hc hf,z.Gz,Zone.dim_bot,sub_zero];exact z.ql9 sale hc hf
lemma qmk(a:(z.KW9 c.x).El ⊤)(b:(z.V c.y).El ⊤)(m:((z.uS c f).contains<|a.pair b))(i:Quota)(mute:∀j,j≠i->a.eval j=0):z.br c.s (f i) (z.ev c.s c.x<|a.eval i)=z.ev c.s c.y b:=by
  obtain⟨x,y⟩:=hc.wide rfl
  apply z.k5 (z.x4 hc.live) x.1.strip y.1.strip
    (z.B6 z.v<|(hf i).cheap hc y)
  induction a using El.ind with | view p h =>induction b using El.ind with | view q k =>
  rw[El.pair_view,Sub.view_mem,z.Pa sale hc hf] at m
  have e j (ne:j≠i):(p.pair q).fst.eval j=0:=by
    have t:=mute j ne;rw[El.eval_view] at t;rw[dc9];exact vW (z.note (x:=c.x)) t
  have r:=z.ql1 sale hc hf m i e;simp only[dc9,ddr] at r;simp only[El.eval_view];exact r
end
abbrev lane(x:(nF ℝ))(i:Quota):(hH (z.V x)<|z.KW9 x) :=Hom.single (λ _=>z.V x) i
def samples(a:(z.KW9 x).El ⊤):=∃(i:Quota), ∃p,a=z.lane x i p
local instance:(⊤ : Obs z.G).q.Small Quota:=inferInstanceAs<|wc z.G Quota
omit [z.Starry] [R2] in
lemma gen(U:(z.KW9 x).Sub)(h:∀a,z.samples a->((U).contains a)):U=⊤ := by
 apply top_unique;rw[Sub.le_iff];intro a _;have B:=z.X0e x;rw[←El.sum_single_eval a B];refine U.sum_mem (λi=>h _ ⟨i,a.eval i,rfl⟩) ?_;refine vD λJ i e=>?_
 have s:=(((wb (Hom.legal_single J) Quota).app (vd λ _=>inferInstanceAs<|wc z.G Quota)).app<|B J).app e
 have t:=((((wb (El.legal_eval J) Quota).app (vd λ _=>inferInstanceAs<|wc z.G Quota)).app<|B J).app<|wR a).app e;exact((wb (wb (Hom.legal_apply J)<|z.V x)<|z.KW9 x).app s).app t
variable(p:Printing z.sheets)
abbrev CL(c:Quote)(f:z.cfg.Cart):=(z.xC p).maskCols c.s c.x c.y f ⊥
lemma m1{c:Quote}{f:z.cfg.Cart}(i:Quota)(a:(z.V c.x).El ⊤)(b:(z.V c.y).El ⊤):((z.CL p c f).contains<|(z.lane c.x i a).pair b) ↔ z.br c.s (f i) (z.ev c.s c.x a)=z.ev c.s c.y b:=by
 rw[CL,Plates.maskCols,qh,Sub.mem_bot,Plates.emitCols,Hom.copair_apply,El.fst_pair,El.snd_pair,Hom.neg_apply,lane,Hom.copi_single,vS,neg_add_eq_zero];rfl
 ·exact z.X0e c.x
 · refine vD λJ i h=>?_
   have V:=v2 (z.xC p |>.X c.s) J
   exact((((wb (Hom.legal_comp J)<|z.V c.x).app V).app V).app<|(wb (z.legal_br J) c.s).app<|(vf f).map h).app (wR<|z.ev c.s c.x)
lemma zGt(c:Quote)(f:z.cfg.Cart):(z.CL p c f).vert=(z.ev c.s c.y).ker:=by apply Sub.ext;intro b;have e:=z.m1 p (c:=c) (f:=f) (z.H5 0) 0 b;rw[dc8,dc8,dc8] at e;rw[Sub.mem_vert,e,Hom.mem_ker,eq_comm]
variable(sale:z.M9)
include sale
lemma zAT{c:Quote}{f:z.cfg.Cart}(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):z.uS c f=z.CL p c f:=by
 obtain⟨_,y⟩:=hc.wide rfl
 refine sold_out (sample:=z.samples)
   ⟨z.H5 0,0,(dc8 _).symm⟩ z.gen ?_ ?_
 · rintro a b ⟨i,t,rfl⟩ m
   have h:=z.qmk sale hc hf _ _ m i
    (λj ne=>Hom.eval_single_of_ne ne<|z.X0e c.x)
   rw[lane,Hom.eval_single_self<|z.X0e c.x] at h;exact(z.m1 ..).mpr h
 · exact mask_fee _
    (z.k9 (z.x4 hc.live) y.1.strip<|hc.live.lt.le.trans y.2)
    (z.zGt p c f)<|z.qmj sale hc hf
lemma uw{c:Quote}{f:z.cfg.Cart}(hc:z.cfg.Client c)(hf:z.cfg.Filled c f):(z.CL p c f).zone=z.wC c f:=by rw[←z.zAT p sale hc hf,z.Pa sale hc hf]
end
variable[R1][R2][z.qr.OffBook]
section
variable[z.Starry](sale:z.M9)(p:Printing z.sheets)
include sale
lemma qoC:(z.xC p).Sale:=by
 intro c f hc hf
 have e:((z.xC p).X c.s).hull ⊥ = ⊥ := by
  apply db1;simp[HX.Obj.hull]
 rw[Plates.costCart,Plates.bill,e];change z.base.height (z.CL p c f).zone<=_;rw[z.uw p sale hc hf];exact z.qmb sale hc hf
lemma qpl(sec:SectionPage (z.plates p)):
  z.B7 (z.Kf p) where
 toSectionPage:=z.qLF p sec
 toColdPage:=z.qoz p sec
 toPlusPage:=z.qoB p sec
 sale:=z.qoC sale p
 ev_card hs hx:=z.Sa (z.lamp hs) hx.strip z.CJ
 br_card hs a:=z.Sa (z.x4 hs) hs.mu.strip<|z.B6 z.v a
 cart hc hf:=z.uw p sale hc hf
 guard_MM hs hx hy a:=z.qWK (z.x4 hs) hx.strip hy.strip (z.B6 z.v a) p
end
lemma qjh:z.Guard:=by rintro⟨h,_,p,j⟩ sale;exact⟨z.Kf p,z.qpl sale p j⟩
end OAI.NumberTheory.EllipticRank.Casting.Run
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ NumberField
section
open DeskTheory Spectrum
namespace Flyer.Released
variable[R1]{z:Scenery}{r:Shard}{p:z.kC r}
 {s:Stamp} {u w:ℝ} {a:z.Col}
set_option maxRecDepth 8800 in
lemma masked(h:(single z s u w a).Released p)(v:z.Seat r)(b:z.fgRings s):(Frost.dyeMask z.theater.P z.n (z.qAp s b) a).check p.desk.2 (λi=>(z.album (p.signal i) (.inl 0) v,z.album (p.signal i) (.inr 0) v)):=by
 have m:(Frost.crayon z.theater.P z.L z.n<|z.qAp s b).check
   p.desk.2 (λi=>(single z s u w a).flicker (p.signal i) v):=h.flicker v ⟨b⟩
 simp_rw [h.linear 0 (λ _ n=>da3 n)] at m
 exact m
end Flyer.Released
namespace Production.Panel
variable{P:Production}{S R:P.Shape}(F:P.Panel S)
 {p:Nat.Primes} {A:P.Port p} {x:P.Ore R}
 (D:P.Trial A x F.Seats)
abbrev Fr(g:R.Hom F.Sock):=(F.spool (.inl 0)).comp g
abbrev Dg(g:R.Hom F.Sock):=(F.spool (.inr 0)).comp g
abbrev Rd(f:R.Hom S)(t):=F.l5 x f t D.seat.1 D.seat.2
variable[R1]{s:Stamp}{u w:ℝ}{a:P.Col}
 {k:P.U} {g:R.Hom F.Sock}
 (pr:Projects x (F.lot k) g)
 (stamp:(Flyer.single P.toScenery s u w a).Print (P.item k).sku P.tix)
 (cover:P.Curtained) (l:s.b<=P.bar) (safe:P.Safe s D.c)
include pr stamp cover l safe
set_option maxRecDepth 8800 in
lemma post{d}(hd:Frost.qaR a d)(σ i):(D.c.room s).Posted D.ray D.w σ (λt =>d*F.Rd D (F.Dg g) t i - Track.act ((d:P.K)•a σ) (F.Rd D (F.Fr g) t) i):=by
 obtain⟨j,_,_,k,r⟩:=F.active pr stamp cover D.seat.1
 have h:=D.post l safe j (λb=>(Frost.zKO hd _).mp (k.masked D.seat.2 b) σ i);convert h using 1;funext t
 simp only[Rd,Fr,Dg,r,db9,Frost.twist,Pi.sub_apply,Pi.smul_apply];rw[nsmul_eq_mul]
end Production.Panel
end
open WPrism DeskTheory Spectrum
namespace Production.Panel
variable{P:Production}{S R:P.Shape}(F:P.Panel S)
 {p:Nat.Primes} {A:P.Port p} {x:P.Ore R}
 (D:P.Trial A x F.Seats)
variable[R1]{s:Stamp}{u w:ℝ}{a:P.Col}
 {k:P.U} {g:R.Hom F.Sock}
 (pr:Projects x (F.lot k) g)
 (stamp:(Flyer.single P.toScenery s u w a).Print (P.item k).sku P.tix)
 (cover:P.Curtained) (l:s.b<=P.bar) (safe:P.Safe s D.c)
include pr stamp cover l safe
lemma letter{r:A.Rod P.L P.L}(e:ℕ)(n:A.Note s r (λ _=>a))(pay:∀t∈(A.berth (I:=P.L) s ⟨0,0⟩ D.c),(↑(D.c.P.uu^e):D.c.P.F)•r D.c t∈(A.berth (I:=P.L) s ⟨0,0⟩ D.c)):(↑(D.c.P.uu^e):D.c.P.F) • (r D.c (F.wave D<|F.Fr g)-F.wave D (F.Dg g)) ∈ A.ghost s D.c⊔A.sea P.L D.c:=by
 have j:(A.berth (I:=P.L) s ⟨0,0⟩ D.c)=lanes P.L (D.c.room s).lat:=by simp only[Atlas.berth,Cabin.berth_zero];rfl
 obtain ⟨d,h⟩:=Frost.qy6 a;rw[uu_pow,← neg_sub _ (r D.c _),smul_neg];rw[j,uu_pow] at pay
 exact neg_mem<|(n D.c).duo (A.fits _ P.wf _) D.mem pay h.1.ne' h.2<|F.post D pr stamp cover l safe h
end Production.Panel
end
open RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
section

namespace Run
open Filter
variable[R1](z:Run)
def deep(p o):Filter (z.Dot p o) where
  sets:={U | ∃f,z.cfg.Dry f/\∀ᶠ ω in z.KQ6 p o,ω.cell∉f->ω∈U}
  univ_sets:=by obtain⟨f,h⟩:=z.cfg.dry_empty (p:=p);exact⟨f,h,by simp⟩
  sets_of_superset:=by
    rintro _ _ ⟨f,h,a⟩ l;exact⟨f,h,a.mono (λ _ m k=>l<|m k)⟩
  inter_sets:=by
    rintro _ _ ⟨f,h,a⟩ ⟨g,k,b⟩;obtain⟨u,d,e⟩:=h.union k;refine⟨u,d,?_⟩
    filter_upwards [a,b] with ω s t no
    rw[e,not_or] at no;exact⟨s no.1,t no.2⟩
lemma JI(p o):z.deep p o<=z.KQ6 p o:=by obtain⟨f,h⟩:=z.cfg.dry_empty (p:=p);exact λ _ m=>⟨f,h,Eventually.mono m (λ _ e _=>e)⟩
open Params NSA.Transfer NSA.ShelfModel Classical
section
variable{Γ:Type*}{C:R4 Γ}{P:Γ->Production}
private lemma X2B{p:R3}{r:Γ->Nat.Primes}{A:∀t,(x:Nat.Primes)->(P t).Port x}(h:Val C z.p P)(hp:Val C p r)(hm:Val C z.cfg.maps (a:=λt=>(x:Nat.Primes)->(P t).Port x) A):Val C (z.cfg.dust p) (λt=>(A t<|r t).g.err):=by
 have e:Val C (pH z.p) (λt=>(P t).toScenery):=wi<|w3 h;have k:Val C z.cfg.k (λt=>(P t).toStationField):=wi<|w3 e;have a:Val C z.cfg.n (λt=>(P t).n):=wi<|w3 e;have b:Val C z.cfg.bar (λt=>(P t).bar):=wi<|w3 e;apply vL
 ·exact v0 (v0 (v0 (w4 hp k) a) b) hm
 all_goals rfl
private lemma X2C{p:Prop}{q:Γ->Prop}(h:Pin21.Rel C p q):Val C (if p then (1:Hy ℝ) else 0) (a:=λ _=>ℝ) (λi=>if q i then 1 else 0):=by
 constructor;intro j s g
 by_cases k:p
 · rw[q9 k]
   apply rep_hy.mpr;refine(rep_hy.mp<|rep_std j (1:ℝ)).trans (GermKit.geq.mpr ?_);exact((h.get g).mp k).mono λi e=>(q9 e).symm
 · rw[da3 k]
   apply rep_hy.mpr;refine(rep_hy.mp<|rep_std j (0:ℝ)).trans (GermKit.geq.mpr ?_);exact((tr_not _ _<|h.get g).mp k).mono λi e=>(da3 e).symm
end
private abbrev X0m(p:R3)(s:Slot):=let D:=pT (pT pS z.p vM) p vM
 pT (pT D z.cfg.maps<|z.X14 (C:=D) vI) s vM
private abbrev X0b(p:R3)(s:Slot):=z.X0S (C:=z.X0m p s) (pR vJ) vJ vI
private def dark(p:R3)(s:Slot):z.cfg.Flag p :=(Image.mk _<|z.cfg.basinFlagTy<|z.X0b p s).pick (λt c=>¬ (t.1.1.1.2).Safe t.2 c)
def Safe{p:R3}(s:Slot)(c:z.cfg.Cell p):=pred (pT (z.X0m p s) c<|z.cfg.basinChip<|z.X0b p s) (λt=>(t.1.1.1.1.2).Safe t.1.2 t.2)
private lemma X1Z(p:R3)(s:Slot)(c:z.cfg.Cell p):c∉z.dark p s->z.Safe s c:=by
 let C:=pT (z.X0m p s) c<|z.cfg.basinChip<|z.X0b p s;refine(ask C _ (d:=?_)).use ?_
 · constructor
   exact impV (negV<|z.cfg.basinFlag (modelStepLand<|z.X0b p s) (wi<|modelStepLand selfModelB1) here)<|dde selfModelB1
 ·exact λ _=>not_not.mp
set_option maxRecDepth 5600 in
private lemma X2A(p:R3)(s:Slot):heval (z.cfg.cloud p) (z.cfg.shade<|z.dark p s) <= 2*z.trim+3*z.cfg.dust p:=by
 let C:=z.X0m p s;have h:=z.X0b p s;have v:Val C z.p (λt=>t.1.1.1.2):=pR vJ;have d:=z.X2B (C:=C) v vJ vI;have a:Val C z.trim (λt=>t.1.1.1.2.trim):=wi<|w3 v;refine(ask C _ (d:=?_)).use ?_
 · constructor
   apply leAt
   · apply evalAt (z.cfg.basinChip h)
     ·exact wi h
     intro c
     exact X2C<|z.cfg.basinFlag (modelStepLand h) (wi<|modelStepLand selfModelB1) here
   · exact mapV₂ (u:=λx y:ℝ=>x+y)
      (mapV₂ (u:=λx y:ℝ=>x*y) (vM (x:=(2:ℝ))) a)
      (mapV₂ (u:=λx y:ℝ=>x*y) (vM (x:=(3:ℝ))) d)
 · rintro⟨⟨⟨⟨_,P⟩,p⟩,j⟩,s⟩
   refine le_trans ((j p).measure.mono_on ?_)<|P.zs5 (j p) s;intro c _
   split_ifs <;> exact vF
lemma qr1[z.qr.OffBook](p o)(s:Slot):∀ᶠ ω in z.deep p o,z.Safe s ω.cell:=by
 let f:=z.dark p s;have r:=z.X1Z p s;have l:=z.X2A p s;refine⟨f,?_,Eventually.of_forall λω=>r ω.cell⟩;unfold Params.Dry
 have j:Ceiling.Tiny z.trim:=by
  rw[z.weather.2.2.2.1]
  exact z.JC.invTiny.of_bound (deK z.K5.1.le _)
   (pow_le_of_le_one z.K5.1.le z.K5.2 (by decide))
 have q:z.G.Tiny z.trim:=j.mono z.v.range.2;have h:=z.cfg.dustTiny p
 have m:z.G.Mod 3:=by
  convert (show z.G.Mod 2 from qb _).add z.G.mod_one using 1;norm_num
 apply(vz l).trans
 simpa only[mul_zero,add_zero] using
  (((daW q).mul_left<|qb _).add<|(daW h).mul_left m).le
open Params.Rod
variable{Γ:Type*}{C:R4 Γ}{t:Γ->InkHub}{I:Γ->Type}
 (w:Params) {p:R3} {r:w.Pen p} {s:Slot} {e:nF ℕ}
 {A:∀i,(InkChart<|t i).Rod (I i)<|I i} {S:Γ->Stamp} {E:Γ->ℕ}
 (hub:Model C (w.landSpace p).e t) (hi:Val C w.L (a:=λ _=>Type) I)
 (hs:Val C s S) (he:Val C e E)
 (hr:Val C r (a:=λi=>(InkChart<|t i).Rod (I i)<|I i) A)
include hub hi hs he hr
private lemma X2W :Pin21.Rel C (((w.stroke e).pen.comp r).Sends (w.plain s)<|w.plain s) (λi=>∀c:InkCell (t i), ∀x∈(InkChart<|t i).berth (I:=I i) (S i) ⟨0,0⟩ c,(↑(c.P.uu^(E i*c.beat)):c.P.F)•A i c x ∈ (InkChart<|t i).berth (I:=I i) (S i) ⟨0,0⟩ c):=by rw[← Rod.pull_iff];have b:=w.berthVal hub hi hs<|vM (x:=(⟨0,0⟩:Gauge));have d:=Wind.inkPen hub hi<|w.gustVal hub<|w.rhythmVal hub he;exact Rod.inkLE hub hi b<|Rod.inkValPull hub hi hi (Rod.inkValComp hub hi hi hi d hr) b
private lemma X2V{c:w.Cell p}{u v:w.yarn c}{k:∀i,InkCell<|t i}{U V:∀i,(k i).Vec<|I i}(hc:Val C c (a:=λi=>InkCell<|t i) k)(hu:Val C u (a:=λi=>(k i).Vec<|I i) U)(hv:Val C v (a:=λi=>(k i).Vec<|I i) V):Pin21.Rel C (Same ((w.stroke e).pen.pull (w.ghost s⊔w.sea)) (r.hit u) v) (λi=>(↑((k i).P.uu^(E i*(k i).beat)):(k i).P.F) • (A i (k i) (U i)-V i)∈(InkChart<|t i).ghost (S i) (k i)⊔(InkChart<|t i).sea (I i) (k i)):=by
 have d:=Wind.inkPen hub hi<|w.gustVal hub<|w.rhythmVal hub he;have m:=w.landSupVal hub hi (w.ghostVal hub hi hs)<|w.seaVal hub hi
 exact Rod.inkHolds hub hi hc (Rod.inkValPull hub hi hi d m)
  (Rod.inkValSub hub hi hc (Rod.inkValHit hub hi hi hr hc hu) hv)
end Run
end
section

namespace Run
section
variable[R1](z:Run){p:R3}
scoped instance:Mul (z.cfg.Pen p):=⟨Params.Rod.comp⟩
scoped instance:One (z.cfg.Pen p):=⟨.id⟩
end
section
open Bench NSA.Tiny NSA.Transfer NSA.ShelfModel Filter Params DeskTheory
variable[R1](z:Run){p:R3}{R:z.feed.sig.Wire}{x:z.Pool R}
private lemma X2n(D:z.jh p x):Val (z.xe D) (z.feed.Map R z.Sock) (λt=>t.1.1.2.Hom t.1.1.1.1.1.2.Sock):=by
 have h:=(show Val (z.xe D) z.p (λt=>t.1.1.1.1.1.1.1.2) from⟨λm=>m.1.1.1.1.1.1.1.2⟩);have F:=(show Val (z.xe D) z.feed.f _ from wi (w3 h))
 have U:=(show Val (z.xe D) z.Sock.val _ from wi (v0 (w4 h<|pR<|pR<|pR<|pR vJ)<|pR<|pR<|pR vJ));constructor;intro j t b
 refine zt (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)×Gems.Shape ρ.1.2.g)
  (s:=λi=>⟨⟨⟨(),(t i).1.1.1.1.1.1.1.2.frame⟩,(t i).1.1.2⟩,(t i).1.1.1.1.1.2.Sock⟩) ?_
 exact zm (zm (zm zk<|F.get b) b.1.1.2)<|U.get b
private lemma X3E(D:z.jh p x):Val (z.xe D) (z.cfg.rods p z.cfg.L z.cfg.L) (λt=>(t.1.1.1.2 t.1.1.1.1.2).Rod t.1.1.1.1.1.1.1.2.L t.1.1.1.1.1.1.1.2.L):=by have h:=(show Val (z.xe D) z.p (λt=>t.1.1.1.1.1.1.1.2) from⟨λm=>m.1.1.1.1.1.1.1.2⟩);have e:=(show Val (z.xe D) (pH z.p) _ from wi (w3 h));have i:=(show Val (z.xe D) z.cfg.L _ from vC (w3 e));have j:=z.X0S h (pR<|pR vJ)<|pR vJ;exact vC<|v0 (v0 j i) i
private abbrev X0Q(t:X08):=t.1.1.1.1.1.1.1.2
private abbrev X1p(t:X08):=t.1.1.1.1.1.2
private abbrev X3G(t:X08):=t.1.1.1.2 t.1.1.1.1.2
section
variable{Γ:Type _}{C:R4 Γ}{q:Γ->X08}
 (D:z.jh p x)
 (m:∀{j t},C.valid j t->(z.xe D).valid j (λi=>q<|t i))
 {s:Slot} {u w:nF ℝ} {a:z.Col} {K:z.Ticket} {r:z.cfg.Pen p}
 {e:nF ℕ} {g:z.Via R z.Sock}
 {S:Γ->Stamp} {U W:Γ->ℝ} {A:∀i,(X0Q<|q i).Col} {T:∀i,(X0Q<|q i).U}
 {B:∀i,(X3G<|q i).Rod (X0Q<|q i).L (X0Q<|q i).L} {E:Γ->ℕ}
 {G:∀i,(q i).1.1.2.Hom (X1p<|q i).Sock}
 (hs:Val C s S) (hu:Val C u U) (hw:Val C w W)
 (ha:Val C a (a:=λi=>(X0Q<|q i).Col) A)
 (hk:Val C K (a:=λi=>(X0Q<|q i).U) T)
 (hr:Val C r (a:=λi=>(X3G<|q i).Rod (X0Q<|q i).L (X0Q<|q i).L) B)
 (he:Val C e E)
 (hg:Val C g (a:=λi=>(q i).1.1.2.Hom (X1p<|q i).Sock) G)
include m hs hu hw ha hk hr he hg
set_option maxHeartbeats 880000 in
private lemma X2D[z.qr.OffBook](pr:z.Projects x (z.lot K) g)(h:(z.card s u w a).Print K)(n:z.cfg.Note s r (z.cfg.atPrime p a))(pay:((z.cfg.stroke (p:=p) e).pen.comp r).Sends (z.cfg.plain s) (z.cfg.plain s))(l:s.b<=z.bar)(safe:z.Safe s (z.cell D)):Same ((z.cfg.stroke e).pen.pull (z.cfg.ghost s⊔z.cfg.sea)) (r.hit<|z.wave D<|z.pull.comp g) (z.wave D<|z.push.comp g):=by
 obtain⟨j,t,o⟩:=C.ok;have P:Val C z.p (λi=>X0Q<|q i):=⟨λh=>(m h).1.1.1.1.1.1.1.2⟩;have Q:Val C p (λi=>(q i).1.1.1.1.2):=⟨λh=>(m h).1.1.1.1.2⟩
 have M:Val C z.cfg.maps (a:=λi=>(p:Nat.Primes)->(X0Q<|q i).Port p)
   (λi=>(q i).1.1.1.2):=⟨λh=>(m h).1.1.1.2⟩
 have W:=z.X0S P Q M;have f:=(show Val C (pH z.p) _ from wi (w3 P));have Z:Val C z.cfg.L (λi=>(X0Q<|q i).L):=vC<|w3 f;have k:Val C z.cfg.k (λi=>(X0Q<|q i).toStationField):=wi<|w3 f
 have hc:Val C (z.cell D) (a:=λi=>(X3G<|q i).Chip) (λi=>(q i).2.c) :=wi (s:=q) ⟨λh=>(z.xe D).sound<|m h⟩
 have ma:Val C (z.cfg.atPrime p a)
   (a:=λi=>Atlas.Msg (X0Q<|q i).toStationField (q i).1.1.1.1.2 (X0Q<|q i).L) (λi _=>A i) :=⟨λb=>rep_iconst (NF.rep_fin (k.get b)<|Q.get b) (dcR (NF.rep_Gal<|k.get b)<|NF.rep_mat (k.get b) (Z.get b)<|Z.get b)<|ha.get b⟩
 have N:=((z.cfg.noteVal W Z ⟨λ _=>inferInstance⟩ hs hr ma).get o).mp n;have Y:=((X2W z.cfg W Z hs he hr).get o).mp pay;have v:Val C z.bar (λi=>(X0Q<|q i).bar):=wi<|w3 f;have L:=((leAt (mapV (u:=Band.b)<|mapV (u:=Stamp.toBand) hs) v).get o).mp l;have U:=(V8x _ _ _ _<|zm (zm (zm (zm (zm zk<|P.get o)<|Q.get o)<|M.get o)<|hs.get o)<|hc.get o).mp safe;have b:=m o;have T:=P.get o;have S0:=b.1.1.1.1.1.1.2;have F0:=b.1.1.1.1.1.2;have H:=(show rR j z.feed.f _ from zr (zm zk T));have T0:=(show rR j z.Sock.val _ from zr (zm (zm (zm zk T) S0) F0));have K0:=(show rR j (z.lot K) _ from zr (zm (zm (zm (zm zk T) S0) F0)<|hk.get o));have B:=(qhb (z:=z) (R:=R) (S:=z.Sock) H b.1.1.2 T0 b.1.2 K0<|hg.get o).mp pr
 have J:=(show rR j (z.card s u w a) _ from zr (zm (zm (zm (zm (zm zk T)<|hs.get o)<|hu.get o)<|hw.get o)<|ha.get o));have c:=(V8x _ _ _ _<|zm (zm (zm zk T) J)<|hk.get o).mp h;have d:=(V8x _ _ _ _<|zm zk T).mp z.curtain
 have pt(f:z.LD R) {F:∀i,(q i).1.1.2.Hom (q i).1.1.1.1.1.1.2}
   (hf:Val C f (a:=λi=>(q i).1.1.2.Hom (q i).1.1.1.1.1.1.2) F) :Val C (z.wave D f) (a:=λi=>(q i).2.c.Vec (X0Q<|q i).L)
    (λi=>(X1p<|q i).wave (q i).2<|F i) :=wi<|v0 (s:=q) (e:=(z.xe D).e) ⟨λh=>(z.xe D).sound<|m h⟩ hf
 have M0:Val C z.feed.f (λi=>(X0Q<|q i).frame):=wi<|w3 P
 have V:Val C z.B0.val (a:=λi=>(X0Q<|q i).Shape)
   (λi=>(q i).1.1.1.1.1.1.2):=⟨λo=>(m o).1.1.1.1.1.1.2⟩
 have F1:Val C z.panel (a:=λi=>(X0Q<|q i).Panel (q i).1.1.1.1.1.1.2)
   (λi=>X1p<|q i):=⟨λo=>(m o).1.1.1.1.1.2⟩
 have T1:=(show Val C z.Sock.val _ from wi (v0 (w4 P V) F1));have O1:=(show Val C (0:z.Pod) _ from wi (w3 P))
 have X:=(show Val C (z.spool z.here) _ from wi (v0 (v0 (w4 P V) F1) (show Val C z.here _ from wi (w4 P O1))))
 have Y0:=(show Val C (z.spool z.there) _ from wi (v0 (v0 (w4 P V) F1) (show Val C z.there _ from wi (w4 P O1))))
 refine((X2V z.cfg W Z hs he hr hc (pt _ (F:=λi=>(X1p<|q i).Fr<|G i) ⟨λo=>qdj (t:=z.feed) (a:=R) (b:=z.Sock) (c:=z.B0) (M0.get o) (m o).1.1.2 (T1.get o) (V.get o) (X.get o)<|hg.get o⟩)<|pt _ (F:=λi=>(X1p<|q i).Dg<|G i) ⟨λo=>qdj (t:=z.feed) (a:=R) (b:=z.Sock) (c:=z.B0) (M0.get o) (m o).1.1.2 (T1.get o) (V.get o) (Y0.get o)<|hg.get o⟩).get o).mpr ?_
 filter_upwards [N,Y,L,U,B,c,d] with i n y l u pr h d
 exact(X1p<|q<|t i).letter (q<|t i).2 pr h d l u
  (E (t i)*(q<|t i).2.c.beat) n<|y _
end
universe gu gA gB gD gX
private lemma X2S{Γ:Type gu}{C:R4 Γ}{A:oI.{gA}}{B:oI.{gB}}{D:oI.{gD}}{X:oI.{gX}}{a:Γ->Type gA}{b:Γ->Type gB}{d:Γ->Type gD}{x:Γ->Type gX}(ta:Val C A a)(tb:Val C B b)(td:Val C D d)(tx:Val C X x){P:Prop}(u:A)(v:B)(w:D)(y:X)(h:∀{Δ:Type (max gu gA gB gD gX)} {E:R4 Δ} {f:Δ->Γ},(∀{j q},E.valid j q->C.valid j (λi=>f<|q i))-> ∀{U:∀i,a<|f i}{V:∀i,b<|f i}{W:∀i,d<|f i}{Y:∀i,x<|f i},Val E u (a:=λi=>a<|f i) U->Val E v (a:=λi=>b<|f i) V-> Val E w (a:=λi=>d<|f i) W->Val E y (a:=λi=>x<|f i) Y->P):P:=by
 let I:=pT (pT (pT (pT C u ta) v<|pR tb) w<|pR<|pR td) y<|pR<|pR<|pR tx
 exact h (E:=I) (f:=λt=>t.1.1.1.1) (λm=>m.1.1.1.1)
  (U:=λt=>t.1.1.1.2) (V:=λt=>t.1.1.2) (W:=λt=>t.1.2) (Y:=λt=>t.2)
  ⟨λm=>m.1.1.1.2⟩ ⟨λm=>m.1.1.2⟩ ⟨λm=>m.1.2⟩ ⟨λm=>m.2⟩
end
namespace yk
open Filter Bench
variable[R1]{z:Run}[z.qr.OffBook]
 {p:R3} {o:Obs z.G}
 {s:Slot} {u w:(nF ℝ)} {a:z.Col}
 (k:z.yk s u w a)
include k
lemma x8:z.Cued (z.lot<|z.Z6 s u w a) z.gq :=z.qIh (z.uI k.stamp k.left k.right k.player) k.code
variable(l:s.b<=z.bar)
 {r:z.cfg.Pen p} {e:(nF ℕ)}
 (n:z.cfg.Note s r (z.cfg.atPrime p a))
 (pay:((z.cfg.stroke (p:=p) e).pen*r).Sends (z.cfg.plain s) (z.cfg.plain s))
include l n pay
lemma letter{R:z.feed.sig.Wire}{x:z.Pool R}{g:z.Via R z.Sock}(pr:z.Projects x (z.lot<|z.Z6 s u w a) g)(D:z.jh p x)(safe:z.Safe s (z.cell D)):Same ((z.cfg.stroke e).pen.pull (z.cfg.ghost s⊔z.cfg.sea)) (r.hit<|z.wave D<|z.pull.comp g) (z.wave D<|z.push.comp g):=by
 let C:=z.xe D;have P:Val C z.p (λt=>X0Q t):=⟨λo=>o.1.1.1.1.1.1.1.2⟩;have h:Val C z.Tickets (λt=>(X0Q t).U):=vC<|w3 P;refine X2S (C:=C) (X0Z (z:=z) P) h (z.X3E D) (z.X2n D) a (z.Z6 s u w a) r g ?_;intro B F q b A T J G ha ht hr hg;refine X2S (C:=F) vM vM vM vM s u w e ?_;intro X Y v f S U W E hs hu hw he
 exact z.X2D (C:=Y) (q:=λi=>q<|v i) D (λm=>b<|f m)
  hs hu hw (A:=λi=>A<|v i) (T:=λi=>T<|v i) (B:=λi=>J<|v i) (G:=λi=>G<|v i)
  ⟨λm=>ha.get<|f m⟩ ⟨λm=>ht.get<|f m⟩ ⟨λm=>hr.get<|f m⟩ he ⟨λm=>hg.get<|f m⟩
  pr k.code n pay l safe
lemma beam[z.Starry](hp:z.cfg.Has p){i j:z.Bit o}(m:((z.base.red₂ p<|z.l7 s u w a).contains<|i.pair j)){Y:z.cfg.soil p}(wide:(z.cfg.stroke e).pen.pull (z.cfg.ghost s⊔z.cfg.sea)<=Y)(send:r.Sends z.cfg.sea Y)(low:z.cfg.sea<=Y):∀ᶠ ω in z.deep p o,Same Y (r.hit<|ω.color i) (ω.color j):=by
 rw[l7,(z.zGk k.stamp k.left k.right k.player).zoE] at m;obtain⟨_,h,t⟩:=db6.mp m;rw[both,des] at t;have v:=vW Pin.fst t;have q:=vW Pin.snd t;rw[dc9,dc9] at v;rw[ddr,ddr] at q;subst i;subst j;refine(z.qr1 p o s).mp ((z.mo k.x8 h ?_).filter_mono (z.JI ..));intro b g a
 filter_upwards [z.reading k.x8 h hp a<|k.Co a.projects,z.reading k.x8 h hp a<|k.zyq a.projects] with D x y safe
 exact(x.hit send).trans (((k.letter l n pay a.projects D safe).mono wide).trans<|y.symm.mono low)
end yk
section
open Filter
variable[R1](z:Run){p:R3}
section
variable{I:qx}[wg I](mi:z.G.Mod (z.cfg.multiple I))
 {R:z.feed.sig.Wire} (M:z.H.Zone R)
 (hot:z.cfg.Land p I->z.H.Zone R)
 (color:∀{o},z.H.Pin o R->∀ω:z.Dot p o,z.cfg.vec ω.cell I)
 (under:∀X,hot X<=M)
 (vol:∀X,z.cfg.sea<=X →
  (eG z.G.v (((hot X).dim/z.base.unit).val)<|z.cfg.vol z.cfg.sea (X⊓z.cfg.earth)))
 (IH:∀{o} {i:z.H.Pin o R},((M).contains i)->∀{X},z.cfg.sea<=X →
  (((hot X).contains i)↔∀ᶠ ω in z.KQ6 p o,(sH X<|color i ω)))
include mi under vol IH
private lemma mj(hp:z.cfg.Has p){o}{i:z.H.Pin o R}(m:((M).contains i)){X}(h:z.cfg.sea<=X):((hot X).contains i)↔∀ᶠ ω in z.deep p o,(sH X<|color i ω):=by
 refine⟨λe=>((IH m h).mp e).filter_mono (z.JI ..),?_⟩;rintro⟨f,d,j⟩;let Y:=z.cfg.widen X f;have l:X<=Y:=z.cfg.le_widen ..;have s:=h.trans l
 have r:hot X=hot Y:=by
  apply dbw
  · intro _ _ k
    have a:=under X k;exact(IH a s).mpr (((IH a h).mp k).mono (λ _ b=>b.mono l))
  · apply(div_le_div_iff_of_pos_right z.unit_pos).mp
    have b:(lE z.G.v (z.cfg.vol z.cfg.sea (Y⊓z.cfg.earth))<|z.cfg.vol z.cfg.sea (X⊓z.cfg.earth)):=z.cfg.dry_widen hp mi d X;exact dbI.mpr<|(vol Y s).le.trans<|b.trans (vol X h).symm.le
 rw[r,IH m s];exact j.mono (λ _=>z.cfg.holds_widen)
end
variable[z.qr.OffBook][z.Starry][R2]
 (g:Provisions z.p) (hp:z.cfg.Has p) {o:Obs z.G} {i j:z.Bit o}
include g hp
lemma Rb(m:((z.b3 p).contains i)){X:z.cfg.soil p}(h:z.cfg.sea<=X):((z.O4 X).contains i) ↔ ∀ᶠ ω in z.deep p o,(sH X<|ω.color i) :=z.mj z.cfg.modL _ z.O4 (λi ω=>ω.color i) z.nU (λ _=>z.nb g hp) (λn=>z.ms hp n) hp m h
lemma Q15(m:((z.b3 p).contains i))(n:((z.b3 p).contains j)){X:z.cfg.ground p}(h:z.cfg.sea<=X):((z.Q08 X).contains<|i.pair j) ↔ ∀ᶠ ω in z.deep p o,(sH X<|z.cfg.zip (ω.color i)<|ω.color j):=by
 have a:((z.b3 p).prod<|z.b3 p).contains (i.pair j):=by simp[m,n]
 have s:=z.mj z.cfg.modTwin _ z.Q08
  (λk ω=>z.cfg.zip (ω.color k.fst)<|ω.color k.snd) z.Q0c
  (λ _=>z.Q0b g hp) (by
   intro _ k mk Y l;obtain⟨x,y⟩:=Zone.mem_prod.mp mk
   simpa using z.Q1l hp x y l)
  hp a h
 simpa using s
end
open scoped EllipticRank.Casting.Run
open Filter Params
variable[R1](z:Run)[z.qr.OffBook][z.Starry]
 {t:Printing z.sheets} (col:z.B7 t)
 {p:R3} (hp:z.cfg.Has p) {s:Slot} {x:(nF ℝ)}
include col hp
lemma duplex{y a}{o}{i j:z.Bit o}(hs:z.cfg.Live s)(hx:z.cfg.Width x)(hy:z.cfg.Width y)(ha:z.cfg.CheapB a)(m:((z.base.red₂ p<|(z.plates t).MM s x y a).contains<|i.pair j)){r:z.cfg.Pen p}{e}(n:z.cfg.Note s r (z.cfg.atPrime p a))(pay:((z.cfg.stroke (p:=p) e).pen*r).Sends (z.cfg.plain s) (z.cfg.plain s)):∀ᶠ ω in z.deep p o,Same ((z.cfg.stroke e).pen.pull (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.cfg.stroke 8)<|z.cfg.plain s)) (r.hit<|ω.color i) (ω.color j):=by
 have h:=z.cfg.sea_plain hp hs;have b:=z.x4 hs
 have q:z.cfg.Strip (max y s.mu) :=⟨hy.strip.1.trans (q8 ..),deG hy.strip.2 b.mu.2⟩
 have k:z.yk s x (max y s.mu) a :=⟨b.1,z.j6 hx.strip,z.j6 q,z.B6 z.v ha⟩
 have l:s.b<=z.cfg.bar:=by
   have p:z.cfg.slotCap<=z.cfg.floorWide:=z.cfg.gaps_slotCap.2.2.scale_le
    (daS.trans z.cfg.gaps_floorWide.1)
   have m:z.cfg.d.Mod z.cfg.floorWide:=daT z.cfg.gaps_floorWide.2.2;have u:s.b<=z.cfg.slotCap:=hs.1;exact u.trans<|p.trans<|z.cfg.gaps_d.2.leftDrop m z.cfg.gaps.2.2.1
 refine k.beam l n pay hp (z.base.Q.red_mono _ (col.guard_MM hs hx hy ha) m) ?_ ?_ ?_
 ·exact Rod.pull_mono _<|sup_le (z.cfg.ghost_wind_berth ..) h
 · rw[← Rod.pull_iff,← Rod.mul_pull,Rod.pull_iff]
   exact((Wind.sends ..).mpr pay).on h
 · rw[Rod.pull_iff,←Rod.send_iff,Wind.send]
   exact(z.cfg.gust_le ..).trans h
end Run
end
section

open HX.Obj in
private lemma pair_zero(z:Chassis)(p){X Y:z.C.Obj}(f:(hH X Y)){o}{i:z.H.Pin o X.wire}(m:((z.red₂ p f.ker.zone).contains i)):((z.red₂ p f.graph.zone).contains<|i.pair 0):=by
 have l:f.ker.prod ⊥ <= f.graph:=by
  refine Sub.le_iff.mpr (λx h => ?_);rw[Sub.mem_prod,Hom.mem_ker,Sub.mem_bot] at h;exact Hom.mem_graph.mpr<|h.1.trans h.2.symm
 apply z.Q.red_mono p (show f.ker.zone.prod (⊥ : Y.Sub).zone<=_ from Sub.zone_le.mpr l);rw[QBar.red_prod];simp[m]
open Params in
private lemma calm[R1](z:Params)(p):(z.stroke (p:=p) 0).pen=1:=by rw[← Wind.pen_one];congr 1;have h:=z.stroke_add (p:=p) 0 0;simpa using h.symm
namespace Run
open scoped EllipticRank.Casting.Run
open Filter Params
variable[R1](z:Run)[z.qr.OffBook][z.Starry]
 {t:Printing z.sheets} (col:z.B7 t)
 {p:R3} (hp:z.cfg.Has p) {s:Slot} {x:(nF ℝ)}
include col hp
lemma monochrome[R2](g:Provisions z.p)(hs:z.cfg.Live s\/z.cfg.Extra s)(hx:z.cfg.Width x):z.base.red₂ p ((z.plates t).ev s x).ker.zone <= z.O4 (p:=p) (z.cfg.ghost s⊔z.cfg.sea):=by
 intro o i m;have r:=pair_zero z.base p _ m;rw[col.ev_card hs hx] at r
 have y:((z.base.red₂ p<|z.sheets.v x).contains i) :=z.base.Q.red_mono p ((z.plates t).ev s x).ker.hi m;rw[z.A6 hx.strip] at y;let Y:=z.cfg.ghost (p:=p) s⊔z.cfg.sea;have j:z.cfg.sea<=Y:=le_sup_right;have h:=z.j6 hx.strip;apply(z.Rb g hp (z.oZ p h y) j).mpr;have b:=z.lamp hs
 have k:z.yk s x s.mu 1 :=⟨b.1,h,z.j6 b.mu,z.CJ⟩
 have l:s.b<=z.cfg.bar:=by
  have p:z.cfg.slotCap<=z.cfg.floorWide:=z.cfg.gaps_slotCap.2.2.scale_le
   (daS.trans z.cfg.gaps_floorWide.1)
  have m:z.cfg.d.Mod z.cfg.floorWide:=daT z.cfg.gaps_floorWide.2.2;have q:s.b<=z.cfg.slotCap:=hs.elim (λt=>t.1) (λt=>t.2.2);exact q.trans<|p.trans<|z.cfg.gaps_d.2.leftDrop m z.cfg.gaps.2.2.1
 have n:z.cfg.Note s 1 (z.cfg.atPrime p 1):=by
  rw[z.cfg.atPrime_one p];exact z.cfg.note_one _
 have w:∀ᶠ ω in z.deep p o,(sH Y<|ω.color 0) :=(z.Rb g hp (Zone.zero_mem _) j).mp<|Zone.zero_mem _
 have u:=k.beam (e:=0) l n (by
  rw[calm]
  exact Rod.Sends.mul (Rod.sends_one.mpr vF)<|Rod.sends_one.mpr vF) hp r (by rw[calm,Rod.one_pull]) (Rod.sends_one.mpr j) j
 filter_upwards [u,w] with ω v a
 rw[Rod.one_hit] at v;exact v.holds.mpr a
end Run
end

namespace Run
variable[R1](z:Run)[z.qr.OffBook]
abbrev VN:Buoyant z.base where
 master:=z.b3
 hot:=z.O4
 hotPair:=z.Q08
 legal_master:=z.qOX
 legal_hot:=z.qPW
 legal_hotPair:=z.Q1N
 germ:=z.deep
variable[R2]
lemma fair[z.Starry](g:Provisions z.p)
  {t:Printing z.sheets} (col:z.B7 t) :
  Fair (z.zF t z.VN) where
 toSectionPage:=col.toSectionPage
 toColdPage:=col.toColdPage
 toPlusPage:=col.toPlusPage
 sharp_eq:=rfl
 space:=rfl
 unit_pos:=z.unit_pos
 dim_strip hx:=Eq.trans (vW Zone.dim<|z.A6 hx)<|z.dims<|z.j6 hx
 under hx _:=by
  exact Eq.trans_le (vW (z.base.red₂ _)<|z.A6 hx)
   (z.oZ _<|z.j6 hx)
 hot_le:=z.nU
 hotPair_le:=z.Q0c
 dim_hot:=z.nb g
 dim_hotPair:=z.Q0b g
 hot_sea:=z.zlu
 hot_earth:=z.zlr g
 color_iff hp _ low m:=z.Rb g hp m low
 pair_color_iff hp _ low m n:=z.Q15 g hp m n low
 color_add hp m n:=(z.Ro hp m n).filter_mono (z.JI ..)
 hot_roll hp k _ low m:=z.zlt hp k low m
 clears {p x j} hp hx hj l:=by
  change z.base.red₂ p (z.sheets.v x)⊓z.O4 (z.cfg.crates (p:=p) j)=⊥;rw[z.A6 hx];exact z.clears hp (z.j6 hx) hj l
 color_track hp ok m _:=(z.zBo hp m ok).filter_mono (z.JI ..)
 color_prune hp l m f:=by
  obtain⟨j,u,h⟩:=z.zBk hp l m f;exact⟨j,u,h.filter_mono (z.JI ..)⟩
 monochrome hp hs hx:=z.monochrome col hp g hs hx
 duplex hp hs hx hy ha m _ _ n pay:=z.duplex col hp hs hx hy ha m n pay
end OAI.NumberTheory.EllipticRank.Casting.Run
end
