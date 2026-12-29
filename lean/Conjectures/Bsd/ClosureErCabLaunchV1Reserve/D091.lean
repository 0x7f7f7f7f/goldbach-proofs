import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D090
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
open DeskTheory
namespace Production.Panel
variable {P:Production} {S:P.Shape} (F:P.Panel S)
 {B:P.Shape} (x:P.Ore B)
variable [PrismAPI] [Spectrum.WAPI] [Laws P.theater.P]
 {I:Type} [Fintype I] {s:I→Stamp} {u:ℝ} {x}
set_option synthInstance.maxSize 2048 in
lemma washed_out (r:P.Reach s u) (cover:P.Curtained)
  {d:P.Row x} {f:B.Hom S}
  (h:F.Tight x (P.n*(u-P.fold)) f)
  (w: ∀i,F.dye x f∈ F.wash d (s i)):
  P.tOh x d f≤Nat.card F.T*(1/(P.n:ℝ)):=by
 rw [tOh,div_le_iff₀ (P.stage.E_pos _),mul_assoc,←Gate.FSum.const]
 rw [show P.hear x f= F.record∘F.voiced x f from funext fun _=>(F.voiced_record ..).symm]
 apply (d.ctx.ent_comp_le _ _).trans
 apply (subadd d.ctx _).trans
 apply FSum.le
 intro j
 rw [←div_le_iff₀ (P.stage.E_pos _)]
 exact r.quiet cover.height (fun i=>(P.shade_sing ..).mp (w i j)) (fun a=>h a j)
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField WPrism DeskTheory DeskTheory.Proof Gate Gems FQ
local instance landLE113 {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas k₀ p n b} {I:Type}:LE (A.Land I):=
 inferInstanceAs (LE (∀c:A.Chip,c.P.Rack I))
local instance landMin113 {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas k₀ p n b} {I:Type}:Min (A.Land I):=
 inferInstanceAs (Min (∀c:A.Chip,c.P.Rack I))
namespace Production
variable (P:Production) {p:Nat.Primes}
abbrev laneFactor (I:Type):ℝ:=Nat.card I/(Nat.card P.L:ℝ)
def tonnage (A:P.Port p) {I} (X Y:A.Land I):ℝ:=
 (∑v,wt P.K*A.fee X Y v)/P.rent
lemma dial_add (a b:FinEmb P.K p→ℝ):
  P.dialFee p (fun v=>a v+b v)=P.dialFee p a+P.dialFee p b:=by
 simp only [dialFee,mul_add,Finset.sum_add_distrib,add_div]
lemma dialScan (x:ℝ):
  P.dialFee p (fun _=>P.scanTime*x)=2*P.bar*(x/P.entryUnit):=by
 unfold dialFee Scenery.scanTime entryUnit Stage.Z
 rw [←Finset.sum_mul,Atlas.wt_total,one_mul]
 have n:(P.n:ℝ)≠0:=P.stage.n_pos.ne'
 change _/(_*(P.n:ℝ))=_
 field_simp
namespace Panel
variable {P} {S:P.Shape} (F:P.Panel S)
abbrev Seats:=F.T×P.Seat P.shard
abbrev count:ℝ:=Nat.card F.T
def stops:P.Stops F.Seats:=fun i=>P.aperture i.2
lemma stopMass:P.stopMass F.stops= F.count*P.audience P.shard:=by
 rw [Scenery.stopMass,FSum.prod]
 simp only [stops,FSum.const]
 rfl
lemma taper (I):
  P.taper F.stops I/P.entryUnit= F.count*P.laneFactor I/P.n:=by
 rw [entryUnit, ←P.audience_par,Scenery.par, ←P.rows,Scenery.taper,stopMass]
 simp only [Scenery.Rows,Nat.card_prod,Nat.cast_mul,laneFactor]
 have a:=(P.audience_pos P.shard).ne'
 have k:(Nat.card (Arch P.K):ℝ)≠0:=by
  rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card]
  exact_mod_cast Module.finrank_pos.ne'
 field_simp
lemma dial_charge (A:P.Port p) {I} (X Y:A.Land I):
  P.dialFee p (fun v=>P.stopMass F.stops*P.charge A X Y v)=
   F.count*P.tonnage A X Y:=by
 unfold dialFee
 simp_rw [mul_left_comm (wt P.K) (P.stopMass F.stops)]
 rw [←Finset.mul_sum, ←P.audience_rent,tonnage,stopMass]
 change (_*_*(∑v,wt P.K*A.fee X Y v))/_=_
 rw [mul_assoc F.count,mul_div_assoc,mul_div_mul_left _ _ (P.audience_pos _).ne']
variable {R:P.Shape} {r:Voice R} {I:Type} [Finite I]
lemma weighing [Spectrum.WAPI] [Laws P.theater.P] (E:Estate P.desk)
   {w} (hw:0≤w) {x:P.Ore R} {f:P.BandRead F.Seats I r}
   (h:P.Focus F.stops w (P.floor x) (P.broadcast x f))
   (hp:p∈P.primes) {A:P.Port p} {X:A.Land I} (hX:A.sea I≤X):
   P.fee x p (P.siren A f X)≤
     F.count*P.tonnage A X (A.earth I)+
      2*P.bar*(8*(F.count*P.laneFactor I/P.n))∧
   P.fee x p (P.siren A f (A.sea I))≤
     P.fee x p (P.siren A f X)+
      F.count*P.tonnage A (A.sea I) (X⊓A.earth I)+
      2*P.bar*((w+8)*(F.count*P.laneFactor I/P.n)-P.heardEnt x LinearMap.id):=by
 have:Flow.Laws P.script.P.flow:=DeskTheory.Proof.Kit.flow_laws P.script.kit
 have en:P.heardEnt x LinearMap.id=
     (P.floor x).ent (P.broadcast x f)/P.entryUnit:=by
   rw [heardEnt,Flow.Ctx.ent_inj _ h.inj,Flow.Ctx.ent_inj]
   exact P.call_injective x
 rw [P.siren_fee _ _ _ hp,P.siren_fee _ _ _ hp]
 have u:=sounding _ E hw h hX
 constructor
 · apply (P.dial_mono fun v=>(u v).1).trans_eq
   rw [P.dial_add,F.dial_charge,P.dialScan,mul_div_assoc 8,F.taper]
 · apply (P.dial_mono fun v=>(u v).2).trans_eq
   rw [P.dial_add,P.dial_add,F.dial_charge,P.dialScan,sub_div,mul_div_assoc,F.taper,en]
   rfl
end Panel
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
open Virtual Chip Filter Theater Sheet
variable {K P α:Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v:K →+* P}
variable {W:World S v α} {T:Theater S v α}
variable {N:Lens J}
open Topology
lemma earn_literal (good:J.Good) (fit:J.Fits L) (e:Hydro T.E)
  {ts} (g:Valid T.c ts) (finite: ⊥ <T.cost 0)
  {f:I→α→P} (held: ∀i,T.c.Holds (S.core 0) (f i))
  (unit: ∀i k, ‖f i k‖ ≤1)
  (q p:ℝ) (eq:T.endpoint ts (Ask J L f)=q) (ep:T.endpoint ts (Full L f)= p):
  p+J.credit≤q+L.cap:=by
 let pay δ:=p+4*F.payoff J.R J.q (fun i=>J.h i/4- δ)
 have cont:Continuous pay:=by unfold pay Fleet.payoff;fun_prop
 have atZero:pay 0= p+J.credit:=by
  unfold pay Stencil.credit Fleet.payoff
  rw [Finset.mul_sum]
  exact congrArg (p+·) (Finset.sum_congr rfl (fun _ _=>by ring))
 rw [←atZero]
 refine le_of_tendsto ((cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) ?_
 filter_upwards [self_mem_nhdsWithin,
  eventually_all.mpr (fun i=>mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0<J.h i/4 by linarith only [good.high i])))] with δ dp gt
 obtain ⟨N,⟨r⟩,⟨a⟩⟩:=Lens.refine_score good fit dp
 obtain ⟨_,_,rig⟩:=Reel.exist_rig e g finite held unit q p eq ep r
 exact rig.settle a good fit (fun i=>sub_nonneg.mpr (gt i).le)
theorem pool_bank [NumberField K] {B:Config.Costs S K}
  {p:Nat.Primes} {w:FinEmb K p} (O:Pool B w)
  (h: ∀i,Hydro (O.eng i)):Bank O.arena:=by
 refine ⟨?_⟩
 intro C F I G _ J L good fit α _ _ c ts g f held unit
 change O.price c _+_≤O.price c _+_
 unfold Pool.price
 rw [←O.E.const J.credit,←O.E.const L.cap,←O.E.add,←O.E.add]
 have a:=O.info (ask_valid J L held g)
 have b:=O.info (full_valid L held g)
 refine O.E.mono (b.1.add (.const _)) (a.1.add (.const _)) (fun i=> ?_)
 let T:Theater S w α:=⟨c,g.config.good,O.eng i⟩
 obtain ⟨_,eq,_⟩:=O.agree c g.config
 exact earn_literal (T:=T) good fit (h i) g
  ((EReal.bot_lt_coe _).trans_eq (eq i).symm) held unit _ _ (a.2 i) (b.2 i)
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Warm
variable (p:Rep S) (i:State S) (σ:Arch K) (M:Mesh) {z:Sensor K α}
lemma cross {X Y:Type} [Finite X] [Finite Y]
   {L:Layout S.Site X} {N:Layout S.Site Y} {f:X→α→ℂ} {g:Y→α→ℂ} {c:ℝ}
   (h:Y ↪ X) (hl:N.Local L h)
   (u:Y→ℂ) (hp:(L.prod N).Pure (fun p=>u p.2)) (hn: ∀y, ‖u y‖ ≤1)
   (hg: ∀y x,glow (c*i.t)*g y x=u y*f (h y) x):
   post (mk i) N g+coin c≤ post (mk i) L f:=by
 have e:(mk i).q.val (.subsingle S.Site Unit) (fun _=>glow (c*i.t))=c:=by
   rw [QPrice.val_const,log_glow,mul_div_cancel_right₀ _ (pos i).ne']
 calc
   _= post (mk i) N (fun y x=>glow (c*i.t)*g y x):=by
     rw [add_comm, ←post_eq_coin _ e,post_add]
     exact post_eq (Equiv.punitProd _) (fun _ _ _ h=>h.2) (fun _=>rfl)
   _≤_:= ?_
 let:=Fintype.ofFinite X
 refine post_forward _ ((Layout.pure_eq (L.local_fst N) (hl.comp (L.local_snd N))).mul hp) ?_ ?_ ?_
 · intro p
   split
   · rw [one_mul];exact hn _
   · simp
 · simp
   grind
 · intro y
   ext;simp [hg,ite_smul,ite_apply]
def weightCell (x:ℂ) (b:Band) (s:ℝ) (j k:ℕ):=
 cell x j k*glow (-s*(b.a*j+b.b*k))
lemma prod_weightCell (x:Fin n→ℂ) (b:Band) (s:ℝ) (j k:Fin n→ℕ):
  ∏l,weightCell (x l) b s (j l) (k l)=
   brick x j k*glow (-s*(b.a*weight j+b.b*weight k)):=by
 simp only [brick,weightCell,glow,weight,Finset.prod_mul_distrib,
  ←Complex.ofReal_prod, ←Real.exp_sum, ←Finset.mul_sum,Finset.sum_add_distrib]
def dart (z:Sensor K α) (r:ℝ):=
 beam (mk i) (S.core z.plus) (S.core z.minus) (fun x (j k:Seat r i.t)=>
  weightCell (σ (z.read x)) z.band z.size j.val k.val)
def ward {m:ℝ} (s:ℝ) (j:Batch n m):=
 glow (s*(weight j.val-m))
lemma ward_bound {m s:ℝ} (hm:0≤ m) (hs:0≤ s) (j:Batch n m):
  ‖ward s j‖ ≤1:=by
 rw [ward,norm_glow,Real.exp_le_one_iff]
 exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (batch_le j hm))
lemma packet_dart (hz:0≤z.size) {o:Pick n} {r:ℝ}
   (hp:cutP (M.step z) o≤r) (hm:cutM (M.step z) o≤r):
   Pay (packet (mk i) σ M i.t z o) (-(units o*ideal i.t z))
    (repeatBy (Fin n) (dart i σ z r)):=by
 have ht:=(pos i).le
 have a:=mul_nonneg (cutP_nn (M.step_pos z).le o) ht
 have b:=mul_nonneg (cutM_nn (M.step_pos z).le o) ht
 rw [Pay, ←coin_move,packet,wave,add_assoc,←map_add,debit_eq,neg_add_rev,add_assoc,neg_add_cancel,add_zero]
 simp only [dart,beam,repeatBy_apply,pre_post,post_sum]
 refine cross i (((readBatch ((max_eq_right a).le.trans (mul_le_mul_of_nonneg_right hp ht))).prodMap
    (readBatch ((max_eq_right b).le.trans (mul_le_mul_of_nonneg_right hm ht)))).trans
     (Equiv.arrowProdEquivProdArrow ..).symm.toEmbedding)
   ?_ (fun y=>ward (z.size*z.band.a) y.1*ward (z.size*z.band.b) y.2) ?_ ?_ ?_
 · intro _ _ _ h l
   exact ⟨fun e=>by simp;rw [h.1 e],fun e=>by simp;rw [h.2 e]⟩
 · exact Layout.Pure.mul (Layout.At.pure (fun _ _ h=>by rw [h.2.1 rfl]))
    (Layout.At.pure (fun _ _ h=>by rw [h.2.2 rfl]))
 · intro y
   rw [norm_mul]
   exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (ward_bound a (mul_nonneg hz z.band.pos.le) _) (norm_nonneg _)
    (ward_bound b (mul_nonneg hz z.band.pos'.le) _)
 · intro y x
   rw [Finset.prod_apply]
   let f:=(fun a=>σ (z.read a))∘x
   change _*brick f _ _=_* ∏l,weightCell (f l) z.band z.size (y.1.val l) (y.2.val l)
   rw [prod_weightCell,ward,ward,glow_mul,mul_comm,mul_left_comm (glow _) (brick ..),glow_mul]
   congr 2
   unfold tick
   ring
def rebate (t:ℝ) (z:Sensor K α) (r:ℝ):=
 if r=0 then (0:ℝ) else ideal t z
def load (z:Sensor K α) (r:ℝ):=
 dart i σ z r+coin (-rebate i.t z r)
def radius (M:Mesh) (z:Sensor K α) (o:Pick n):=
 M.step z*units o
lemma radius_nn (z:Sensor K α) (o:Pick n):0≤radius M z o:=by
 exact mul_nonneg (M.step_pos z).le (by cases o<;> simp [units])
lemma packet_load (hz:0≤z.size) (hn:0<n) (o:Pick n):
   packet (mk i) σ M i.t z o≤repeatBy (Fin n) (load i σ z (radius M z o)):=by
 have h:=M.step_pos z
 rw [load,map_add,repeatBy_coin,Fintype.card_fin]
 refine (packet_dart i σ M hz ?_ ?_).budget ?_
 · cases o
   · simp [radius,units,cutP]
   · exact cutP_le h.le _
 · cases o
   · simp [radius,units,cutM]
   · exact cutM_le h.le _
 · cases o<;> simp [rebate,radius,units,h.ne',hn.ne']
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow LEX LEX.Env Filter
variable {E:LEX.Env}
private lemma rows (s:List E.Row) (κ:Clock) (h: ∀i< s.length,κ i=0):
  (tapsAt s κ).stamp 0= tapsAt s κ∧feesAt s κ=0:=by
 induction s generalizing κ with
 | nil=>exact ⟨rfl,rfl⟩
 | cons r s ih=>
  specialize ih κ.rest fun i l=>h (i+1) (by simpa using! l)
  rw [tapsAt,feesAt,show κ.now=0 from h 0 (by simp),Test.add_stamp,ih.1,ih.2]
  simp
private lemma stamp (c:E.Chart) (A T:Exact E.Ω):
  c.q none 0 (T+A.stamp 0)≤c.q none 0 T:=by
 induction A using Test.induction with
 | zero=>simp
 | step r S ih=>
  rw [add_comm _ S,Test.add_stamp,←add_assoc]
  apply le_trans _ ih
  rcases r with ⟨d,(_|⟨⟨⟩⟩),f⟩
  simpa using! c.cap none 0 f (T+S.stamp 0) le_rfl
set_option maxHeartbeats 480000 in
lemma recede {α:Type} {f:E.Ω→α} {b:ℝ}
  (q: ∀ᶠ c in E.charts, ∃z:ℝ,c.inc none 0 z (LEX.Env.tap (E:=E) f 1)≤b)
  {τ:E.Trace} {X:Exact E.Ω}
  (g:τ.Good X) (h:τ.Live X f):
  τ.H X f≤b:=by
 let T:=X.stamp 0+LEX.Env.tap (E:=E) f 1
 have m:τ.Good T:=g.read h 1
 obtain ⟨c,⟨z,u⟩,lim,base⟩:=(q.and (m.cold.limit.and m.cold.base)).exists
 let κ:Clock:=fun i=>if i= τ.rows.length+1 then z else 0
 have step:τ.bill c none T κ≤b:=by
  obtain ⟨a,d⟩:=rows τ.rows κ (fun _ l=>ite_eq_right (by omega))
  unfold Trace.bill
  erw [Trace.fee,Trace.credit,show τ.w κ=0 from ite_eq_right (by omega),
    show τ.z κ=z from ite_eq_left rfl,d,zero_mul,zero_add,sub_zero,add_zero]
  apply le_trans _ u
  simp only [Chart.inc,T,mul_zero,neg_zero,Trace.frozen]
  have v:=stamp c (tapsAt τ.rows κ+X) (c.lead 0 z+LEX.Env.tap (E:=E) f 1)
  rw [Test.add_stamp,a] at v
  refine sub_le_sub ?_ le_rfl
  let F:=LEX.Env.tap (E:=E) f 1
  let L:=widen (J:=plain) (c.lead 0 z)
  let R:=widen (J:=plain) (tapsAt τ.rows κ)
  change c.q none 0 (L+(R+(X.stamp 0+F)):Exact E.Ω)≤
    c.q none 0 (L+F:Exact E.Ω)
  unfold L R F
  simp only [Test.widen_plain]
  simpa only [add_assoc,add_comm,add_left_comm] using v
 suffices τ.q none T≤0+b by simpa using! this
 apply le_of_tendsto_of_tendsto lim ((base.comp (τ.far_sub κ)).add_const b)
 refine .of_forall fun y=> ?_
 have k:(T.stamp 0).Stitch T T:=by simpa using! T.stitch_dil 0 1
 exact (sub_add_cancel y κ ▸ τ.bill_stitch c none k (y-κ) κ).trans (add_le_add le_rfl step)
variable {c:E.Chart} {z:ℝ}
private lemma recede_spot (g:c.Sound) (hz:0≤z)
  (T:Exact E.Ω) (s:Finset E.Spot) (m:s⊆c):
  c.q none 0 (T+ ∑p∈ s,p.lead 0 z)≤c.q none 0 T+ ∑p∈ s,p.tax 0 z:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert p s n ih=>
  have hp:p∈c:=m (by simp)
  let X:=T+ ∑a∈ s,a.lead 0 z
  rw [Finset.sum_insert n,Finset.sum_insert n,
   (add_comm) (p.lead ..),add_comm (p.tax ..),←add_assoc,←add_assoc]
  refine le_trans ?_ (add_le_add (ih ((Finset.subset_insert ..).trans m)) le_rfl)
  change c.q none 0 (X+p.lead 0 z)≤c.q none 0 X+p.tax 0 z
  cases p with
  | root r=>simpa [Spot.lead,Spot.tax] using! c.cap none 0 r.sym X le_rfl
  | key a=>
   obtain ⟨l,u⟩:=g a hp
   have cap:c.e a.res≤a.e:=
    mul_le_mul_of_nonneg_right (l.capacity c u hp) (div_pos E.D_pos E.Z_pos).le
   apply (c.cap none 0 a.res X hz).trans
   simpa [Spot.tax] using! mul_le_mul_of_nonneg_left cap hz
set_option maxHeartbeats 480000 in
lemma recede_key {α:Type} {f:E.Ω→α} {b:ℝ}
  (q: ∀ᶠ c in E.charts, ∃a:E.Key,Spot.key a∈c∧ ∃z:ℝ,0≤z∧
    c.ctx.Q none 0 (Test.exact 1 (f∘c.emb)+Test.exact z (a.res∘c.emb))≤
     b+z*(E.pad a.kind).reel.e)
  {τ:E.Trace} {X:Exact E.Ω}
  (g:τ.Good X) (h:τ.Live X f):
  τ.H X f≤b*(E.D/E.Z):=by
 classical
 refine recede ?_ g h
 filter_upwards [q,eventually_sound] with c hc m
 obtain ⟨a,n,z,hz,j⟩:=hc
 have cost:c.q none 0 (LEX.Env.tap (E:=E) f 1+LEX.Env.tap (E:=E) a.res z)≤
    b*(E.D/E.Z)+(Spot.key a).tax 0 z:=by
  unfold Chart.q
  erw [mul_zero, ←Test.pull_dil]
  have e:=Kit.cold_scale c.ctx 0 ((LEX.Env.tap (E:=E) f 1+LEX.Env.tap (E:=E) a.res z).pull c.emb) E.D_pos.le
  rw [smul_zero] at e
  rw [←Test.dil] at e
  change c.ctx.Q none 0 _/_≤_
  erw [e,Test.add_pull,Test.exact_pull,Test.exact_pull]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j E.D_pos.le) E.Z_pos.le).trans ?_
  change _≤_+(z+2*0)*((E.pad a.kind).reel.e*(E.D/E.Z))
  exact le_of_eq (by ring)
 refine ⟨z,?_⟩
 have k:=(recede_spot m hz (LEX.Env.tap (E:=E) f 1+(Spot.key a).lead 0 z)
  _ (Finset.erase_subset (Spot.key a) c)).trans (add_le_add cost le_rfl)
 rw [add_assoc,Finset.add_sum_erase _ _ n,add_assoc,Finset.add_sum_erase _ _ n,
  (add_comm) (LEX.Env.tap (E:=E) f 1)] at k
 apply sub_le_iff_le_add.mpr
 change c.q none (-(2*0)) (widen (J:=plain) (c.lead 0 z)+LEX.Env.tap (E:=E) f 1:Exact E.Ω)≤_+c.tax 0 z
 rw [mul_zero,neg_zero,Test.widen_plain]
 exact k
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open OAI.NumberTheory.RankCircuits.Flow (Test)
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {E:ANG.Studio ι} {B:Beacon A E.a} {C:B.Coast}
open ANG hiding tap
namespace Ping
variable {f:A.Wire→E.Ω→ZMod 2}
open Beacon
variable [Fintype A.X] [Fintype A.Y]
def back (B:Beacon A E.a) (f:A.Wire→E.Ω→ZMod 2):Exact E.Ω:=
 ∑i,tap (f i) (B.depth i/E.D)
variable (g:B.Good) (h:Typed f)
include g h
private lemma angle (j:B.F.Entry):
   ∃S:Finset (Sector ι),
    (∀k∈ S,Disjoint (interior k.cone) {p | B.G.CoverZ (B.point j) p})∧
    ∀R:Realm E, ∀p,R.Holds (gate f) p→
     R.Holds (call B f j- ∑k∈ S,proj k (call B f j)) p:=by
 have col:=h.color (B:=B) j
 obtain ⟨T,apart,covers,faces⟩:=mesh_sector (origin (call B f j)) A.sz
 have exp:Agree (call B f j) (∑k∈T,proj k (call B f j)):=
   resolution col.start apart (fun p hp _=>covers p (interior_subset hp))
 let fits (k:Sector ι):= ∃z,B.G.gz z=B.point j∧k≤A.sz z
 refine ⟨{k∈T | ¬fits k},?_,?_⟩
 · intro k m
   obtain ⟨m,n⟩:=Finset.mem_filter.mp m
   rw [Set.disjoint_left]
   rintro p hp ⟨z,eq,hz⟩
   exact Set.disjoint_left.mp ((faces k m z).resolve_left (fun l=>n ⟨z,eq,l⟩)) hp hz
 · intro R p t
   apply (exp.sub (.refl _)).symm.holds
   rw [←Finset.sum_filter_add_sum_filter_not T fits,add_sub_cancel_right]
   refine .sum fun k m=> ?_
   obtain ⟨-,z,eq,l⟩:=Finset.mem_filter.mp m
   exact (proj_nested col l).holds (proj_holds _ (proj_typed _ col).color
    ((agrees g h j z eq).symm.holds (t.map (· z))))
lemma answer {v:FinEmb E.K two} (radar: ∀C:B.Coast,Radar E.C v C)
  {τ:E.lex.Trace} {x:ℝ}
  (b:τ.Bid (mode v) (widen (tap (wire f)+tap (gate f) (beat/E.D))) x):
  τ.Bid (mode v) (widen (back B f)) (x-(B.J.credit-B.toll)/E.Z):=by
 choose S d l using angle g h
 let C:B.Coast:=⟨S,d⟩
 let P:Cabin C E.Ω:=⟨f,fun j k=>proj k (call B f j)⟩
 have ok:P.Legal
  | .inl i=>h i
  | .inr q=>proj_typed q.2 (h.color (B:=B) q.1)
 have pick:τ.May (P.shore+P.near) (tap (wire f)+tap (gate f) (beat/E.D)):=by
  apply ANG.may
  intro R
  simp only [Cabin.shore,Cabin.near,tap,Realm.has_add,Realm.has_sum,Realm.has_tap]
  rintro ⟨w,t⟩
  constructor
  · rintro (i|q)-
    · exact w.map (· i)
    · change R.Holds (ANG.proj q.2 (call B f q.1)) (vert 0)
      exact proj_holds (b:=R) (p:=vert 0) (x:=call B f q.1) q.2
       (Typed.color (B:=B) h q.1) (Ping.held (p:=vert 0) (B:=B) (f:=f) w q.1)
  · intro j _
    change R.Held (call B f j- ∑k:S j,proj k (call B f j)) _
    rw [←Finset.attach_eq_univ,Finset.sum_attach _ (fun k=>ANG.proj k (call B f j))]
    exact l j R _ t
 exact (Cabin.relay (radar C) ok ((b.freeW pick le_rfl).down Test.snd_le)).down
  (Test.widen_mono (show P.far≤_ from Test.snd_le))
end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι:Type} [Fintype ι] {E:Studio ι}
structure Cheap {F:Env} {A:Type} (f:F.Ω→A) (cap:ℝ):Prop where
 climb (τ:F.Trace) {a b}:a≤b→τ.May (tap f b) (tap f a) ((b-a)*cap)
namespace Cheap
variable {F:Env} {A B:Type} {f:F.Ω→A} {cap:ℝ}
lemma unit (h:Cheap f cap) (τ:F.Trace):τ.May (tap f 1) (tap f) cap:=by
 simpa using h.climb τ zero_le_one
lemma H {τ:F.Trace} {X:Exact F.Ω}
  (h:Cheap f cap) (g:τ.Good X) (l:τ.Live X f):τ.H X f≤cap:=
 g.H_cap l (by simpa using (h.unit τ).trans (l.may 0))
lemma mono (h:Cheap f cap) {p} (l:cap≤ p):Cheap f p:=
 ⟨fun τ _ _ e=>(h.climb τ e).mono (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr e))⟩
lemma reflect {p:A→B} (hinj:Function.Injective p)
  (h:Cheap (p∘f) cap):Cheap f cap where
 climb τ _ _ l:=
  ((h.climb τ l).up (Test.exact_le.mpr fun _ _ a=>congrArg p (a.eq le_rfl))).down
   (Test.exact_le.mpr fun _ _ a=>hinj (a.eq le_rfl))
variable {I:Type} {V:I→Type} {g:F.Ω→ ∀i,V i}
lemma pi' [Fintype I] {c:I→ℝ} (h: ∀i,Cheap (fun x=>g x i) (c i)):
  Cheap g (∑i,c i) where
 climb τ a b l:=by
  rw [Finset.mul_sum]
  refine May.down (May.sum fun i _=>((h i).climb τ l).up
   (Test.exact_le.mpr fun _ _ k=>congrFun (k.eq le_rfl) i)) ?_
  exact Test.exact_le.mpr fun _ _ k=>funext fun i=>
   k.eq (Test.le_total (fun j=>tap (fun x=>g x j) b) i)
lemma pi [Finite I] {c:I→ℝ} (h: ∀i,Cheap (fun x=>g x i) (c i)):
  Cheap g (∑ᶠ i,c i):=by
 let:=Fintype.ofFinite I
 rw [finsum_eq_sum_of_fintype]
 exact pi' h
lemma typed {x:E.Ω→A} [Finite A] {k:Sector ι} (h:Typed k x):
  Cheap x (k.mass*Real.log (Nat.card A)*(E.D/E.Z)) where
 climb τ _ _ le:=by
  refine May.cap τ ?_ le
  filter_upwards [h.hue] with c hc
  apply mul_le_mul_of_nonneg_right _ (div_pos E.D_pos E.Z_pos).le
  rw [Kit.ent_eq]
  refine hc.capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
  exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective)
end Cheap
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {I:Type} [Finite I]
variable {A:Type}
lemma agree_pi {A:I→Type} [∀i,AddCommGroup (A i)] {f g:E.Ω→ ∀i,A i}
 (h: ∀i,Agree (fun t=>f t i) (fun t=>g t i)):
 Agree f g:=fun R d=> .pi fun i=>h i R d
lemma agreed_at [AddCommGroup A] {f g:E.Ω→A} (h:Agree f g) (d) (τ:E.lex.Trace):
  τ.May (tap g d) (tap f d):=
 may fun _ j=>(Realm.has_tap d).mpr (h.holds ((Realm.has_tap d).mp j))
section Finsum
variable {x:I→E.Ω→A}
lemma typed_fin [AddCommMonoid A] {k:Sector ι} (h: ∀i,Typed k (x i)):
  Typed k (∑ᶠ i,x i):=by
 let:=Fintype.ofFinite I
 rw [finsum_eq_sum_of_fintype]
 exact .sum fun i _=>h i
lemma color_fin [AddCommMonoid A] (h: ∀i,Colorful (x i)):
  Colorful (∑ᶠ i,x i):=by
 let:=Fintype.ofFinite I
 rw [finsum_eq_sum_of_fintype]
 exact .sum fun i _=>h i
lemma agree_fin [AddCommGroup A] {y:I→E.Ω→A} (h: ∀i,Agree (x i) (y i)):
  Agree (∑ᶠ i,x i) (∑ᶠ i,y i):=by
 let:=Fintype.ofFinite I
 simp_rw [finsum_eq_sum_of_fintype]
 exact .sum fun i _=>h i
lemma holds_fin [AddCommMonoid A] {R:Realm E} {p:Temp ι} (h: ∀i,R.Holds (x i) p):
  R.Holds (∑ᶠ i,x i) p:=by
 let:=Fintype.ofFinite I
 simp_rw [finsum_eq_sum_of_fintype]
 exact .sum fun i _=>h i
end Finsum
variable {τ:E.lex.Trace} {X:Exact E.Ω}
lemma proj_live {m:ℕ} [NeZero m] {f:E.Ω→ZMod m} (k:Sector ι)
  (h:Colorful f) (l:τ.Live X f):
  τ.Live X (proj k f):=by
 refine Knows.trans ?_ l
 refine Knows.mk' (fun _ b=>Based.exact_iff.mpr (proj_on k h (Based.exact_iff.mp b))) fun d=> ?_
 exact may fun _ j=>(Realm.has_tap d).mpr (proj_holds k h ((Realm.has_tap d).mp j))
variable {F:Env} {σ:F.Trace} {Y:Exact F.Ω}
lemma live_zero [Zero A]:σ.Live Y (0:F.Ω→A):=
 .le (Test.exact_le.mpr fun _ _ _=>rfl)
lemma live_fin [AddCommMonoid A] {x:I→F.Ω→A} (l: ∀i,σ.Live Y (x i)):
  σ.Live Y (∑ᶠ i,x i):=by
 let:=Fintype.ofFinite I
 simp_rw [finsum_eq_sum_of_fintype]
 exact Finset.sum_induction _ _ (fun _ _ h j=>h.map₂ j (· + ·)) live_zero (fun i _=>l i)
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
abbrev bundle (E:Env) {A:Type} (d:Station E.C A):E.flow.Desk:=
 ⟨_,E.kit.box d⟩
abbrev family (E:Env) {I:Type} [Fintype I] {A:I→Type}
  (d:(i:I)→Station E.C (A i)):Ctx E.flow:=
 Ctx.ofFamily fun i=>E.bundle (d i)
abbrev single (E:Env) {A:Type} (d:Station E.C A):Ctx E.flow:=
 Ctx.single (E.bundle d)
open Trace
namespace Seat
variable {A:Type} {d:Station E.C A} (x:E.Seat d) {P:Flow.Ports}
def roster:E.Roster (E.single d):=
 ⟨fun _=>x,fun _ _ _=>Subsingleton.elim (α:=Unit) ..⟩
@[simp] lemma roots_roster:x.roster.roots={x.root}:=by
 rw [←Finset.coe_inj,Batch.coe_roots,Finset.coe_singleton]
 change Set.range (fun _:Unit=>x.root)=_
 simp
lemma vec_roster:x.roster.vec=x.sym:=rfl
lemma exists_fresh (d:Station E.C A) (s:Finset E.Root):
   ∃x:E.Seat d,x.root∉ s:=
 ⟨⟨s.sup Root.index+1⟩,fun h=>Nat.not_succ_le_self _ (Finset.le_sup (f:=Root.index) h)⟩
lemma to_root (t:ℝ):Test.exact t x.root.sym≤Test.exact (P:=P) t x.sym:=
 Test.exact_le.mpr fun _ _ a=>x.read.injective (a.eq le_rfl)
lemma from_root (t:ℝ):Test.exact t x.sym≤Test.exact (P:=P) t x.root.sym:=
 Test.exact_le.mpr fun _ _ a=>congrArg x.read (a.eq le_rfl)
lemma good (t:ℝ):(start {x.root}).Good (tap x.sym t):=by
 rw [←x.roots_roster]
 exact x.roster.good_vec t
lemma q_start (v:E.Mode) (t):
  (start {x.root}).q v (Test.exact t x.sym)= t*E.rate d:=
 ((x.good t).valid v).q_congr (x.from_root t) (x.to_root t) |>.trans (by
  simpa [tap] using price_single x.root t v)
lemma p_start (t):(start {x.root}).p (tap x.sym t)= t*E.rate d:=
 q_start x none t
lemma reads (v:E.Mode) (T:Test (E.port v) A):
  (start {x.root}).q v (Test.exact 0 x.sym+T.pull x.sym)=
   (E.single d).Q v 0 (T.dil E.D)/E.Z:=by
 rw [←x.roots_roster]
 exact x.roster.starts_zero v T
lemma entropy {F:Type} (f:A→F):
  (start {x.root}).H (tap x.sym) (f∘x.sym)=
   (E.single d).ent f*(E.D/E.Z):=by
 rw [←x.roots_roster]
 exact x.roster.H_start f
variable {τ:E.Trace} {C:Exact E.Ω}
lemma add_good (g:τ.Good C) (m:x.root∉ τ.roots) (t):
  (τ.enlarge {x.root}).Good (C+tap x.sym t):=
 g.enlarge (x.good t) (by simpa)
lemma add_p (g:τ.Good C) (m:x.root∉ τ.roots) (t):
  (τ.enlarge {x.root}).p (C+tap x.sym t)= τ.p C+t*E.rate d:=by
 rw [g.enlarge_p (x.good t) (by simpa),x.p_start]
lemma add_q {v} {T} (g:τ.Valid v T) (m:x.root∉ τ.roots) (t):
  (τ.enlarge {x.root}).q v (T+Test.exact t x.sym)= τ.q v T+t*E.rate d:=
 (g.enlarge_q ((x.good t).valid v) (by simpa)).trans
  (congrArg (_+ ·) (x.q_start v t))
end Seat
namespace Batch
variable {I:Type} {α:I→Type} {d: ∀i,Station E.C (α i)}
 (x:E.Batch d)
section Finite
variable [Finite I]
lemma mem_iff {r}:r∈x.roots↔ ∃i,x.root i=r:=by
 rw [←Finset.mem_coe,coe_roots];rfl
lemma from_roots (t):tap x.sym t≤rootsTest x.roots t:=
 Test.exact_le.mpr fun _ _ a=>funext fun i=>a.eq
  (((x.seat i).from_root t).trans (Test.le_sum
   (T:=fun r:E.Root=>tap r.sym t) (x.mem i)))
lemma to_roots (t):rootsTest x.roots t≤ tap x.sym t:=by
 refine Test.sum_le.mpr fun r m=> ?_
 obtain ⟨i,rfl⟩:=x.mem_iff.mp m
 exact ((x.seat i).to_root t).trans
  (Test.exact_le.mpr fun _ _ a=>congrFun (a.eq le_rfl) i)
lemma good (t):(start x.roots).Good (tap x.sym t):=
 good_start (Based.exact_iff.mpr x.on_roots) (x.to_roots _)
end Finite
section
variable [Fintype I]
abbrev roster:E.Roster (E.family d):=x
lemma reads (v) (T:Test (E.port v) (∀i,α i)):
  (start x.roots).q v (Test.exact 0 x.sym+T.pull x.sym)=
   (E.family d).Q v 0 (T.dil E.D)/E.Z:=
 x.roster.starts_zero v T
lemma entropy {F:Type} (f:(∀i,α i)→F):
  (start x.roots).H (tap x.sym) (f∘x.sym)=
   (E.family d).ent f*(E.D/E.Z):=
 x.roster.H_start f
lemma sum_roots {G:Type*} [AddCommMonoid G] (f:E.Root→G):
  ∑r∈x.roots,f r= ∑i,f (x.root i):=by
 have u:x.roots= Finset.univ.map ⟨x.root,x.inj⟩:=by
  ext a
  simp only [x.mem_iff,Finset.mem_map,Finset.mem_univ,true_and]
  rfl
 rw [u,Finset.sum_map];rfl
lemma sum_rate: ∑r∈x.roots,r.e= ∑i,E.rate (d i):=by simp [x.sum_roots,root]
lemma sum_ht: ∑r∈x.roots,r.ht= ∑i,E.ht (d i):=by simp [x.sum_roots,root]
def taps (s:I→ℝ):= ∑i,tap (x.seat i).sym (s i)
lemma taps_good (s):(start x.roots).Good (x.taps s):=by
 refine good_start (Based.sum_iff.mpr fun i _=>Based.exact_iff.mpr
  ((x.seat i).support (x.mem i))) ?_
 rw [rootsTest,x.sum_roots,taps,Test.sum_stamp]
 exact Test.sum_le.mpr fun i m=>
  ((x.seat i).to_root _).trans (Test.le_sum
   (T:=fun i=>(tap (x.seat i).sym (s i)).stamp 0) m)
lemma price_taps (s) (v):
  (start x.roots).q v (widen (x.taps s))= ∑i,s i*E.rate (d i):=by
 have h:=x.roster.start_price v s 0
 rw [add_zero,Test.zero_dil,E.kit.flow_laws.empty,zero_div,zero_add,
  Flow.Ctx.reveals,Test.sum_pull] at h
 rw [taps,map_sum]
 exact h
end
end Batch
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Warm
variable (p:Rep S) (i:State S)
abbrev Socket (α:Type):=α→ℕ→ℕ→ℂ
def endcap (u:α→β) (a s r t:ℝ) (F:Socket β) (x:α) (j p:Seat r t):=
 if p.val≤j.val then F (u x) j.val p.val*glow (-s*a*j.val) else 0
def socket (u:α→β) (y a s r:ℝ) (F:Socket β):=
 beam (mk i) (S.core y) 0 (endcap u a s r i.t F)
def wraps (u:α→β) (a d:ℝ) (g:ℝ→ℝ) (r t ε:ℝ) (F:Socket β):Prop:=
 ∀x (j p:ℕ),p≤j→(j:ℝ)≤r*t→
  ‖F (u x) j p‖ ≤Real.exp (d*a*((j:ℝ)-p)+t*(g (j/t)+ ε))
def spoolFee (a:ℝ) (g:ℝ→ℝ) (s r t:ℝ):=
 if r=0 then g 0 else s*span a t+expAvg a g
variable {a d ε:ℝ} {g:ℝ→ℝ}
lemma socketPay [Finite α] [Nonempty α] (u:α→β)
   (ha:0<a) (hd:0<d) (hg:Gauge g) (hε:0< ε):
   ∀ᶠ s in atTop, ∀x y:ℝ,dist x 0=d→dist x y= s-d→ ∀r≥0,
     ∀p:Rep S, ∀ᶠ i in p.f, ∀F,wraps u a d g r i.t ε F→
      Pay (socket i u y a s r F) (spoolFee a g s r i.t+5*ε)
       (stamp (mk i) (S.core x) u):=by
 have t:Tendsto (fun s=>s-d) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_id
 filter_upwards [t.eventually (mist_eventually ha hg),
     t.eventually ((shift_limit ha hg).eventually_le_const (lt_add_of_pos_right _ hε))]
   with s ok he x y hx hy r hr p
 filter_upwards [vent p _ (row_limit hr) u hε,
   fare_limit p (mistOK_zero ha hd) hr hε hx,
   fare_limit p ok hr hε hy] with i v front rear F hF
 let A (w:α) (j k:Seat r i.t):=
   if k.val≤j.val then
     F (u w) j.val k.val*glow (-(d*a*((j.val:ℝ)-k.val))-i.t*g (j.val/i.t)) else 0
 have kiosk:=v.beam (S.core x) A
   (fun _ _ e=>by unfold A;rw [e])
   (c:=ε) (by
     intro w j k;unfold A;split
     swap; · rw [norm_zero];positivity
     rw [norm_mul,norm_glow]
     rename_i hk
     refine (mul_le_mul_of_nonneg_right (hF _ _ _ hk (seg_le (by positivity) _)) (by positivity)).trans_eq ?_
     rw [←Real.exp_add]
     congr 1;ring)
 refine ((Pay.trans (rear.double front A) kiosk).sub ?_).budget ?_
 · apply le_of_eq
   rw [socket]
   congr 1
   funext w j k
   unfold endcap tails tail A
   split
   · simp only [mul_assoc,glow_mul,Pi.zero_apply]
     congr 2;ring
   · simp
 · rw [spoolFee,charge,charge,shift_zero ha]
   split
   · rw [Pi.zero_apply]
     linarith
   · linarith
def Meld (u:α→β) (f:α→ℂ) (C:Socket α)
  (L:Socket β) (R:Socket α):Prop:=
 ∀x j k,cell (f x) j k=
  ∑p∈ Finset.range (j+1), ∑q∈ Finset.range (k+1),
   C x p q*L (u x) j p*R x k q
lemma capSum {n:ℕ} (j:Fin n) (f:ℕ→ℂ):
  (∑p:Fin n,if p.val≤j.val then f p.val else 0)=
   ∑p∈ Finset.range (j.val+1),f p:=by
 rw [Fin.sum_univ_eq_sum_range (fun p=>if p≤j.val then f p else 0),
  ←Finset.sum_filter]
 congr 1
 ext
 simp;omega
lemma Meld.cell {u:α→β} {f C L R} (h:Meld u f C L R)
   (x:α) (b:Band) (s:ℝ) {r t:ℝ} (j k:Seat r t):
   weightCell (f x) b s j.val k.val=
    ∑p,endcap u b.a s r t L x j p*
     ∑q,C x p.val q.val*endcap id b.b s r t R x k q:=by
 unfold weightCell
 rw [h]
 simp only [←capSum,endcap,Finset.sum_mul,ite_mul,zero_mul,id_eq]
 refine Finset.sum_congr rfl fun p _=> ?_
 split
 swap; · rfl
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun q _=> ?_
 split
 · rw [mul_add,←glow_mul]
   simp only [mul_assoc]
   ring_nf
 · ring
def center (C:Socket α) (r:ℝ):=
 kiosk (mk i) 0 (fun x (z:Row r i.t)=>C x z.1.val z.2.val)
abbrev point (b:Band) (z:α→𝓞 K) (s:ℝ):Sensor K α:=
 ⟨b,z,0,s⟩
lemma Meld.dart {σ:Arch K} {z:α→𝓞 K} {u:α→β} {C L R}
  (h:Meld u (fun x=>σ (z x)) C L R) (b:Band) (s r:ℝ):
  dart i σ (point b z s) r≤center i C r+
   (socket i u s b.a s r L+socket i id (-s) b.b s r R):=by
 let A:=endcap u b.a s r i.t L
 let B (x) (j k:Seat r i.t):=C x j.val k.val
 let D x j k:=endcap id b.b s r i.t R x k j
 have g:=fuse (mk i) (S.core s) 0 (S.core (-s)) A
  (fun x j k=> ∑q,B x j q*D x q k)
 have l:=fuse (mk i) 0 0 (S.core (-s)) B D
 rw [beam_kiosk,beam_swap _ _ _ D] at l
 rw [add_left_comm]
 refine le_trans ?_ (g.trans (add_le_add le_rfl l))
 unfold Warm.dart
 simp only [Sensor.plus,Sensor.minus,zero_add,zero_sub]
 apply le_of_eq
 congr 1
 funext x j k
 exact h.cell x b s j k
def tariff (b:Band) (g h:ℝ→ℝ) (s:ℝ):=
 s*b.rate+(expAvg b.a g+expAvg b.b h)
lemma rate_pos (b:Band):0<b.rate:=by
 have:=b.pos
 have:=b.pos'
 refine Real.log_pos ((lt_div_iff₀ (by positivity)).mpr ?_)
 nlinarith [pow_pos (sub_pos.mpr b.lt) 2]
lemma rate_eq (b:Band):
  b.rate= -Real.log b.a-Real.log b.b-2*Real.log (reach b):=by
 have:=b.pos
 have:=b.pos'
 rw [Band.rate,reach,Real.log_div (by positivity) (by positivity),Real.log_pow,
  Real.log_div (by positivity) (by positivity),
  Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
  show (4:ℝ)=2^2 by norm_num,Real.log_pow]
 push_cast;ring
lemma covers (b:Band) (g h:ℝ→ℝ) (z:α→𝓞 K):
   ∀ᶠ s in atTop, ∀r t,spoolFee b.a g s r t+spoolFee b.b h s r t-
    rebate t (point b z s) r≤ tariff b g h s:=by
 filter_upwards [eventually_ge_atTop
   ((g 0+h 0-(expAvg b.a g+expAvg b.b h))/b.rate)] with s hs r t
 rw [spoolFee,spoolFee,rebate,tariff]
 split
 · rwa [sub_zero,←sub_le_iff_le_add, ←div_le_iff₀ (rate_pos b)]
 · rw [rate_eq]
   dsimp [span,ideal,point]
   exact le_of_eq (by ring)
def marks (d e:ℝ) (u:α→β):=
 stamp (mk i) (S.core d) u+stamp (mk i) (S.core (-e)) id
lemma dispatch [Finite α] [Nonempty α] (σ:Arch K) (b:Band)
  (z:α→𝓞 K) (u:α→β) {e:ℝ} (hd:0<d) (he:0<e) {h:ℝ→ℝ}
  (hg:Gauge g) (hh:Gauge h) (hε:0< ε):
  ∀ᶠ s in atTop, ∀r≥0, ∀p:Rep S, ∀ᶠ i in p.f, ∀C L R,
   Meld u (fun x=>σ (z x)) C L R→
   wraps u b.a d g r i.t ε L→wraps id b.b e h r i.t ε R→
   Pay (load i σ (point b z s) r) (tariff b g h s+10*ε)
    (center i C r+marks i d e u):=by
 filter_upwards [socketPay (S:=S) u b.pos hd hg hε,
  socketPay (S:=S) (@id α) b.pos' he hh hε,covers b g h z,
  eventually_ge_atTop d,eventually_ge_atTop e] with s plus minus cov sd se r hr p
 filter_upwards [plus d s (by rw [Real.dist_eq,sub_zero,abs_of_pos hd])
   (by rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr sd)]) r hr p,
  minus (-e) (-s) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos he])
   (by rw [Real.dist_eq,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr se)]) r hr p]
  with i plus minus C L R m hl hr
 have t:=((plus L hl).add (minus R hr)).before (center i C r)
 refine ((t.sub (m.dart i b s r)).adjust _).budget ?_
 linarith [cov r i.t]
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Warm
variable (p:Rep S) (i:State S) (σ:Arch K) (M:Mesh) {z:Sensor K α}
variable {B:ℝ}
lemma ratio_le (hB:1≤B):Real.exp (-B)≤1/2:=by
 rw [Real.exp_neg, ←one_div]
 exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp B])
def delta (B:ℝ):=2*Real.exp (-B)
lemma exp_delta (hB:1≤B):Real.exp (-delta B)+Real.exp (-B)≤1:=by
 rw [Real.exp_neg,←one_div,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
 have h:=ratio_le hB
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
 unfold delta
 nlinarith [Real.exp_pos (-B)]
def eased (b:Band) (s B:ℝ):=
 (s*(b.a+b.b)-delta B)/(2*s)
lemma easing {b:Band} {s:ℝ} (hB:1≤B) (hs:1≤ s*b.a):
  0< s∧0<eased b s B∧
  2*s*(-Real.log (eased b s B)-Real.log (reach b))≤100*Real.exp (-B)/b.a:=by
 have ha:=b.pos
 have sp:=pos_of_mul_pos_left (zero_lt_one.trans_le hs) ha.le
 have hb:1≤ s*b.b:=hs.trans (mul_le_mul_of_nonneg_left b.lt.le sp.le)
 have hd:delta B≤1:=by unfold delta;linarith [ratio_le hB]
 have p:s*b.a≤ s*(b.a+b.b)-delta B:=by linarith
 have q:=(mul_pos sp ha).trans_le p
 have he:0<eased b s B:=div_pos q (by positivity)
 refine ⟨sp,he,?_⟩
 rw [←Real.log_inv,←Real.log_div (inv_pos.mpr he).ne' (reach_pos b).ne']
 calc
  _≤2*s*((eased b s B)⁻¹/reach b-1):=mul_le_mul_of_nonneg_left
   (Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr he) (reach_pos b))) (by positivity)
  _=2*s*delta B/(s*(b.a+b.b)-delta B):=by
   unfold eased reach;field_simp;ring
  _≤2*s*delta B/(s*b.a):=div_le_div_of_nonneg_left (by unfold delta;positivity)
   (mul_pos sp ha) p
  _≤_:=by unfold delta;field_simp;linarith
def lamp (f:ℂ) (b:Band) (s B:ℝ) (j k:ℕ):=
 cell (f*glow (-(s*b.a))) j k*glow (-delta B)^k
lemma lamp_bound {f:ℂ} {b:Band} {s:ℝ} (hB:1≤B)
  (hf:B+Real.log (max 1 ‖f‖)≤ s*b.a) (j k:ℕ):
  ‖lamp f b s B j k‖ ≤1:=by
 have h: ‖f*glow (-(s*b.a))‖ ≤Real.exp (-B):=by
  rw [norm_mul,norm_glow,Real.exp_neg (s*b.a),←div_eq_mul_inv,
   div_le_iff₀ (by positivity), ←Real.exp_add]
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (by linarith))
 unfold lamp cell
 rw [norm_mul,norm_pow,norm_glow,norm_mul,norm_pow,Complex.norm_natCast]
 rcases le_or_gt k j with g|g
 swap; · simp [Nat.choose_eq_zero_of_lt g]
 rw [mul_comm, ←mul_assoc,mul_right_comm]
 refine le_trans ?_ (pow_le_one₀ (by positivity) ((add_le_add le_rfl h).trans (exp_delta hB)) (n:=j))
 rw [add_pow]
 exact Finset.single_le_sum (f:=fun k=>Real.exp (-delta B)^k*
  ‖f*glow (-(s*b.a))‖ ^(j-k)*(j.choose k:ℝ))
  (fun _ _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le g))
lemma glow_pow (x) (n:ℕ):
 glow x^n= glow (n*x):=by simp [glow,Real.exp_nat_mul]
lemma lamp_eq (f:ℂ) (b:Band) {s:ℝ} (hs:0< s) (B t:ℝ) (j k:ℕ):
  weightCell f b s j k=
   lamp f b s B j k*tail (eased b s B) (2*s) 0 t k:=by
 unfold weightCell lamp tail cell
 rcases le_or_gt k j with g|g
 swap; · simp [Nat.choose_eq_zero_of_lt g]
 rw [mul_pow,glow_pow,glow_pow]
 simp only [mul_assoc,glow_mul,Nat.cast_sub g,Pi.zero_apply]
 congr 3
 unfold eased
 field_simp;ring
variable [Finite α] [Nonempty α] {ε:ℝ}
lemma load_held (hB:1≤B)
   (hb: ∀x,B+Real.log (max 1 ‖σ (z.read x)‖)≤z.size*z.band.a)
   {r:ℝ} (hr:0≤r) (hε:0< ε):
   ∀ᶠ i in p.f,
     Pay (load i σ z r) (100*Real.exp (-B)/z.band.a+ ε)
      (stamp (mk i) (S.core z.plus) z.read):=by
 have hl:1≤z.size*z.band.a:=
   (hB.trans (le_add_of_nonneg_right (Real.log_nonneg (le_max_left ..)))).trans
     (hb (Classical.ofNonempty))
 obtain ⟨hs,he,le⟩:=easing hB hl
 filter_upwards [vent p _ (row_limit hr) z.read (half_pos hε),
     fare_limit p (mistOK_zero he (mul_pos zero_lt_two hs)) hr (half_pos hε) (space hs.le)]
   with i vent fare
 let A (x:α) (j k:Seat r i.t):=lamp (σ (z.read x)) z.band z.size B j.val k.val
 have kiosk:=vent.beam (S.core z.plus) A
   (fun _ _ e=>by unfold A;rw [e])
   (c:=0) (fun x _ _=>by rw [mul_zero,Real.exp_zero];exact lamp_bound hB (hb x) ..)
 unfold load dart
 simp_rw [lamp_eq _ _ hs B i.t]
 refine ((Pay.trans (fare.send _ A) kiosk).adjust _).budget ?_
 have nn:0≤100*Real.exp (-B)/z.band.a:=by have:=z.band.pos;positivity
 rw [charge,rebate,shift_zero he]
 split
 · simp;linarith
 · unfold ideal span
   linear_combination le
lemma ticket_held [NumberField K] (m:Mean (Rep S)) (hn:0<n) {x:Config S K α}
  (hx:x.Valid) (hz:0≤z.size) (h:x.Holds (S.core z.plus) z.read) (hB:1≤B)
  (hb: ∀x,B+Real.log (max 1 ‖σ (z.read x)‖)≤z.size*z.band.a):
  ticket m σ M n (x+sensor z)≤
   ticket m σ M n x+100*Real.exp (-B)/z.band.a:=by
 refine le_of_forall_pos_le_add fun ε hε=> ?_
 rw [add_assoc]
 refine (play_quote m (.arch σ 1 zero_lt_one) M hn (hx.add (good_sensor.mpr hz))).le'
  ((play_quote m (.arch σ 1 zero_lt_one) M hn hx).add (quote_const ..)) fun p=> ?_
 filter_upwards [eventually_all.mpr (fun o:Pick n=>
  load_held p σ hB hb (radius_nn M z o) hε)] with i g
 apply peak_le hn hx.sep.add
 rw [map_add,boxes_sensor]
 rintro _ ⟨u,hu,_,⟨o,rfl⟩,rfl⟩
 refine (cost_mono ((((g o).repeatBy n).sub (packet_load i σ M hz hn o)).use
  (box_hand hu h)).le).trans ?_
 rw [cost_coin,mul_add (n:ℝ) (play ..),EReal.coe_add]
 exact add_le_add (le_peak hn hx.sep hu) le_rfl
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter
variable {k:Sector ι} {f:Face ι} {m:ℕ} [NeZero m]
abbrev modSignal {α:Type} (m:ℕ) (x:α→ℤ):α→ZMod m:=
 fun u=>(x u:ZMod m)
abbrev onPaper {m:ℕ} {α:Type} (x:α→ZMod m):α→ℤ:=
 fun u=>((x u).val:ℤ)
def fits {α:Type} (x:α→ℤ) (w:ℝ):Prop:=
 ∀u, |(x u:ℝ)| ≤w
lemma onPaper_fits {α:Type} (x:α→ZMod m):fits (onPaper x) m:=
 fun u=>by
  rw [onPaper,Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact_mod_cast (x u).val_lt.le
lemma fits.mono {α:Type} {x:α→ℤ} {w v} (h:fits x w) (l:w≤v):
  fits x v:=
 fun u=>(h u).trans l
omit [NeZero m] in
lemma fits.mod_eq {α:Type} {x:α→ℤ} {w} (h:fits x w)
  (l:2*w< m) (u v:α) (eq:modSignal m x u= modSignal m x v):
  x u=x v:=by
 have b: |x u-x v| < m:=by
  exact_mod_cast ((abs_sub _ _).trans (add_le_add (h u) (h v))).trans_lt (by linarith:w+w< m)
 have d:(m:ℤ)∣x u-x v:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
  rw [Int.cast_sub]
  exact sub_eq_zero.mpr eq)
 by_contra he
 exact b.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he)) (by
  rcases abs_choice (x u-x v) with j | j<;>rw [j]
  exact d
  exact dvd_neg.mpr d))
lemma fits.rangeLog {α:Type} [Finite α] [Nonempty α]
  {x:α→ℤ} {H:ℝ} (h:fits x (m/H^2)) (hh:0<H) (y:α→ZMod m):
  Config.rangeLog (x-onPaper y)≤Real.log m+2/H^2:=by
 let r:= ⌊(m:ℝ)/H^2⌋
 have rp:0≤r:=Int.floor_nonneg.mpr (by positivity)
 have mp:0<(m:ℝ):=by exact_mod_cast Nat.pos_of_neZero m
 have le:Set.range (x-onPaper y)⊆ Set.Icc (-r-m+1) r:=by
  rintro _ ⟨u,rfl⟩
  have j: |x u| ≤r:=Int.le_floor.mpr (by exact_mod_cast h u)
  have k:=(y u).val_lt
  simp only [Pi.sub_apply,onPaper,Set.mem_Icc]
  rw [abs_le] at j
  omega
 have b:=Nat.card_mono (Set.finite_Icc _ _) le
 conv_rhs at b=>rw [←Finset.coe_Icc,Nat.card_coe_set_eq,Set.ncard_coe_finset,Int.card_Icc]
 let a:=Nat.card (Set.range (x-onPaper y))
 have k:(a:ℝ)≤ m+2*(r:ℝ):=by
  exact_mod_cast (show (a:ℤ)≤ m+2*r by unfold a;omega)
 have ap:0<(a:ℝ):=by exact_mod_cast (show 0<a from Nat.card_pos)
 change Real.log a≤_
 rw [←sub_le_iff_le_add',←Real.log_div ap.ne' mp.ne']
 refine (Real.log_le_sub_one_of_pos (div_pos ap mp)).trans ?_
 rw [sub_le_iff_le_add,div_le_iff₀ mp]
 have:(r:ℝ)≤ m/H^2:=Int.floor_le _
 linear_combination k+2*this
namespace Split
variable (s:Split k f) {x:E.Ω→ℤ}
abbrev minus (m:ℕ) [NeZero m] (x:E.Ω→ℤ):=onPaper (s.L (modSignal m x))
abbrev plus (m:ℕ) [NeZero m] (x:E.Ω→ℤ):=onPaper (s.R (modSignal m x))
def spill (m:ℕ) [NeZero m] (x:E.Ω→ℤ):=x-s.minus m x-s.plus m x
lemma minus_typed (h:Typed k x):Typed s.l (s.minus m x):=
 (s.left_typed (x:=modSignal m x) (h.map _)).by_eq fun _ _=>congrArg (fun z:ZMod m=>(z.val:ℤ))
lemma plus_typed (h:Typed k x):Typed s.r (s.plus m x):=
 (s.right_typed (x:=modSignal m x) (h.map _)).by_eq fun _ _=>congrArg (fun z:ZMod m=>(z.val:ℤ))
lemma spill_typed (h:Typed k x):Typed k (s.spill m x):=
 (h.sub ((s.minus_typed h).mono s.l_le)).sub ((s.plus_typed h).mono s.r_le)
lemma spill_mod:
  modSignal m (s.spill m x)= modSignal m x-s.L (modSignal m x)-s.R (modSignal m x):=by
 funext u
 simp only [modSignal,spill,minus,plus,onPaper,Pi.sub_apply,Int.cast_sub,Int.cast_natCast,
  ZMod.natCast_zmod_val]
variable {H:ℝ}
private lemma see {c:E.lex.Chart} (hh:2≤H) (j:fits x (m/H^2))
   (tx:Hue E.a (gallery c) k (x∘c.emb))
   (tl:Hue E.a (gallery c) s.l (s.L (modSignal m x)∘c.emb))
   (tr:Hue E.a (gallery c) s.r (s.R (modSignal m x)∘c.emb)):
   ∃z:ℝ,0≤z∧
    (gallery c).reel.price .cold (send 1 (s.spill m x∘c.emb)+
     send z (modSignal m (s.spill m x∘c.emb)))≤
     spillage (Real.log m) H+z*(k.mass*Real.log m):=by
 let l:=s.L (modSignal m x)∘c.emb
 let r:=s.R (modSignal m x)∘c.emb
 have i:fits (x∘c.emb) (m/H^2):=fun _=>j _
 have a:Hue E.a (gallery c) k (onPaper l):=(tl.mono s.l_le).by_eq fun _ _=>congrArg (fun z:ZMod m=>(z.val:ℤ))
 have b:Hue E.a (gallery c) k (onPaper r):=(tr.mono s.r_le).by_eq fun _ _=>congrArg (fun z:ZMod m=>(z.val:ℤ))
 have v:Hue E.a (gallery c) k (s.spill m x∘c.emb):=(tx.sub a).sub b
 refine short (a:=E.a) (fun _ _=>congrArg (fun z:ℤ=>(z:ZMod m))) (v.by_eq fun _ _=>congrArg Int.cast) (rangeLog_zmod _)
   (Real.log_nonneg (by exact_mod_cast Nat.pos_of_neZero m)) (by linarith) s.ne ?_ ?_
 · refine ⟨s.l,s.left.subset.trans Set.inter_subset_right,_,_,l,_,tl,rangeLog_zmod _,
    tx.sub b,i.rangeLog (by positivity) _,fun u w m n=> ?_⟩
   change x (c.emb u)-onPaper r u=x (c.emb w)-onPaper r w at n
   change x (c.emb u)-onPaper l u-onPaper r u=x (c.emb w)-onPaper l w-onPaper r w
   rw [sub_right_comm,n,sub_right_comm,show onPaper l u=onPaper l w by rw [onPaper,onPaper,m]]
 · refine ⟨s.r,s.right.subset.trans Set.inter_subset_right,_,_,r,_,tr,rangeLog_zmod _,
    tx.sub a,i.rangeLog (by positivity) _,fun u w m n=> ?_⟩
   exact congrArg₂ (·-·) n (show onPaper r u=onPaper r w by rw [onPaper,onPaper,m])
lemma spill_fee {τ:E.lex.Trace} {X:Exact E.Ω}
   (hh:2≤H) (j:fits x (m/H^2)) (h:Typed k x)
   (g:τ.Good X) (live:τ.Live X (s.spill m x)):
   τ.H X (s.spill m x)≤ spillage (Real.log m) H*(E.D/E.Z):=by
 have b:1≤(m:ℝ):=by exact_mod_cast Nat.pos_of_neZero m
 have sm:2*(m/H^2)< m:=by
   rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
   nlinarith only [show (2:ℝ)^2≤H^2 by gcongr,b]
 have t:Typed k (modSignal m x):=h.map _
 rcases s.cases t with ⟨c,d⟩ | ⟨n,name,a,p,e⟩
 · rw [g.H_zero (fun u v=>by
    simp only [spill,minus,plus,onPaper,L,R,Function.comp_apply,Pi.sub_apply]
    rw [d u v,j.mod_eq sm u v (c u v)])]
   have:=Real.log_nonneg b
   have:=div_pos E.D_pos E.Z_pos
   unfold spillage
   positivity
 refine recede_key ?_ g live
 filter_upwards [e,h.hue,(s.left_typed t).hue,(s.right_typed t).hue] with c hc tx tl tr
 obtain ⟨z,hz,k⟩:=s.see hh j tx tl tr
 refine ⟨_,hc,z,hz,?_⟩
 have eq:(s.key n name).res= modSignal m (s.spill m x):=by
   rw [spill_mod]
   unfold L R
   rw [←p,←a]
   rfl
 erw [eq,Kit.Q_cold,map_add,manifest_exact,manifest_exact]
 exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (s.budget E m) hz))
end Split
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open OAI.NumberTheory.RankCircuits.Flow (Test)
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {E:ANG.Studio ι} {B:Beacon A E.a} {C:B.Coast}
open ANG hiding tap
namespace Ping
variable {f:A.Wire→E.Ω→ZMod 2}
def cap (E:Studio ι) (A:Problem ι):=
 ∑ᶠ i,(A.color i).mass*Real.log 2*(E.D/E.Z)
def posts (E:Studio ι) (A:Problem ι) (i:A.Wire):=
 sectorStation E.C E.a (A.color i) (ZMod 2)
lemma rate (E:Studio ι) (i:A.Wire):
  E.lex.rate (posts E A i)=
   (A.color i).mass*Real.log 2*(E.D/E.Z):=by
 rw [LEX.Env.rate,posts,fresh_e]
 simp [Nat.card_eq_fintype_card,ZMod.card]
abbrev Crowd (E:Studio ι) (A:Problem ι):=E.lex.Batch (posts E A)
lemma crowd (A:Problem ι) (s:Finset E.lex.Root):
  ∃P:Crowd E A,Disjoint s P.roots:=
 Batch.exists_fresh _ _
lemma Typed.on (h:Typed f) {s:Set E.lex.Root} (near:On s (wire f)):
   On s (gate f):=by
 apply On.pi
 intro z
 change On s (sum f z)
 unfold sum
 let:=Fintype.ofFinite A.X
 let:=Fintype.ofFinite A.Y
 simp only [finsum_eq_sum_of_fintype]
 have add {x y:E.Ω→ZMod 2} (i:On s x) (j:On s y):
    On s (x+y):=i.map₂ j (· + ·)
 refine Finset.sum_induction _ _ (fun _ _=>add) (.const 0) fun x _=>
   Finset.sum_induction _ _ (fun _ _=>add) (.const 0) fun y _=> ?_
 split
 · exact proj_on _ ((h _).color.mul (h _).color)
    (near.map (fun u=>u (.inl x)*u (.inr y)))
 · exact .const 0
open Trace
variable (P:Crowd E A)
def crew (i:A.Wire):=(P.seat i).sym
lemma typed:Typed (crew P):=fun i=>
 Hue.seat (E:=E) (P.seat i) (fresh_hue _ _ _ _)
lemma gate_live (τ:E.lex.Trace) (d):τ.Live (tap P.sym d) (gate (crew P)):=
 (τ.live_on ((typed P).on P.on_roots) d).up (P.to_roots _)
def activation:ℝ:=(start P.roots).H (tap P.sym) (gate (crew P))
set_option maxHeartbeats 480000 in
lemma base (d:ℝ):(start P.roots).p (tap P.sym d)=d*cap E A:=by
 let:=Fintype.ofFinite A.Wire
 refine ((P.good d).cold.q_congr (P.from_roots d) (P.to_roots d)).trans ?_
 have h:=price_roots P.roots d none
 change (start P.roots).q none (widen (J:=plain) (rootsTest P.roots d))=_ at h
 rw [Test.widen_plain,P.sum_rate] at h
 rw [cap,finsum_eq_sum_of_fintype]
 exact h.trans (congrArg (d* ·) (Finset.sum_congr rfl fun i _=>rate E i))
def high (d ρ:ℝ):Exact E.Ω:=
 tap P.sym d+tap (gate (crew P)) (d+ ρ)
lemma high_good (d ρ:ℝ):(start P.roots).Good (high P d ρ):=
 (P.good d).tap (gate_live P _ _) _
lemma price_zero (ρ) (pos:0≤ ρ):
  (start P.roots).p (high P 0 ρ)= ρ*activation P:=by
 rw [high,zero_add]
 exact (P.good 0).H_at (gate_live P _ _) pos
lemma high_bound (d ρ) (pos:0≤ ρ):
  d*cap E A+ ρ*activation P≤(start P.roots).p (high P d ρ):=by
 rw [←price_zero P ρ pos, ←le_neg_add_iff_add_le, ←neg_mul, ←base]
 refine Bid.cold ?_ (high_good ..)
 let t:=start P.roots
 have y:=(gate_live P t (-d)).at_depth (-d)
 exact ((P.good (-d)).bid.free y le_rfl).stitch (high_good P d ρ).bid
  (.add (.tap _ _ Test.fst_le Test.fst_le (by linarith))
   (.tap _ _ Test.snd_le Test.snd_le (by linarith)))
open Beacon
lemma credit [Fintype A.X] [Fintype A.Y] (g:B.Good)
  {v:FinEmb E.K two} (radar: ∀C:B.Coast,Radar E.C v C):
  B.J.credit/E.Z≤beat/E.D*activation P:=by
 let ρ:=beat/E.D
 have start_bid:(start P.roots).Bid (mode v)
    (widen (tap P.sym+tap (gate (crew P)) ρ)) (ρ*activation P):=by
  have h:=high_good P 0 ρ
  have b:=(h.bidW (mode v)).mono (h.cold_bound (mode v))
  rw [price_zero P ρ (div_pos beat_pos E.D_pos).le,high,zero_add] at b
  exact b
 let t (i):=B.depth i/E.D
 have price:(start P.roots).q (mode v) (widen (back B (crew P)))=B.toll/E.Z:=by
  refine (P.price_taps t _).trans ?_
  rw [toll,Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _=> ?_)
  rw [rate]
  have ep:=E.D_pos
  unfold t
  field_simp
 have k:=(answer g (typed P) radar start_bid).bound ((P.taps_good t).valid _)
 rw [price,sub_div] at k
 exact (show _≤ ρ*activation P by linarith only [k])
end Ping
end OAI.NumberTheory.EllipticRank.Apex
namespace OAI.NumberTheory.EllipticRank.Apex
open ANG Ping
variable {ι:Type} [Fintype ι]
def Call (E:Studio ι):=
 ∀{A:Problem ι} (P:Crowd E A) {x},Light A x→x*(E.D/E.Z)≤activation P
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι:Type} [Fintype ι] {E:Studio ι}
abbrev lamp (k:ℕ) (y:E.Ω→Dig):E.Ω→Bits k:=fun t=>(y t).val
variable {k:ℕ}
abbrev beam (j:Sector ι) (x:E.Ω→Bits k) (y:E.Ω→Dig):E.Ω→Bits k:=
 proj j (x*lamp k y)
namespace beam
variable {x x' :E.Ω→Bits k} {y:E.Ω→Dig} (j:Sector ι)
lemma typed (tx:Colorful x) (ty:Colorful y):
  Typed j (beam j x y):=
 proj_typed j (tx.mul (ty.map fun d=>(d.val:Bits k)))
lemma live (tx:Colorful x) (ty:Colorful y) {τ:E.lex.Trace} {X:Exact E.Ω}
  (h:τ.Live X x) (g:τ.Live X y):
  τ.Live X (beam j x y):=
 proj_live j (tx.mul (ty.map fun d=>(d.val:Bits k))) (h.map₂ g (fun a b=>a*b.val))
lemma holds {s t:Sector ι} (tx:Typed s x) (ty:Typed t y)
  {R:Realm E} {a b c:ℝ} (h:R.Held x a) (g:R.Held y b)
  (eq: ∀p∈ s.cone, ∀q∈ t.cone,p+q∈j.cone→(p+q) none=1→
    c≤a*p none+b*q none):
  R.Held (beam j x y) c:=
 h.product_vert (g.map fun d=>(d.val:Bits k)) tx (ty.map fun d=>(d.val:Bits k)) eq
lemma zero:
  Agree (beam (k:=k) j 0 y) 0:=by
 unfold beam
 rw [zero_mul,agree_zero]
 exact proj_zero j
lemma add (tx:Colorful x) (tx' :Colorful x') (ty:Colorful y):
  Agree (beam j (x+x') y) (beam j x y+beam j x' y):=by
 unfold beam
 rw [add_mul]
 exact proj_add j (tx.mul (ty.map fun d=>(d.val:Bits k))) (tx'.mul (ty.map fun d=>(d.val:Bits k)))
lemma neg (tx:Colorful x) (ty:Colorful y):
  Agree (beam j (-x) y) (-(beam j x y)):=by
 unfold beam
 rw [neg_mul]
 exact proj_neg j (tx.mul (ty.map fun d=>(d.val:Bits k)))
lemma mul (tx:Colorful x) (ty:Colorful y) (a:Bits k):
  Agree (beam j (fun t=>a*x t) y) (fun t=>a*beam j x y t):=by
 unfold beam
 have h:=proj_map j (tx.mul (ty.map fun d=>(d.val:Bits k))) (AddMonoidHom.mulLeft a)
 rwa [show (fun t=>a*x t)*lamp k y= fun t=>a*(x*lamp k y) t from
  funext fun t=>mul_assoc ..]
lemma fin {I:Type} [Finite I] {x:I→E.Ω→Bits k}
  (tx: ∀i,Colorful (x i)) (ty:Colorful y):
  Agree (beam j (∑ᶠ i,x i) y) (∑ᶠ i,beam j (x i) y):=by
 let:=Fintype.ofFinite I
 unfold beam
 rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.sum_mul]
 exact proj_sum j fun i _=>(tx i).mul (ty.map fun d=>(d.val:Bits k))
end beam
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι:Type} [Fintype ι] {E:Studio ι}
structure OpenAir (E:Studio ι) {A:Type} (x:Station E.C A) (cap:ℝ):Prop where
 rate:E.lex.rate x=cap
 height:x.ready.ht=0
def piAir {F:Studio ι} {I:Type} [Finite I] {A:I→Type} (x: ∀i,Station F.C (A i)):
  Station F.C (∀i,A i):=
 letI:=Fintype.ofFinite I;piSt x
namespace OpenAir
lemma pi {I:Type} [Finite I] {A:I→Type} {x: ∀i,Station E.C (A i)} {c:I→ℝ}
  (h: ∀i,OpenAir E (x i) (c i)):
  OpenAir E (piAir (F:=E) x) (∑ᶠ i,c i) where
 rate:=by
  let:=Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype, ←fun i=>(h i).rate,Env.rate]
  rw [←Finset.sum_mul]
  congr 1
  exact Reel.H_tuple (fun i=>(x i).ready.roll) fun _=>id
 height:=by
  let:=Fintype.ofFinite I
  refine le_antisymm ((Reel.ht_pi (fun i=>(x i).ready)).trans ?_) (Reel.Ready.ht_nonneg _)
  exact (Finset.sum_eq_zero (fun i _=>(h i).height)).le
lemma sector (k:Sector ι) (A:Type) [Finite A] [Nonempty A]:
  OpenAir E (sectorStation E.C E.a k A) (k.mass*Real.log (Nat.card A)*(E.D/E.Z)) where
 rate:=by rw [Env.rate,fresh_e]
 height:=fresh_ht ..
end OpenAir
lemma hueAir {I:Type} [Finite I] {A:I→Type} {x: ∀i,Station E.C (A i)}
  {k:Sector ι} {B:Type} (i:I) (f:A i→B) (h:Hue E.a (x i) k f):
  Hue E.a (piAir (F:=E) x) k (fun z=>f (z i)):=
 letI:=Fintype.ofFinite I;(hue_pi ..).mpr h
end OAI.NumberTheory.EllipticRank.Gate
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable (E) (A:Problem ι) (R I:Type) (k:ℕ)
section Fresh
variable [Finite R] [Finite I]
def xPad:Station E.C (X A R I k):=
 piAir (F:=E) fun _=>piAir (F:=E) fun _=>piAir (F:=E) fun x=>
  sectorStation E.C E.a (A.sx x) (Bits k)
def fuel:Station E.C (Y A R):=
 piAir (F:=E) fun _=>piAir (F:=E) fun y=>sectorStation E.C E.a (A.sy y) Dig
lemma xPad_hue (r i x):Hue E.a (xPad E A R I k) (A.sx x) (fun f=>f r i x):=
 by
  unfold xPad
  refine hueAir (A:=fun _=>I→A.X→Bits k) r (fun f=>f i x) ?_
  refine hueAir (A:=fun _=>A.X→Bits k) i (fun g=>g x) ?_
  exact hueAir x id (fresh_hue _ _ _ _)
lemma fuel_hue (r y):Hue E.a (fuel E A R) (A.sy y) (fun g=>g r y):=
 by
  unfold fuel
  refine hueAir (A:=fun _=>A.Y→Dig) r (fun g=>g y) ?_
  exact hueAir y id (fresh_hue _ _ _ _)
lemma xCap_sum:
  xCap E A R I k=
   ∑ᶠ _:R, ∑ᶠ _:I, ∑ᶠ x,(A.sx x).mass*Real.log (Nat.card (Bits k))*(E.D/E.Z):=by
 let:=Fintype.ofFinite R
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite A.X
 simp [xCap,finsum_eq_sum_of_fintype,←Finset.sum_mul,Bits,Nat.card_eq_fintype_card,ZMod.card,Real.log_pow]
 ring
lemma yCap_sum:
  yCap E A R= ∑ᶠ _:R, ∑ᶠ y,(A.sy y).mass*Real.log (Nat.card Dig)*(E.D/E.Z):=by
 let:=Fintype.ofFinite R
 let:=Fintype.ofFinite A.Y
 simp [yCap,finsum_eq_sum_of_fintype,←Finset.sum_mul,Dig,Nat.card_eq_fintype_card,ZMod.card]
 ring
lemma xPad_open:OpenAir E (xPad E A R I k) (xCap E A R I k):=by
 rw [xCap_sum]
 exact .pi fun _=> .pi fun _=> .pi fun _=> .sector ..
lemma fuel_open:OpenAir E (fuel E A R) (yCap E A R):=by
 rw [yCap_sum]
 exact .pi fun _=> .pi fun _=> .sector ..
end Fresh
variable {E A R I k}
def XTyped (f:E.Ω→X A R I k):= ∀r i x,Typed (A.sx x) (fun t=>f t r i x)
def YTyped (g:E.Ω→Y A R):= ∀r y,Typed (A.sy y) (fun t=>g t r y)
def ZTyped (z:E.Ω→Z A R I k):= ∀r i p,Typed (A.sz p) (fun t=>z t r i p)
variable {f f' :E.Ω→X A R I k} {g:E.Ω→Y A R}
lemma XTyped.add (h:XTyped f) (j:XTyped f'):XTyped (f+f'):=
 fun r i x=>(h r i x).add (j r i x)
variable [Finite R] [Finite I]
lemma XTyped.cheap (h:XTyped f):Cheap f (xCap E A R I k):=by
 rw [xCap_sum]
 exact .pi fun r=> .pi fun i=> .pi fun x=> .typed (h r i x)
lemma YTyped.cheap (h:YTyped g):Cheap g (yCap E A R):=by
 rw [yCap_sum]
 exact .pi fun r=> .pi fun y=> .typed (h r y)
lemma xPad_typed (s:E.lex.Seat (xPad E A R I k)):XTyped s.sym:=
 fun r i x=>(xPad_hue E A R I k r i x).seat s
lemma fuel_typed (s:E.lex.Seat (fuel E A R)):YTyped s.sym:=
 fun r y=>(fuel_hue E A R r y).seat s
end Drum
end Apex
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E:Env} {τ:E.Trace} {A B:Exact E.Ω}
variable {F G:Type} {f:E.Ω→F} {g:E.Ω→G}
lemma tap_pair_lo (d):tap f d+tap g d≤ tap (fun t=>(f t,g t)) d:=
 Test.both (Test.exact_le.mpr fun _ _ a=>congrArg Prod.fst (a.eq le_rfl))
  (Test.exact_le.mpr fun _ _ a=>congrArg Prod.snd (a.eq le_rfl))
lemma tap_pair_hi (d):tap (fun t=>(f t,g t)) d≤ tap f d+tap g d:=
 Test.exact_le.mpr fun _ _ a=>Prod.ext (a.eq Test.fst_le) (a.eq Test.snd_le)
lemma H_taps (h:τ.Good A) (l:τ.Live A f) (m:τ.Live A g):
  τ.H A (fun t=>(f t,g t))= τ.p (A.stamp 0+(tap f 1+tap g 1)):=
 (h.read (l.pair m) 1).p_congr (add_le_add le_rfl (tap_pair_hi 1))
  (add_le_add le_rfl (tap_pair_lo 1))
lemma H_pair_eq {s:Finset E.Root}
  (h:τ.Good A) (j:(start s).Good B) (d:Disjoint τ.roots s)
  (l:τ.Live A f) (m:(start s).Live B g):
  (τ.enlarge s).H (A+B) (fun t=>(f t,g t))= τ.H A f+(start s).H B g:=by
 rw [H_taps (h.enlarge j d) (l.enlarge_left _ _) (m.enlarge_right _ _),
  Test.add_stamp,add_add_add_comm]
 exact (h.read l 1).enlarge_p (j.read m 1) d
variable {p:Station E.C G} (w:E.Seat p)
lemma H_self:(start {w.root}).H (tap w.sym) w.sym=E.rate p:=
 ((w.good 0).read .refl 1).p_congr
  (Test.both (Test.exact_mono zero_le_one) le_rfl) Test.snd_le
  |>.trans ((w.p_start 1).trans (one_mul _))
lemma H_fresh (h:τ.Good A) (n:w.root∉ τ.roots) (l:τ.Live A f):
  (τ.enlarge {w.root}).H (A+tap w.sym) (fun t=>(f t,w.sym t))= τ.H A f+E.rate p:=by
 rw [H_pair_eq h (w.good 0) (by simpa) l .refl,H_self]
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Trampoline
open Trace
variable {X Y F:Type} [AddCommGroup X] [AddCommGroup Y]
 {fuel:Station E.C F} {f:E.Seat fuel} {p:Station E.C X}
 {x:E.Ω→X} {y:E.Ω→Y} {yp:E.Seat p→E.Ω→Y}
 {m b cap loss ε:ℝ} {A:Exact E.Ω}
lemma joint (h:Trampoline f p x y yp m b cap loss ε) (z:E.Seat p)
  {τ:E.Trace} {u v}
  (l:τ.Bid none (A+tap x+tap f.sym m+tap y (1+b)+tap z.sym) u)
  (r:τ.Bid none (A.stamp 0+tap x+tap f.sym+tap z.sym 1) v):
  τ.Bid none
    (A+tap x 1+tap f.sym m+tap z.sym 1+tap (yp z) (2+b))
    (u+cap+ ε+(v+ ε)):=by
 have i:=l.use (h.copy z _) (Test.tap_add (by exact (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))) (by exact Test.snd_le))
 have j:=i.use (h.forward z _) (by exact (Test.both Test.snd_le (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))))
 have left:τ.Bid none
    (A+tap (x+z.sym) 1+tap f.sym m+tap z.sym+tap (yp z) (1+b))
    (u+cap+ ε):=
  j.down (Test.both (by exact (Test.both (Test.both (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ le_rfl)))))) (Test.subleft _ Test.snd_le)) (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))) (Test.subleft _ (Test.subleft _ Test.snd_le)))) (Test.tap_of_sum y (by exact Test.snd_le) (by exact (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))))
 have right:=r.use (h.up z _) (by exact (Test.both Test.snd_le (Test.subleft _ Test.snd_le)))
 let B:=A.stamp 0+tap x+tap f.sym+tap z.sym 1+
  tap (yp z) 1+tap (x+z.sym)
 have right' :τ.Bid none B (v+ ε):=
  right.down (Test.both le_rfl (Test.tap_add (by exact (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))) (by exact Test.subtap (Test.subleft _ Test.snd_le) (by norm_num))))
 apply left.stitch right'
 refine Test.Stitch.down
  (T:=A+tap f.sym m+tap z.sym 1+tap (x+z.sym) 1+tap (yp z) (2+b))
  (by exact (Test.Stitch.add (Test.Stitch.add (Test.Stitch.add (Test.Stitch.add (Test.Stitch.retain_plain (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ le_rfl)))) (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ le_rfl))))))
    (Test.Stitch.tap m 0 (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) (by linarith only)))
    (Test.Stitch.tap 0 1 (Test.subleft _ Test.snd_le) (Test.subleft _ (Test.subleft _ Test.snd_le)) (by linarith only)))
    (Test.Stitch.tap 1 0 (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) Test.snd_le (by linarith only)))
    (Test.Stitch.tap (1+b) 1 Test.snd_le (Test.subleft _ Test.snd_le) (by linarith only)))) ?_
 exact Test.both (Test.both (Test.both (Test.both (by exact (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ le_rfl)))))
  (Test.tap_of_add z.sym (by exact (Test.subleft _ Test.snd_le)) (by exact (Test.subleft _ (Test.subleft _ Test.snd_le))))) (by exact (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))) (by exact (Test.subleft _ (Test.subleft _ Test.snd_le)))) (by exact Test.snd_le)
lemma bounce (h:Trampoline f p x y yp m b cap loss ε):
  Bounce f x y m b (loss+3*ε):=by
 classical
 intro τ fresh A g
 let ρ:=τ.enlarge {f.root}
 let M:=A+tap x+tap f.sym m+tap y (1+b)
 have base:ρ.Good M:=by
  refine (f.add_good g fresh m).tap ((h.xknown _).trans ?_) _
  exact .blind (by simp only [tap,Test.add_stamp,Test.exact_stamp];exact (Test.both (Test.subleft _ Test.snd_le) Test.snd_le))
 obtain ⟨z,out⟩:=Seat.exists_fresh p ρ.roots
 let σ:=ρ.enlarge {z.root}
 let c:=E.rate p
 let e:=E.rate fuel
 have startBid:σ.Bid none (M+tap z.sym) (ρ.p M):=by
  simpa [z.add_p base out] using (z.add_good base out 0).bid
 have shift (d s):σ.Bid none
    (A.stamp 0+tap x+tap f.sym d+tap z.sym s)
    (d*e+s*c):=by
  have r:=(z.add_good (f.add_good (g.stamp 0) fresh d) out s).bid
  rw [z.add_p _ out,f.add_p _ fresh,g.zero,zero_add] at r
  simpa [tap,e,c] using r
  · exact g.stamp 0
  · exact f.add_good (g.stamp 0) fresh d
 let T:=tap z.sym+tap f.sym+tap (yp z) 1
 have finalBid:σ.Bid none ((A+tap x 1)+T)
    (ρ.p M+cap+3*ε-m*e):=by
  have l:=h.joint z startBid (shift 0 1)
  have r:=(shift (-m) (-1)).use (h.down z _) (by exact (Test.both Test.snd_le (Test.subleft _ Test.snd_le)))
  refine (l.stitch r ?_).mono (by linarith only)
  exact (Test.Stitch.add (Test.Stitch.add (Test.Stitch.retain_plain (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ le_rfl)))) (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ le_rfl)))))
    (Test.Stitch.tap 1 0 (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) (by linarith only)))
    (Test.Stitch.add (Test.Stitch.add (Test.Stitch.tap 1 (-1) (Test.subleft _ Test.snd_le) (Test.subleft _ Test.snd_le) (by linarith only))
    (Test.Stitch.tap m (-m) (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ (Test.subleft _ Test.snd_le)) (by linarith only)))
    (Test.Stitch.tap (2+b) (-(1+b)) Test.snd_le Test.snd_le (by linarith only))))
 have zv:z.root∉ τ.roots∧f.root≠z.root:=by
  simp [ρ] at out
  exact ⟨out.1,Ne.symm out.2⟩
 let s:Finset E.Root:={f.root,z.root}
 have d:Disjoint τ.roots s:=by simp [s,fresh,zv.1]
 have σ_eq:σ= τ.enlarge s:=by simp [σ,ρ,s, ←enlarge_union]
 have feet:(start s).Good (tap z.sym+tap f.sym):=by
  have a:=f.add_good (z.good 0) (by simp [zv.2]) 0
  rw [start_enlarge,Finset.union_comm,Finset.singleton_union] at a
  exact a
 have r:(start s).Good T:=feet.tap (h.pknown z _) _
 have act:cap≤(start s).p T+loss:=by
  simpa [H,tap] using h.active z zv.2
 have l:τ.Good (A+tap x 1):=
  g.transfer (.blind (by simp [tap])) (.blind (by simp [tap]))
 rw [σ_eq] at finalBid
 have price:=finalBid.cold (l.enlarge r d)
 rw [l.enlarge_p r d] at price
 change _+m*e≤ ρ.p M+_
 linarith only [price,act]
end Trampoline
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Warm
variable (p:Rep S) (i:State S)
 [Finite α] [Nonempty α] {I:Type} [Fintype I] {σ:Arch K}
 {b:I→Band} {z:I→α→𝓞 K} {u:α→β} {s d e ε:ℝ}
 (c:Cert b z u σ d)
def root:Ledger (mk i) α:=
 stamp (mk i) 0 id
def ground (u:α→β) (d e s:ℝ):=
 root i+marks i d e u+stamp (mk i) (S.core (-s)) id
def pad (u:α→β) (d s:ℝ):=
 root i+stamp (mk i) (S.core d) u+stamp (mk i) (S.core (-s)) id
lemma pad_le:pad i u d s≤ ground i u d e s:=
 (add_le_add) (add_le_add le_rfl (le_add_of_nonneg_right (stock_stamp ..).pos)) le_rfl
lemma ground_price (u:α→β) (hd:0<d) (he:0<e)
  (hs:e≤ s) (hε:0< ε):
  ∀ᶠ i in p.f,Pay (ground i u d e s)
   (s*mass α+d*rangeLog u+3*ε) (root i):=by
 have x:dist 0 d=d:=by rw [dist_comm,Real.dist_eq,sub_zero,abs_of_pos hd]
 have y:dist 0 (-e)=e:=by rw [Real.dist_eq,zero_sub,neg_neg,abs_of_pos he]
 have w:dist (-e) (-s)= s-e:=by rw [Real.dist_eq,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr hs)]
 filter_upwards [transfer p u x hε,transfer p (@id α) y hε,transfer p (@id α) w hε]
  with i cue fore aft
 rw [Scene.core_zero] at cue fore
 have hand:Hand (root i (α:=α)) (root i):=(stock_stamp ..).hand
 refine ((aft.use (stock_stamp ..).hand.before.before).trans
  (((cue.over (stamp_mono _ (fun _ _=>congrArg u))).add fore).use (hand.add hand))).budget ?_
 rw [show rangeLog (@id α)= mass α by simp [mass,rangeLog]]
 linarith
lemma dominates (r:I→ℝ): ∃M:ℝ,0<M∧ ∀j,r j≤M:=by
 obtain ⟨b,h⟩:=(Set.finite_range r).bddAbove
 exact ⟨max 1 b,lt_max_of_lt_left zero_lt_one,fun j=>le_max_of_le_right (h ⟨j,rfl⟩)⟩
lemma setup (he: ∀j,c.reach≤e*(b j).b)
   {r:I→ℝ} (hr: ∀j,0≤r j) (hε:0< ε):
   ∀ᶠ i in p.f, ∃C:I→Socket α,
     Pay (∑j,center i (C j) (r j)) (c.theta+ ε+ ε) (root i)∧
     ∀j, ∃L R,
      Meld u (fun x=>σ (z j x)) (C j) L R∧
      wraps u (b j).a d (c.g j) (r j) i.t ε L∧
      wraps id (b j).b e (c.h j) (r j) i.t ε R:=by
 obtain ⟨M,hM,hm⟩:=dominates r
 filter_upwards [p.good.temp.eventually (c.factor _ _ hM hε),
   vent p _ (rows_limit hr) (@id α) hε] with i hi v
 obtain ⟨C,L,R,meld,box,left,right⟩:=hi
 have g (j):=mul_le_mul_of_nonneg_right (hm j) (pos i).le
 have a (j) (k:Seat (r j) i.t):=(seg_le (mul_nonneg (hr j) (pos i).le) k).trans (g j)
 refine ⟨C,?_,?_⟩
 · simp only [center,kiosk_sum]
   exact v.post _ _ (fun x y h=>by rw [show x=y from h]) (fun _ _=>box _ _ _ (fun _=>a ..) (fun _=>a ..))
 · intro j
   refine ⟨_,_,meld j,fun x k l hl hk=>left _ _ _ _ hl (hk.trans (g j)), ?_⟩
   intro x k l hl hk
   exact (right j x k l hl (hk.trans (g j))).trans (Real.exp_le_exp.mpr
     (add_le_add (mul_le_mul_of_nonneg_right (he j) (by exact sub_nonneg.mpr (by exact_mod_cast hl))) le_rfl))
def flight (σ:Arch K) (b:I→Band) (z:I→α→𝓞 K) (u:α→β)
  (d s:ℝ) (r:I→ℝ):=
 pad i u d s+ ∑j,load i σ (point (b j) (z j) s) (r j)
def ceiling (s:ℝ):=s*(mass α+ ∑j,(b j).rate)+d*rangeLog u+c.bound
omit [Nonempty α] in
lemma Pay.release {i:State S} {u v:Ledger (mk i) α} {c a b:ℝ}
  (h:Pay u c v) (g:cost v≤a) (le:a+c≤b):
  cost u≤b:=
 (cost_mono h.le).trans (by
  rw [cost_coin]
  refine (add_le_add g le_rfl).trans ?_
  rwa [←EReal.coe_add,EReal.coe_le_coe_iff])
lemma transport (hd:0<d) (hε:0< ε):
  ∀ᶠ s in atTop, ∀(p:Rep S) (r:I→ℝ),(∀j,0≤r j)→
   ∀ᶠ i in p.f,cost (flight i σ b z u d s r)≤ ↑(ceiling c s+ ε):=by
 obtain ⟨e,he,dom⟩:=dominates fun j=>c.reach/(b j).b
 have reach (j):=(div_le_iff₀ (b j).pos').mp (dom j)
 let δ:=ε/(6+10*Fintype.card I)
 have hδ:0< δ:=by unfold δ;positivity
 filter_upwards [eventually_all.mpr (fun j=>
   dispatch (S:=S) σ (b j) (z j) u hd he (c.gauge_g j) (c.gauge_h j) hδ),
   eventually_ge_atTop e] with s hs se p r hr
 filter_upwards [eventually_all.mpr (fun j=>hs j _ (hr j) p),
  setup p c reach hr hδ,ground_price p u hd he se hδ,
  hub (α:=α) p hδ] with i send fix price zero
 obtain ⟨C,ctr,R⟩:=fix
 choose L R meld left right using R
 have t:=pay_sum (fun j=>send j _ _ _ (meld j) (left j) (right j))
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at t
 have g:Hand (ground i u d e s) (root i+ ∑_:I,marks i d e u):=
  (stock_stamp ..).hand.more.more.add (hand_sum fun _ _=>
   ((stock_stamp ..).add (stock_stamp ..)).hand.before.more)
 refine ((((t.trans (ctr.after _)).use g).trans price).sub
  (add_le_add (pad_le i) le_rfl)).release zero ?_
 simp only [tariff,ceiling,Cert.bound,Finset.sum_const,Finset.card_univ,
  nsmul_eq_mul,Finset.sum_add_distrib, ←Finset.mul_sum]
 have eq:δ*(6+10*(Fintype.card I:ℝ))= ε:=
  div_mul_cancel₀ _ (by positivity)
 linear_combination eq.le
omit [Finite α] [Nonempty α] in
lemma interior_cluster (hs:0< s):
  Interior (cluster S b z s):=by
 refine ⟨valid_id.sep.add.add, ?_⟩
 simp [Strict,cluster,Multiset.mem_sum,Config.mask]
 intro
 exact hs
lemma ticket_cert [NumberField K] (m:Mean (Rep S)) (M:Mesh)
  (hd:0<d) (hε:0< ε):
  ∀ᶠ s in atTop, ∀n,0<n→
   ticket m σ M n (cluster S b z s+record (S.core d) u)≤ceiling c s+ ε:=by
 filter_upwards [eventually_gt_atTop 0,transport (S:=S) c hd hε] with s hs h n hn
 have hx:(cluster S b z s+record (S.core d) u).Valid:=(interior_cluster hs).record.valid
 refine (play_quote m (.arch σ 1 zero_lt_one) M hn hx).le' (quote_const ..) fun p=> ?_
 let Z j:=point (b j) (z j) s
 let r (o:I→Pick n) (j):=radius M (Z j) (o j)
 filter_upwards [eventually_all.mpr fun o=>h p (r o) (fun _=>radius_nn ..)] with i hot
 apply peak_le hn hx.sep
 rw [cluster,add_right_comm _ (∑_,_),add_right_comm _ (record (S.core (-s)) _)]
 simp only [map_add,map_sum,boxes_record,Config.mask,boxes_sensor,Set.singleton_add_singleton]
 rintro _ ⟨_,rfl,_,hm,rfl⟩
 obtain ⟨g,hg,rfl⟩:=(Set.mem_finsetSum ..).mp hm
 choose o ho using fun j=>hg (Finset.mem_univ j)
 calc
  _≤cost (repeatBy (Fin n) (flight i σ b z u d s (r o))):=by
   apply cost_mono
   simp only [flight,pad,map_add,map_sum]
   refine add_le_add le_rfl (Finset.sum_le_sum fun j _=> ?_)
   rw [←ho]
   exact packet_load i σ M hs.le hn _
  _≤_:=by
   rw [cost_repeatBy,Fintype.card_fin,←nsmul_eq_mul,EReal.coe_nsmul]
   exact nsmul_le_nsmul_right (hot o) _
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open Classical
open Transfer.Prog
private theorem plotLive114 {J:Probe} {u:J→Slot} (h:NSA.Plot u):
  NSA.Plot (fun j=>z.Live (u j)):=by
 have q:=Lift.plot_map Stamp.toBand h
 have a:=Lift.plot_map (fun r:ℝ=>r⁻¹) (Lift.plot_map Band.a q)
 have l {x:J→Hy ℝ} (f:NSA.Plot x):NSA.Plot (fun i=>x i≤z.slotCap):=
  legal_truth.map (Lift.plot_map₂ (fun r t:ℝ=>r≤ t) f (legal_auto z.slotCap J))
 exact (legal_and.map (l (Lift.plot_map Band.b q))).app
  ((legal_and.map (l a)).app (l (Lift.plot_map Stamp.t h)))
private theorem plotBerth114 {J:Probe} {d:J→HPrime} {u:J→Slot} {a:J→Mode}
  (hp:NSA.Plot d) (hs:NSA.Plot u) (ha:NSA.Plot a):
  NSA.Plot (fun j=>z.berth (p:=d j) (u j) (a j)):=by
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) hp) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) hs) ha)
private theorem plotOne114 {J:Probe} {d:J→HPrime} (hp:NSA.Plot d):
  NSA.Plot (fun j=>(1:z.Pen (d j))):=by
 refine plot_read _ _ _ ?_
 repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
set_option maxHeartbeats 750000 in
private theorem plotStroke114 {J:Probe} {d:J→HPrime}
  {X:∀ j,z.soil (d j)} (hp:NSA.Plot d) (hx:NSA.Plot X) (n:Hy ℕ):
  NSA.Plot (fun j=>Params.Wind.blow (z.stroke n) (X j)):=by
 have a:NSA.Plot (fun j=>z.rhythm (p:=d j) n):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have b:NSA.Plot (fun j=>z.stroke (p:=d j) n):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact a | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have e:NSA.Plot (fun j=>(z.stroke (p:=d j) n).pen):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact b | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 refine plot_read _ _ _ ?_
 repeat' first | exact hx | exact e | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
private theorem strip114 {J:Probe} {u:J→Hy ℝ} (h:NSA.Plot u):
  NSA.Plot (fun j=>z.Strip (u j)):=
 (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b)
  (legal_auto (0:Hy ℝ) J) h))).app
  (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) h (legal_auto z.bar J)))
private theorem geom114 {J:Probe} {d:J→HPrime} {s t:J→Slot}
   (p:NSA.Plot d) (u:NSA.Plot s) (v:NSA.Plot t):
   NSA.Plot (fun i=>z.rimLens (p:=d i) (s i) (t i))∧
   NSA.Plot (fun i=>z.ovalLens (p:=d i) (s i) (t i)):=by
 refine ⟨plotStroke114 z p ?_ 2,plotStroke114 z p ?_ 2⟩
 · exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) p) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) u) v)
 · have a:=plotBerth114 z p u (legal_auto Mode.canon J)
   have c:=plotBerth114 z p v (legal_auto Mode.canon J)
   refine plot_read _ _ _ (plot_push _ _ (plot_push _ _ ?_ a) c)
   repeat' first | exact p | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
variable {z} {s t:Slot} {k:(fixed Nat)}
namespace Axis
variable (h:z.SplitJoint s t p)
include h
set_option synthInstance.maxSize 2048 in
lemma polaris_stern (g:(Params.Wind.blow (z.stroke 1) (z.plain (p:=p) s))≤z.slit s t):
  (z.polaris (p:=p) s t).Sends (z.stern s .canon) (z.rimLens s t):=by
 rw [←Rod.pull_iff,rimLens,Wind.pull_blow,h.pull_polaris,stern,
  ←z.stroke_four_two,Wind.swap,Wind.le_iff]
 exact (z.stroke_anti (by norm_num:(1:(fixed Nat))≤4) _).trans g
set_option synthInstance.maxSize 2048 in
lemma polaris_bow:
  (z.polaris (p:=p) s t).Sends (z.bowtop s .canon) (z.ovalLens s t):=
 (Wind.sends ..).mpr h.sends_polaris
set_option synthInstance.maxSize 2048 in
lemma polaris_full:
  z.ovalLens (p:=p) s t≤
   z.rimLens s t⊔(z.polaris s t).send (z.bowtop s .canon):=by
 rw [ovalLens,rimLens,bowtop,Wind.send_blow,←Wind.sup,Wind.le_iff]
 exact h.polaris_onto
end Axis
namespace LensOnAir
variable (h:z.LensOnAir s t p)
include h
set_option synthInstance.maxSize 2048 in
lemma portSide:
  Model (z.hull s p .canon) (z.stern (p:=p) s .canon) (z.bowtop s .canon):=by
 obtain ⟨_,h⟩:=h;exact z.model_hull h.has h.low z.valid_canon
set_option synthInstance.maxSize 2048 in
lemma starSide:
  Model (z.hull t p .canon) (z.stern (p:=p) t .canon) (z.bowtop t .canon):=by
 obtain ⟨_,h⟩:=h;exact z.model_hull h.has h.high z.valid_canon
end LensOnAir
variable (z)
set_option synthInstance.maxSize 2048 in
def sightLo (s t:Slot) (p:HPrime):
  (HX.Hom ((z.hull s p .canon).obj) ((z.glass s t p).obj)):=
 render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris s t)
  (fun h _=>⟨h.portSide.fits,h.glass⟩)
set_option synthInstance.maxSize 2048 in
def sightAux (s t:Slot) (p:HPrime):
  (HX.Hom ((z.hull t p .canon).obj) ((z.glass s t p).obj)):=
 render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris t s)
  (fun h _=>⟨h.starSide.fits,h.glass'⟩)
set_option synthInstance.maxSize 2048 in
def sightHi (s t p):= -(z.sightAux s t p)
set_option synthInstance.maxSize 2048 in
theorem legal_sightLo:Legal z.sightLo:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ t=>plot_fun fun J l d p=>?_
 have a:=(s.reindex i).reindex l
 have b:=t.reindex l
 have x:=plotBerth114 z p a (legal_auto Mode.canon J)
 have g:=geom114 z p a b
 have v:=(z.legal_render.map p).app (((z.legal_LensOnAir.map a).app b).app p)
 have w:=(v.app (((z.legal_hull.map a).app p).app (legal_auto Mode.canon J))).app (((z.legal_glass.map a).app b).app p)
 have u:=(((w.app (plotStroke114 z p x 6)).app (plotStroke114 z p x 2)).app g.1).app g.2
 refine (u.app ?_).app (plot_proof fun _ h _=>⟨h.portSide.fits,h.glass⟩)
 refine plot_read _ _ _ (plot_push _ _ (plot_push _ _ ?_ a) b)
 repeat' first | exact p | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
set_option synthInstance.maxSize 2048 in
theorem legal_sightAux:Legal z.sightAux:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ t=>plot_fun fun J l d p=>?_
 have a:=(s.reindex i).reindex l
 have b:=t.reindex l
 have x:=plotBerth114 z p b (legal_auto Mode.canon J)
 have g:=geom114 z p b a
 have v:=(z.legal_render.map p).app (((z.legal_LensOnAir.map a).app b).app p)
 have w:=(v.app (((z.legal_hull.map b).app p).app (legal_auto Mode.canon J))).app (((z.legal_glass.map a).app b).app p)
 have u:=(((w.app (plotStroke114 z p x 6)).app (plotStroke114 z p x 2)).app g.1).app g.2
 refine (u.app ?_).app (plot_proof fun _ h _=>⟨h.starSide.fits,h.glass'⟩)
 refine plot_read _ _ _ (plot_push _ _ (plot_push _ _ ?_ b) a)
 repeat' first | exact p | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
set_option synthInstance.maxSize 2048 in
theorem legal_sightHi:Legal z.sightHi:=
 legal_fun fun _ _ hs=>plot_fun fun _ r _ ht=>plot_fun fun J t _ hp=>
  Plot.app (Plot.app (Plot.app (HX.Hom.legal_neg J)
   (Stage.legal_obj.map (((z.legal_hull.map (ht.reindex t)).app hp).app
    (legal_auto Mode.canon J))))
   (Stage.legal_obj.map (((z.legal_glass.map ((hs.reindex r).reindex t)).app (ht.reindex t)).app hp)))
   (((z.legal_sightAux.map ((hs.reindex r).reindex t)).app (ht.reindex t)).app hp)
namespace Hinge
variable {z} (h:z.Hinge s t p k)
include h
set_option synthInstance.maxSize 2048 in
lemma plot_Lo:
  Plot _ _ (z.sightLo s t p) (z.stern s .canon) (z.bowtop s .canon)
   (z.rimLens s t) (z.ovalLens s t) (z.polaris (p:=p) s t):=
 plot_render h.air h.has (Axis.polaris_stern (z:=z) h.split h.stroke_slits.1) (Axis.polaris_bow (z:=z) h.split)
set_option synthInstance.maxSize 2048 in
lemma plot_aux' :
  Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
   (z.rimLens t s) (z.ovalLens t s) (z.polaris (p:=p) t s):=
 plot_render h.air h.has (Axis.polaris_stern (z:=z) h.split.swap h.stroke_slits.2)
  (Axis.polaris_bow (z:=z) h.split.swap)
set_option synthInstance.maxSize 2048 in
lemma plot_aux:
  Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
   (z.rimLens s t) (z.ovalLens s t) (z.polaris (p:=p) t s):=by
 rw [rim_swap,oval_swap];exact h.plot_aux'
set_option synthInstance.maxSize 2048 in
lemma marks_Lo:
  Marks _ (z.sightLo s t p).ker ((Params.Wind.blow (z.stroke 2) (z.slit (p:=p) s t))):=by
 have m:=h.plot_Lo.ker
 rwa [rimLens,Wind.pull_blow,h.split.pull_polaris] at m
set_option synthInstance.maxSize 2048 in
lemma full_Lo:(z.sightLo s t p).Surjective:=
 h.plot_Lo.surj h.air.portSide h.air.glass (Axis.polaris_full (z:=z) h.split)
set_option synthInstance.maxSize 2048 in
lemma marks_Hi:
  Marks _ (z.sightHi s t p).ker ((Params.Wind.blow (z.stroke 2) (z.slit (p:=p) t s))):=by
 have e:(z.sightHi s t p).ker=(z.sightAux s t p).ker:=by
  apply HX.Obj.Sub.ext;intro;simp [sightHi,Hom.mem_ker,Hom.neg_apply]
 rw [e]
 have m:=h.plot_aux'.ker
 rwa [rimLens,Wind.pull_blow,h.split.swap.pull_polaris] at m
set_option synthInstance.maxSize 2048 in
lemma full_Hi:(z.sightHi s t p).Surjective:=by
 have g:=h.plot_aux'.surj h.air.starSide h.air.glass' (Axis.polaris_full (z:=z) h.split.swap)
 intro _ x;obtain ⟨y,e⟩:=g (-x)
 exact ⟨y,by rw [sightHi,Hom.neg_apply,e,neg_neg]⟩
end Hinge
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
private theorem sum114 {G:Scale} {x y r:G.R} {a b c d:fixed ℝ}
  (u:AlmostEq G.v (a+(b-c)) d) (e:AlmostEq G.v x.val a)
  (j:AlmostEq G.v b y.val) (k:AlmostEq G.v c r.val):x=G.res d-(y-r):=by
 rw [eq_sub_iff_add_eq]
 have w:AlmostEq G.v d (x+(y-r)).val:=by
  rw [Scale.R.val_add,Scale.R.val_sub]
  exact AlmostEq.trans (AlmostEq.symm u) (AlmostEq.add (AlmostEq.symm e) (AlmostEq.sub j k))
 exact (Scale.res_eq w).symm
private theorem bar114:z.G.Mod z.bar:=z.gaps.2.2.2.1.mono z.rG.le
variable (hp:z.Has p) (hs:z.Live s)
include hp hs
set_option synthInstance.maxSize 2048 in
lemma vol_stern (a):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.vol (z.stern (p:=p) s a) (z.bowtop s a)) (z.bar*s.mu)):=by
 rw [stern,bowtop, ←stroke_four_two,Wind.swap,Wind.vol]
 exact z.vol_gust hp hs (bar114 z) (z.beats_bar p) a
omit hp hs in
set_option synthInstance.maxSize 2048 in
lemma payload {w} (h:z.G.Mod w):z.B*z.G.res w=z.G.res (z.bar*w):=
 (Scale.res_mul (bar114 z) h).symm
set_option synthInstance.maxSize 2048 in
lemma free_hull₂:
  (z.hull₂ s p).obj.Free (2*z.B) (z.unit*z.G.res s.mu):=
 (z.model_hull₂ hp hs).free_eight rfl (by
  have e:=(z.model_hull₂ hp hs).size.trans
   (z.vol_gust hp hs ((B35.twoMod z.G).mul (bar114 z)) (z.beats_full p) _)
  rw [mul_left_comm _ z.unit,mul_comm z.unit,←div_eq_iff z.unit_pos.ne']
  rw [show 2*z.B=z.G.res (2*z.bar) by rw [Scale.res_mul (B35.twoMod z.G) (bar114 z),Scale.res_ofNat],←Scale.res_mul ((B35.twoMod z.G).mul (bar114 z)) (hs.mu.2.mono (WdB105.dockScale z.toParams))]
  exact (Scale.res_eq e.symm).symm)
set_option synthInstance.maxSize 2048 in
lemma free_hull (a):
  (z.hull s p a).obj.Free z.B (z.unit*z.G.res s.mu):=
 (z.model_hull_any hp hs a).free_four (z.stroke_four_two _) (by
  rw [mul_left_comm _ z.unit,mul_comm z.unit,←div_eq_iff z.unit_pos.ne']
  rw [z.payload (hs.mu.2.mono (WdB105.dockScale z.toParams))]
  exact (Scale.res_eq ((z.model_hull_any hp hs a).size.trans (z.vol_stern hp hs _)).symm).symm)
variable (ha:z.Valid a) (hb:z.Valid b)
include ha hb
set_option synthInstance.maxSize 2048 in
lemma stern_top:z.stern (p:=p) s a≤z.bowtop s b:=
 z.stroke_inward hp hs (Grow.change ha z.gaps_buoy.1.le) (Grow.change hb z.gaps_buoy.1.le) (by norm_num)
set_option synthInstance.maxSize 2048 in
lemma carry_one_range (h:z.Visa (p:=p) s a b 1):
  Marks (z.hull s p b) (z.carry s p a b 1).range (z.bowtop (p:=p) s a):=by
 have:=(z.cruise_one hp hs ha hb h).range
  (z.model_hull hp hs ha) (z.model_hull hp hs hb)
 rwa [Rod.one_send,sup_of_le_right (z.stern_top hp hs hb ha)] at this
set_option maxHeartbeats 600000 in
set_option synthInstance.maxSize 2048 in
lemma carry_dim (h:z.Visa (p:=p) s a b 1):
  (z.carry s p a b 1).range.dim/z.unit=
   z.B*z.G.res s.mu-(z.wharf s p b-z.wharf s p a):=by
 have lo:=z.stern_top hp hs hb ha
 have hi:z.bowtop (p:=p) s a≤z.bowtop s b:=Wind.mono _ h.le
 have m:=z.model_hull hp hs hb
 have d:=z.vol_stern hp hs b
 have l:z.vol (z.bowtop (p:=p) s a) (z.bowtop s b)=z.drag s p b-z.drag s p a:=by
  rw [←z.debt_eq hi,drag_sub,bowtop,bowtop,debt_wind]
 rw [←z.vol_add m.link lo hi,l] at d
 rw [z.payload (hs.mu.2.mono (WdB105.dockScale z.toParams))]
 exact sum114 d (m.dim (z.carry_one_range hp hs ha hb h) lo hi)
  (z.wharf_follows hp hs hb) (z.wharf_follows hp hs ha)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {y w:(fixed Real)} {j:(fixed Nat)}
variable {s t:Slot} {a b:Mode}
open Transfer.Prog
variable (hp:z.Has p) (hs:z.Live s)
set_option synthInstance.maxSize 2048 in
lemma fits_sea (hp:z.Has p) (hx:z.Strip x):
  Fits (z.stage₂ p x) (z.sea (p:=p)) z.earth:=by
 rw [←z.wall_sea];exact z.master_fits₂ hp hx
set_option synthInstance.maxSize 2048 in
def launch₂ (s:Slot) (p:HPrime) (x:(fixed Real)):
  (HX.Hom ((z.stage₂ p x).obj) ((z.hull₂ s p).obj)):=
 render (z.Live s∧z.Strip x) _ _ _ _ _ _ 1
  (fun h hp=>⟨z.fits_sea hp h.2,z.model_hull₂ hp h.1⟩)
set_option synthInstance.maxSize 2048 in
def launch (s:Slot) (p:HPrime) (x:(fixed Real)):
  (HX.Hom ((z.stageY p x).obj) ((z.hull s p .canon).obj)):=
 render (z.Live s∧z.Strip x) _ _ _ _ _ _ 1
  (fun h hp=>⟨z.master_fitsY hp h.2,z.model_hull hp h.1 z.valid_canon⟩)
set_option synthInstance.maxSize 2048 in
theorem legal_launch:Legal z.launch:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ p=>plot_fun fun J l _ x=>?_
 have a:=(s.reindex i).reindex l
 have c:=p.reindex l
 have y:=plotBerth114 z c a (legal_auto Mode.canon J)
 have g:=(z.legal_render.map c).app ((legal_and.map (plotLive114 z a)).app (strip114 z x))
 have w:=(g.app ((z.legal_stageY.map c).app x)).app (((z.legal_hull.map a).app c).app (legal_auto Mode.canon J))
 have base {d:J→HPrime} (hp:NSA.Plot d):NSA.Plot (fun j=>z.tailstock (p:=d j))∧NSA.Plot (fun j=>z.stock (p:=d j)):=by
  have earth:NSA.Plot (fun j=>z.earth (p:=d j) (I:=z.L)):=by
   refine plot_read _ _ _ ?_
   repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have sea:NSA.Plot (fun j=>z.sea (p:=d j) (I:=z.L)):=by
   refine plot_read _ _ _ ?_
   repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have sup {X Y:∀ j,z.soil (d j)} (x:NSA.Plot X) (y:NSA.Plot Y):
    NSA.Plot (fun j=>X j⊔Y j):=by
   refine plot_read _ _ _ ?_
   repeat' first | exact y | exact x | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
  have raise {X:∀ j,z.soil (d j)} (x:NSA.Plot X):
    NSA.Plot (fun j=>z.raise (X j)):=sup sea (plotStroke114 z hp x 2)
  exact ⟨raise (plotStroke114 z hp earth 4),raise earth⟩
 have r:=base c
 exact (((((w.app r.1).app r.2).app (plotStroke114 z c y 6)).app (plotStroke114 z c y 2)).app (plotOne114 z c)).app
  (plot_proof fun _ h hp=>⟨z.master_fitsY hp h.2,z.model_hull hp h.1 z.valid_canon⟩)
set_option synthInstance.maxSize 2048 in
theorem legal_launch₂:Legal z.launch₂:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ p=>plot_fun fun J l _ x=>?_
 have a:=(s.reindex i).reindex l
 have c:=p.reindex l
 have y:=plotBerth114 z c a (legal_auto Mode.canon J)
 have g:=(z.legal_render.map c).app ((legal_and.map (plotLive114 z a)).app (strip114 z x))
 have w:=(g.app ((z.legal_stage₂.map c).app x)).app ((z.legal_hull₂.map a).app c)
 refine (((((w.app ?_).app ?_).app (plotStroke114 z c y 8)).app y).app (plotOne114 z c)).app (plot_proof fun _ h hp=>⟨z.fits_sea hp h.2,z.model_hull₂ hp h.1⟩)
 all_goals
  refine plot_read _ _ _ ?_
  repeat' first | exact c | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
section
set_option synthInstance.maxSize 2048 in
lemma earth_plain (s):z.earth≤z.plain (p:=p) s:=by rw [plain_eq];exact le_sup_left
set_option synthInstance.maxSize 2048 in
lemma stroke_two_four (K:z.soil p):(Params.Wind.blow (z.stroke 2) ((Params.Wind.blow (z.stroke 4) K)))=(Params.Wind.blow (z.stroke 6) K):=by
 rw [Wind.swap,stroke_four_two]
end
include hp hs
set_option synthInstance.maxSize 2048 in
lemma plot_launch₂ (hx:z.Strip x):
  Plot (z.stage₂ p x) (z.hull₂ s p) (z.launch₂ s p x)
   z.sea z.earth (z.baseboard (p:=p) s) (z.plain s) 1:=
 plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr (z.sea_plain hp hs))
  (Rod.sends_one.mpr (z.earth_plain s))
set_option synthInstance.maxSize 2048 in
lemma plot_launch (hx:z.Strip x):
   Plot (z.stageY p x) (z.hull s p .canon) (z.launch s p x)
    z.tailstock z.stock (z.stern (p:=p) s .canon) (z.bowtop s .canon) 1:=by
 have m:=z.model_hull hp hs z.valid_canon
 refine plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr ?_) (Rod.sends_one.mpr ?_)
 · exact sup_le m.low (by rw [stroke_two_four];exact Wind.mono _ (z.earth_plain s))
 · exact sup_le m.high (Wind.mono _ (z.earth_plain s))
set_option synthInstance.maxSize 2048 in
lemma clip_launch₂ (hx:z.Strip x) (l:t≤ s):
  (z.clipHull₂ s t p).comp (z.launch₂ s p x)=z.launch₂ t p x:=
 ((z.plot_clipHull₂ hp hs l).comp (z.plot_launch₂ hp hs hx)).eq
  (z.plot_launch₂ hp (hs.mono l) hx) (one_mul _)
set_option synthInstance.maxSize 2048 in
lemma clip_launch (hx:z.Strip x) (l:t≤ s):
  (z.clipHull s t p .canon).comp (z.launch s p x)=z.launch t p x:=
 ((z.plot_clipHull hp hs z.valid_canon l).comp (z.plot_launch hp hs hx)).eq
  (z.plot_launch hp (hs.mono l) hx) (one_mul _)
omit hs
variable {M:z.mat} (g:z.Pass x y M)
include g
set_option synthInstance.maxSize 2048 in
lemma plot_iy₂:
   Plot (z.stage₂ p x) (z.stage₂ p y) (z.vy₂ p x y M)
    (z.sea (p:=p)) z.earth z.sea z.earth (z.nib M):=
 ⟨z.sign_iy₂ hp g,z.fits_sea hp g.left.strip,z.fits_sea hp g.right.strip,
   z.nib_sea g.ok,z.nib_earth g.ok⟩
set_option synthInstance.maxSize 2048 in
lemma plot_iy:
   Plot (z.stageY p x) (z.stageY p y) (z.vy p x y M)
    (z.tailstock (p:=p)) z.stock z.tailstock z.stock (z.nib M):=
 ⟨z.sign_iy hp g,z.master_fitsY hp g.left.strip,z.master_fitsY hp g.right.strip,
   z.raise_send (z.nib_sea g.ok) ((Wind.sends ..).mpr (z.nib_earth g.ok)),
   z.raise_send (z.nib_sea g.ok) (z.nib_earth g.ok)⟩
include hs
set_option synthInstance.maxSize 2048 in
lemma launch_iy₂:
  (z.launch₂ s p y).comp (z.vy₂ p x y M)=(z.upright₂ s p M).comp (z.launch₂ s p x):=
 ((z.plot_launch₂ hp hs g.right.strip).comp (z.plot_iy₂ hp g)).eq
  ((z.cruise_upright₂ hp hs g.ok).comp (z.plot_launch₂ hp hs g.left.strip)) (by simp)
set_option synthInstance.maxSize 2048 in
lemma launch_iy:
  (z.launch s p y).comp (z.vy p x y M)=
   (z.upright s p .canon .canon M).comp (z.launch s p x):=
 ((z.plot_launch hp hs g.right.strip).comp (z.plot_iy hp g)).eq
  ((z.cruise_upright hp hs z.valid_canon g.ok).comp (z.plot_launch hp hs g.left.strip))
  (by simp)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
section
open HX.Obj
variable {G:Scale} {σ:Sig G} {C:HX G σ} {X Y Z:C.Obj}
set_option synthInstance.maxSize 2048 in
lemma tide_cost {f:(HX.Hom (X) (Z))} {g:(HX.Hom (Y) (Z))} {a:(HX.Hom (X) (X))} {b:(HX.Hom (Y) (Y))}
  {i:(HX.Hom (X) (Y))} {r:(HX.Hom (Y) (X))}
  (split:r.comp i=Hom.id _) (arc:r.comp b=a.comp r)
  (extends' :g.comp i= f) (full:(g.comp b).Surjective):
  Z.dim-(f.comp a).rank≤Y.dim-X.dim:=by
 have si {o} (x:X.El o):r (i x)=x:=by simpa using Hom.congr split x
 have decomp:(g.image r.ker)⊔(f.comp a).range= ⊤ :=by
  refine top_unique (fun _ z _=>Sub.mem_sup.mpr ?_)
  obtain ⟨y,rfl⟩:=full z
  have k:((r.ker).contains (b y-i (a (r y)))):=by
    simpa [Hom.mem_ker,si,sub_eq_zero] using Hom.congr arc y
  exact ⟨_,Hom.mem_image.mpr ⟨_,k,rfl⟩,_,(f.comp a).apply_mem_range (r y),
    by rw [←extends'];simp⟩
 have m:=Sub.dim_inf_add_sup (g.image r.ker) (f.comp a).range
 have rk:r.Surjective:=by intro _ x;exact ⟨_,si x⟩
 have d:=r.dim_ker_add_range
 rw [decomp,Sub.dim_top] at m
 rw [rk.range,Sub.dim_top] at d
 unfold Hom.rank
 linarith [(g.image r.ker⊓(f.comp a).range).dim_nonneg,g.dim_image_le r.ker]
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {y w:(fixed Real)} {j:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
lemma tide {Y:z.H.Obj} {f:(HX.Hom (z.Vy x p) (Y))} {a b:(fixed Real)}
  (hp:z.Has p) (hx:z.Width x)
  (h: ∀y,z.Width y→z.G.res x<z.G.res y→
   ∃g:(HX.Hom (z.Vy y p) (Y)),g.comp (z.vy p x y 1)= f∧(g.comp (z.lunar p y a b)).Surjective):
  (f.comp (z.lunar p x a b)).Surjective:=by
 rw [Hom.surjective_iff_dim_le_rank]
 by_contra! e
 let r:=(f.comp (z.lunar p x a b)).rank
 change r<Y.dim at e
 obtain ⟨d,pos,sm,gap⟩: ∃d,0<d∧d≤1∧(z.B*z.unit)*d<Y.dim-r:=by
  have u:=mul_pos z.B_pos z.unit_pos
  have v:=sub_pos.mpr e
  have w:0<2*(z.B*z.unit):=by positivity
  refine ⟨min 1 ((Y.dim-r)/(2*(z.B*z.unit))),lt_min zero_lt_one (div_pos v w),min_le_left .., ?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right ..) u.le)
  rw [←mul_div_assoc,div_lt_iff₀ w]
  nlinarith [mul_pos u v]
 let y:=x+d.val
 have dp:0≤d.val:=by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr pos.le
 have du:d.val≤1:=by simpa only [Scale.R.val_one] using Scale.R.val_le.mpr sm
 have hy:z.Width y:=⟨add_nonneg hx.1 dp,hx.2.add (Scale.Mod.of_between z.d.mod_one dp du)⟩
 have eq:z.G.res y=z.G.res x+d:=by
  rw [show y=x+d.val from rfl,Scale.res_add (hx.2.mono (WdB105.dockScale z.toParams)) d.mod,Scale.res_val]
 obtain ⟨g,comm,surj⟩:=h y hy (by linarith)
 have l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x y):=AlmostLE.of_le (le_add_of_nonneg_right dp)
 have k:=tide_cost (z.snip_iy hp hx hy l) (z.snip_lunar hp hx.strip hy.strip l a b) comm surj
 rw [(z.free_Vy' hp y).dim,(z.free_Vy' hp x).dim,z.dim_strip hx.strip,z.dim_strip hy.strip,
  eq,mul_add,mul_add] at k
 unfold r at gap;linarith
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {J:NSA.Obj.{0}}
variable (f:(NSA.Arr (J) ((NSA.Arr (z.k.Gal) (z.k.K))))) (l:(NSA.Arr (z.L) (J))) (k:(NSA.Arr (z.L) (fixed ℤ)))
variable (hp:z.Has p) (hs:z.Live s)
section
include hp hs
set_option synthInstance.maxSize 2048 in
lemma plot_trim:
  z.Cruise (z.sail s s p .sep .sep (z.trim s p f l k)) (z.trim s p f l k):=
 z.plot_sail hp hs hs z.valid_sep z.valid_sep (z.trim_preserves ..)
set_option synthInstance.maxSize 2048 in
lemma bij_trim:(z.sail s s p .sep .sep (z.trim s p f l k)).Bijective:=by
 have g:=z.plot_trim f l k hp hs
 have h:=z.plot_trim f l (z.antiskew k) hp hs
 have m:=(z.model_hull hp hs z.valid_sep).idPlot
 have c:=(g.comp h).eq m (z.trim_cancel ..)
 have e:=z.trim_cancel f l (z.antiskew k) s p
 rw [show z.antiskew (z.antiskew k)=k by simp [antiskew]] at e
 apply Hom.bijective_of_inverse (z.sail s s p .sep .sep (z.trim s p f l (z.antiskew k)))
 · intro;rw [←Hom.comp_apply,(h.comp g).eq m e,Hom.id_apply]
 · intro;rw [←Hom.comp_apply,c,Hom.id_apply]
end
open Classical in
set_option synthInstance.maxSize 2048 in
def trueGlass (s:Slot) (p:HPrime) {J:NSA.Obj.{0}}
  (f:(NSA.Arr (J) ((NSA.Arr (z.k.Gal) (z.k.K))))) (l:(NSA.Arr (z.L) (J))) (k:(NSA.Arr (z.L) (fixed ℤ))):
  (z.hull s p .sep).obj.Aut:=
 if h:z.Live s∧z.Has p then ⟨_,z.bij_trim f l k h.2 h.1⟩ else .refl _
include hp hs
set_option synthInstance.maxSize 2048 in
lemma plot_trueGlass:
  z.Cruise (z.trueGlass s p f l k).hom (z.trim s p f l k):=by
 rw [trueGlass,dite_eq_left (And.intro hs hp)]
 exact z.plot_trim f l k hp hs
set_option synthInstance.maxSize 2048 in
lemma fix_true {U L} (m:Marks (z.hull s p .sep) U L) (d:z.stern s .sep≤L)
  (h:(z.trim s p f l k).Sends L L):
  (z.trueGlass s p f l k).hom.image U=U:=
 HX.Obj.Sub.eq_of_le_of_dim_ge ((z.plot_trueGlass f l k hp hs).paints.maps m m d h)
  ((z.trueGlass s p f l k).dim_image U).ge
set_option synthInstance.maxSize 2048 in
lemma true_canon:
  (z.trueGlass s p f l k).hom.image (z.carry s p .canon .sep 1).range=
   (z.carry s p .canon .sep 1).range:=by
 refine z.fix_true f l k hp hs (z.carry_one_range hp hs z.valid_canon z.valid_sep ?_)
  (z.stern_top hp hs z.valid_sep z.valid_canon)
  ((Wind.sends ..).mpr (z.trim_preserves ..))
 exact z.visa_shape Mode.sep.shape_min (by simp) s p
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
set_option synthInstance.maxSize 2048 in
lemma CanDraw.plot {z:Boat} [Fair z] {X Y:z.Stage} {K L P Q:z.soil p} {r}
   (h:CanDraw X Y K L P Q r):Plot X Y h.draw K L P Q r:=
 ⟨h.paints,h.source,h.target.fits,h.low,h.high⟩
set_option synthInstance.maxSize 2048 in
abbrev keelLens (s t:Slot):z.soil p:=(Params.Wind.blow (z.stroke 6) (z.joint s t))
set_option synthInstance.maxSize 2048 in
def deckPair (s t:Slot) (p:HPrime):=
 z.theater (z.keelLens (p:=p) s t) (z.rimLens s t)
variable {z} {s t:Slot} {k:(fixed Nat)}
namespace Hinge
variable (h:z.Hinge s t p k)
include h
set_option synthInstance.maxSize 2048 in
lemma model_deckPair:
  Model (z.deckPair s t p) (z.keelLens (p:=p) s t) (z.rimLens s t):=
 z.theater_model h.has (h.joint_sea (by norm_num))
  (z.stroke_anti (by norm_num) _)
  ((z.gust_le ..).trans (h.split.joint_roof _))
set_option synthInstance.maxSize 2048 in
lemma canPort:
   CanDraw (z.deckPair s t p) (z.hull s p .canon)
    (z.keelLens (p:=p) s t) (z.rimLens s t) (z.stern s .canon) (z.bowtop s .canon) 1:=
 ⟨h.model_deckPair.fits,h.air.portSide,
   Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..)),
   Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..))⟩
set_option synthInstance.maxSize 2048 in
lemma canStar:
   CanDraw (z.deckPair s t p) (z.hull t p .canon)
    (z.keelLens (p:=p) s t) (z.rimLens s t) (z.stern t .canon) (z.bowtop t .canon) 1:=
 let a:=(z.joint_le (p:=p) s t).trans inf_le_right
 ⟨h.model_deckPair.fits,h.air.starSide,
   Rod.sends_one.mpr (Wind.mono _ a),Rod.sends_one.mpr (Wind.mono _ a)⟩
set_option synthInstance.maxSize 2048 in
lemma fullPort:h.canPort.draw.Surjective:=by
 refine h.canPort.plot.surj h.model_deckPair h.air.portSide ?_
 rw [Rod.one_send,rimLens,bowtop,←plain,z.plain_eq,Wind.sup,z.ghost_wind]
 exact sup_le ((Wind.mono _ (z.earth_joint ..)).trans le_sup_right)
  ((z.ghost_stern ..).trans le_sup_left)
set_option synthInstance.maxSize 2048 in
lemma fiberComm:
  (z.sightLo s t p).comp h.canPort.draw=(z.sightHi s t p).comp h.canStar.draw:=by
 rw [sightHi,
  show (-(z.sightAux s t p)).comp _= -( (z.sightAux s t p).comp h.canStar.draw) from
   Hom.ext (fun _=>by simp [Hom.neg_apply,Hom.comp_apply]),
  eq_neg_iff_add_eq_zero]
 have g:=(h.plot_Lo.comp h.canPort.plot).add (h.plot_aux.comp h.canStar.plot)
 refine g.paints.eq_of (g.target.paints_zero _) g.source g.target ?_
 rw [mul_one,mul_one]
 intro c x hx
 rw [Rod.sub_hit,Rod.zero_hit,sub_zero]
 exact ((Wind.sends ..).mpr h.split.sends_sum) hx
set_option synthInstance.maxSize 2048 in
lemma fiberFill:
  (z.sightHi s t p).ker≤h.canStar.draw.image h.canPort.draw.ker:=by
 have a:=h.model_deckPair.marks_top.inf h.canPort.plot.ker
 rw [top_inf_eq,Rod.one_pull] at a
 have b:=h.canStar.paints.image h.model_deckPair h.air.starSide a
  (le_inf h.model_deckPair.le (Rod.sends_one.mp h.canPort.low)) inf_le_left
  h.canStar.low (h.canStar.high.on inf_le_left)
 refine h.marks_Hi.le b ((Wind.mono _ h.split.swap.slit_fill).trans ?_)
 rw [Rod.one_send,Wind.sup,Wind.inf,z.ghost_wind,z.ghost_wind,z.joint_swap]
 exact sup_le_sup (z.ghost_stern ..) (inf_le_inf le_rfl (z.ghost_stern ..))
end Hinge
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
set_option synthInstance.maxSize 2048 in
lemma square_neg_hom {G:Scale} {σ:Sig G} {C:HX G σ} {X Y Z U:C.Obj}
  {f:(HX.Hom (X) (Y))} {g:(HX.Hom (Z) (U))} {a:(HX.Hom (X) (Z))} {b:(HX.Hom (Y) (U))}
  (h:b.comp f= g.comp a):b.comp (-f)=(-g).comp a:=by
 apply Hom.ext
 intro x
 rw [Hom.comp_apply,Hom.neg_apply,Hom.comp_apply,Hom.neg_apply,
  Hom.apply_neg,←Hom.comp_apply,h,Hom.comp_apply]
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
set_option synthInstance.maxSize 2048 in
def shrinkGlass (s t r u p):=z.refract s t r u p 1
set_option synthInstance.maxSize 2048 in
theorem legal_shrinkGlass:Legal z.shrinkGlass:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ t=>plot_fun fun _ j _ r=>
  plot_fun fun _ k _ u=>plot_fun fun _ l _ p=>?_
 have a:=(((s.reindex i).reindex j).reindex k).reindex l
 have b:=((t.reindex j).reindex k).reindex l
 exact (((((z.legal_refract.map a).app b).app ((r.reindex k).reindex l)).app (u.reindex l)).app p).app (plotOne114 z p)
variable {z} {s t:Slot} {k:(fixed Nat)}
namespace Hinge
variable (h:z.Hinge s t p k)
include h
set_option synthInstance.maxSize 2048 in
lemma shrink_sights {r u} (l:r≤ s) (m:u≤ t) (g:z.Hinge r u p k):
   (z.shrinkGlass s t r u p).comp (z.sightLo s t p)=
    (z.sightLo r u p).comp (z.clipHull s r p .canon)∧
   (z.shrinkGlass s t r u p).comp (z.sightHi s t p)=
    (z.sightHi r u p).comp (z.clipHull t u p .canon):=by
 have a:=h.refract g (Rod.sends_one.mpr (h.split.joint_mono l m g.split))
   (Rod.sends_one.mpr (inf_le_inf (z.berth_mono l _) (z.berth_mono m _)))
 constructor
 · refine (a.comp h.plot_Lo).eq_of
    (g.plot_Lo.comp (z.plot_clipHull h.has h.low z.valid_canon l)) ?_
   rw [one_mul,mul_one]
   exact (Wind.sends ..).mpr (h.split.polaris_mono l m g.split _)
 · refine square_neg_hom ((a.comp h.plot_aux).eq_of
    (g.plot_aux.comp (z.plot_clipHull h.has h.high z.valid_canon m)) ?_)
   rw [one_mul,mul_one,rim_swap]
   exact (Wind.sends ..).mpr (h.split.swap.polaris_mono m l g.split.swap _)
end Hinge
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {r:z.Pen p}
set_option synthInstance.maxSize 2048 in
def Prepaid (s:Slot) (r:z.Pen p):=
 ((z.stroke 1).pen*r).Sends (z.plain s) (z.plain s)
set_option synthInstance.maxSize 2048 in
def draft (s:Slot):z.soil p:=
 (z.stroke 1).pen.pull (z.baseboard s)
set_option synthInstance.maxSize 2048 in
lemma draft_eq (s):z.draft (p:=p) s=(Params.Wind.blow (z.stroke 7) (z.plain s)):=by
 rw [draft,Wind.pull,baseboard,show (8:(fixed Nat))=1+7 by norm_num,stroke_add,Wind.mul,Wind.inv]
set_option synthInstance.maxSize 2048 in
lemma base_draft (s):z.baseboard (p:=p) s≤z.draft s:=by
 rw [draft_eq];exact z.stroke_anti (by norm_num) _
set_option synthInstance.maxSize 2048 in
lemma Prepaid.base {z:Boat} {r:z.Pen p} (h:z.Prepaid s r):
  r.Sends (z.baseboard s) (z.draft s):=by
 rw [draft,←Rod.pull_iff,←Rod.mul_pull,Rod.pull_iff]
 exact (Wind.sends ..).mpr h
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha hb
set_option synthInstance.maxSize 2048 in
lemma prepaid (k:r.Sends (z.berth s a) (z.berth s b)):z.Prepaid s r:=by
 replace k:=(Wind.sends (z.ballast (-a.shift)) ..).mpr k
 rw [←berth_twist, ←berth_twist] at k
 refine Rod.Sends.mul ?_ (k.on (z.berth_shape (by simpa using a.shape_min) (by simp) s))
 rw [←Rod.send_iff]
 refine z.one_inward hp hs ?_ (Grow.change z.valid_canon z.gaps_buoy.1.le)
 unfold Light;rw [Mode.shift_twist,load_add]
 apply Scale.Mod.add (Grow.change hb z.gaps_buoy.1.le)
 rw [load,hintCast_neg,neg_div];exact Scale.Mod.neg (Grow.change ha z.gaps_buoy.1.le)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Params
open ShelfModel Transfer Transfer.Prog
open Fintype (ofFinite)
open Filter.Eventually (of_forall)
open NF NSA.Pin21 FlightRep Filter Classical
section
variable {z:Params} {j:Stage} {k:Sample→StationField} {L:Sample→Type}
 {p:HPrime} {q:Sample→Nat.Primes} (g:Rep j z.k k) (l:Rep j z.L L) (u:Rep j p q)
include g l u
private lemma mask114 {S:IPred (z.k.fin p)} {s:∀ i,FinEmb (k i).K (q i)→Prop}
   (h:Rep j S s):
   Rep j (z.mask S) (fun i v=>if s i v then (1:Row (k i) (L i)) else 0):=by
 have V:=rep_fin g u
 have U:=rep_Gal g
 have T:=rep_mat g l l
 have W:=rep_arr U T
 refine opack_rep _ _ _ _ _ _ V W ?_
 intro v r t e
 have d:=rep_truth (rep_ieval (V.reidx r) (rep_std r.stage Prop) (h.reidx r) e)
 obtain ⟨Y,w⟩:=(W.reidx r).exists_represented
   (fun i=>if s (r i) (t i) then 1 else 0)
 by_cases a:v∈S
 · rw [if_pos a]
   have hh:Rep r.stage (1:z.branch) _:=(rep_iconst U T (rep_matrixOne g l)).reidx r
   have y:(1:z.branch)=Y:=(hh.eq_iff w).mpr (by
    filter_upwards [d.mp a] with i hi
    exact (if_pos hi).symm)
   exact y.symm ▸ w
 · rw [if_neg a]
   have hh:Rep r.stage (0:z.branch) _:=(rep_iconst U T (rep_matrixZero g l l)).reidx r
   have y:(0:z.branch)=Y:=(hh.eq_iff w).mpr (by
    filter_upwards [(tr_not _ _ d).mp a] with i hi
    exact (if_neg hi).symm)
   exact y.symm ▸ w
end
variable [PrismAPI] (z:Params) {p:HPrime}
section
universe u v
variable{j b:Stage}{q₀:Prop}{G:Type u}{A:G->Type v}{I:Obj.{v}}{e:Prog.Env G}
variable{s:Sample->G}{y: ∀i,A (s i)}{x:I}{f: ∀t,A t}
private abbrev jp{A:Type u}{B:Type v}{x:Hy A}{y:Hy B}{a:Sample->A}{b:Sample->B} (p:Rep j x a)(q:Rep j y b):=Lift.rep_map₂ Prod.mk p q
private abbrev zm:=@models_empty j
private abbrev zp:=@models_push j G A I e x s y
private abbrev zt:=@rep_readType j G A e s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zd (w:I)(a:Sample->Type v):=@discharge j b q₀ I w a
private abbrev zx (w:I)(a:Type v):=@dischargeFixed j b q₀ I w a
private abbrev zb:=doneBase j q₀
private abbrev zc:=doneClose b q₀
private abbrev zs{C:Type u}:=@rep_std j C
private abbrev zi{C:Sample->Type v}{w: ∀i,C i}:=@Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G)(F:G->Type v){J:Obj.{v}}(w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G)(A:G->Type v)(f: ∀t,A t)(I:Obj.{v}) (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev za114 (e:Prog.Env G)(P:G->Prop){q:Prop}(h:q):=Prog.assumeProof G P q e h
private abbrev zw (u:Prog.Env G)(P:G->Prop):=Prog.readProp G P u
private abbrev zr{h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev zwp{P:G->Prop}:=@tr_readProp j G P e s
end
private abbrev ua114:=Σ e:((StationField×Nat.Primes)×ℕ)×ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
private abbrev zAh (z:Params)(p:HPrime):=(zu (zu (zu (zu (zu Prog.empty (λ ρ=>StationField) z.k) (λ ρ=>Nat.Primes) p) (λ ρ=>ℕ) z.n) (λ ρ=>ℝ) z.bar) (λ ρ=>∀p₀:Nat.Primes,Atlas ρ.1.1.1.2 p₀ ρ.1.2 ρ.2) z.maps)
private theorem zBh (z:Params)(p:HPrime){b:Stage}{q:Prop} (k: ∀{j s},Models j (zAh z p) s→Rep j z.k (λ i=>(s i).1.1.1.1.2)->Rep j p (λ i=>(s i).1.1.1.2)→Rep j z.n (λ i=>(s i).1.1.2)->Rep j z.bar (λ i=>(s i).1.2)->Rep j z.maps (λ i=>(s i).2)->Need j b q):q:=
 zc (λ _=>zx z.k _ (zs StationField) (λ _ a=>zx p _ (zs Nat.Primes) (λ _ c=>zx z.n _ (zs ℕ) (λ _ d=>zx z.bar _ (zs ℝ) (λ _ e=>zd z.maps _ (zt (zp (zp (zp zm a) d) e)) (λ r _ f=>k (zp (zp (zp (zp (zp zm (zi a r)) (zi c r)) (zi d r)) (zi e r)) f) (zi a r) (zi c r) (zi d r) (zi e r) f))))))
private abbrev zCh114 (s:Slot)(M:z.localMat p):=zu (zu (zu (zAh z p) (λ _=>Type) z.L) (λ _=>Stamp) s) (λ ρ=>let e:=ρ.1.1;Atlas.Msg e.1.1.1.1.2 e.1.1.1.2 ρ.1.2) M
set_option maxHeartbeats 650000 in
private lemma curtain114 (f:IPred (z.k.fin p)) (s:Slot):
   z.Note s (z.prune (z.placeFlag f)) (z.mask f):=by
 refine zBh z p λ {_ W} m g q nn bb ff=>zx z.L _ (zs Type) λ L l=>zx s _ (zs Stamp) λ S v=>
   zd f _ (rep_arr (NF.rep_fin g q) (zs Prop)) λ r F x=>zb ?_
 obtain⟨t,_,w⟩:=reindex_of_eventually ((rep_finite (zi l r)).mp z.finite.out)
 have mm:=(m.reidx r).reidx t
 have ll:=(zi l r).reidx t
 have h:=(zi g r).reidx t
 have d:=(zi q r).reidx t
 have a:=mask114 (z:=z) h ll d (zi x t)
 have n:=models_assumeProof _ (λ ρ=>Finite ρ.1.1.2) _ (z.zCh114 s (z.mask f))
   z.finite.out _ w (zp (zp (zp mm ll) ((zi v r).reidx t)) a)
 have b:Rep _ (z.placeFlag f) _:=zr (zp mm (zi x t))
 have u:Rep _ (z.prune (z.placeFlag f)) _:=zr (zp (zp mm ll) b)
 have e:Tr _ (z.Note s (z.prune (z.placeFlag f)) (z.mask f)) _:=zwp (zp n u)
 refine e.mpr (of_forall λ i c=>?_)
 letI:=w i
 letI:=ofFinite (L (r (t i)))
 by_cases e:F (t i) c.v
 · simp only [Atlas.prune,e,if_true]
   have j:=Cabin.letter_float (ι:=L (r (t i))) (c.room (S (r (t i)))) 1
   rw [WPrism.float_one,penNib_one] at j
   exact j
 · simp only [Atlas.prune,e,if_false]
   exact Cabin.letter_zero _
end Params
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
set_option synthInstance.maxSize 2048 in
lemma note_mask (f:IPred (z.k.fin p)) (s):
  z.Note s (z.prune (z.placeFlag f)) (z.mask f):=by
 exact Params.curtain114 z.toParams f s
variable {s t:Slot} {a b:Mode}
set_option synthInstance.maxSize 2048 in
lemma carry_mask (hp:z.Has p) (hs:z.Live s) (ha:z.Valid a)
  (f:IPred (z.k.fin p)) (U):(z.carry s p a a (z.mask f)).image U≤U:=by
 have h:=z.cruise_note hp hs ha ha (z.note_mask f s) (z.prune_sends ..)
 exact h.paints.prunes h.source U
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open Classical
variable {s t:Slot} {a b:Mode}
set_option synthInstance.maxSize 2048 in
def rewind (p:HPrime) (q:(fixed Nat)) (a:Mode):=
 if p=z.q then a.twist q else a
set_option synthInstance.maxSize 2048 in
lemma light_rewind {q} (hq:z.Seat q) (ha:z.Light a):z.Light (z.rewind p q a):=by
 unfold rewind;split
 · unfold Light;rw [Mode.shift_twist,load_add];exact Scale.Mod.add ha (Grow.change hq z.gaps_buoy.1.le)
 · exact ha
set_option synthInstance.maxSize 2048 in
lemma valid_unwind' {q} (hq:z.Seat q) (ha:z.Valid a):z.Valid (z.unwind p q a):=by
 unfold unwind;split
 · exact ha.twist (by rw [load,hintCast_neg,neg_div];exact Scale.Mod.neg hq)
 · exact ha
set_option synthInstance.maxSize 2048 in
lemma rewind_unwind (p q a):z.rewind p q (z.unwind p q a)=a:=by
 unfold rewind unwind;split
 · rw [←Mode.twist_add,neg_add_cancel,Mode.twist_zero]
 · rfl
set_option synthInstance.maxSize 2048 in
def winch (q:(fixed Nat)):z.Wind p:=z.jib z.q q
set_option synthInstance.maxSize 2048 in
lemma winch_berth (s a q):
   (Params.Wind.blow (z.winch (p:=p) q) (z.berth s a))=z.berth s (z.rewind p q a):=by
 unfold winch rewind;split
 · subst p;rw [jib_p,berth_twist]
 · exact z.jib_off_berth (Ne.symm ‹_›) s a _
set_option synthInstance.maxSize 2048 in
lemma winch_bowtop (s a q):
  (Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))=z.bowtop s (z.rewind p q a):=by
 rw [bowtop,Wind.swap,winch_berth]
set_option synthInstance.maxSize 2048 in
lemma winch_stern (s a q):
  (Params.Wind.blow (z.winch (p:=p) q) (z.stern s a))=z.stern s (z.rewind p q a):=by
 rw [stern,Wind.swap,winch_berth]
set_option synthInstance.maxSize 2048 in
structure Hoist (s:Slot) (p:HPrime) (q:(fixed Nat)) (a:Mode):Prop where
 deep:z.baseboard s≤(Params.Wind.blow (z.winch (p:=p) q) (z.stern s a))
 roll:(Params.Wind.blow (z.stroke 4) (z.plain s))≤(Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))
 safe:(Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))≤z.plain s
set_option synthInstance.maxSize 2048 in
lemma Hoist.base {z:Boat} {q} (h:z.Hoist s p q a):
  z.baseboard s≤(Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a)):=
 h.deep.trans (Wind.mono _ (z.stroke_anti (by norm_num) _))
private theorem hoist114 {G:Scale} {x a b c:fixed ℝ} {r:G.R}
  (m:G.Mod x) (h:AlmostEq G.v a (2*x)) (k:AlmostEq G.v b (x/2))
  (v:AlmostEq G.v c r.val):AlmostEq G.v (a+(c-b)) (3*G.res x/2+r).val:=by
 rw [Scale.R.val_add,show a+(c-b)=a-b+c by ring]
 refine AlmostEq.add ?_ v
 rw [Scale.R.val_div,Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_ofNat]
 have j:G.Mod (3/2):=(B35.twoMod G).of_between (by norm_num) (by norm_num)
 refine AlmostEq.trans (AlmostEq.sub h k) ?_
 rw [show 2*x-x/2=(3/2)*x by ring,←div_mul_eq_mul_div]
 exact AlmostEq.mul (AlmostEq.refl _) (Scale.res_approx m) j m
variable (hp:z.Has p) (hs:z.Live s)
variable {q:(fixed Nat)} (hq:z.Seat q)
include hp hs hq
set_option synthInstance.maxSize 2048 in
lemma stirs (ha:z.Light a):z.Hoist s p q a:=by
 have h:z.Light (z.rewind p q a):=z.light_rewind hq ha
 constructor
 · rw [winch_stern]
   exact z.stroke_inward hp hs (Grow.change z.valid_canon z.gaps_buoy.1.le) h (by norm_num)
 · rw [winch_bowtop]
   exact z.stroke_inward hp hs (Grow.change z.valid_canon z.gaps_buoy.1.le) h (by norm_num)
 · rw [winch_bowtop]
   exact z.stroke_le hp hs h (Grow.change z.valid_canon z.gaps_buoy.1.le) (by norm_num)
set_option synthInstance.maxSize 2048 in
lemma drag_rewind (ha:z.Valid a):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.drag s p (z.rewind p q a)) ((z.wharf s p a-(if p=z.q then z.G.res (z.fare z.q q*s.nu) else 0)).val)):=by
 rw [rewind];split
 · subst p
   rw [←z.wharf_twist hp hs ha hq]
   exact z.wharf_follows hp hs (ha.twist hq)
 · rw [sub_zero];exact z.wharf_follows hp hs ha
set_option maxHeartbeats 600000 in
set_option synthInstance.maxSize 2048 in
lemma hoist_size (ha:z.Valid a):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.vol (z.baseboard s) ((Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a)))) ((3*z.B/2*z.G.res s.mu+z.wharf s p a-
   (if p=z.q then z.G.res (z.fare z.q q*s.nu) else 0)).val)):=by
 let d:=z.rewind p q a
 have h:=z.stirs hp hs hq (show z.Light a from (Grow.change ha z.gaps_buoy.1.le))
 rw [←z.debt_eq h.base,z.winch_bowtop,bowtop,baseboard,plain,
  ←z.debt_add (z.link_gust ..) ((z.link_room s d).trans (z.link_gust ..).symm),
  ←z.debt_add (z.link_room s d) (z.link_gust ..).symm,
  ←z.debt_neg ((Params.Wind.blow _ (z.berth s d))),z.debt_eq (z.gust_le ..),z.debt_eq (z.gust_le ..),
  ←plain,←drag]
 have full:=z.vol_gust hp hs ((B35.twoMod z.G).mul (bar114 z)) (z.beats_full p) Mode.canon
 have mid:=z.vol_gust hp hs (by rw [div_eq_mul_inv];exact (bar114 z).mul (z.G.mod_one.of_between (by norm_num) (by norm_num))) (z.beats_film p) d
 rw [mul_assoc] at full
 rw [div_mul_eq_mul_div] at mid
 rw [div_mul_eq_mul_div,mul_assoc,z.payload (hs.mu.2.mono (WdB105.dockScale z.toParams))]
 rw [←sub_eq_add_neg]
 have drag:=z.drag_rewind hp hs hq ha
 rw [add_sub_assoc (3*_/2)]
 unfold d at*
 rw [plain]
 exact hoist114 ((bar114 z).mul (hs.mu.2.mono (WdB105.dockScale z.toParams))) full mid drag
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {y w:(fixed Real)} {j:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
lemma floodArc {s:Slot} {L:z.soil p} {Y:z.Stage} {f:(HX.Hom (z.Vy x p) (Y.obj))}
   (hx:z.Width x)
   (model:Model Y ((Params.Wind.blow (z.stroke 6) L)) ((Params.Wind.blow (z.stroke 2) L)))
   (sign:Paints (z.stageY p x) Y f ((Params.Wind.blow (z.stroke 6) L)) 1)
   (earth:z.earth≤L)
   (gen:L≤(Params.Wind.blow (z.stroke 4) L)⊔z.earth)
   (off: ∀c:z.Cell p, ¬c.Lit s→ ∀u:z.yarn c,Params.Land.Holds (Params.Wind.blow (z.stroke 6) L) u)
   (extra: ∀y j,z.Width y→z.Digits p j y→z.G.res x<z.G.res y→
     ∃h,0<h∧ ∃d,z.Plays d h∧(Params.Wind.blow (z.ballast j) L)≤(Params.Wind.blow (z.gust d) L)):
   (f.comp (z.lunar p x s.a s.b)).Surjective:=by
 have hp:=model.hp
 have top:z.stock≤(Params.Wind.blow (z.stroke 2) L):=sup_le model.high (Wind.mono _ earth)
 have cov:(Params.Wind.blow (z.stroke 6) L)⊔z.stock=(Params.Wind.blow (z.stroke 2) L):=by
   refine le_antisymm (sup_le model.le top) ((Wind.mono _ gen).trans ?_)
   rw [Wind.sup,stroke_two_four]
   exact sup_le_sup le_rfl le_sup_right
 have den:z.tailstock≤(Params.Wind.blow (z.stroke 6) L):=by
   refine sup_le model.low ?_
   rw [stroke_two_four];exact Wind.mono _ earth
 apply z.tide hp hx
 intro y hy lt
 have mk:CanDraw _ _ _ _ _ _ 1:=
   ⟨z.master_fitsY hp hy.strip,model,Rod.sends_one.mpr den,Rod.sends_one.mpr top⟩
 refine ⟨mk.draw,?_,?_⟩
 · have l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x y):=(Scale.res_le_iff (hx.2.mono (WdB105.dockScale z.toParams)) (hy.2.mono (WdB105.dockScale z.toParams))).mp lt.le
   exact (mk.paints.comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l))) mk.low).eq_same sign model.fits
     (by rw [one_mul,nib_one])
 let j:=z.step p y
 have m:z.Digits p j y:=z.step_digits hp hy.strip
 obtain ⟨h,pos,d,u,k⟩:=extra y j hy m lt
 have low:z.rim j≤(Params.Wind.blow (z.stroke 6) L)⊔(Params.Wind.blow (z.gust d) ((Params.Wind.blow (z.stroke 2) L))):=by
   refine sup_le (model.low.trans le_sup_left) ?_
   rw [wall,Wind.sup,stroke_two_four,Wind.swap (z.gust d)]
   exact sup_le ((Wind.mono _ ((Wind.mono _ earth).trans k)).trans le_sup_right)
     ((Wind.mono _ earth).trans le_sup_left)
 refine flood (z.model_stageY m) model pos u low cov ?_
 have act:=(mk.paints.mono le_sup_left).comp (z.sign_lunar m s.a s.b) (Rod.sends_one.mpr low)
 rw [one_mul] at act
 refine act.congr mk.source ?_
 intro c v _
 by_cases hc:c∈z.fog s.a s.b
 · rw [Rod.sub_hit,Rod.one_hit,bow,z.prune_on hc,sub_self];simp
 · exact (off c (Cell.fog_lit.not.mp hc) _).mono le_sup_left
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
set_option synthInstance.maxSize 2048 in
lemma bow_part (l:t≤ s) (x) (K:z.soil p):
   (z.bow s.a x-z.bow t.a x).Sends K (z.ghost t):=by
 intro c y _
 by_cases h:c.Lit t
 · rw [Rod.sub_hit,bow,bow]
   by_cases k:c∈z.fog s.a x
   · rw [z.prune_on k,z.prune_on ((h.fog l x).mp k),sub_self];simp
   · rw [z.prune_off k,z.prune_off ((h.fog l x).not.mp k),sub_self];simp
 · exact z.ghost_all h _
set_option synthInstance.maxSize 2048 in
def rotor (s p a) (x:(fixed Real)):RadialView (z.hull s p a).obj:=
 fun y=>z.sail s s p a a (z.bow x y)
set_option synthInstance.maxSize 2048 in
def radar (s p a):=z.rotor s p a s.a
set_option synthInstance.maxSize 2048 in
theorem legal_rotor:Legal z.rotor:=by
 refine legal_fun fun _ _ x=>plot_fun fun _ i _ p=>plot_fun fun _ r _ y=>
  plot_fun fun _ t _ a=>plot_fun fun J s _ b=>?_
 have h:=((p.reindex r).reindex t).reindex s
 have u:=(((x.reindex i).reindex r).reindex t).reindex s
 have v:=(y.reindex t).reindex s
 refine (((((z.legal_sail.map u).app u).app h).app v).app v).app ?_
 have g:=a.reindex s
 refine Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ ?_
  (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ ?_ g) b)))
 all_goals repeat' first | exact h | exact legal_auto _ J | refine Transfer.Prog.plot_push _ _ ?_ ?_
set_option synthInstance.maxSize 2048 in
theorem legal_radar:Legal z.radar:=
 legal_fun fun _ _ hs=>plot_fun fun _ r _ hp=>plot_fun fun _ t _ ha=>
  Plot.app (((z.legal_rotor.map ((hs.reindex r).reindex t)).app (hp.reindex t)).app ha)
   (Lift.plot_map Band.a (Lift.plot_map Stamp.toBand ((hs.reindex r).reindex t)))
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha
set_option synthInstance.maxSize 2048 in
lemma cruise_rotor (x y):z.Cruise (z.rotor s p a x y) (z.bow x y):=
 z.plot_sail hp hs hs ha ha (z.bow_sends ..)
set_option synthInstance.maxSize 2048 in
lemma cruise_radar (x):z.Cruise (z.radar s p a x) (z.bow s.a x):=z.cruise_rotor hp hs ha ..
set_option synthInstance.maxSize 2048 in
lemma rotor_rainbow:
  z.Rainbow (z.hull s p a) (z.stern (p:=p) s a) (z.bowtop s a)
   (z.rotor s p a) (z.bar*s.t) s.a s.b where
 model:=z.model_hull hp hs ha
 legal:=(((z.legal_rotor.app (legal_auto s)).app (legal_auto p)).app (legal_auto a)).app
  (legal_auto s.a)
 sign x y:=(z.cruise_rotor hp hs ha x y).paints
 pos:=s.a_pos
 le:=s.lt.le
 cap:=s.b_le.trans ((mul_le_mul_of_nonneg_right p.num_two_le s.a_pos.le).trans_eq (mul_comm ..))
 md:=(bar114 z).mul (hs.mod.2.2.mono (WdB105.dockScale z.toParams))
 density c hc:=by
  rw [stern,bowtop,←stroke_four_two,Wind.swap,density_wind]
  exact z.density_gust hs (bar114 z) (z.beats_bar p) a c (Cell.fog_lit.mp hc)
 total:=by
  rw [mul_assoc, ←s.full.muOn,s.muOn_full]
  exact (z.model_hull hp hs ha).size.trans (z.vol_stern hp hs a)
set_option synthInstance.maxSize 2048 in
lemma radar_on:(z.radar s p a).On s.a s.b:=(z.rotor_rainbow hp hs ha).on
set_option synthInstance.maxSize 2048 in
lemma radar_rank {x y} (c:s.Cell x y):
  ((z.radar s p a).slice x y).range.dim=z.B*(z.unit*z.G.res (s.muOn x y)):=by
 have k:=z.rotor_rainbow hp hs ha
 rw [radar,k.slice c.1 c.2.1 c.2.2]
 have d:=k.dim c.1 c.2.1 c.2.2
 rw [mul_assoc,←c.muOn] at d
 rw [mul_left_comm _ z.unit,mul_comm z.unit,←div_eq_iff z.unit_pos.ne']
 rw [z.payload ((Slot.mm36 hs.mod _ _).mono (WdB105.dockScale z.toParams))];exact (Scale.res_eq (AlmostEq.symm d)).symm
set_option synthInstance.maxSize 2048 in
lemma clipHull_radar (l:t≤ s) (x):
  (z.clipHull s t p a).comp (z.radar s p a x)=
   (z.radar t p a x).comp (z.clipHull s t p a):=by
 have h:=z.plot_clipHull hp hs ha l
 refine (h.comp (z.cruise_radar hp hs ha x)).eq_of
  ((z.cruise_radar hp (hs.mono l) ha x).comp h) ?_
 rw [one_mul,mul_one]
 exact (z.bow_part l x _).to (z.ghost_stern ..)
include hb
set_option synthInstance.maxSize 2048 in
lemma radar_carry {A:z.localMat p} (h:z.Visa s a b A) (x):
  (z.radar s p b x).comp (z.carry s p a b A)=
   (z.carry s p a b A).comp (z.radar s p a x):=
 let k:=z.cruise_poem hp hs ha hb h
 ((z.cruise_radar hp hs hb x).comp k).eq (k.comp (z.cruise_radar hp hs ha x)) (z.bow_comm ..)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
set_option synthInstance.maxSize 2048 in
lemma rollIm_nonpos' {G:Scale} {σ:Sig G} {C:HX G σ} [C.Rolls] (X:C.Obj) {h:G.R} (l:h≤0):
 X.rollIm h= ⊤ :=HX.Obj.Sub.roll_nonpos _ l
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
set_option synthInstance.maxSize 2048 in
abbrev wake (s:Slot) (a:Mode) (w:z.Wind p):=
 (Params.Wind.blow (z.stroke 2) (((Params.Wind.blow (z.stroke 4) (z.berth s a))⊔(Params.Wind.blow w (z.berth s a)))))
set_option synthInstance.maxSize 2048 in
lemma wake_eq (s a) (w:z.Wind p):
  z.wake s a w=z.stern s a⊔(Params.Wind.blow w (z.bowtop s a)):=by
 rw [wake,Wind.sup,stroke_two_four,Wind.swap _ w]
set_option synthInstance.maxSize 2048 in
lemma wake_le {w u:z.Wind p} (h:(Params.Wind.blow w (z.berth s a))≤(Params.Wind.blow u (z.berth s a))):
  z.wake s a w≤z.wake s a u:=
 Wind.mono _ (sup_le_sup le_rfl h)
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha
set_option synthInstance.maxSize 2048 in
lemma marks_power (e):
  Marks (z.hull s p a) (z.rowPower s p a e).range (z.wake s a (z.ballast (p:=p) e)):=by
 rw [wake_eq]
 have m:=z.model_hull hp hs ha
 exact (z.cruise_power hp hs ha e).range m m
set_option synthInstance.maxSize 2048 in
lemma marks_hull_roll {d:z.Pulse p} {h} (u:z.Plays d h):
  Marks (z.hull s p a) ((z.hull s p a).obj.rollIm h) (z.wake s a (z.gust d)):=by
 rw [wake_eq];exact (z.model_hull hp hs ha).wind u
set_option synthInstance.maxSize 2048 in
lemma power_range_le {e:(fixed Nat)} {h} (mh:z.G.Mod h)
   (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (h*s.b) (z.fare p e-s.t*p.log*a.flag))):
   (z.rowPower s p a e).range≤(z.hull s p a).obj.rollIm (z.G.res h):=by
 rcases le_or_gt (z.G.res h) 0 with neg | pos
 · rw [rollIm_nonpos' (z.hull s p a).obj neg];exact le_top
 obtain ⟨d,u,k⟩:=z.ballast_le_roll hp hs mh pos l
 exact (z.marks_power hp hs ha e).le (z.marks_hull_roll hp hs ha u) (z.wake_le k)
set_option synthInstance.maxSize 2048 in
lemma le_power_range {e:(fixed Nat)} {h} (mh:z.G.Mod h)
  (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.fare p e+s.t*p.log*a.flag) (h*s.a))):
  (z.hull s p a).obj.rollIm (z.G.res h)≤(z.rowPower s p a e).range:=by
 obtain ⟨d,u,k⟩:=z.roll_le_ballast hp hs mh l
 exact (z.marks_hull_roll hp hs ha u).le (z.marks_power hp hs ha e) (z.wake_le k)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {J:NSA.Obj.{0}}
variable (f:(NSA.Arr (J) ((NSA.Arr (z.k.Gal) (z.k.K))))) (l:(NSA.Arr (z.L) (J))) (k:(NSA.Arr (z.L) (fixed ℤ)))
variable (hp:z.Has p) (hs:z.Live s)
set_option synthInstance.maxSize 2048 in
def fishtail (s:Slot) (p:HPrime) (q:(fixed Nat)):=
 (z.clipHull s (z.notch s q) p .sep).ker
include hp hs
set_option synthInstance.maxSize 2048 in
lemma marks_fishtail (q):
  Marks (z.hull s p .sep) (z.fishtail s p q)
   (z.stern (p:=p) s .sep⊔z.ghost (z.notch s q)):=by
 have m:=(z.plot_clipHull hp hs z.valid_sep (z.notch_le s q)).ker
 rwa [Rod.one_pull,stern,←z.berth_pad (z.notch_le s q),Wind.sup,z.ghost_wind] at m
set_option synthInstance.maxSize 2048 in
lemma true_tail (q):
  (z.trueGlass s p f l k).hom.image (z.fishtail s p q)=z.fishtail s p q:=
 z.fix_true f l k hp hs (z.marks_fishtail hp hs q) le_sup_left
  (((z.plot_trueGlass f l k hp hs).low.to le_sup_left).sup
   ((z.ghost_sends ..).to le_sup_right))
set_option synthInstance.maxSize 2048 in
lemma raise_tail {r:z.Pen p} {g:(z.hull s p .sep).obj.End} (c:z.Cruise g r)
  {a b} (d:r.Sends (z.ghost (z.notch s a)) (z.ghost (z.notch s b))):
  g.image (z.fishtail s p a)≤z.fishtail s p b:=
 c.paints.maps (z.marks_fishtail hp hs _) (z.marks_fishtail hp hs _) le_sup_left
  ((c.low.to le_sup_left).sup (d.to le_sup_right))
variable {f} (u: ∀j,z.k.TensorUnit p (f j))
include u
set_option synthInstance.maxSize 2048 in
lemma true_torque {A B h} (uh:z.HasOrder A B l k h) (q):
  ((z.upright s p .sep .sep (z.fromInt A)).comp
   ((z.trueGlass s p f l k).hom.comp
   ((z.carry s p .sep .sep (z.atPrime p (z.spin f l k))).comp
   (z.upright s p .sep .sep (z.fromInt B))))).image (z.fishtail s p q)
    ≤z.fishtail s p (q+h):=by
 have n:=z.note_poem s (z.atPrime p (z.spin f l k))
 have c:=z.cruise_note hp hs z.valid_sep z.valid_sep n
  (n.stable _ (z.whirl_ok l k u) (Or.inl le_rfl))
 exact z.raise_tail hp hs
  ((z.cruise_upright hp hs z.valid_sep (z.ok_fromInt A)).comp
   ((z.plot_trueGlass f l k hp hs).comp
    (c.comp (z.cruise_upright hp hs z.valid_sep (z.ok_fromInt B)))))
  (z.boost_ghost l k u uh s n q)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
end
