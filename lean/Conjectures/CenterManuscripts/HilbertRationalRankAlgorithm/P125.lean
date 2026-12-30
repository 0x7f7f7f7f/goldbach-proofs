import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P121
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P123
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal
open Filter Topology
private lemma narrow (s:Finset ℚ) :
  ∃ d,0<d /\ ∀ t∈s,d <= scale t/10 :=
 Eventually.exists (f:=𝓝[>] (0:ℝ))
  (Eventually.and self_mem_nhdsWithin ((eventually_all_finset s).mpr λt _ =>
   eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by (have:=(scale_pos t);positivity)))))
variable [TapeTheory] [FlagTheory.{1}] [PriceTheory] [CrossTheory] [ActivationTheory]
instance:Access where
 activate E:=by
  filter_upwards [ActivationTheory.activate E] with u hu
  intro a
  obtain ⟨ac,h⟩:=hu a
  refine ⟨ac,λS menu T _ prep=>Experiment.ready prep ?_⟩
  intro n k x req
  obtain ⟨d,hd,thin⟩:=narrow req
  refine ⟨x.family S hd, ?_⟩
  intro t ht low
  let y:Leaf a n k:={x with S,menu,T,time:=t}
  rw [bill_here] at low
  have act:=h y.scene T low
  filter_upwards [eventually_cofinite_ne a.arena.p] with q hq
  exact y.won hd (thin t ht) act hq
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI
namespace NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
namespace Activation
namespace Scene
open RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
section
variable(w:FinEmb d.K d.arena.p)
def wind(a):=warpIso ((c.day w).see (d.script.gates (c.ripple w a)))
lemma Er (a σ):c.ripple w a σ∈(c.day w).safe :=
 λz=>c.l.mark_shift _ z
lemma zOf (a x):
  (c.day w).iris (c.P.route (c.ripple w a) x) =
   push (c.wind w a) ((c.day w).iris x) :=
 (c.day w).iris_route (c.Er w a) x
abbrev cover(x:ℝ):=(c.day w).film (c.R w x)
lemma qqu (a x):c.wind w a (c.cover w x)=c.cover w x:=by
 have h:=(c.day w).sees_gates (c.Er w a)
 have k:=(c.day w).valid_gates (c.Er w a)
 rw [wind,warpIso,dite_eq_left h,Stage.Obj.Hom.rIso_apply]
 refine Stage.Obj.Hom.Stable.map_eq ?_ h.1
 refine (c.day w).map_film_le k ?_
 have sends:=c.full.sends_base_unram k.rat d.arena.unram k.integral
 intro y hy
 rw [R,c.P.mem_shift, <- Tower.Hom.mul_apply,
  <- (c.P.hot_commute_power _ k.rat _).eq,Tower.Hom.mul_apply]
 exact sends hy
namespace Duo
variable{c}{w}{m:c.Duo}{t x:ℝ}
lemma Sampler.gap_le (h:m.Sampler w t x):
  gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) <= m.col c.Kc w t:=by
 have bot:(c.L w).down c.qvp<=c.R w x:=by
  refine ((c.L w).down_anti ?_).trans (c.P.shift_hi _ x)
  exact (neg_le_neg ((actSlot _).lo_mono _ (neg_le_neg h.bound))).trans (AU _ _)
 rw [← m.qpc]
 exact Chi.leak_long h.weighted (m.shrink w) bot _ (B:=m.B w t)
  (c.P.zcc ((m.destination w).compl t) (m.Ea w t) (m.qk1 w t) _ h.nonneg)
set_option maxRecDepth 4096 in
lemma Sampler.miss (h:m.Sampler w t x) {y}
  (k:m.Sampler w (t+10/u.L) y):
  (c.day w).trace (cut (m.fst w) (t+10/u.L))⊓c.cover w x = ⊥ := by
 suffices c.R w x<=(c.R w y).down u.P from k.weighted.shield u.P this
 have z:8*scale c.q*u.P<=x-y:=by
  have e:10/u.L*Chi.mult u c.q=10*scale c.q*u.P:=by
   have:=u.L_pos.ne'
   unfold Chi.mult;field_simp
  linarith only [h.lo,k.hi,e,show scale c.q<=2*scale c.q*u.P by nlinarith only [u.ubP,u.P_pos,(scale_pos c.q)]]
 unfold R
 rw [← c.P.shift_down,show x=y+(x-y) by ring,c.P.shift_add]
 exact c.P.shift_mono _ _ ((c.P.shift_lo ..).trans ((c.L w).down_anti (qSU c.q z)))
end Duo
lemma Cl:rate c.Flag=scale c.q*0.1:=by
 rw [c.embed.toGrade.rate_eq (X:=c.S.State) (Y:=c.Flag),c.S.rate_state,XU,
  actSlot_width]
set_option maxRecDepth 4096 in
lemma yu:rate (F (c.day w).bar.Cut) <= scale c.q*u.P:=by
 rw [(c.day w).grade.rate_eq (X:=c.Flag),c.Cl,
  show (c.day w).depth=u.P from rfl]
 nlinarith only[u.ubP,u.P_pos,(scale_pos c.q)]
namespace Duo
variable{c}(m:c.Duo)
set_option maxRecDepth 4096 in
lemma shield (t:ℝ) (ht:t∈band u):
  ∃ x,gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) <= m.col c.Kc w t ∧
   len ((c.day w).trace (cut (m.fst w) t)⊓c.cover w x)
    <= scale c.q*u.P/u.L^(0.9:ℝ):=by
 obtain ⟨x,h⟩:=m.sample w (t:=t) ⟨by (have hl:=u.L_pos;have z:scope u<=u.L:=(Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.1:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _);have a:=u.coefLN (a:=1) (b:=2) (c:=2) (by decide) (by norm_num);rw [pow_one] at a;have b:=a.trans (u.LpowP (by norm_num));have k:10/u.L<=1:=(div_le_one hl).mpr (by linarith only [u.ubL]);linarith only [ht.1,z,b,k,u.L0,show 0<=10/u.L by positivity]),by (have hl:=u.L_pos;have z:scope u<=u.L:=(Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.1:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _);have a:=u.coefLN (a:=1) (b:=2) (c:=2) (by decide) (by norm_num);rw [pow_one] at a;have b:=a.trans (u.LpowP (by norm_num));have k:10/u.L<=1:=(div_le_one hl).mpr (by linarith only [u.ubL]);linarith only [ht.2,z,b,k,u.L0,show 0<=10/u.L by positivity])⟩
 obtain ⟨y,k⟩:=m.sample w (t:=t+10/u.L) ⟨by (have hl:=u.L_pos;have z:scope u<=u.L:=(Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.1:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _);have a:=u.coefLN (a:=1) (b:=2) (c:=2) (by decide) (by norm_num);rw [pow_one] at a;have b:=a.trans (u.LpowP (by norm_num));have k:10/u.L<=1:=(div_le_one hl).mpr (by linarith only [u.ubL]);linarith only [ht.1,z,b,k,u.L0,show 0<=10/u.L by positivity]),by (have hl:=u.L_pos;have z:scope u<=u.L:=(Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.1:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _);have a:=u.coefLN (a:=1) (b:=2) (c:=2) (by decide) (by norm_num);rw [pow_one] at a;have b:=a.trans (u.LpowP (by norm_num));have k:10/u.L<=1:=(div_le_one hl).mpr (by linarith only [u.ubL]);linarith only [ht.2,z,b,k,u.L0,show 0<=10/u.L by positivity])⟩
 refine ⟨x,h.gap_le,?_⟩
 have le:t<=t+10/u.L:=YZ (by (have:=u.L_pos;positivity))
 let a (r):=(c.day w).trace (cut (m.fst w) r)
 have e:=gap_inf_right_le (a t) (a (t+10/u.L)) (c.cover w x)
 have e':=(sub_le_gap _ _).trans e
 rw [h.miss k,len_bot,sub_zero,gap,inf_eq_right.mpr
  ((c.day w).trace_mono (antitone_cut (m.fst w) le))] at e'
 refine e'.trans ?_
 dsimp only [a]
 rw [(c.day w).len_trace,(c.day w).len_trace, <- mul_sub]
 refine (MX ((m.destination w).forward.bounds le)
  (c.day w).depth_nn).trans ?_
 rw [c.Cl,show (c.day w).depth=u.P from rfl,ddc]
 (have sq:=scale_pos c.q;have hp:=u.P_pos;have hl:=u.L_pos;have e:=u.slackDivL (PU sq hp).le 1 0.9 1 (by norm_num) (by norm_num);rw[Real.rpow_one] at e;simp only[JJ] at e ⊢; linarith only[e])
set_option maxRecDepth 4096 in
lemma qNd (a):
  Leakage u (scale c.q*u.P) ((c.day w).iris (m.fst w)) ((c.day w).iris (m.snd w))
   (c.wind w a) (m.col c.Kc w) where
 nonneg:=by (have:=u.P_pos;have:=(scale_pos c.q);positivity)
 auto:=(c.wind w a).embed
 tail_f:=((m.destination w).forward.through (c.day w).grade).tail.trans
  (LY (c.yu w) (by (have:=u.L_pos;positivity)))
 tail_n:=((m.destination w).back.through (c.day w).grade).tail.trans
  (LY (c.yu w) (by (have:=u.L_pos;positivity)))
 center:=(m.destination w).center (c.day w).grade
 integrable:=m.Fb ..
 shield t ht:=by
  rw [(c.day w).cut_iris,(c.day w).cut_iris]
  obtain ⟨x,k⟩:=m.shield w t ht
  exact ⟨Chi.qRj (Y:=F (c.day w).bar.Cut) (c.day w).grade
   ((m.destination w).compl t),_,c.qqu w a x,k⟩
end Duo
end
set_option maxRecDepth 4096 in
lemma quiet (low:c.initial.mass <= scale c.q*u.L^4)
   {Y:c.Flag} (seed:c.Pulse Y):c.Quiet Y:=by
 obtain ⟨m⟩:Nonempty c.Duo:=inferInstance
 refine ⟨_,λw=>TZ u.L_pos.le (m.qNd w 0).leak_nonneg,
   m.qM7 _ low,λw a => ?_⟩
 rw [← c.qKv, <- c.qKv,c.zOf]
 have o:=m.destination w
 obtain ⟨n,p⟩:=m.orthos seed w
 refine ((m.qNd w a).transport_push (c.day w).grade o.eq n p ?_ ?_).trans
   (CZ (by (have sq:=scale_pos c.q;have hp:=u.P_pos;have hl:=u.L_pos;exact ddU (by positivity) (by positivity) (Real.rpow_le_rpow_of_exponent_le u.L0 (by norm_num)))) AY)
 · rw [size_sq_cadd,p,show (c.day w).depth=u.P from rfl]
   have k:=o.small
   rw [c.Cl] at k
   (have sq:=scale_pos c.q;have hp:=u.P_pos;have a:=u.coefL (a:=0.02) (c:=1e10) (by norm_num) (by norm_num);have b:=MX a sq.le;rw [WU (scale c.q) u.P,AK];apply MX _ hp.le;have z:=u.slackL sq.le 0.001 0.02 1 (by norm_num) (by norm_num);linarith only [seed.size_sq,k,b,sq,z])
 · dsimp only
   change dist (push _ ((c.day w).iris _):F (c.day w).bar.Cut) _^2<=_
   rw [← c.zOf]
   refine ((c.day w).dist_sq ..).trans ?_
   rw [show (c.day w).depth=u.P from rfl]
   (have sq:=scale_pos c.q;have hp:=u.P_pos;have hl:=u.L_pos;refine(MX (m.absorb seed w a) hp.le).trans ?_;rw[←mul_div_assoc,WU];exact ddU (by positivity) (by positivity) (Real.rpow_le_rpow_of_exponent_le u.L0 (by norm_num)))
end Activation.Scene
instance [TapeTheory] [FlagTheory.{1}]:PulseTheory where
 quiet low _ seed:=Activation.Scene.quiet _ low seed
end RFS
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE
namespace OAI.NumberTheory
namespace RankCircuits
open RankCircuits.NSA Pin21
namespace Square
open NSA Growth HX HX.Obj
section
open ScaleSeq
namespace Plates
lemma qkR(z:Params){n}(A:Fin (n+1)->z.branch)(ok:∀i,z.OkB (A i))(ht:∀i,z.htB (A i)<=0):
  ∃j, ∀c,z.Buys c (z.booked (A j))->∀i,z.Buys c (z.booked (A i)):=by
 by_cases h:∀i,z.booked (A i)=0
 ·exact⟨0,λ _ _ i=> .inl (h i)⟩
 obtain⟨j,k⟩:=not_forall.mp h;refine⟨j,?_⟩;intro c b i;obtain⟨B,_,d,_,w⟩:=Or.resolve_left b k;exact .inr ⟨_,rfl,d,ok i,le_trans (by gcongr;exact(ht i).trans (z.htB_nonneg B)) w⟩
lemma zLl(z:Plates true)[Pages z](G:z.G=SlackS 600000000)(sharp:z.sharp=EjS 54)(r:z.roomy=false)(u:z.unit=1){q n}(net:z.Net q)(sale:MeshSaleN z n q):
  PriceN z n:=by
 intro s x y A hs hm hx hy d ok ht h;obtain⟨i,b⟩:=qkR z.toParams A ok ht
 have w:z.kZ s x y (z.booked (A i)):=
  .inr ⟨_,rfl,d,ok i,by rwa[UJ (ht i) (z.htB_nonneg _),add_zero]⟩
 obtain⟨j,p,R,o,Q,f,a⟩:=net.fills G sharp r hs hx hy hm w;let c:Quote:=q.ask j;let B:=λi=>z.booked (A i);change z.Peer s c.s at p;change(eG z.G.v x c.x) at R;change(eG z.G.v y c.y) at o;have W:z.Live c.s:=(net.1 j).1;change z.Wide c.y at f
 have m:z.MMN s x y B=z.MMN c.s c.x c.y B:=by
  refine z.qbD (z.ev_surj hs hy.1 (W5 (hs.lt.le.trans hy.2))) (z.ev_surj W f.1 (W5 (W.lt.le.trans f.2))) B ?_;intro k;rw[z.qbJ hs hx.1 Q.1 hy.1 f.1 R o];exact z.qbG p Q.1 f.1 ((b c a k).cheap (net.1 j) f)
 rw[m];have l:=sale j Q f B (b c a);rw[u,div_one] at l
 letI:PrismAPI:=prismAPI
 have v:=hy.width.2.mono z.dLeG;have nu:=(z.nu29 hs).mono z.dLeG;have E:z.G.Mod z.K0:=z.bound_K0.2.change (B35.twoMod _);have t:=(z.t29 hs).mono z.dLeG
 have T:z.G.Mod s.self:=by
  refine C1 ?_ s.self_pos.le s.self_bounds.2;rw[JJ];exact t.mul ((t.mul (B35.twoMod _)).mul (hs.mod.2.1.mono z.dLeG))
 have e:eG z.G.v (y*s.nu+z.K0*s.self) (z.limit c):=
  (o.mul p.nu v nu).add (p.self.mul_left E)
 change z.height (z.MMN c.s c.x c.y B)<=_;change lE (Slack 600000000) (z.height (z.MMN c.s c.x c.y B)).val (z.limit c) at l;have g:Grow (Slack 600000000) z.G.v 1:=by rw[G];exact(KW _).1
 exact dbI.mpr ((l.shrink g).trans
  (e.symm.trans (A1 ((v.mul nu).add (E.mul T)))).le)
end Plates
end
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Scale-> sC,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank
namespace Desk
section
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable(z:Roost){x y:(nF ℝ)}{s:Slot}
open Flux
lemma qzu(Y V):z.extend (Y⊓V)=z.extend Y⊓z.extend V:=by
 have h:z.enter (Y⊓V)=z.enter Y⊓z.enter V:=Relay.send_inf ..
 unfold extend Marquee.spread
 erw [h,<-Obj.Sub.zone_inf,<-Hom.image_inf_preimage,
  z.lit.fN.preimage_image]
 congr 2
 have:z.M.G.Small (HFin z.lit.W):=W3 z.lit.canopy.mod
 exact Obj.Sub.pi_inf (A:=λ _:HFin z.lit.W=>z.M.V 1) (U:=λ _=>z.enter Y) (V:=λ _=>z.enter V)
  (T4 λQ _ _=>C4 _ Q) (T4 λQ _ _=>C4 _ Q)
  (T4 λQ _ _=>C4 _ Q)
section
open Obj
variable{p:Plates true}[Rooted p](b:Span p){U V:p.C.Zone p.w}
abbrev qhv(U:p.C.Zone p.w):=b.sheets.restrict U 1
lemma qhA(h:U<=V):qhv b U<= qhv b V:=b.sheets.zqe h 1
lemma zoj:b.sheets.v 1=(b.U⊓p.v 1)⊔b.L:=by
 change _⊓p.v (min p.ledge (max 0 1))⊔_=_;rw[max_eq_right (by(positivity)),min_eq_right (by(exact le_of_lt (Params.qNn p.toParams).left))]
lemma zoi:qhv b b.L=⊥ :=
 db1 (by unfold qhv;rw[b.sheets.zPp (U:=b.L) AY];exact inf_eq_left.mpr (b.sheets.V 1).le)
lemma zog:qhv b b.U=⊤ :=
 db1 (by
  unfold qhv
  erw [b.sheets.zPp b.le,inf_eq_right.mpr ?_]
  ·rfl
  ·rw[zoj];exact sup_le inf_le_left b.le)
lemma zoh(h:b.L<=U)(k:b.L<=V):
  qhv b (U⊓V)=qhv b U⊓qhv b V:=
 db1 (by
  unfold qhv
  erw [b.sheets.zPp (le_inf h k),Sub.zone_inf,
   b.sheets.zPp h,b.sheets.zPp k,inf_inf_inf_comm U (b.sheets.v 1),inf_idem];rfl)
abbrev qhr(U:p.C.Zone p.w):p.G.R:=(qhv b U).dim
lemma zof(h:b.L<=U)(k:U<=b.U):
  qhr b U=p.mass U-p.mass b.L:=by
 unfold qhr qhv Sheets.mass Sub.dim;rw[b.sheets.zPp h,p.toSheets.zPo,p.toSheets.zPo,zoj];change(U⊓(_⊔b.L)).dim-b.L.dim=_
 rw[inf_comm U,sup_comm _ b.L,sup_inf_assoc_of_le _ h,
  inf_comm b.U,inf_assoc,inf_eq_right.mpr k,inf_comm (p.v 1)]
 have e:=b.L.dim_inf_add_sup (U⊓p.v 1);rw[<-inf_assoc,inf_eq_left.mpr h] at e;linarith
end
section
open RankCircuits.XTR
structure Hit (p:Concert) where
 t:Template z.H.C
 reads:Reads p t
 room:z.total.Sector
 lower:z.ask.Sync room.lo
 upper:z.ask.Sync room.hi
 size:1<=room.obj.dim
 pay:∀j,z.ask.price j room.hi-z.ask.price j room.lo<=10*z.ask.target j*room.obj.dim
 x:t.N->room.obj.Sub
 legal:lL x
 sync (i):z.ask.Sync (room.up (t.emit x i))
 cheap:t.penalty x<=room.obj.dim/100
lemma hit(music:SheetMusic)(sat:∀t,z.ask.Answer t)(p:Concert):
  Nonempty (z.Hit p):=by
 obtain⟨t,r⟩:=music (StageSize.floor_le 50) z.H.C p;obtain⟨s,x,l,h,a,b,c,d,e⟩:=sat t;exact⟨⟨t,r,s,l,h,b,a,x,c,d,e⟩⟩
namespace Hit
variable{z}{p:Concert}(d:z.Hit p)
abbrev b:Span z.M:=z.span d.lower d.upper d.room.le
lemma mint:d.b.Mint z.sheet:=
 z.mint _ _ _ (d.room.dim_obj ▸ d.size)
  (λj=>d.room.dim_obj ▸ d.pay j)
abbrev pass(U:d.room.obj.Sub):=z.extend (d.room.up U)
abbrev menu(i:d.t.N):=d.pass (d.t.emit d.x i)
lemma legal_menu:lL d.menu:=T4 λI _ h=>
 z.qOS.map (((Obj.Sector.legal_up.map (C4 z.total I)).app
  (C4 d.room I)).app (((d.t.legal_emit.map (C4 d.room.obj I)).app
   (d.legal I)).app h))
lemma pass_mono:Monotone d.pass:=λ _ _ h=>z.extend_mono (d.room.up_le_up.mpr h)
lemma low(U):d.b.L<=d.pass U:=z.extend_mono (d.room.lo_le U)
lemma high(U):d.pass U<=d.b.U:=z.extend_mono (d.room.le_hi U)
lemma qe5:Carry d.room.obj.dim d.b.amount:=by
 rw[d.room.dim_obj];exact z.BZ d.lower d.upper d.room.le
lemma grid:d.b.Grid z.lit.grid:=z.qF5 d.lower d.upper d.room.le
variable[Rooted z.M]
abbrev seat(U):=qhv d.b (d.pass U)
lemma zu5:d.seat ⊥ = ⊥ := by
 rw[seat,pass,d.room.up_bot];exact zoi d.b
lemma zvh:d.seat ⊤ = ⊤ := by
 rw[seat,pass,d.room.up_top];exact zog d.b
lemma zve:Monotone d.seat:=λ _ _ h=>qhA d.b (d.pass_mono h)
lemma zvb(U V):d.seat (U⊓V)=d.seat U⊓d.seat V:=by
 rw[seat,pass,d.room.up_inf,z.qzu];exact zoh d.b (d.low _) (d.low _)
lemma zu7(U:d.room.obj.Sub):Carry U.dim (qhr d.b (d.pass U)):=by
 rw[zof d.b (d.low _) (d.high _),
  <-dcd U.dim d.room.lo.dim,<-d.room.dim_up]
 exact(z.cT _).sub (z.cT _)
end Hit
end
lemma lane_bound:receipt.Mod (hlog (hcard z.M.L)):=by
 have p:(1:(nF ℝ))<=hcard z.M.L:=by(exact Settings.lge z.M.toSettings)
 have:0<=hlog (hcard z.M.L):=logLower p
 change StageSize.floorG.Mod _
 exact C1 (show StageSize.floorG.Mod (Slack 640000000) from
  (X5 (Slack_gap (by decide:600000000<640000000))).change (KW 600000000).2)
  this z.qTD
lemma room:(Much receipt.v 1 ((z.pairing .mid).cold.A)):=by
 rw[show(z.pairing .mid).cold.A=logHorizonCore from(z.fuel .mid).budget];change(Much StageSize.floorG.v _ _);exact(Slack_horizon_gap (by decide:0<600000000)).shrink (KW _).1
lemma discount:(Much z.M.h.v z.M.rate.val 1):=by
 change(Much StageSize.H.v _ _)
 exact z.ready.watered.rebate.shrink
  ((dcc.mp (StageSize.H_floor.le.trans (StageSize.floor_le 12))).change (HQ 12).1)
open Low RankCircuits.XTR
namespace Hit
variable{z}{p:Concert}[Rooted z.M](d:z.Hit p)
abbrev scope:Scope d.b.sheets.toParams:=
 ⟨receipt,StageSize.floor_le 17,StageSize.H_floor⟩
variable(r:Rolling z.M)
abbrev cuts:=(r.trial d.b).toPlates
abbrev axis:GridAction (d.cuts r).toSheets:=r.grid d.b z.lit.grid d.grid
variable{r}
omit [Rooted z.M] in
lemma qT8:RadixSync z.lit.grid z.lit.W d.b.L:=z.aG d.lower
omit [Rooted z.M] in
lemma zLm:RadixSync z.lit.grid z.lit.W d.b.U:=z.aG d.upper
private def slip{P:Plates true}[Rooted P]{a:Rolling P}(h:a.Sound)
  (b:Span P) (s:Scope b.sheets.toParams) {g:GridAction P.toSheets}
  (w:nF ℕ) (hg:b.Grid g) (lo:RadixSync g w b.L) (hi:RadixSync g w b.U)
  (m:s.L.Mod w) (e:0<b.amount) (ds:Much P.h.v P.rate.val 1)
  (st:s.L<P.G) (tn:Oracle.Thin P.G.v) (lw:Oracle.Low s.L)
  (c:Low.Pairing P.C P.H P.Q.red P.Q.ht) (u:Much s.L.v 1 c.cold.A)
  {N:oI.{0}} (q:N->P.C.Zone P.w) (hq:lL q)
  (l:∀i,b.L<=q i) (v:∀i,q i<=b.U):Ask (a.trial b).toPlates s where
 grid:=a.grid b g hg
 pages:=a.pages b
 total:=a.total b
 W:=w
 mod:=m
 top:=b.U
 bounded:=h.bounded hg lo hi
 pos:=e
 discount:=ds
 strict:=st
 thin:=tn
 low:=lw
 compiler:=c
 room:=u
 S:=N
 menu:=q
 legal_menu:=hq
 range i:=⟨l i,v i⟩
def Md(h:r.Sound):Ask (d.cuts r) d.scope:=
 slip h d.b d.scope z.lit.W d.grid d.qT8 d.zLm
  ((X5 (Q_gap (by decide:500000000<509999999))).change
    ((X5 (Q_Slack_gap 600000000)).change (KW 600000000).2))
  d.mint.pos z.discount
  (lt_of_le_of_lt (StageSize.floor_le 0) (CX (by decide:0<17)))
  (Much.shrink cloud_thin (castEj_mod.change (X5 (Q_Cloud_gap 510000001 1))))
  (low_slack (by decide)) (z.pairing .mid) z.room d.menu d.legal_menu
  (λ _=>d.low _) (λ _=>d.high _)
lemma qFG(h:r.Sound)(i):GoodCut (d.cuts r) (d.axis r) (d.menu i):=
 h.cuts d.grid (z.aG (d.sync i)) (d.low _) (d.high _)
lemma meshSale(h:r.Sound):MeshSale (d.cuts r) z.sheet:=
 h.price z.ready.watered d.mint
end Roost.Hit
end
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic Steps RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable(z:Roost){x y:(nF ℝ)}{s:Slot}
open Flux Low RankCircuits.XTR
namespace Hit
variable{z}{p:Concert}[Rooted z.M](d:z.Hit p){r:Rolling z.M}{h:r.Sound}(o:Outcome (d.Md h))
lemma qTZ:(o.b.out.V 1).dim=1:=by
 have:=o.pages
 rw[o.b.out.dim_V_mass (by(exact let Q:=kb ((nF ℝ).El);let W:Basis Q:=tab 3 [1];let E:=Slack 600000000;dah (λ R=>ddi Q o.b.out.d.v (fo W 0 0 o.b.out.d.v (λ T=>R (And.intro (@dah (Good Q true false 1) (λ T=>(ddg Q) (ddm Q 1 T))) T)) (db3 Q o.b.out.G.v E 1 ((KW 600000000).right) (λ T=>(Iff.mp (Op.ltNot Q 0 E) ((Slack_growth 600000000).left)) (Step.of_zero Q E true T))) (Mag.zero Q W o.b.out.d.v) (by dsimp only[Checked,digit,W,tab];rfl))))),dc7,o.render.one,XU]
abbrev cut(i:d.t.N):=o.b.out.restrict (o.menu i) 1
lemma legal_cut:lL (d.cut o):=by
 unfold cut
 exact T4 λI _ h=>
  (o.b.out.legal_restrict.map (o.legal_menu.map h)).app (C4 (1:nF ℝ) I)
lemma ZJ(i:d.t.N):
  (o.render.V 1).Matches (d.seat (d.t.emit d.x i)) (d.cut o i):=
 o.menu_matches i 1
lemma qhp{H:sC}{P:Plates true}[Rooted P]{a:Rolling P}{b:Span P}{s:Scope b.sheets.toParams}{f:Ask (a.trial b).toPlates s}(o:Outcome f){X:P.C.Zone P.w}{x y:H.R}{v}(hx:Carry x (qhr b X))(hy:Carry y b.amount)(hp:0<b.amount)(e:(o.render.V 1).Matches (qhv b X) v):
  Carry (x/y) v.dim:=by
 apply Carry.transit s.le (hx.div hy (ne_of_gt hp));have w:=e.dim;unfold Tune.Span at w;rw[o.render.unit] at w;exact w
lemma ratio{U:d.room.obj.Sub}{u}(e:(o.render.V 1).Matches (d.seat U) u):
  Carry (U.dim/d.room.obj.dim) u.dim:=by
 exact qhp (a:=r) (b:=d.b) o (d.zu7 U) d.qe5 d.mint.pos e
private lemma flip{v x y:(nF ℝ)} (h:(eG v x y)):(eG v y x):=by(exact dcp h)
lemma qCL:Forwards (d.t.emit d.x) (d.cut o) where
 bot {i} e:=(d.ZJ o i).eq (o.render.V 1).bot (by rw[e,d.zu5];rfl)
 top {i} e:=(d.ZJ o i).eq (o.render.V 1).top (by rw[e,d.zvh];rfl)
 mono e:=(d.ZJ o _).le (d.ZJ o _) (d.zve e)
 dim i j:=by
  rw[d.qTZ,div_one];apply flip;refine d.ratio o ?_;rw[d.zvb];exact(d.ZJ o i).inf (d.ZJ o j)
lemma qho{P:Plates true}[Rooted P]{a:Rolling P}{b:Span P}{s:Scope b.sheets.toParams}{f:Ask (a.trial b).toPlates s}(o:Outcome f)(hs:s.L=SlackS 600000000)(q:QuoteSheet)(N:P.Net q)(M:MeshSale (a.trial b).toPlates q):
  PricePage o.b.out:=
 haveI:=o.pages
 o.b.out.upgrade hs rfl rfl o.render.one q N (o.meshSale _ M hs)
lemma price:PricePage o.b.out:=
 qho (a:=r) (b:=d.b) o rfl z.sheet z.net (d.meshSale h)
variable(ok:∀p,Anchorage (o.qzK p))
abbrev dock:Dock z.finish:=
 ⟨⟨o.b.engine,o.b.paper,o.b.ink⟩,o.pages,o.render.one,o.discount,d.price o,ok _,o.grid⟩
lemma album:Nonempty (Album (d.dock o ok).station p):=by
 obtain⟨b,s,j,e⟩:=d.reads d.x d.legal d.size d.cheap (d.cut o) (d.legal_cut o)
  (d.qTZ o) (d.qCL o)
 refine⟨⟨b,λv l a=>o.menu (s v l a),?_,λ _ _ _=>o.good _ (d.qFG h _),e⟩⟩
 exact T4 λ _ _ a=>A4 λ _ t _ b=>A4 λ _ u _ c=>
  o.legal_menu.map (((j.map ((a.reindex t).reindex u)).app (b.reindex u)).app c)
lemma history(scan:r.SoundScan)(g:Gauges z.M):
  History (d.dock o ok).station.toTrial:=
 ⟨z.M,inferInstance,r,d.b,d.scope,o.b,o.render,o.pages,rfl,g,scan,z.lane_bound,z.sound.test_L⟩
end Desk.Roost.Hit
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> hH,HX.Obj.prod-> hO,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Hom.id-> vZ,NSA.Scale.sum-> va
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square NSA
section
open Pin21 Growth HX ScaleSeq Gate Gems FQ
open scoped Performance
namespace Run
variable(z:Run)
open StageSize (rolls)
lemma YP:z.G.Mod rolls/\((Much z.cfg.d.v 1 (rolls:qt))):=by
 change z.v.level.Mod _/\_;have e:z.cfg.bar=StageSize.R.v:=z.facts.1;have c:(EjS 17).Mod (Ej 17):=(HQ 17).2
 have h:=(Q_strictMono.monotone (show 500000000<=510000000 by decide)).trans
   (Ej_zero.ge.trans (dd9 17).1)
 have m:Much StageSize.R.v 1 (rolls:Hy ℝ):=(Q_gap (show 300000000<500000000 by decide)).shrink (QS_cmp _).1
 exact⟨(C1 c (UW _).le h).mono z.v.range.1,z.cfg.gaps_d.2.trans_grow<|q4 z.cfg.gaps.2.2.1.le<|e.le.trans<|m.scale_le<|UW 500000000⟩
variable[z.qr.OffBook]
lemma zOq(X:z.C.Zone z.B0):X.dim<=z.G.res rolls*z.base.unit:=by
 rw[z.unit,<-L3 z.YP.1 z.O2.2.2];refine(z.press.vol_bound X).trans ?_;rw[z.qE2];change z.G.res (z.Z0*z.A7)<=_;rw[vs]
 have a:=C1 z.YP.1
  ((zero_le_two.trans z.sE).trans z.Lh) z.tape.2
 exact(a.mul z.O2.2.2).resLe (z.YP.1.mul z.O2.2.2)
  (GX z.tape.2<|q3.trans z.O2.1)
lemma zrh:((by refine(imB1 (aB pS z.qr.1) _).pick ?_;exact(λR=>R.2.dial.k)))=logUnit z.cfg.n*rolls:=by have n:z.cfg.n=Pitch.n:=z.size.n;rw[n];exact Eq.trans (by(refine(w6 (aB pS z.p) _) ?_;intro _);rfl) z.pitch.k
lemma qji(u v:qw):((2:qw)^u)^v=(2:qw)^(u*v):=by refine(w7 (aB (aB pS u) v) _) ?_;intro K;exact(pow_mul (2:ℕ) K.1.2 K.2).symm
lemma zrb:z.motor.slide (Square.base z.cfg.n^rolls)=0:=by
 apply Eq.trans<|vW z.motor.slide<|qji (logUnit z.cfg.n) rolls;apply Eq.trans<|vW (λu:qw=>z.motor.slide ((2:qw)^u)) z.zrh.symm;rw[GridMotor.slide,z.Fj];let h:=pT pS z.p vM;let j:=pT h z.B0.val<|vC<|w3<|vL (w3 here) rfl vT;let l:=pT j z.panel<|vC<|w4 vI here;refine(w7 l _) ?_;intro K;refine Eq.trans ?_ K.2.zEP;apply vW K.2.strut
 apply vW ((2^K.1.1.2.dial.k:ℕ) • ·)
 apply Matrix.ext;intro i k;simp[Matrix.one_apply]
lemma qjU(n r u:qw)(p:0<(n:qt))(h:1<=r)(w:(n:qt)-1<=(u:qt)*hlog 2):1+hlog ((((2:qw)^u)^(r-1)):qw)/n<=((u*r:qw):qt)*hlog 2/n+1/(n:qt):=by
 revert p h w;refine(w7 (aB (aB (aB pS n) r) u) _) ?_;rintro _ p h w
 rw[<-add_div,le_div_iff₀ p,AV,FU,div_mul_cancel₀ _ p.ne',Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,Nat.cast_sub h]
 push_cast at *
 linarith only[w]
lemma zro:1+z.cfg.logSize (Square.base z.cfg.n^(rolls-1))<=z.A7+1/z.n:=by
 have e:z.A7=Pitch.W:=Eq.trans (by
  refine(w7 (aB pS z.p) _) ?_;intro
  rfl) z.pitch.width
 have r:1<=rolls:=by
  exact(dbJ (α:=ℝ)).mp (by rw[QW];exact(Q_large _).2.le_one (UW _))
 have n:z.cfg.n=Pitch.n:=z.size.n;have m:z.n=Pitch.n:=z.size.n;rw[Params.logSize,n,m,e];exact qjU Pitch.n rolls (logUnit Pitch.n) (UW _) r (Pitch.qTC _).1
variable[PrismAPI]
lemma qMw:(z.axis 1).ker (z.motor.slide (Square.base z.cfg.n^(rolls-1)))=⊥ := by
 have h1:z.Size 1:=⟨q3,one_le_two.trans z.sE⟩
 have h:=z.Bj z.size_zero h1 (by(refine(w6 (aB (aB pS z.p)<|QN 500000000) _) ?_;intro _);positivity)
  ((z.cfg.ht_nonneg _).trans<|z.cfg.ht_natMat _) z.zro
 rw[z.l1,bot_sup_eq,db7,mul_zero,zero_add,<-z.yF h1] at h;rw[<-ddp];refine vt ?_ (Zone.dim_nonneg _);linarith only[h,(z.axis 1).dim_ker_add_image<|z.motor.slide (Square.base z.cfg.n^(rolls-1))]
lemma zu6:Canopy z.jS.action rolls where
 large:=z.YP.2
 mod:=z.YP.1
 zero:=z.zrb
 last:=by rw[z.iI (x:=1) ⟨q3,z.cfg.d.mod_one⟩];exact z.qMw
 cap:=z.zOq
end Run
end
open Growth HX ScaleSeq Gate Gems FQ
open scoped Performance
namespace Run
variable(z:Run)[PrismAPI][z.qr.OffBook]
omit [PrismAPI] [z.qr.OffBook] in
lemma jr(x:qt):0<=min z.bar (max 0 x)/\min z.bar (max 0 x)<=z.cfg.bar:=by change 0<=min z.cfg.bar (max 0 x)/\min z.cfg.bar (max 0 x)<=z.cfg.bar;exact⟨le_min z.cfg.gaps.2.2.1.le (q8 ..),dcB ..⟩
lemma qHx:Hem.Bound z.sheets where
 unit_nonneg:=z.unit_pos.le
 bound x:=by
  change(z.axis _).dim<=z.base.unit*z.G.res z.cfg.bar;rw[z.yF<|z.j6<|z.jr x]
  exact MX (by
   change z.cfg.G.res (min z.cfg.bar<|max 0 x)<=z.cfg.G.res z.cfg.bar;have m:=z.cfg.on_r.2.mono z.cfg.rG.le;have h:=z.jr x
   exact(C1 m h.1 h.2).resLe m h.2) z.unit_pos.le
 dim h:=by rw[z.A6 h];exact z.yF<|z.j6 h
 height x:=z.qDa<|z.j6<|z.jr x
 track hx hy ok c:=by
  rw[z.A6 hx,z.A6 hy];exact z.qgF (z.j6 hx) (z.j6 hy) ok c
 split hx hy p e:=by
  rw[z.A6 hx,z.A6 hy];exact z.qgA (z.j6 hx) (z.j6 hy) p e
lemma span:z.Span:=by let:=z.qHx;exact⟨z.star_on,⟨z.jS,z.zu6⟩,Hem.zEQ _,Hem.page z.sheets⟩
end Casting.Run
namespace Flux
open RankCircuits.NSA.Pin21 Gems FQ RankCircuits NSA HX Growth
section
open scoped EllipticRank.FQ
variable{z:wh}{m:Mill z}
structure Sweep (X:m.C.Obj) where
 D:qw
 small:z.G.Mod D
 short:(Grow 2 ((D:qt)) z.A)
 s:z.Ω->((hH X X))
 spell:∀a,Spell<|s a
 inj:∀a,(s a).Injective
 low:qw->z.Ω->Prop
 gM:qw->z.Ω->z.Ω
 braid:z.Ω->qw->z.Ω->z.Ω
 mate_low {k}:k<D->∀a,low k (gM k a) ↔ ¬low k a
 inv {k}:k<D->∀a,gM k (gM k a)=a
 start g a:s (braid g 0 a)=(s g).comp (s a)
 done g a:braid g D a=a
 shift g {k}:k<D->∀a,braid g (k+1) a=braid g k a ∨
  braid g (k+1) a=gM k (braid g k a)
 flips g {k}:k<D->∀a,braid g k (gM k a)=gM k (braid g k a)
 low_next g {k}:k<D->∀a,low k (braid g (k+1) a)↔low k a
 legal_s:lL s
 Mg:lL spell
 legal_low:lL low
 legal_mate:lL gM
 legal_braid:lL braid
namespace Sweep
variable{X:m.C.Obj}(w:Sweep X)
lemma submod(U V N:X.Sub):L7 N (U⊓V)+L7 N (U⊔V)<= L7 N U+L7 N V:=by have h:=U.travel_sort V N N;rw[inf_idem,sup_idem] at h;unfold L7;linarith[MX h m.lip_nonneg,qni U V]
open Classical in
def tick(k:qw)(a:z.Ω)(y:z.Ω->X.Sub):X.Sub:=if w.low k a then y a⊓y (w.gM k a) else y a⊔y (w.gM k a)
open Classical in
lemma zus:HX.Obj.Schematic (λp=>w.tick (ifst p)<|isnd p):=.ite (.inf (.read legal_isnd) (.read w.legal_mate.uncurryPair)) (.sup (.read legal_isnd) (.read w.legal_mate.uncurryPair)) w.legal_low.uncurryPair
lemma qJj(g)(k:qw)(a)(y:z.Ω->X.Sub):(w.s g).image (w.tick k a y)=w.tick k a (λb=>(w.s g).image<|y b):=by
 unfold tick
 split
 ·rw[<-Hom.image_inf_preimage,(w.inj g).preimage_image]
 ·rw[Hom.image_sup]
lemma qkd(g){k}(j:k<w.D)(a)(y:z.Ω->X.Sub):w.tick k (w.braid g (k+1) a) y=w.tick k a (λb=>y<|w.braid g k b):=by
 classical
 simp only[tick,w.low_next g j,w.flips g j]
 rcases w.shift g j a with h|h
 ·rw[h]
 ·rw[h,w.inv j,inf_comm,sup_comm]
variable[wc z.G z.Ω]
private lemma saving(v:qw->z.Ω->z.G.R) (j:∀k,k<w.D->∀a,w.low k a -> v (k+1) a+v (k+1) (w.gM k a)<=v k a+v k (w.gM k a)) (lv:lL v):z.meanRoll (v w.D)<=z.meanRoll (v 0):=by
 refine LY ?_ Quote.WP.le
 apply Legal.descend (f:=λk=>va<|v k) (by exact λI=>vB λJ r x a=>v1 (v1 (wb (Scale.legal_sum J)<|Input.Ω z) (vd λi=> ‹Scale.Small z.G (Input.Ω z)›))<|v1 (lv J) ‹Plot x›) w.small
 intro k hk
 have e t:va (λa=>v t a+v t (w.gM k a)) = va (v t)+va (v t):=by
  rw[ddQ (by exact λI=>v1 (lv I)<|v2 t I) (by exact λI=>vB λJ r x a=>wa (lv J) (v2 t J)<|v1 (v1 (w.legal_mate J)<|v2 k J) ‹Plot x›),Scale.sum_bij (w.gM k) (by exact λI=>v1 (w.legal_mate I)<|v2 k I) (Function.Involutive.bijective<|w.inv hk) (g:=v t) (by exact λI=>v1 (lv I)<|v2 t I) (f:=λa=>v t<|w.gM k a) λ _=>rfl]
 have dbl{x y:z.G.R}:x+x<=y+y->x<=y:=by intro h;linarith
 apply dbl;rw[<-e,<-e]
 apply dbZ (by exact λI=>vB λJ r x a=>wa (Scale.legal_add J) (wa (lv J) (v2 (k+1) J) ‹Plot x›)<|wa (lv J) (v2 (k+1) J)<|v1 (v1 (w.legal_mate J)<|v2 k J) ‹Plot x›) (by exact λI=>vB λJ r x a=>wa (Scale.legal_add J) (wa (lv J) (v2 k J) ‹Plot x›)<|v1 (wb (lv J) k)<|wa (w.legal_mate J) (v2 k J) ‹Plot x›)
 intro a
 by_cases l:w.low k a
 ·exact j k hk a l
 simpa only[w.inv hk,GV] using j k hk _ ((w.mate_low hk a).mpr l)
lemma a4{u v:z.Ω->z.G.R}(lu:lL u)(lv:lL v)(h:∀a,u a<=v a)(s:∃a,u a<v a):z.meanRoll u<z.meanRoll v:=div_lt_div_of_pos_right (Scale.sum_lt lu lv h s) Quote.WP
lemma qVC(u:z.Ω->z.G.R)(lu:lL u):∃a,u a<=z.meanRoll u:=by
 obtain⟨a⟩:Nonempty z.Ω:=by
  refine(w7 (extend NSA.Pin21.start z.f vM) _) ?_;rintro⟨_,F⟩;infer_instance
 by_contra! h
 exact lt_irrefl _<|(FG _).symm.trans_lt<|a4 (by exact λI=>vB λJ r x a=>v2 (Input.meanRoll z u) J) lu (λi=>(h i).le) ⟨a,h a⟩
def Fixed(U:X.Sub):Prop:=∀g,(w.s g).image U=U
def pull(N:X.Sub)(a):=(w.s a).preimage N
omit [wc z.G z.Ω] in
lemma legal_pull:lL w.pull:=by unfold pull;exact λI=>vB λJ r x a=>vB λJ_1 r x_1 a=>v1 (v1 (wb (wb (Hom.legal_preimage J_1) X) X)<|v1 (w.legal_s J_1) ‹Plot x_1›)<|v1 (T3 ‹Plot x› J_1)<|v1 (vf r J_1)<|XX J_1
lemma Fy(h:qas X)(U N:X.Sub):cost (w.pull N) U=z.meanRoll (λa=>L7 N<|(w.s a).image U):=by
 unfold cost
 rw[<-FG (charge m U),<-qVz _ (by exact λI=>vB λJ r x a=>v1 (wb (wb (Obj.Sub.legal_travel J) X) U)<|v1 (v1 (legal_pull w J)<|v2 N J) ‹Plot x›),<-VO (by exact λI=>vB λJ r x a=>v2 (charge m U) J) (by exact λI=>vB λJ r x a=>wa (Scale.legal_mul J) (v2 m.lip J)<|v1 (v1 (v1 (Obj.Sub.legal_travel J)<|v2 X J)<|v2 U J)<|wa (legal_pull w J) (v2 N J) ‹Plot x›)]
 congr 1;funext a;rw[pull,<-(w.inj a).travel_image,((w.inj a).bijective vF).2.image_preimage,L7];have c:=Clean.spell (w.spell a) h h
 rw[vt (c.AS U) (by
  simpa only[(w.inj a).preimage_image] using c.BS ((w.s a).image U))]
set_option synthInstance.maxSize 2048 in
lemma orbit(p:qas X)(U N:X.Sub):∃V:X.Sub,w.Fixed V/\L7 N V<=cost (w.pull N) U:=by
 classical
 have:=E2 z.G z.Ω
 obtain⟨y,u,j,t⟩:=m.idc X w.D w.short (x:=λa=>(w.s a).image U)
   (by exact λI=>vB λJ r x a=>v1 (v1 (wb (wb (Hom.legal_image J) X) X)<|v1 (w.legal_s J) ‹Plot x›)<|v2 U J) (f:=w.tick) w.zus
 obtain⟨a,v⟩:=qVC (lu:=by exact λI=>vB λJ r x a=>v1 (wb (wb (lG J) X) N)<|wa (u J) (v2 w.D J) ‹Plot x›) λa=>L7 N<|y w.D a
 refine⟨y w.D a,λg=> ?_,v.trans ?_⟩
 · have h:=w.saving (lv:=by exact λI=>vB λJ r x a=>vB λJ_1 r x_1 a=>v1 (wa (Obj.Sub.legal_travel J_1) (v2 X J_1)<|wa (wb (wb (Hom.legal_image J_1) X) X) (v2 (w.s g) J_1)<|wa (u J_1) (v1 (T3 ‹Plot x› J_1)<|v1 (vf r J_1)<|XX J_1) ‹Plot x_1›)<|wa (u J_1) (v1 (T3 ‹Plot x› J_1)<|v1 (vf r J_1)<|XX J_1)<|v1 (wa (w.legal_braid J_1) (v2 g J_1)<|v1 (T3 ‹Plot x› J_1)<|v1 (vf r J_1)<|XX J_1) ‹Plot x_1›) (λk a=>((w.s g).image<|y k a).travel<|y k<|w.braid g k a) (λk hk b l=>by
       simp only[t k hk,w.qkd g hk,w.qJj];rw[tick,tick,tick,tick];simp only[l,w.mate_low hk,w.inv hk,if_true,not_true_eq_false,if_false];rw[sup_comm,sup_comm<|y k _]
       exact HX.Obj.Sub.travel_sort ..)
   simp only[w.done,j,w.start,vc,HX.Obj.Sub.travel_self] at h;rw[<-HX.Obj.Sub.travel_zero]
   by_contra e
   exact not_lt_of_ge h<|a4 (by exact λI=>vB λJ r x a=>v2 0 J) (by exact λI=>vB λJ r x a=>v1 (wa (Obj.Sub.legal_travel J) (v2 X J)<|v1 (wb (wb (wb (Hom.legal_image J) X) X)<|w.s g)<|wa (u J) (v2 w.D J) ‹Plot x›)<|wa (u J) (v2 w.D J) ‹Plot x›) (λ _=>HX.Obj.Sub.travel_nonneg ..) ⟨a,(HX.Obj.Sub.travel_nonneg ..).lt_of_ne<|Ne.symm e⟩
 · simp only[w.Fy p,<-congrFun j]
   apply w.saving (λk a=>L7 N<|y k a) (lv:=by exact λI=>vB λJ r x a=>vB λJ_1 r x_1 a_1=>(v1 (v1 (v1 (lG J_1) (v2 X J_1):) (v2 N J_1):) (v1 (v1 (u J_1) (v1 (T3 a J_1) (v1 (vf r J_1) (XX J_1):):):) a_1:):))
   intro k hk b l;simp[t k hk,tick,l,w.mate_low hk,w.inv hk];rw[sup_comm];exact submod ..
omit [wc z.G z.Ω] in
set_option maxHeartbeats 520000 in
lemma board{α:Type*}{r:Pool z}{a:Mold m α}(w:Sweep a.carrier)(s:qas a.carrier)(c:Canvas r a.carrier)(p:∀x,w.Fixed<|a.cut x)(y:∀U,w.Fixed U->∃x,a.cut x=U):Board r a:=by
 intro T N d lN ld;have:=r.small;let k(t) (g):Shade r (w.pull (N t) g):=(d t).preimage (w.spell g) c.1
 have j:lL k:=by
   refine vD λ _ _ t=>vB λJ u _ g=> ?_;have q:=v2 a.carrier.wire J;have v:=(((Pool.Paint.qio (r:=r) J).app q).app q).app<|wR c.1.val;exact(v.app<|plot_val<|w.Mg.map g).app (plot_val<|ld.map<|t.reindex u)
 refine⟨λt=>DZ (k t) λI=>(j I).app<|wR t, ?_,λt=>⟨λx=> ?_, ?_⟩⟩
 · refine vD λJ x h=> ?_
   have v:Plot (λi g=>(k (x i) g).val):=vB λ _ u _ b=>plot_val<|((j.map h).reindex u).app b;exact((wb (qlm (r:=r) m J) a.carrier.wire).app v).app (vd λi=>v.legal i)
 ·simpa only[w.Fy s,p x _,FG] using(It (hN:=by exact λI=>v1 (legal_pull w I)<|v2 (N t) I) (hd:=by exact λI=>v1 (j I)<|v2 t I) (k t) s).upper (a.cut x)
 · obtain⟨U,l⟩:=(It (hN:=by exact λI=>v1 (legal_pull w I)<|v2 (N t) I) (hd:=by exact λI=>v1 (j I)<|v2 t I) (k t) s).lower
   obtain⟨V,f,h⟩:=w.orbit s U<|N t;obtain⟨x,rfl⟩:=y V f;exact⟨x,h.trans l⟩
end Sweep
end
section
variable{z:wh}
def zNF(h I:qx)(D:qw):qx:=obj (aB (aB (aB pS h) I) D) λR=>Rotor R.1.1.2 R.1.2 R.2
abbrev Wheel(h I:qx)(D:qw):=(zNF h I D).El
namespace Wheel
variable{Ω I:qx}{D:qw}(w:Wheel Ω I D)
def mute(b:nF Bool) (a:Ω) (i:I):Prop:=(by refine pred (aB (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) b) a) i) ?_;exact(λR=>R.1.1.1.2.mute R.1.1.2 R.1.2 R.2))
def src(a:Ω) (i:I):I:=(by refine(imB1 (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) a) i) _).pick ?_;exact(λR=>R.1.1.2.src R.1.2 R.2))
def low(k:qw) (a:Ω):Prop:=(by refine pred (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) k) a) ?_;exact(λR=>R.1.1.2.low R.1.2 R.2))
def gM(k:qw) (a:Ω):Ω:=(by refine(imB1 (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) k) a) _).pick ?_;exact(λR=>R.1.1.2.mate R.1.2 R.2))
def braid(g:Ω) (k:qw) (a:Ω):Ω:=(by refine(imB1 (aB (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) g) k) a) _).pick ?_;exact(λR=>R.1.1.1.2.braid R.1.1.2 R.1.2 R.2))
lemma onto(a) (j):∃i,w.src a i=j:=by(refine(w7 (aB (aB (aB (aB (aB (aB pS I) Ω) D) w) a) j) _) ?_;rintro⟨⟨⟨⟨⟨⟨_,I⟩,Ω⟩,D⟩,w⟩,a⟩,j⟩);exact w.onto a j
variable{G:sC}{kx:Sig G}{C:HX G kx}{s:Obs G}
 [wc G I] (V:C.Obj) (b:nF Bool)
open Classical
set_option synthInstance.maxSize 2048 in
lemma uy:lL (w.mute b):=by refine vD λ _ _ h=>vB λJ r _ k=> ?_;dsimp only[mute,pred,aB,imB1,extend];refine Transfer.Prog.plot_readProp _ _ ?_;refine vU _ _ ?_ k;refine vU _ _ ?_ (h.reindex r);exact v2 _ J
lemma dG:lL w.src:=by refine vD λ _ _ h=>vB λJ r _ k=> ?_;dsimp only[src,Image.pick,aB,imB1,extend];refine vm _ _ _ ?_;refine vU _ _ ?_ k;refine vU _ _ ?_ (h.reindex r);exact v2 _ J
private def rot(a:Ω)(i:I):hH (V.pow I) V:=if w.mute b a i then -Hom.eval _ (w.src a i) else Hom.eval _ (w.src a i)
lemma tm:lL (w.rot V b):=by
 refine vD λ _ _ h=>vB λJ u _ t=> ?_;have e:=(w.dG.map<|h.reindex u).app t
 have v:=((wb (Hom.legal_eval (C:=C) J) I).app (vd λ _=>(inferInstance:wc G I))).app (show Plot (λ(_:J) (_:I)=>V) from vB λK _ _ _=>v2 V K);have n:=(wb (Hom.legal_neg J)<|V.pow I).app<|wR V;exact plot_ite (((w.uy b).map<|h.reindex u).app t) (n.app<|v.app e)<|v.app e
def row(a:Ω):hH (V.pow I) (V.pow I):=Hom.pi<|w.rot V b a
lemma ww:lL (w.row V b):=by
 refine vD λP _ h=> ?_
 exact((((wb (Hom.legal_pi P) I).app (vd λ _=>(inferInstance:wc G I))).app<|wR<|V.pow I).app (vB λJ _ _ _=>v2 V J)).app ((w.tm V b).map h)
private def rs(a:Ω)(i:I):Spell (w.rot V b a i):=if h:w.mute b a i then ((Spell.eval _<|w.src a i).neg).move (q9 h).symm else (Spell.eval _<|w.src a i).move (BJ h).symm
private lemma prs:lL (w.rs V b):=by
 refine vD λ _ _ h=>vB λJ u _ t=> ?_;have e:=(w.dG.map<|h.reindex u).app t;have d:=vd (I:=J) λ _=>(inferInstance:wc G I)
 have v:=((wb (Hom.legal_eval (C:=C) J) I).app d).app
  (show Plot (λ(_:J) (_:I)=>V) from vB λK _ _ _=>v2 V K)
 have r:=(((wb (Spell.legal_eval (C:=C) J) I).app d).app (show Plot (λ(_:J) (_:I)=>V) from vB λK _ _ _=>v2 V K)).app e;have n:=((wb (wb (Spell.legal_neg J)<|V.pow I) V).app<|v.app e).app r;unfold rs;refine plot_dite (((w.uy b).map<|h.reindex u).app t) ?_ ?_
 ·exact vB λ _ f _ _=>plot_val<|n.reindex f
 ·exact vB λ _ f _ _=>plot_val<|r.reindex f
def t8(a:Ω):Spell (w.row V b a):=.pi (w.rs V b a) (vD λJ _ _=>v2 V J) (λJ=>(w.prs V b J).app<|wR a)
lemma d0:lL (w.t8 V b):=by
 refine vD λJ x h=> ?_;have c:Plot (λ(_:J) (_:I)=>V):=vB λK _ _ _=>v2 V K;have p:=(wb (wb (Spell.legal_pi (C:=C) J) I)<|V.pow I).app c;have q:=(w.prs V b).map h
 exact((((p.app (vd λ _=>(inferInstance:wc G I))).app<|(w.tm V b).map h).app q).app (vd λi=>c.legal i)).app (vd λi=>q.legal i)
lemma HC(a)(x:(V.pow I).El s)(i):(w.row V b a x).eval i = if w.mute b a i then -x.eval (w.src a i) else x.eval (w.src a i):=by
 rw[row,Hom.eval_pi (hA:=vD λJ _ _=>v2 V J) (hf:=λJ=>(w.tm V b J).app<|wR a)]
 unfold rot;split <;> simp
lemma qJI(a):(w.row V b a).Injective:=by
 rw[ddE];intro x h;apply HX.Obj.El.pi_ext;intro j;obtain⟨i,rfl⟩:=w.onto a j;have e:=w.HC V b a x i;rw[h] at e
 split at e <;> simpa using e.symm
lemma zDE(g a):w.row V b (w.braid g 0 a)=(w.row V b g).comp (w.row V b a):=by
 apply Hom.ext;intro x;apply HX.Obj.El.pi_ext;intro i
 have n:¬w.mute b (w.braid g 0 a) i↔(w.mute b g i↔w.mute b a (w.src g i)):=by
  (refine(w7 (aB (aB (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) b) g) a) i) _) ?_;rintro⟨⟨⟨⟨⟨⟨⟨⟨_,Ω⟩,I⟩,D⟩,w⟩,b⟩,g⟩,a⟩,i⟩);dsimp only;exact w.mute_start ..
 have e:w.src (w.braid g 0 a) i=w.src a (w.src g i):=by
  (refine(w7 (aB (aB (aB (aB (aB (aB (aB pS I) Ω) D) w) g) a) i) _) ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,I⟩,Ω⟩,D⟩,w⟩,g⟩,a⟩,i⟩);dsimp only;exact w.src_start ..
 rw[vS,HC,e,HC,HC]
 split_ifs <;> simp_all
variable(Z:C.Obj)
def swing(a:Ω):(hH (((hO (V.pow I) ((hO (V.pow I) Z))))) ((hO (V.pow I) ((hO (V.pow I) Z))))):=(w.row V (std false) a).prod<|(w.row V (std true) a).prod<|vZ Z
lemma qlv:lL (w.swing V Z):=by unfold swing;exact λI_1=>vB λJ r x a=>wa (v1 (v1 (wb (wb (Hom.legal_prod J)<|Obj.pow V I)<|Obj.pow V I)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|v2 (Obj.prod (Obj.pow V I) Z) J) (v1 (ww w V (std false) J) a)<|wb (v1 (wb (wb (wb (wb (Hom.legal_prod J)<|Obj.pow V I)<|Obj.pow V I) Z) Z)<|v1 (ww w V (std true) J) a)<|vZ Z
def tB(a):Spell (w.swing V Z a):=((w.t8 _ _ _).comp (.fst ..)).pair <| (((w.t8 _ _ _).comp (.fst ..)).pair ((Spell.id _).comp (.snd ..))).comp (.snd ..)
lemma qly:lL (w.tB V Z):=by unfold tB;exact λI_1=>vB λJ r x a=>v1 (wa (wa (wb (v1 (Spell.legal_pair J)<|v2 (Obj.prod (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I) (v2 (Obj.prod (Obj.pow V I) Z) J)<|v1 (wa (wb (v1 (Hom.legal_comp J)<|v2 (Obj.prod (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I) (v2 (Obj.pow V I) J)<|v1 (ww w V (std false) J) a)<|v2 (Hom.fst (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J) (v1 (wa (v1 (v1 (Hom.legal_comp J)<|v2 (Obj.prod (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J)<|v2 (Obj.prod (Obj.pow V I) Z) J) (v2 (Obj.prod (Obj.pow V I) Z) J)<|wb (v1 (wb (wb (wb (wb (Hom.legal_prod J)<|Obj.pow V I)<|Obj.pow V I) Z) Z)<|v1 (ww w V (std true) J) a)<|vZ Z)<|v2 (Hom.snd (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J)<|v1 (wa (v1 (wb (wb (v1 (Spell.legal_comp J)<|v2 (Obj.prod (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I)<|Obj.pow V I)<|v2 (Hom.fst (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J) (v1 (ww w V (std false) J) a)<|v1 (d0 w V (std false) J) a)<|v2 (Spell.fst (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J)<|v1 (wa (v1 (v1 (v1 (v1 (Spell.legal_comp J)<|v2 (Obj.prod (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|v2 (Hom.snd (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J) (v1 (wa (wb (v1 (Hom.legal_pair J)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I) (v2 Z J)<|v1 (wa (wb (v1 (Hom.legal_comp J)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I) (v2 (Obj.pow V I) J)<|v1 (ww w V (std true) J) a)<|v2 (Hom.fst (Obj.pow V I) Z) J)<|v2 (Hom.comp (vZ Z)<|Hom.snd (Obj.pow V I) Z) J)<|v1 (wa (wa (wb (v1 (Spell.legal_pair J)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I) (v2 Z J)<|v1 (wa (wb (v1 (Hom.legal_comp J)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I) (v2 (Obj.pow V I) J)<|v1 (ww w V (std true) J) a)<|v2 (Hom.fst (Obj.pow V I) Z) J) (v2 (Hom.comp (vZ Z)<|Hom.snd (Obj.pow V I) Z) J)<|v1 (wa (v1 (wb (wb (v1 (Spell.legal_comp J)<|v2 (Obj.prod (Obj.pow V I) Z) J)<|Obj.pow V I)<|Obj.pow V I)<|v2 (Hom.fst (Obj.pow V I) Z) J) (v1 (ww w V (std true) J) a)<|v1 (d0 w V (std true) J) a)<|v2 (Spell.fst (Obj.pow V I) Z) J)<|v2 (Spell.comp (Spell.id Z)<|Spell.snd (Obj.pow V I) Z) J)<|v2 (Spell.snd (Obj.pow V I)<|Obj.prod (Obj.pow V I) Z) J
lemma qJJ(a):(w.swing V Z a).Injective:=by intro s x y h;simp[swing,HX.Obj.El.ext_iff,(w.qJI V _ a).eq_iff] at h;simpa only[HX.Obj.El.ext_iff]
lemma zDF(g a):w.swing V Z (w.braid g 0 a)=(w.swing V Z g).comp (w.swing V Z a):=by apply Hom.ext;intro x;simp[swing,zDE]
lemma hG(a)(U:V.Sub):U.pow I<=(w.row V b a).preimage (U.pow I):=by
 rw[HX.Obj.Sub.le_iff];intro x hx;rw[HX.Obj.Sub.mem_pi (hA:=vD λJ _ _=>v2 V J) (hU:=vD λJ _ _=>v2 U J)] at hx;rw[qh,HX.Obj.Sub.mem_pi (hA:=vD λJ _ _=>v2 V J) (hU:=vD λJ _ _=>v2 U J)];intro i;rw[HC]
 split <;> simp[hx]
lemma qBi(U S:V.Sub)(T:Z.Sub)(a):(w.swing V Z a).image ((U.pow I).prod<|(S.pow I).prod T) = (U.pow I).prod ((S.pow I).prod T):=by
 apply ddJ _ ((w.qJJ V Z a).dim_image _).ge;rw[C9];intro s x hx;simp[swing] at hx ⊢
 exact⟨qh.mp<|w.hG V _ a U hx.1,qh.mp<|w.hG V _ a S hx.2.1,hx.2.2⟩
lemma qms{k}:k<D->∀a,w.low k (w.gM k a) ↔ ¬w.low k a:=by
 intro h a;revert h
 (refine(w7 (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) k) a) _) ?_;intro K)
 dsimp only;intro h;exact K.1.1.2.mate_low h K.2
lemma qmq{k}:k<D->∀a,w.gM k (w.gM k a)=a:=by
 intro h a;revert h
 (refine(w7 (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) k) a) _) ?_;intro K)
 dsimp only;intro h;exact K.1.1.2.inv h K.2
lemma qmo g a:w.braid g D a=a:=by
 (refine(w7 (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) g) a) _) ?_;intro K)
 exact K.1.1.2.done K.1.2 K.2
lemma qmt g {k}:k<D->∀a,w.braid g (k+1) a=w.braid g k a \/ w.braid g (k+1) a=w.gM k (w.braid g k a):=by
 intro h a;revert h
 (refine(w7 (aB (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) g) k) a) _) ?_;intro K)
 dsimp only;intro h;exact K.1.1.1.2.shift K.1.1.2 h K.2
lemma qmp g {k}:k<D->∀a,w.braid g k (w.gM k a)=w.gM k (w.braid g k a):=by
 intro h a;revert h
 (refine(w7 (aB (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) g) k) a) _) ?_;intro K)
 dsimp only;intro h;exact K.1.1.1.2.flips K.1.1.2 h K.2
lemma qmr g {k}:k<D->∀a,w.low k (w.braid g (k+1) a)↔w.low k a:=by
 intro h a;revert h
 (refine(w7 (aB (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) g) k) a) _) ?_;intro K)
 dsimp only;intro h;exact K.1.1.1.2.low_next K.1.1.2 h K.2
lemma qlQ:lL (w.low):=by refine vD λ _ _ h=>vB λJ r _ k=> ?_;dsimp only[low,pred,aB,imB1,extend];refine Transfer.Prog.plot_readProp _ _ ?_;refine vU _ _ ?_ k;refine vU _ _ ?_ (h.reindex r);exact v2 _ J
lemma qlU:lL w.gM:=by refine vD λ _ _ h=>vB λJ r _ k=> ?_;dsimp only[gM,Image.pick,aB,imB1,extend];refine vm _ _ _ ?_;refine vU _ _ ?_ k;refine vU _ _ ?_ (h.reindex r);exact v2 _ J
lemma qlO:lL w.braid:=by refine vD λ _ _ h=>vB λ _ r _ k=>vB λJ u _ t=> ?_;dsimp only[braid,Image.pick,aB,imB1,extend];refine vm _ _ _ ?_;refine vU _ _ ?_ t;refine vU _ _ ?_ (k.reindex u);refine vU _ _ ?_ ((h.reindex r).reindex u);exact v2 _ J
end Wheel
def Wheel.sweep{m:Mill z}{I:qx}[wc z.G I]{D:qw}(w:Wheel z.Ω I D)(V Z:m.C.Obj)(small:z.G.Mod D)(short:(Grow 2 ((D:qt)) z.A)):
  Sweep ((hO (V.pow I) ((hO (V.pow I) Z)))) where
 D:=D
 small:=small
 short:=short
 s:=w.swing V Z
 spell:=w.tB V Z
 inj:=w.qJJ V Z
 low:=w.low
 gM:=w.gM
 braid:=w.braid
 start:=w.zDF V Z
 mate_low:=w.qms
 inv:=w.qmq
 done:=w.qmo
 shift:=w.qmt
 flips:=w.qmp
 low_next:=w.qmr
 legal_s:=w.qlv V Z
 Mg:=w.qly V Z
 legal_low:=w.qlQ
 legal_mate:=w.qlU
 legal_braid:=w.qlO
end
open scoped EllipticRank.FQ
variable{z:wh}
namespace Wheel
variable{G:sC}{kx:Sig G}{C:HX G kx}{s:Obs G}
 {Ω I:qx} {D:qw} {X Y V Z:C.Obj} [wc G I]
abbrev RA(X:C.Obj):=(vZ X+vZ X).Injective
open HX.Obj
lemma half(h:RA X)(U:X.Sub)(x:X.El s)(j:((U).contains (x+x))):((U).contains x):=by
 have e:(vZ X+vZ X).image U=U:=by
  refine Sub.eq_of_le_of_dim_ge ?_ (h.dim_image U).ge;rw[C9];intro t y hy;simpa using U.add_mem hy hy
 rw[<-h.apply_mem_image,e];simpa using j
lemma dr(h:RA V):RA (V.pow I):=by rw[RA,Hom.injective_iff_top];intro x y e;apply El.pi_ext;intro i;apply h;simpa using vW (λz=>El.eval z i) e
abbrev F7(U:X.Sub)(f:(hH X X)):=f.image U<=U
lemma F7.mem{U:X.Sub}{f:(hH X X)}(p:F7 U f){x:X.El s}(h:((U).contains x)):((U).contains<|f x):=p<|f.mem_image_of_mem h
lemma qGG(h:RA X)(W:((hO X Y)).Sub)(s:F7 W ((-vZ X).prod<|vZ Y)):W=((Hom.fst X Y).image W).prod ((Hom.snd X Y).image W):=by
 have j(z:((hO X Y)).El ⊤) (hz:((W).contains z)):((W).contains<|z.fst.pair 0):=by
   let T:=((vZ X).pair (0:(hH X Y))).preimage W
   have m:((T).contains z.fst):=by
    apply half h;unfold T;rw[qh];convert W.sub_mem hz (s.mem hz) using 2;simp[El.ext_iff]
   simpa[T] using m
 apply Sub.ext;intro z;rw[Sub.mem_prod,ql,ql];constructor
 ·exact λhz=>⟨⟨z,hz,by simp⟩,⟨z,hz,by simp⟩⟩
 · simp only[Hom.fst_apply,Hom.snd_apply]
   rintro⟨⟨a,l,e⟩,⟨b,k,d⟩⟩;convert W.add_mem (j a l) (W.sub_mem k<|j b k) using 2;simp[El.ext_iff,e,d]
lemma F7.push{U:X.Sub}{f:(hH X X)}(p:F7 U f){g:(hH Y Y)}{q:(hH X Y)}(e:g.comp q=q.comp f):F7 (q.image U) g:=by rw[F7,<-vc,e,vc];exact q.image_mono p
variable(w:Wheel Ω I D)(b:nF Bool){W:(V.pow I).Sub}
open Classical
def mask(V:C.Obj)(p:I->Prop):(hH (V.pow I)<|V.pow I):=Hom.pi λi=>if p i then Hom.eval _ i else 0
lemma legal_mask:lL (mask (I:=I) V):=by unfold mask;exact λI_1=>vB λJ r x a=>v1 (wa (v1 (wb (Hom.legal_pi J) I) (vd λi=> ‹Scale.Small G I›)) (v2 (pow V I) J) (vB λJ_1 r x a=>v2 V J_1)) (vB λJ_1 r x_1 a=>plot_ite (wa (T3 ‹Plot x› J_1) (v1 (vf r J_1)<|XX J_1) ‹Plot x_1›) (wa (v1 (wb (Hom.legal_eval J_1) I) (vd λi=> ‹Scale.Small G I›)) (vB λJ r x a=>v2 V J) ‹Plot x_1›)<|v2 0 J_1)
lemma ZI {p:I->Prop} (x:(V.pow I).El s) (i:I) (k:lL p:=by exact vA _):(mask V p x).eval i=if p i then x.eval i else 0:=by
 have j:lL (λi=>if p i then Hom.eval (λ _:I=>V) i else 0):=by
  refine vD λJ _ h=>plot_ite (k.map h) ?_ (v2 0 J)
  exact(((wb (Hom.legal_eval (C:=C) J) I).app (vd λ _=>(inferInstance:wc G I))).app (vB λK _ _ _=>v2 V K)).app h
 rw[mask,Hom.eval_pi (hA:=vD λJ _ _=>v2 V J) j]
 split <;> simp
lemma zDJ(h:RA V){a}(p:F7 W (w.row V b a))(e:∀j,w.src a j=j):F7 W (mask V<|w.mute b a):=by
 rw[F7,C9,Sub.le_iff];intro x hx;rw[qh];apply half<|dr h;convert W.sub_mem hx (p.mem hx) using 2;apply El.pi_ext;intro i;rw[El.eval_add,El.eval_sub,ZI _ _ λJ=>(w.uy b J).app<|wR a,HC,e]
 split <;> simp
def qLz(i:I):(Arr (IPred Ω)<|IPred I):=(by refine(imB1 (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) b) i) _).pick ?_;exact(λρ p j=>∀(a:ρ.1.1.1.1.1.2),p a->(∀(k:ρ.1.1.1.1.2),ρ.1.1.2.src a k=k)->ρ.1.1.2.mute ρ.1.2 a ρ.2->ρ.1.1.2.mute ρ.1.2 a j))
def keeps(i:I)(p:IPred Ω)(j:I):Prop:=j∈w.qLz b i p
lemma d4(i:I):lL (w.keeps b i):=by unfold keeps;exact λI_1=>vB λJ r x a=>vB λJ_1 r x_1 a=>v1 (legal_truth J_1)<|wa (wb (wb (legal_ieval J_1) I)<|fixed Prop) (v1 (vf (qLz w b i) J_1)<|v1 (T3 ‹Plot x› J_1)<|v1 (vf r J_1)<|XX J_1) ‹Plot x_1›
lemma qDS(i j):w.keeps b i IPred.fullP j↔j=i:=by
 (refine(w7 (aB (aB (aB (aB (aB (aB (aB pS I) Ω) D) w) b) i) j) _) ?_;rintro⟨⟨⟨⟨_,w⟩,b⟩,i⟩,j⟩)
 dsimp only;constructor
 · intro h
   by_contra z
   obtain⟨a,e,m,k⟩:=w.separate b _ _<|Ne.symm z;exact k<|h a trivial e m
 ·intro e;subst j;exact λ _ _ _ l=>l
lemma d8(a:Ω)(i:I)(p:IPred Ω)(j:I):w.keeps b i (IPred.plus a p) j↔w.keeps b i p j /\ ((∀k,w.src a k=k)/\w.mute b a i->w.mute b a j):=by
 (refine(w7 (aB (aB (aB (aB (aB (aB (aB (aB (aB pS I) Ω) D) w) a) b) i) p) j) _) ?_;rintro⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,Ω⟩,D⟩,w⟩,a⟩,b⟩,i⟩,p⟩,j⟩)
 dsimp only;grind
lemma zDI[wc G Ω](h:RA V)(q:∀a,F7 W<|w.row V b a)(i:I):(Hom.single (λ _=>V) i).image ((Hom.eval _ i).image W)<=W:=by
 have s (p:IPred Ω):lL (w.keeps b i p):=λJ=>(w.d4 b i J).app<|wR p
 have l(p:IPred Ω) (a:Ω):((mask V<|w.keeps b i<|IPred.plus a p).image W).leak W ≤
     ((mask V<|w.keeps b i p).image W).leak W:=by
   by_cases ok:(∀k,w.src a k=k)/\w.mute b a i
   · have t(j):w.keeps b i (IPred.plus a p) j↔w.keeps b i p j/\w.mute b a j:=by
      rw[d8];exact and_congr Iff.rfl ⟨λf=>f ok,λh _=>h⟩
     have g:=w.zDJ b h (q a) ok.1
     have e:mask V (w.keeps b i<|IPred.plus a p) = (mask V<|w.keeps b i p).comp (mask V<|w.mute b a):=by
      apply Hom.ext;intro x;apply El.pi_ext;intro j;rw[vS,ZI _ _<|s _,ZI _ _<|s _,ZI _ _ λJ=>(w.uy b J).app<|wR a];simp[t,ite_and]
     rw[e,vc];exact Sub.leak_mono_left ((mask V _).image_mono g) _
   · have e:w.keeps b i (IPred.plus a p)=w.keeps b i p:=by
      ext j;simp only[d8,ok,false_implies,and_true]
     rw[e]
 have e:mask V (w.keeps b i IPred.fullP) = (Hom.single (λ _=>V) i).comp (Hom.eval _ i):=by
   apply Hom.ext;intro x;apply El.pi_ext;intro j;rw[ZI _ _<|s _,vS,Hom.eval_apply,Hom.eval_single];simp only[qDS]
   split <;> simp_all only
 have f:mask V (w.keeps b i IPred.emptyP)=vZ _:=by
   apply Hom.ext;intro x;apply El.pi_ext;intro j;rw[ZI _ _<|s _,q9,ddH]
   (refine(w7 (aB (aB (aB (aB (aB (aB (aB pS I) Ω) D) w) b) i) j) _) ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,I⟩,Ω⟩,D⟩,w⟩,b⟩,i⟩,j⟩);simp
 have d:=ipred_telescope (hμ:=by exact λI_1=>vB λJ r x a=>v1 (wa (Sub.legal_leak J) (v2 (pow V I) J)<|wb (v1 (wb (wb (Hom.legal_image J)<|pow V I)<|pow V I)<|v1 (legal_mask J)<|v1 (d4 w b i J) ‹Plot x›) W)<|v2 W J) (λp=>((mask V<|w.keeps b i p).image W).leak W)
   (λp a _=>l p a)
 rw[e,f,vc,show(vZ _).image W=W by apply Sub.ext;intro;simp[ql]] at d
 exact Sub.leak_eq_zero.mp<|vt (by simpa using d) (Sub.leak_nonneg ..)
lemma uniform[wc G Ω][Nonempty I](h:RA V)(q:∀a,F7 W<|w.row V b a):∃U:V.Sub,W=U.pow I:=by
 have e(i j:I):(Hom.eval _ j).image W<=(Hom.eval _ i).image W:=by
   obtain⟨a,r⟩:∃a,w.src a i=j:=by(refine(w7 (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) i) j) _) ?_;rintro⟨⟨⟨⟨⟨_,I⟩,D⟩,w⟩,i⟩,j⟩);dsimp only;exact w.transit i j
   rw[C9];intro s x hx;rw[qh,Hom.eval_apply];have t:=(Hom.eval _ i).mem_image_of_mem<|(q a).mem hx;rw[Hom.eval_apply,HC,r] at t
   split at t <;> simpa using t
 obtain⟨i⟩:= ‹Nonempty I›;refine⟨(Hom.eval _ i).image W,vt ?_ ?_⟩
 · rw[Sub.le_iff]
   intro x hx;rw[Sub.mem_pi (hA:=vD λJ _ _=>v2 V J) (hU:=vD λJ _ _=>v2 _ J)];exact λj=>(e i j)<|ql.mpr ⟨x,hx,by simp⟩
 · rw[Sub.pow,Sub.pi_eq_join (hA:=vD λJ _ _=>v2 V J) (hU:=vD λJ _ _=>v2 _ J)]
   refine Sub.join_le (λj=>((Hom.single _ j).image_mono<|e j i).trans<|w.zDI b h q j) ?_;refine vD λJ _ t=> ?_
   have e:=(((wb (Hom.legal_single (C:=C) J) I).app (vd λ _=>(inferInstance:wc G I))).app (show Plot (λ(_:J) (_:I)=>V) from vB λK _ _ _=>v2 V K)).app t;exact((wb (wb (Hom.legal_image J) V)<|V.pow I).app e).app (wR _)
private def qlE(a:Ω):Prop:=by refine pred (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) b) a) ?_;exact λρ=>∀c i,ρ.1.1.2.mute c ρ.2 i↔c=ρ.1.2
lemma isolate:∃a,(w.row V b a = -vZ _) /\ ∀c,c≠b->w.row V c a=vZ _:=by
 obtain⟨a,l,r⟩:∃a,(∀i,w.src a i=i)/\w.qlE b a:=by
  (refine(w7 (aB (aB (aB (aB (aB pS Ω) I) D) w) b) _) ?_;rintro⟨⟨⟨⟨⟨_,Ω⟩,I⟩,D⟩,w⟩,b⟩);dsimp only;exact w.isolate b
 have r(c:nF Bool) (i:I):w.mute c a i↔c=b:=by
  (revert r;refine(w7 (aB (aB (aB (aB (aB (aB (aB (aB pS Ω) I) D) w) b) a) c) i) _) ?_;rintro⟨⟨⟨_,a⟩,c⟩,i⟩)
  dsimp only;exact λh=>h c i
 refine⟨a,?_,λc hc=> ?_⟩
 ·apply Hom.ext;intro x;apply El.pi_ext;intro i;simp[HC,r,l]
 ·apply Hom.ext;intro x;apply El.pi_ext;intro i;simp[HC,r,hc,l]
lemma peel[wc G Ω][Nonempty I](h:RA V)(s:Ω->((hH Z Z))){T:((hO (V.pow I) Z)).Sub}(q:∀a,F7 T<|(w.row V b a).prod<|s a)(e:∃a,w.row V b a = -vZ _/\s a=vZ _):∃U:V.Sub, ∃R:Z.Sub,T=(U.pow I).prod R /\ ∀a,F7 R (s a):=by
 obtain⟨a,f,r⟩:=e;have j:=qGG (dr h) T (by simpa[f,r] using q a)
 obtain⟨U,u⟩:=w.uniform b h (W:=(Hom.fst _ _).image T) λg=>(q g).push (by apply Hom.ext;intro x;simp)
 rw[u] at j;exact⟨U,_,j,λg=>(q g).push (by apply Hom.ext;intro x;simp)⟩
lemma zKZ[wc G Ω][Nonempty I](h:RA V){T:((hO (V.pow I) ((hO (V.pow I) Z)))).Sub}(q:∀a,(w.swing V Z a).image T=T):∃U S:V.Sub, ∃R:Z.Sub,T=(U.pow I).prod ((S.pow I).prod R):=by
 obtain⟨a,f,d⟩:=w.isolate (V:=V)<|std false
 obtain⟨U,L,t,k⟩:=w.peel (std false) h
  (λg=>(w.row V (std true) g).prod<|vZ Z) (T:=T) (λg=>(q g).le)
  ⟨a,f,by
   rw[d _ (by refine(w5 pS _) ?_;intro;exact(show true≠false by decide))]
   apply Hom.ext;intro x;simp⟩
 obtain⟨g,r,_⟩:=w.isolate (V:=V)<|std true;obtain⟨S,R,l,_⟩:=w.peel (std true) h (λ _=>vZ Z) k ⟨g,r,rfl⟩;exact⟨U,S,R,by rw[t,l]⟩
end Flux.Wheel
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> hH,NSA.Legal-> lL,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Obj.pi-> q0,HX.Hom.id-> vZ,NSA.Scale.sum-> va
namespace OAI.NumberTheory.EllipticRank
namespace Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth
variable{z:wh}
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
def bZ(D:sC){G:sC}(x:G.R):=0<x/\D.Mod x.val /\ ¬ D.Tiny x.val
def O0(z:Input)(n:ℕ):z.G.R:=z.G.res<|Ej n
lemma Qe(z:Input)[Regime z]:(Grow z.G.v (Ej 50) 1):=by (exact ddY (HQ 50).right vR)
lemma zD(p:Job m):bZ qpC p.V.dim:=by
 have h:0<p.V.dim:=by
  by_contra hn
  have e:=vt (not_lt.mp hn) p.V.dim_nonneg;apply p.ok.dim_visible;rw[e,qR];exact ddX _
 exact⟨h,p.ok.dim_mod,p.ok.dim_visible⟩
lemma OQ(p:Job m)(i):bZ qpC (p.target i):=⟨p.ok.target_pos i,p.ok.target_mod i,p.ok.target_visible i⟩
lemma gD(p:Job m)(i):zef.Mod (p.rate i).val:=p.ok.rate_mod i
lemma Zg(m:Mill z):(EjS 16).Mod m.lip.val/\Ej 14<=m.lip.val:=by
 rw[m.lip_eq];have s:Ej 15<=z.L:=(Regime.discount (z:=z)).trans z.j_size.2.2.2.1;have p:0<=Ej 15:=zero_le_two.trans<|dcC 15;have h:=A1 z.j_size.2.2.2.2
 have k:Grow z.G.v (Ej 16) 1:=(X5<|Ej_gap (i:=16) (j:=50) (by decide)).change<|Qe z
 have w:EjS 16<=z.G:=(HQ 16).1.change k
 have a:Ej 14+1<Ej 15:=(Ej_gap (i:=14) (j:=15) (by decide)).lt_of_mod
    (Grow.add (J6 _)<|Q6 _) p
 refine⟨(h.symm.shrink w).bounded Regime.lip_bound,?_⟩;have l:Much z.G.v (z.L-(z.G.res z.L).val) 1:=h
 exact(le_sub_iff_add_le.mpr<|a.le.trans s).trans
  (sub_le_comm.mp l.tinyLE)
lemma qu1(m:Mill z):zef.Tiny m.δ.val/\0<=m.δ:=by
 rw[m.δ_eq,z.d_eq];have s:0<=z.l:=z.j_size.2.1.trans z.j_size.2.2.1
 have h:zef.Tiny z.l⁻¹:=(((Ej_gap (i:=14) (j:=15) (by decide)).trans_grow<|q4 (zero_le_two.trans<|dcC 15)<|Regime.discount (z:=z)).invTiny).shrink (HQ 14).1
 have w:zef<=z.G:=(HQ 14).1.change
  ((X5<|Ej_gap (i:=14) (j:=50) (by decide)).change<|Qe z)
 have k:=h.mod.mono w
 have t:zef.Tiny (z.l⁻¹-(z.G.res z.l⁻¹).val):=(A1 k).shrink w
 refine⟨by simpa using h.sub t,?_⟩;rw[<-db7];exact(J3 z.G.mod_zero k).mpr (vz<|inv_nonneg.mpr s)
abbrev Page:=HFin<|EjN 19
instance:Nonempty Page:=by
 have:0<EjN 19:=by
  rw[<-hnatCast_lt (α:=ℝ),hnatCast_zero,deD];linarith only[(dd9 19).left,(dd9 0).right.left,(Q_large 510000000).left]
 unfold Page
 (revert this;refine(w5 (ad pS<|EjN 19) _) ?_;rintro _ this)
 exact⟨⟨0,this⟩⟩
instance:wc z.G Page:=W3 (by rw[deD];exact(X5<|Ej_gap (i:=19) (j:=50) (by decide)).change (Qe z))
omit [Regime z] in
lemma nl:z.G.res (hcard Page)= O0 z 19:=by rw[Page,ZW];rfl
end EllipticRank.Flux.Job
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:wh}
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
open IPred
lemma Score.qCO{v:Form p}(h:Score v)(a:p.Seat)(U:(a.pow I).X.Sub):v (a.pow I) U<=va λi=>v a (U.fragment i):=by
 have j:lL v:=h.zlJ;have l:lL (λ _:I=>a.X):=vh _
 have V:lL (λq:IPred I=>v (a.pow I)<|U.tail q):=vD λP _ k=>(j.map<|wR<|a.pow I).app
    (((((HX.Obj.Sub.legal_tail.map<|wR I).app (vd λ _=> ‹wc z.G I›)).app<|l P).app<|wR U).app k)
 have e:=sum_before _ V;rw[U.tail_emptyP,U.tail_fullP,h.bot,sub_zero] at e;rw[<-e]
 have d:lL (λi:I=>before i):=vD λP _ h=>vm _ _ _
    (vU _ _ (vU _ _ (v2 qQ P)<|v2 I P) h)
 refine dbZ ?_ ?_ λi=> ?_
 · exact vD λP _ i=>(Scale.legal_sub.map<|V.map<|d.map i).app
    (V.map<|(legal_plus.map i).app<|d.map i)
 · exact vD λP _ i=>(j.map<|wR a).app
    (((((HX.Obj.Sub.legal_fragment.map<|wR I).app (vd λ _=> ‹wc z.G I›)).app<|l P).app<|wR U).app i)
 rw[U.tail_plus,sub_le_iff_le_add'];exact h.split (.eval a i) _
abbrev row(a:I->p.Seat):=q0 λi=>(a i).X
structure Packing (a:I->p.Seat) (b:p.Seat) (f:(hH (row a) b.X)):Prop where
 zlJ:lL a
 single (i):Moves (a i) b (f.comp<|Hom.single (λi=>(a i).X) i)
 eval (i):∃r,Moves b (a i) r/\r.comp f=Hom.eval (λi=>(a i).X) i
variable{a:I->p.Seat}{b:p.Seat}{f:(hH (row a) b.X)}
lemma Packing.pow(c:p.Seat):
  Packing (λ _=>c) (c.pow I) (vZ _) where
 zlJ:=vh _
 single i:=by simpa using Moves.single c i
 eval i:=⟨_,Moves.eval c i,by simp⟩
lemma Score.pack{v:Form p}(h:Score v)(k:Packing a b f) (U:∀i,(a i).X.Sub) (hU:lL U:=by exact vA _):v b (f.image (.pi U))=va λi=>v (a i) (U i):=by
 have j:lL a:=k.zlJ;let T:=HX.Obj.Sub.pi U;have l:lL v:=h.zlJ;have t:lL (λi=>(a i).X):=vD λ _ _ i=>(Seat.legal_X p).map<|j.map i
 have e:=sum_before (λq:IPred I=>v b<|f.image<|T.tail q) (by
  refine vD λP _ i=>(l.map<|wR b).app ?_
  have u:=((((HX.Obj.Sub.legal_tail.map<|wR I).app (vd λ _=> ‹wc z.G I›)).app<|t P).app<|wR T).app i
  exact(wb (wb (Hom.legal_image.map<|wR<|row a) b.X) f).app u)
 rw[T.tail_emptyP,T.tail_fullP,Hom.image_bot,h.bot,sub_zero] at e;refine e.symm.trans<|vW va (funext λi=> ?_);obtain⟨r,y,w⟩:=k.eval i
 have x:r.image (f.image<|T.tail<|before i)=U i:=by
  rw[<-vc,w];exact HX.Obj.Sub.fragment_pi U i
 have s:=h.p7 y (k.single i)
  (by rw[<-vX,w];apply Hom.ext;intro;simp(disch:=assumption))
  (f.image<|T.tail<|before i) (by
   rw[x,vc]
   exact f.image_mono<|HX.Obj.Sub.inject_tail_pi U i)
 rw[x,<-Hom.image_inf_preimage,Hom.ker,<-L9,w] at s;rw[T.tail_plus,sub_eq_iff_eq_add'];exact s
lemma Score.pi{v:Form p}(h:Score v)(c:p.Seat) (U:I->c.X.Sub) (hU:lL U:=by exact vA _):v (c.pow I) (.pi U)=va λi=>v c (U i):=by simpa only[Hom.id_image] using h.pack (Packing.pow c) U hU
lemma Score.pow{v:Form p}(h:Score v)(c:p.Seat)(U:c.X.Sub)(T:qx)[wc z.G T]:v (c.pow T) (U.pow T)=z.G.res (hcard T)*v c U:=by rw[HX.Obj.Sub.pow,h.pi c (λ _=>U)<|vh _,q5]
lemma Packing.injective(k:Packing a b f):f.Injective:=by
 have h:lL a:=k.zlJ;rw[ddE];intro x hx;apply HX.Obj.El.pi_ext;intro i;obtain⟨r,_,e⟩:=k.eval i
 simpa(disch:=(first | assumption | exact vA _)) [hx] using
   vW (λg:(hH _ _)=>g x) e.symm
lemma Packing.comp{c:p.Seat}{g:(hH b.X c.X)}{r:(hH c.X b.X)}(k:Packing a b f)(hg:Moves b c g)(hr:Moves c b r)(e:r.comp g=vZ _):Packing a c (g.comp f) where
 zlJ:=k.zlJ
 single i:=by rw[vX];exact hg.comp<|k.single i
 eval i:=by
  obtain⟨s,hs,w⟩:=k.eval i;exact⟨_,hs.comp hr,by rw[vX,<-vX r,e];simpa using w⟩
end EllipticRank.Flux.Job
namespace RankCircuits.Square.ws
open NSA Growth HX Pas
structure Thin {plain:Bool} (z:Plates plain):Prop where
 mod:z.G.Mod (hlog<|hcard z.L)
 test:Testable z.L
namespace Deck
variable{plain:Bool}{z:Plates plain}[HIdx z.L](t:Deck z)
abbrev Y(s:Slot)(m:Mode):=z.Y s t.p m
abbrev vv(s:Slot)(m:Mode)(A:z.mat):(t.Y s m).End:=z.verY s t.p m m A
abbrev lane(s:Slot)(m:Mode)(A:zMat z.L):(t.Y s m).End:=t.vv s m<|z.front A
abbrev proj(s:Slot)(m:Mode)(c:Pas.Swatch z.L):=t.lane s m<|zMask c
lemma aX:lL t.Y:=vD λP _ h=>(z.legal_Y.map h).app<|wR t.p
lemma qQ0:lL t.vv:=vD λ _ _ h=>vB λP r _ i=>((wb (z.legal_verY.map<|h.reindex r) t.p).app i).app i
lemma legal_lane:lL t.lane:=by
 have L:lL z.JQ:=vD λP _ h=>vm _ _ _
  (vU _ _ (vU _ _ (v2 qQ P)<|v2 z.L P) h)
 have R:lL z.fromInt:=vD λP _ h=>vm _ _ _
  (vU _ _ (vU _ _ (vU _ _ (v2 qQ P)<|v2 z.L P)<|v2 z.k P) h)
 exact vD λ _ _ h=>vB λ _ r _ i=>vB λ _ u _ a=>((t.qQ0.map<|(h.reindex r).reindex u).app<|i.reindex u).app<|R.map<|L.map a
lemma legal_proj:lL t.proj:=by
 have L:lL (λc:Pas.Swatch z.L=>zMask c):=vD λP _ h=>vm _ _ _
  (vU _ _ (vU _ _ (vU _ _ (v2 qQ P)<|v2 z.L P)<|v2 (idxDec (I:=z.L)) P) h)
 exact vD λ _ _ h=>vB λ _ r _ i=>vB λ _ u _ a=>((t.legal_lane.map<|(h.reindex r).reindex u).app<|i.reindex u).app<|L.map a
section
variable(z)
open Classical
omit [HIdx z.L] in
lemma qDG:z.front 0=0:=by (refine(w5 (w0 z.toParams.L z.toParams.k) _) ?_;intro _);simp
omit [HIdx z.L] in
lemma qDD(A B:zMat z.L):z.front (A+B)=z.front A+z.front B:=by (refine(w5 (w1 z.toParams.L z.toParams.k A B) _) ?_;intro _);ext;simp
lemma qDF:z.front 1=1:=by (refine(w5 (ad (w0 z.toParams.L z.toParams.k)<|idxDec (I:=z.toParams.L)) _) ?_;intro K;letI:=K.2);ext;simp[Matrix.one_apply]
lemma qDE(A B:zMat z.L):z.front (A*B)=z.front A*z.front B:=by (refine(cG (ad (w1 z.toParams.L z.toParams.k A B)<|idxFin (I:=z.toParams.L)) _).use ?_;intro K;letI:=K.2);ext;simp[Matrix.mul_apply];congr!
end
variable[Pages z]{s:Slot}{m:Mode}(hs:z.Live s)(hm:z.Valid m)
lemma flies(s:Slot)(m:Mode)(A:zMat z.L):z.FliesV s t.p m m (z.front A):=(z.ok_fromInt _).flies ..
include hs hm
lemma DU:t.lane s m 0=0:=by rw[lane,vv,qDG,z.verY_zero hs t.has hm hm]
lemma au(A B:zMat z.L):t.lane s m (A+B)=t.lane s m A+t.lane s m B:=by rw[lane,qDD];exact z.verY_add hs t.has hm hm (t.flies ..) (t.flies ..)
lemma CU:t.lane s m 1=1:=by rw[lane,qDF];exact z.verY_one hs t.has hm
lemma F6(A B:zMat z.L):t.lane s m (A*B)=(t.lane s m A).comp (t.lane s m B):=by rw[lane,qDE];exact z.verY_mul hs t.has hm hm hm (t.flies ..) (t.flies ..)
open Classical
def board(hs:z.Live s)(hm:z.Valid m):Board z.L (t.Y s m) where
 seat:=t.lane s m
 mount A B:=⟨t.lane s m (if A*B=1/\B*A=1 then A else 1),by
  split
  · rename_i h
    exact Hom.bijective_of_inverse (t.lane s m B)
     (λx=>by rw[<-vS,<-t.F6 hs hm,h.2,t.CU hs hm];simp)
     (λx=>by rw[<-vS,<-t.F6 hs hm,h.1,t.CU hs hm];simp)
  · rw[t.CU hs hm]
    exact(1:(t.Y s m).Aut).bijective⟩
 seat_legal:=(t.legal_lane.app<|legal_all s).app<|legal_all m
 mount_legal:=by
  have M:lL (λa b:zMat z.L=>a*b):=
    vD λ _ _ a=>vB λT r _ b=>vm _ _ _
     (vU _ _ (vU _ _ (vU _ _
      (vU _ _ (vU _ _ (vU _ _
      (v2 qQ T)<|v2 z.L T) (v2 z.L T)) (v2 z.L T))
      (v2 (idxFin (I:=z.L)) T)) (a.reindex r)) b)
  refine vD λ _ _ a=>vB λT r _ b=>
    ((t.legal_lane.app<|legal_all s).app<|legal_all m).map ?_
  have x:=a.reindex r;have w:=v2 (1:zMat z.L) T;have e:=legal_internal_eq.map<|v2 (zMat z.L) T
  exact plot_ite ((legal_and.map<|(e.app<|(M.map x).app b).app w).app
    ((e.app<|(M.map b).app x).app w)) x w
lemma covers:(t.board hs hm).Covers λ _=>True where
 cheap _:=trivial
 add _ _:=t.au hs hm ..
 mul _ _:=t.F6 hs hm ..
 one:=t.CU hs hm
 mount _ _ h k:=by simp only[board,q9<|And.intro h k]
lemma n2(c):(t.proj s m c).comp (t.proj s m c)=t.proj s m c:=(t.covers hs hm).mask_idem c
lemma zjP(h:Thin z)(c):(t.proj s m c).rank=(t.Y s m).dim*z.G.res (density c):=have:=h.test;(t.covers hs hm).rank_mask h.mod c
lemma zjQ(j:Thin z)(f:(t.Y s m).End)(k:∀A,(t.lane s m A).comp f=f.comp (t.lane s m A))(c):((t.proj s m c).comp f).rank=f.rank*z.G.res (density c):=by
 have:=j.test
 rw[Hom.rank,(t.covers hs hm).pack_sub j.mod (U:=λd=>((t.proj s m d).comp f).range) (by
     refine vD λT _ i=> ?_;have x:=v2 (t.Y s m) T
     exact((Hom.legal_range.map x).app x).app (((((Hom.legal_comp.map x).app x).app x).app<|((t.legal_proj.app<|legal_all s).app<|legal_all m).map i).app<|wR f)) _ c,<-density_rexpect_mul]
 · apply vW
   funext i;rw[<-Hom.rank]
   obtain e|e:c i=std true\/c i=std false:=by refine(w5 (ad pS<|c i) _) ?_;rintro⟨_,b⟩;cases b <;> simp
   ·rw[q9 e,e,show t.proj s m _=vZ _ from(t.covers hs hm).mask_true,Hom.id_comp]
   · rw[e,BJ (by refine(w5 pS _) ?_;intro;change false≠true;decide),
       show t.proj s m _=0 from(t.covers hs hm).mask_false,show(0:(t.Y s m).End).comp f=0 by apply Hom.ext;intro;simp,end_rank_zero]
 · intro A c d _ fits
   have h:(t.lane s m A).comp (t.proj s m c)=(t.proj s m d).comp (t.lane s m A):=(t.covers hs hm).slide_mask trivial fits;change(t.lane s m A).image _<=_
   rw[Hom.range,<-vc,<-vX,h,vX,k,<-vX,vc];exact Hom.image_le_range ..
end Deck
variable{G:sC}{κ:Sig G}{C:HX G κ}{X:C.Obj}
lemma BO{Y:C.Obj}(f:(hH X Y)):f.ker.dim+f.rank=X.dim:=by simpa only[top_inf_eq,Obj.Sub.dim_top,Hom.rank,Hom.range] using f.dim_inf_ker_add_image ⊤
lemma Qh{I:qx}[wc G I]{Y:I->C.Obj} {f:∀i,(hH X<|Y i)} {x:X.El ⊤} (j:lL Y:=by exact vA _) (hf:lL f:=by exact vA _):(((Hom.pi f).ker).contains x)↔∀i,f i x=0:=by
 rw[Hom.mem_ker];refine⟨λe i=> ?_,λh=>HX.Obj.El.pi_ext λi=> ?_⟩
 ·rw[<-Hom.eval_pi j hf,e,HX.Obj.El.eval_zero]
 ·rw[Hom.eval_pi j hf,h,HX.Obj.El.eval_zero]
variable{n:qw}[wc G (HFin n)]{Y:HFin n->C.Obj}(f:∀i,(hH X (Y i)))
def past(k:qw):X.Sub:=HX.Obj.Sub.meet λi=>(if hval i<k then (f i).ker else ⊤)
variable{f}(hY:lL Y)(hf:lL f)
include hY hf
lemma d9:lL (λ(k:qw) (i:HFin n)=>if hval i<k then (f i).ker else ⊤):=by
 refine vD λ _ _ h=>vB λP r _ i=> ?_
 exact plot_ite (legal_truth.map<|G2 (λx y:ℕ=>x<y) (legal_hval.map i)<|h.reindex r)
  (((Hom.legal_ker.map<|wR X).app<|hY.map i).app<|hf.map i)
  (Obj.Sub.legal_top.map<|wR X)
lemma d3:lL (past f):=vD λP _ k=>((((Obj.Sub.legal_meet.map<|wR<|HFin n).app (vd λ _=> ‹wc G (HFin n)›)).app<|wR X).app<|(d9 hY hf).map k)
lemma d7:lL (λi=>((f i).image<|past f<|hval i).dim):=vD λP _ i=>(Obj.Sub.legal_dim.map<|hY.map i).app<|(((Hom.legal_image.map<|wR X).app<|hY.map i).app<|hf.map i).app<|(d3 hY hf).map<|legal_hval.map i
lemma SC{x:X.El ⊤}{k:qw}:((past f k).contains x)↔∀i,hval i<k->f i x=0:=by
 rw[past,Obj.Sub.mem_meet<|(d9 hY hf).app<|legal_all k];refine forall_congr' λi=> ?_
 split <;> simp[*]
omit hY hf in
lemma da(i j:HFin n):hval j<hval i+1↔hval j<hval i\/j=i:=by refine(w5 (ad (w0 n i) j) _) ?_;rintro⟨K,j⟩;change j.val<K.2.val+1↔j.val<K.2.val\/j=K.2;rw[Nat.lt_succ_iff,le_iff_lt_or_eq,Fin.val_inj]
lemma lq:(Hom.pi f).rank=va (λi=>((f i).image<|past f<|hval i).dim):=by
 have zero:past f 0=⊤ := by
  apply Obj.Sub.ext;intro x;rw[SC hY hf];simp[show ∀k:qw, ¬k<0 by intro k;refine(w5 (ad pS k) _) ?_;intro t;exact Nat.not_lt_zero _]
 have h:past f n=(Hom.pi f).ker:=by
  apply Obj.Sub.ext;intro x;rw[SC hY hf,Qh hY hf];simp[show ∀i:HFin n,hval i<n by intro i;refine(w5 (w0 n i) _) ?_;rintro⟨⟨_,n⟩,i⟩;exact i.isLt]
 have j(i:HFin n):past f (hval i+1)=past f (hval i)⊓(f i).ker:=by
  apply Obj.Sub.ext;intro x;rw[Obj.Sub.mem_inf,SC hY hf,SC hY hf,Hom.mem_ker];simp only[da,or_imp,forall_and,forall_eq]
 have l:=Legal.sum_step (f:=λk=> -(past f k).dim)
  (vD λP _ i=>Scale.legal_neg.map<|(Obj.Sub.legal_dim.map<|wR X).app<|(d3 hY hf).map i) n
 rw[zero,h,Obj.Sub.dim_top] at l
 rw[show(Hom.pi f).rank = - (Hom.pi f).ker.dim - -X.dim by
  linarith only[BO<|Hom.pi f],<-l]
 congr 1;funext i;rw[j];linarith only[(f i).dim_inf_ker_add_image<|past f<|hval i]
lemma zlL:(Hom.pi f).rank<=va (λi=>(f i).rank):=by
 rw[lq hY hf]
 exact dbZ (d7 hY hf)
  (vD λP _ i=>((Hom.legal_rank.map<|wR X).app<|hY.map i).app<|hf.map i) λi=>Obj.Sub.dim_mono (Hom.image_le_range ..)
lemma qM2{m:HFin n->X.End}(hm:lL m)(h:∀i j,hval i<hval j->(f i).comp (m j)=0):va (λi=>((f i).comp<|m i).rank)<=(Hom.pi f).rank:=by
 rw[lq hY hf]
 refine dbZ (vD λP _ i=>((Hom.legal_rank.map<|wR X).app<|hY.map i).app<|(((wb (Hom.legal_comp.map<|wR X) X).app<|hY.map i).app<|hf.map i).app<|hm.map i)
  (d7 hY hf) λi=>Obj.Sub.dim_mono ?_
 unfold Hom.range;rw[vc];apply Hom.image_mono;rw[G6];intro x _;rw[SC hY hf];intro j hj;rw[<-vS,h j i hj];simp
end RankCircuits.Square.ws
end
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth
variable{z:wh}
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
structure Embed (a b:p.Seat) where
 f:(hH a.X b.X)
 r:(hH b.X a.X)
 forward:Moves a b f
 backward:Moves b a r
 back:r.comp f=vZ _
namespace Embed
variable{a b c:p.Seat}
lemma score(e:Embed a b){v:Form p}(h:Score v)(U):v b (e.f.image U)=v a U:=h.inject e.forward e.backward e.back U
def trans(e:Embed a b)(d:Embed b c):Embed a c where
 f:=d.f.comp e.f
 r:=e.r.comp d.r
 forward:=d.forward.comp e.forward
 backward:=e.backward.comp d.backward
 back:=by rw[vX,<-vX d.r,d.back,Hom.id_comp,e.back]
def refl(a:p.Seat):Embed a a where
 f:=vZ _
 r:=vZ _
 forward:= .id a
 backward:= .id a
 back:=Hom.id_comp _
def single(a:p.Seat)(i:I):Embed a (a.pow I) where
 f:=Hom.single (λ _=>a.X) i
 r:=Hom.eval _ i
 forward:= .single a i
 backward:= .eval a i
 back:=by apply Hom.ext;intro;simp(disch:=(first | assumption | exact vh _))
open Scale
open NSA.Transfer NSA.ShelfModel in
lemma dL{I J:qx}[hI:wg I][hJ:wg J](h:hcard I<=hcard J):∃g:Arr I J,Function.Injective (λi=>g i):=by
 obtain⟨j,A,B,a,b⟩:=pair_rep_hy I J
 have s:=((rep_finite a).mp hI.out).and<|((rep_finite b).mp hJ.out).and<|(ple (rep_hcard a)<|rep_hcard b).mp h;obtain⟨r,_,w⟩:=reindex_of_eventually s
 let e(i:Sample):A (r i) ↪ B (r i):=by
  letI:=(w i).1;letI:=(w i).2.1
  exact(Finite.equivFin _).toEmbedding.trans
   ((Fin.castLEEmb (w i).2.2).trans (Finite.equivFin _).symm.toEmbedding)
 obtain⟨g,t⟩:=(TQ (a.reidx r)<|b.reidx r).exists_represented λi=>e i;refine⟨g,λ{x y} hxy=> ?_⟩;obtain⟨u,X,k⟩:=(a.reidx r).exists_rep x;obtain⟨v,Y,l⟩:=((a.reidx r).reidx u).exists_rep y;have H:=((a.reidx r).reidx u).reidx v;have T:=((b.reidx r).reidx u).reidx v;have d:=(t.reidx u).reidx v
 exact((k.reidx v).eq_iff l).mpr (((P8 H T d (k.reidx v)).eq_iff (P8 H T d l)).mp hxy |>.mono λi h=>(e (u (v i))).injective h)
lemma qkU(a:p.Seat)(h:hcard I<=hcard J):Nonempty (Embed (a.pow I)<|a.pow J):=by
 have k:=z.G.small_hFinite I;have l:=z.G.small_hFinite J;obtain⟨g,s⟩:=dL h;let F:=MatZ.pick z.G (λi=>g i)<|vf g;refine⟨⟨_,_,Moves.actZ a vF F.transpose,Moves.actZ a vF F,?_⟩⟩;rw[<-Hom.actZ_comp,<-Hom.actZ_id (le_refl z.G)];congr 1;apply MatZ.eq_of_entries;intro i j;rw[MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.id_entry]
 split <;> split <;> first | rfl | grind[Function.Injective]
end EllipticRank.Flux.Job.Embed
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:wh}
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]{K:qx}[wc z.G K]
open Classical Scale
lemma slots(p:Job m)(h:hcard I*hcard J<=hcard K):∃f,Packing (λ _:I=>p.deck J) (p.deck K) f:=by
 have a:=z.G.small_hFinite I;have o:=z.G.small_hFinite J;have E:=z.G.small_hFinite K;rw[<-hcard_prod] at h;obtain⟨g,q⟩:=Embed.dL h
 have d(i:I) (t:J) (i':I) (t':J) (u:g (ipair i t)=g (ipair i' t')):i=i'/\t=t':=by
   have v:=q u;exact⟨by simpa using vW ifst v,by simpa using vW isnd v⟩
 have c:lL (λi:I=>λt:J=>g<|ipair i t):=vD λ _ _ i=>vB λ _ r _ t=>(vf g).map<|(legal_ipair.map<|i.reindex r).app t;let pick(i:I):=MatZ.pick z.G (λt=>g<|ipair i t)<|c.app<|legal_all i;let run(i):=Hom.actZ vF p.V (pick i).transpose
 have n:lL run:=by
   refine vD λT y i=> ?_;have j:=v2 J T;have k:=v2 K T;have w:=vd λ _:T=> ‹wc z.G J›;have b:=vd λ _:T=> ‹wc z.G K›;have A:=c.map i
   have M:=(((((MatZ.legal_pick.map j).app k).app w).app b).app A).app
     (vd λs=>c.app<|legal_all<|y s)
   have W:=((((MatZ.legal_transpose.map j).app k).app w).app b).app M;have Q:=((((Hom.legal_actZ (D:=z.G)).map k).app j).app (vd λ _=>le_refl z.G)).app<|wR p.V;exact((((Q.app b).app w).app b).app w).app W
 refine⟨Hom.copi run,vh _,λi=> ?_,λi=> ?_⟩
 ·rw[Hom.copi_comp_single (vh _) n];exact Moves.actZ ..
 refine⟨_,Moves.actZ p.base vF<|pick i, ?_⟩;refine Hom.pi_left_ext ?_ (vh _);intro i';rw[vX,Hom.copi_comp_single (vh _) n];unfold run;rw[<-Hom.actZ_comp]
 by_cases e:i=i'
 · subst i'
   have l:(pick i).comp (pick i).transpose=MatZ.id z.G J:=by
     apply MatZ.eq_of_entries;intro t u;rw[MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.id_entry]
     by_cases l:t=u
     ·subst u;rw[q9 rfl,q9 rfl]
     ·rw[BJ λh=>l (d _ _ _ _ h).2.symm,BJ l]
   rw[l,Hom.actZ_id];apply Hom.ext
   simp(disch:=(first | assumption | exact vh _))
 · have l:(pick i).comp (pick i').transpose=0:=by
     apply MatZ.eq_of_entries;intro t u;rw[MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.zero_entry];exact BJ λh=>e (d _ _ _ _ h).1.symm
   rw[l,Hom.actZ_zero];apply Hom.ext;intro x;rw[Hom.zero_apply,vS,Hom.eval_apply];symm;exact Hom.eval_single_of_ne e<|vh _
end EllipticRank.Flux.Job
namespace RankCircuits.Square.ws
open NSA Growth HX Pas
structure Stencil where
 n:qw
 bucket:Line qw
 time:Line qw
 bucket_mono:Monotone (λi:qw=>bucket i)
 time_mono:Monotone (λi:qw=>time i)
 bound (i:qw):bucket i<n
namespace Stencil
variable(a:Stencil)
abbrev I:=HFin a.n
def l4(i:a.I):qw:=a.time<|hval i
lemma qf9{i j:a.I}(h:hval i<=hval j):a.l4 i<=a.l4 j:=a.time_mono h
def depth(i:qw):qw:=a.time<|a.bucket i
def switch(i:a.I):iC:=(by refine(im (ad (w0 a.2 a.1) i) _).pick ?_;exact(λρ k=>decide (ρ.1.1.2 k=ρ.2.val)))
end Stencil
namespace Deck
variable{plain:Bool}{z:Plates plain}[HIdx z.L](t:Deck z)(a:Stencil)
abbrev tile(i:a.I):=select t.index<|a.switch i
def band(j:z.L):qw:=a.bucket<|t.index j
lemma rj{i:a.I}{j}:t.tile a i j=std true↔t.band a j=hval i:=by (refine(w5 (ad (ad (ad (ad (ad (ad pS z.L) a.bucket) a.n) i) t.index) j) _) ?_;rintro⟨⟨⟨⟨⟨⟨_,L⟩,k⟩,n⟩,i⟩,t⟩,j⟩);simp
lemma depth{i:a.I}{j}(h:t.tile a i j=std true):a.depth (t.index j)=a.l4 i:=vW (λk=>a.time k)<|(t.rj a).mp h
abbrev P(s:Slot)(m:Mode)(i:a.I):=t.proj s m<|t.tile a i
lemma legal_switch:lL a.switch:=by
 unfold Stencil.switch
 exact vD λT _ i=>vm _ _ _
  (vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 a.bucket T)<|v2 a.n T) i)
private lemma ct{L:qx}(u:Line L):lL (select u):=by
 refine vD λT b i=> ?_;dsimp only[select,Image.pick,ad,extend]
 refine vm ((ρ:(_:(_:Unit)×Type)×(ℕ->Bool))×(ρ.1.2->ℕ))
  (λρ=>ρ.1.1.2->Bool) (λρ=>ρ.1.2 ∘ ρ.2) ?_
 exact vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 L T) i)<|v2 u T
lemma p6:lL (t.P a):=by
 unfold P
 exact vD λ _ _ s=>vB λ _ r _ m=>vB λ _ u _ i=>((t.legal_proj.map<|(s.reindex r).reindex u).app<|m.reindex u).app<|(ct t.index).map<|(legal_switch a).map i
lemma rg(s:Slot)(m:Mode):lL (t.P a s m):=((t.p6 a).app<|legal_all s).app<|legal_all m
lemma qkS{S:qx}[HIdx S](b c:Pas.Swatch S)(h:∀i,b i=std true->c i≠std true):zMask b*zMask c=0:=by revert h;refine(w5 (ad (w1 S idxFin idxDec b) c) _) ?_;rintro⟨⟨⟨⟨_,f⟩,d⟩,b⟩,c⟩ h;letI:=f;letI:=d;change ∀i,b i=true->c i≠true at h;ext k l;simp[Matrix.diagonal_apply];grind
lemma dI{S:qx}[HIdx S](A:zMat S)(b c:Pas.Swatch S)(h:∀i j,b i=std true->c j=std true->A i j=0):zMask b*(A*zMask c)=0:=by
 revert h;refine(cG (w2 S idxFin idxDec A b c) _).use ?_;rintro⟨⟨⟨⟨⟨_,f⟩,d⟩,A⟩,b⟩,c⟩ h;letI:=f;letI:=d;change ∀i j,b i=true->c j=true->A i j=0 at h;ext i j
 by_cases e:b i=true <;> by_cases w:c j=true <;> simp[e,w]
 exact h i j e w
set_option maxHeartbeats 440000 in
lemma qkM{S:qx}[HIdx S](w:nF ℤ)(A:zMat S):(w•(1:zMat S))*A=A*(w•(1:zMat S)):=by refine(cG (ad (w1 S idxFin idxDec w) A) _).use ?_;rintro⟨⟨⟨⟨⟨_,S⟩,f⟩,d⟩,w⟩,A⟩;letI:=f;letI:=d;change(w•(1:Matrix S S ℤ))*A=A*(w•(1:Matrix S S ℤ));rw[smul_mul_assoc,FU,mul_smul_comm,XU]
variable[Pages z]{s:Slot}{m:Mode}(hs:z.Live s)(hm:z.Valid m)
include hs hm
lemma UY(i:a.I):(t.P a s m i).comp (t.P a s m i)=t.P a s m i:=t.n2 hs hm _
lemma P_zero{i j:a.I}(h:hval i≠hval j):(t.P a s m i).comp (t.P a s m j)=0:=by unfold P proj;rw[<-t.F6 hs hm,<-t.DU hs hm];congr 1;exact qkS _ _ λk b c=>h<|((t.rj a).mp b).symm.trans<|(t.rj a).mp c
lemma qVX[wc z.G a.I]{V:(t.Y s m).Sub}{x:(t.Y s m).El ⊤}(h:∀i,((V).contains<|t.P a s m i x)):((V).contains x):=by
 let U:=HX.Obj.Sub.meet λi=>(t.P a s m i).preimage V
 let c(k:qw):Pas.Swatch z.L:=(by refine(im (w1 z.toSettings.12 a.2 t.5 k) _).pick ?_;exact(λρ j=>decide (ρ.1.1.2 (ρ.1.2 j)<ρ.2)));let D k:=U⊓(t.proj s m<|c k).preimage V
 have v:D 0=U:=by
  have e:t.proj s m (c 0)=0:=by
   rw[show c 0=iconst z.L (std false) by unfold c;(refine(w5 (ad (w0 z.L a.bucket) t.index) _) ?_;rintro⟨⟨⟨_,q⟩,r⟩,f⟩);simp]
   exact(t.covers hs hm).mask_false
  unfold D;rw[e];apply Obj.Sub.ext;intro;simp
 have p:D a.n=U⊓V:=by
  have e:t.proj s m (c a.n)=1:=by
   rw[show c a.n=iconst z.L (std true) by
    unfold c;have b:=a.bound;(revert b;refine(w5 (w1 a.bucket a.n z.L t.index) _) ?_;rintro⟨⟨⟨⟨_,q⟩,r⟩,o⟩,d⟩ b);funext j;exact decide_eq_true<|b<|d j]
   exact(t.covers hs hm).mask_true
  unfold D;rw[e];apply Obj.Sub.ext;intro;simp
 have l:(D 0).dim<=(D a.n).dim:=by
  have Q:lL c:=vD λT _ k=>vm _ _ _
   (vU _ _ (vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 z.L T)<|v2 a.bucket T)<|v2 t.index T) k)
  have L:=(t.legal_proj.app<|legal_all s).app<|legal_all m
  have W:lL (λk=>(D k).dim):=by
   refine vD λT _ k=> ?_;have Y:=v2 (t.Y s m) T;have R:=(((Hom.legal_preimage.map Y).app Y).app<|L.map<|Q.map k).app<|wR V;exact(Obj.Sub.legal_dim.map Y).app ((wb (Obj.Sub.legal_inf.map Y) U).app R)
  refine Legal.ascend W
   (by simpa only[Stencil.I,ZW] using z.G.small_mod a.I) ?_
  intro k hk
  obtain⟨i,rfl⟩:∃i:a.I,hval i=k:=by
   (revert hk;refine(w5 (w0 k a.n) _) ?_;rintro⟨⟨_,k⟩,r⟩ hk);exact⟨⟨k,hk⟩,rfl⟩
  have e:t.proj s m (c (hval i+1))=t.proj s m (c<|hval i)+t.P a s m i:=by
   unfold P proj;rw[<-t.au hs hm];congr 1
   unfold c;(refine(w5 (ad (ad (ad (ad (ad (ad pS z.L) idxDec) a.bucket) t.index) a.n) i) _) ?_;rintro⟨⟨⟨⟨⟨⟨_,L⟩,h⟩,b⟩,i⟩,n⟩,j⟩);ext;simp[Matrix.diagonal_apply];split_ifs <;> omega
  refine Obj.Sub.dim_mono ?_;rw[Obj.Sub.le_iff];intro y;simp only[D,Obj.Sub.mem_inf,qh,e,Hom.add_apply];exact λ ⟨g,w⟩=>⟨g,V.add_mem w<|qh.mp<|Obj.Sub.meet_le _ i g⟩
 rw[v,p] at l
 have k:=Obj.Sub.eq_of_le_of_dim_ge inf_le_left l;have u:U<=V:=by rw[<-k];exact inf_le_right
 have L:=((t.p6 a).app<|legal_all s).app<|legal_all m
 have E:lL (λi=>(t.P a s m i).preimage V):=by
  refine vD λT _ i=> ?_;have Y:=v2 (t.Y s m) T;exact(((Hom.legal_preimage.map Y).app Y).app<|L.map i).app (wR V)
 apply u;rw[Obj.Sub.mem_meet E];exact λi=>qh.mpr<|h i
lemma YU[wc z.G a.I]{X:z.H.Obj}{f:(hH (t.Y s m) X)}{V:X.Sub}{x:(t.Y s m).El ⊤}(h:∀i,((V).contains<|f<|t.P a s m i x)):((V).contains<|f x):=qh.mp<|t.qVX a hs hm λi=>qh.mpr<|h i
end RankCircuits.Square.ws.Deck
end
namespace RankCircuits.Square.ws
open RankCircuits.NSA.Pin21 NSA Growth HX Pas
structure Profile (m:qw) where
 target:Line qw
 bound (i):target i<=m
 slope (i j):target i<=target j+(i-j)
namespace Profile
variable{m:qw}
lemma zC7{L:Type}[Finite L](m:ℕ)(s r t:L->ℕ)(u:∀i j,r i<=t j+(s i-s j))(v:∀i,r i<=m):∃p:ℕ->ℕ,(∀k,p k<=m)/\(∀i j,p i<=p j+(i-j)) /\ ∀i,r i<=p (s i)/\p (s i)<=t i:=by
 let:=vl L;let p(k:ℕ):=Finset.univ.sup λi=>r i-(s i-k)
 have h(k:ℕ) (i):r i-(s i-k)<=p k:=Finset.le_sup (f:=λi=>r i-(s i-k))<|dcK _
 refine⟨p,λk=>Finset.sup_le (λi _=>by have:=v i;omega),λi j=>Finset.sup_le (λl _=>by have:=h j l;omega),λi=>⟨by simpa using h (s i) i,Finset.sup_le (λj _=>by have:=u j i;omega)⟩⟩
lemma zC5{L:qx}[wg L](r t u:Line L)(v:∀i j,t i<=u j+(r i-r j))(q:∀i,t i<=m):∃p:Profile m, ∀i,t i<=p.target (r i)/\p.target (r i)<=u i:=by
 obtain⟨p,b,s,h⟩:∃p:Line qw,(∀k,p k<=m) /\ (∀i j,p i<=p j+(i-j)) /\ ∀i,t i<=p (r i)/\p (r i)<=u i:=by
  have l:=(inferInstance:wg L)
  (revert l v q;refine(cG (ad (w1 L t u r) m) _).use ?_;rintro⟨⟨⟨⟨⟨_,L⟩,t⟩,u⟩,r⟩,m⟩ v q l)
  let:=l;exact zC7 m r t u v q
 exact⟨⟨p,b,s⟩,h⟩
variable(p:Profile m)
lemma mono:∀i j,i<=j->p.target i<=p.target j:=by
 have h:=p.slope;intro i j hij;specialize h i j
 suffices ∀(x y k l:qw),x<=y+(k-l)->k<=l->x<=y from this _ _ _ _ h hij
 intro x y k l;refine(w5 (w1 x y k l) _) ?_;rintro⟨⟨⟨K,y⟩,k⟩,l⟩;change K.2<=y+(k-l)->k<=l->K.2<=y;intro u v;simpa only[Nat.sub_eq_zero_of_le v,Nat.add_zero] using u
def Gh(m n:qw):Line qw:=(by refine(im (w0 m n) _).pick ?_;exact(λρ i=>(i*(ρ.1.2+1)+ρ.2-1)/ρ.2))
def Oe(m n:qw):Line qw:=(by refine(im (w0 m n) _).pick ?_;exact(λρ i=>((i+1)*(ρ.1.2+1)-1)/ρ.2))
variable{n:qw}(hn:0<n)
def bucket(n:qw):Line qw:=(by refine(im (ad (w0 p.1 n) m) _).pick ?_;exact(λρ i=>ρ.1.1.2 i*ρ.1.2/(ρ.2+1)))
def low(hn:0<n):Stencil where
 n:=n
 bucket:=p.bucket n
 time:=Gh m n
 bucket_mono:=by
  intro i j e;have h:=p.mono _ _ e
  (revert h;refine(w5 (ad (w1 p.target i j n) m) _) ?_;rintro⟨⟨⟨⟨⟨_,cap0⟩,i⟩,j⟩,n⟩,m⟩ h);change cap0 i*n/(m+1)<=cap0 j*n/(m+1);gcongr
 time_mono:=by intro i j e;(revert e;refine(w5 (w1 i j m n) _) ?_;rintro⟨⟨⟨⟨_,i⟩,j⟩,m⟩,n⟩ e);change(i*(m+1)+n-1)/n<=(j*(m+1)+n-1)/n;gcongr
 bound i:=by
  have h:=p.bound i
  (revert h hn;refine(w5 (w1 p.target i m n) _) ?_;rintro⟨⟨⟨⟨_,cap0⟩,i⟩,m⟩,n⟩ hn h)
  change cap0 i*n/(m+1)<n;rw[Nat.div_lt_iff_lt_mul (by omega),vs n]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h) hn
def high(h:0<n):Stencil:={ p.low h with time:=Oe m n,time_mono:=by intro i j e;(revert e;refine(w5 (w1 i j m n) _) ?_;rintro⟨⟨K,m⟩,n⟩ e);change((K.1.2+1)*(m+1)-1)/n<=((K.2+1)*(m+1)-1)/n;gcongr }
lemma below(i):(p.low hn).depth i<=p.target i:=by
 change Gh m n (p.bucket n i)<=p.target i
 have j(k m n:ℕ) (h:0<n):(k*n/(m+1)*(m+1)+n-1)/n<=k:=by
  rw[<-Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h,Nat.succ_mul];have:=Nat.div_mul_le_self (k*n) (m+1);omega
 (revert hn;refine(w5 (w1 n m p.target i) _) ?_;rintro _ hn)
 exact j _ _ _ hn
lemma above(i):p.target i<=(p.high hn).depth i:=by
 change p.target i<= Oe m n (p.bucket n i)
 have j(k m n:ℕ) (h:0<n):k<=((k*n/(m+1)+1)*(m+1)-1)/n:=by
  rw[Nat.le_div_iff_mul_le h]
  have:=(Nat.div_lt_iff_lt_mul (show 0 < m+1 by omega)).mp
    (Nat.lt_succ_self (k*n/(m+1)))
  rw[Nat.succ_eq_add_one] at this;omega
 (revert hn;refine(w5 (w1 n p.target i m) _) ?_;rintro _ hn)
 exact j _ _ _ hn
lemma width(i:HFin n):((p.high hn).l4 i:qt)<=((p.low hn).l4 i:qt)+((m:qt)+1)/n:=by
 change(Oe m n (hval i):qt)<=(Gh m n (hval i):qt)+_
 (revert hn;refine(w5 (ad (w0 n m) i) _) ?_;rintro⟨⟨⟨_,n⟩,m⟩,i⟩ hn)
 change 0<n at hn;change(↑(((i.val+1)*(m+1)-1)/n):ℝ) <= ↑((i.val*(m+1)+n-1)/n)+((m:ℝ)+1)/n;rw[<-sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul,sub_le_iff_le_add']
 beta_reduce
 norm_cast
 have:=Nat.div_mul_le_self ((i.val+1)*(m+1)-1) n
 have:=(Nat.div_lt_iff_lt_mul hn).mp
  (Nat.lt_succ_self ((i.val*(m+1)+n-1)/n))
 rw[Nat.succ_mul] at this;have:=Nat.succ_mul i.val (m+1);rw[Nat.succ_eq_add_one] at this;omega
end RankCircuits.Square.ws.Profile
section
open RankCircuits.NSA Pin21 RankCircuits.Growth
namespace RankCircuits.Square.ws
open NSA Growth HX Pas
section
variable{G:sC}{κ:Sig G}{C:HX G κ}{X:C.Obj}{f:X.End}{V:X.Sub}
lemma Ff(h:f.Bijective)(r:f.image V<=V):f.image V=V:=Obj.Sub.eq_of_le_of_dim_ge r (h.1.dim_image _).ge
lemma fz(h:f.Bijective)(r:f.image V<=V){x:X.El ⊤}:((V).contains<|f x)↔((V).contains x):=by simpa only[Ff h r] using(h.1.apply_mem_image (x:=x) (U:=V))
end
namespace Deck
variable{plain:Bool}{z:Plates plain}[HIdx z.L](t:Deck z)
abbrev W:=(t.w:(nF ℤ))•(1:zMat z.L)
lemma qDC:z.front t.W=z.natMat t.w:=by
 unfold W
 (refine(w5 (w1 z.toParams.L z.toParams.k t.w idxDec) _) ?_;intro _)
 ext;simp only[Matrix.map_apply,Matrix.smul_apply,Matrix.one_apply]
 split_ifs <;> simp
variable[Pages z]{s:Slot}{m:Mode}(hs:z.Live s)(hm:z.Valid m)
include hs hm
lemma jZ(A):(t.lane s m t.W).comp (t.lane s m A)=(t.lane s m A).comp (t.lane s m t.W):=by rw[<-t.F6 hs hm,<-t.F6 hs hm];congr 1;exact qkM _ _
lemma bI:(t.lane s m t.W).Bijective:=by rw[lane,t.qDC];exact z.natY_bij_of_digit hs t.has hm t.positive (by(exact Much.shrink t.charge (dcV z.toSettings).right))
lemma FE:(t.lane s m t.F).comp (t.lane s m t.E)=t.lane s m t.W:=by rw[<-t.F6 hs hm,t.undo]
lemma As:(t.lane s m t.F).Bijective:=Hom.Bijective.of_comp_outer (g:=t.lane s m t.E) (by rw[t.FE hs hm];exact t.bI hs hm)
lemma Zr:(t.lane s m t.E).Bijective:=dd8 (f:=t.lane s m t.F) (by rw[t.FE hs hm];exact t.bI hs hm)
lemma NB:(t.lane s m t.N).comp (t.lane s m t.B)=t.lane s m t.W:=by rw[<-t.F6 hs hm,t.inverse]
lemma RY:(t.lane s m t.N).Bijective:=Hom.Bijective.of_comp_outer (g:=t.lane s m t.B) (by rw[t.NB hs hm];exact t.bI hs hm)
lemma qal:(t.lane s m t.B).Bijective:=dd8 (f:=t.lane s m t.N) (by rw[t.NB hs hm];exact t.bI hs hm)
lemma EU:(t.lane s m t.E).comp (t.lane s m t.U)=t.lane s m t.N:=by rw[<-t.F6 hs hm,t.factor]
lemma qde:(t.lane s m t.U).Bijective:=dd8 (f:=t.lane s m t.E) (by rw[t.EU hs hm];exact t.RY hs hm)
lemma BN:(t.lane s m t.B).comp (t.lane s m t.N)=t.lane s m t.W:=by
 apply Hom.ext;intro x;apply(t.RY hs hm).1
 rw[<-vS,<-vS (t.lane s m t.N) (t.lane s m t.W),<-vX,t.NB hs hm,t.jZ hs hm]
variable(a:Stencil)
lemma qdf{i j:a.I}(h:hval j<hval i):(t.P a s m i).comp ((t.lane s m t.U).comp<|t.P a s m j)=0:=by
 unfold P proj;rw[<-t.F6 hs hm,<-t.F6 hs hm,<-t.DU hs hm];congr 1;refine dI _ _ _ λk l b c=> ?_
 by_contra e
 have u:=t.upper
 have d:t.index k<=t.index l:=by
  revert e;revert u;refine(w5 (ad (w1 z.L t.index t.U k) l) _) ?_;rintro⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,k⟩,l⟩ r;exact r k l
 rw[<-(t.rj a).mp b,<-(t.rj a).mp c] at h;exact(not_lt_of_ge<|a.bucket_mono d) h
lemma qbX{i j:a.I}(h:hval i<hval j):(t.P a s m i).comp ((t.lane s m t.N).comp<|t.P a s m j)=0:=by
 unfold P proj;rw[<-t.F6 hs hm,<-t.F6 hs hm,<-t.DU hs hm];congr 1;refine dI _ _ _ λk l b c=> ?_
 by_contra e
 have u:=t.lower
 have d:t.index l<=t.index k:=by
  revert e;revert u;refine(w5 (ad (w1 z.L t.index t.N k) l) _) ?_;rintro⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,k⟩,l⟩ r;exact r k l
 rw[<-(t.rj a).mp b,<-(t.rj a).mp c] at h;exact(not_lt_of_ge<|a.bucket_mono d) h
variable[wc z.G a.I]
lemma qbV(k:qw):(t.lane s m t.N).image (past (t.P a s m) k)<=past (t.P a s m) k:=by
 rw[G6];intro x hx;rw[SC (vh _)<|t.rg a s m] at hx ⊢;intro i hi;rw[<-vS,<-Obj.Sub.mem_bot];apply t.YU a hs hm;intro j;rw[Obj.Sub.mem_bot]
 rcases lt_or_ge (hval i) (hval j) with h | h
 ·rw[<-vS,vX,t.qbX hs hm a h];simp
 ·rw[hx j<|h.trans_lt hi,dc8]
lemma qdn(k:qw):(t.lane s m t.W).image (past (t.P a s m) k)<=past (t.P a s m) k:=by rw[G6];intro x hx;rw[SC (vh _)<|t.rg a s m] at hx ⊢;intro i hi;rw[<-vS,<-t.jZ hs hm,vS,hx i hi,dc8]
lemma Ur(k:qw)(x:(t.Y s m).El ⊤):(∀i,hval i<k->t.P a s m i (t.lane s m t.B x)=0) ↔ ∀i,hval i<k->t.P a s m i x=0:=by rw[<-SC (vh _) (t.rg a s m),<-SC (vh _) (t.rg a s m),<-fz (t.RY hs hm) (t.qbV hs hm a k),<-vS,t.NB hs hm];exact fz (t.bI hs hm)<|t.qdn hs hm a k
lemma qam(i:a.I){x:(t.Y s m).El ⊤}(h:∀j,hval j<hval i->t.P a s m j x=0):t.P a s m i (t.lane s m t.B x)=0↔t.P a s m i x=0:=by
 have g:=(t.Ur hs hm a (hval i) x).mpr h
 simpa only[da,or_imp,forall_and,deI g,deI h,forall_eq] using t.Ur hs hm a (hval i+1) x
end RankCircuits.Square.ws.Deck
end
namespace RankCircuits.Square.ws
open RankCircuits.NSA.Pin21 NSA Growth HX Pas
namespace Deck
variable{plain:Bool}{z:Plates plain}[HIdx z.L](t:Deck z)
abbrev can(s:Slot):=t.Y s .canon
abbrev sep(s:Slot):=t.Y s .sep
abbrev change(s:Slot):(hH (t.can s)<|t.sep s):=z.changeY s t.p .canon .sep
abbrev steps:=z.gapBill t.s t.p .sep .canon
abbrev clear:=z.vertical t.p<|z.powMat t.p t.steps
abbrev R(s:Slot):(hH (t.sep s)<|t.can s):=z.fly s t.p .sep .canon t.clear
abbrev walk(s:Slot):(t.can s).End:=z.powY s t.p .canon t.steps
abbrev wall:=t.C.range
abbrev late(s:Slot):=(t.sep s).rollIm (z.B/2)
lemma am:lL t.can:=vD λT _ s=>(t.aX.map s).app<|wR Mode.canon
lemma qQ1:lL t.walk:=vD λT _ s=>(wb (wb (z.legal_powY.map s) t.p) Mode.canon).app<|wR t.steps
lemma Ah:z.d.Mod (z.load t.steps):=z.mod_gapBill t.live t.has z.qp z.qq
section
variable[Pages z]
lemma fE(s):z.Sub s t.p .canon .sep:=z.sub_shape Mode.sep.shape_min (by simp) s t.p
section
variable{s:Slot}(h:s<=t.s)
include h
lemma eE:z.Flies s t.p .sep .canon t.clear:=z.flies_res t.live h (z.flies_gapBill ..)
lemma XY:(t.R s).comp (t.change s)=t.walk s:=z.fly_changeY (t.live.mono h) t.has z.qq z.qp z.qq (t.eE h)<|t.fE s
lemma Mw{M}(g:z.k.IntegralAt t.p M):(t.change s).comp (t.vv s .canon M)=(t.vv s .sep M).comp (t.change s):=(z.changeY_fly (t.live.mono h) t.has z.qq z.qq z.qp (t.fE s) (z.fliesV g ..)).trans (z.fly_changeY (t.live.mono h) t.has z.qq z.qp z.qp (z.fliesV g ..)<|t.fE s).symm
lemma qmV(A):(t.change s).comp (t.lane s .canon A)=(t.lane s .sep A).comp (t.change s):=t.Mw h<|(z.ok_fromInt _).integralAt _
lemma R_v{M}(g:z.k.IntegralAt t.p M):(t.R s).comp (t.vv s .sep M)=(t.vv s .canon M).comp (t.R s):=by
 unfold R vv Plates.verY
 rw[<-z.fly_mul (t.live.mono h) t.has z.qp z.qp z.qq (t.eE h) (z.fliesV g ..),<-z.fly_mul (t.live.mono h) t.has z.qp z.qq z.qq (z.fliesV g ..) (t.eE h),z.powComm]
lemma fM(A):(t.R s).comp (t.lane s .sep A)=(t.lane s .canon A).comp (t.R s):=t.R_v h<|(z.ok_fromInt _).integralAt _
lemma sy(A):(t.walk s).comp (t.lane s .canon A)=(t.lane s .canon A).comp (t.walk s):=z.powY_fly (t.live.mono h) t.has z.qq z.qq (t.flies ..) _
lemma qMB:t.late s<=(t.change s).range:=le_trans (Obj.rollIm_anti _ (show z.B/10<=z.B/2 by linarith only[z.B_pos]))
   (z.change_bar (t.live.mono h) t.has z.qq z.qp<|t.fE s)
lemma qMA:(t.can s).rollIm (z.B/2)<=(t.R s).range:=by
 refine le_trans (b:=(t.walk s).range) ?_ ?_
 · have m:z.G.Mod (z.bar/2):=by
    have m:z.G.Mod z.bar:=z.gaps.2.2.2.1.mono z.toSettings.rG.le;exact m.of_between (half_pos z.gaps.2.2.1).le (half_lt_self z.gaps.2.2.1).le
   have l:z.B/2=z.G.res (z.bar/2):=by
    have a:=ddt m m;rw[add_halves] at a;unfold Params.B;linarith only[a]
   rw[l];have j:=t.live.mono h;have k:=t.has;apply z.le_powY_range j k z.qq m
   have r:z.d.Mod (z.fare t.p t.steps+s.t*t.p.log*Mode.canon.flag):=by
    refine(z.fare29 k t.Ah).add ((j.mod.2.2.mul<|z.log29 k).mul ?_);unfold Mode.flag
    split
    ·exact z.d.mod_zero
    ·exact z.d.mod_one
   apply vz;have a:=B29.far ((r.mul j.mod.2.1).mul<|B29.twoMod z.d) z.gaps_d.2 z.gaps.2.2.1;rw[<-JJ] at a;exact(UK s.a_pos).mp ((le_div_iff₀ (by norm_num:(0:Hy ℝ)<2)).mpr a.le)
 · rw[<-t.XY h,Hom.range,vc]
   exact Hom.image_le_range ..
lemma bO:(t.can s).Free z.B (z.unit*z.G.res s.mu):=z.free_Y_mass (t.live.mono h) t.has z.qq
lemma ST:(t.sep s).Free z.B (z.unit*z.G.res s.mu):=z.free_Y_mass (t.live.mono h) t.has z.qp
lemma qcr:(t.R s).ker<=t.late s:=by have k:=Hom.ker_suffix (t.ST h) (t.bO h)<|t.qMA h;rwa[sub_half] at k
end
lemma qMC:t.late t.s<=t.wall:=t.qMB vF
lemma Qq{M}(g:z.k.IntegralAt t.p M)(h:(t.vert M).Bijective):(t.vert M).image t.wall=t.wall:=by refine Obj.Sub.eq_of_le_of_dim_ge ?_ (h.1.dim_image _).ge;change(t.vv _ _ _).image ((t.change _).image ⊤)<=_;rw[<-vc,<-t.Mw vF g,vc];exact Hom.image_le_range ..
end
abbrev cut:=z.notch t.s
abbrev trim(i:qw):=z.resY t.s (t.cut i) t.p .canon
abbrev tail(i:qw):=z.tailY t.s t.p .canon i
abbrev YI(i:qw):=z.tailY t.s t.p .sep i
abbrev UX(i:qw):=z.unit*z.G.res t.s.mu-z.unit*z.G.res (t.cut i).mu
lemma legal_cut:lL t.cut:=vD λT _ i=>vm _ _ _<|vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 t.s T)<|v2 z.n T) i
lemma legal_trim:lL t.trim:=vD λT _ i=>(wb ((z.legal_resY.map<|wR t.s).app<|t.legal_cut.map i) t.p).app<|wR Mode.canon
lemma cut_le(i):t.cut i<=t.s:=z.notch_le ..
lemma QF(i):z.Live (t.cut i):=t.live.mono<|t.cut_le i
section
variable[Pages z]
lemma trim_surj(i):(t.trim i).Surjective:=z.resY_surj_canon t.live (t.cut_le i) t.has
lemma qDo(i):(t.tail i).Free z.B (t.UX i):=by
 have r:=Obj.Sub.Free.kernel (t.bO vF) (t.trim i)
  (k:=z.unit*z.G.res (t.cut i).mu)
 rw[Hom.image_top,(t.trim_surj i).range,top_inf_eq] at r;exact r<|t.bO<|t.cut_le i
lemma ZY(i):(t.R t.s).image (t.YI i)<=t.tail i:=z.fly_tailY t.live t.has z.qp z.qq (t.eE vF) i
lemma zqk{i}{U:t.xh.Sub}(h:U<=t.YI i)(k:U.Free z.B (t.UX i)):(t.R t.s).preimage (t.tail i)<=U⊔t.late t.s:=by
 have r:=Hom.preimage_suffix (t.ST vF) (t.bO vF)
  k (t.qDo i) (t.qMA vF)
  ((Hom.image_mono _ h).trans<|t.ZY i)
 rwa[sub_half] at r
lemma YQ(i A):(t.trim i).comp (t.lane t.s .canon A)=(t.lane (t.cut i) .canon A).comp (t.trim i):=z.resY_fly t.live (t.cut_le i) t.has z.qq z.qq (t.flies ..)
lemma bD(i){M}(g:z.k.IntegralAt t.p M){x:t.Can.El ⊤}(h:((t.tail i).contains x)):((t.tail i).contains (t.vv t.s .canon M x)):=dbP.mp (z.fly_tailY t.live t.has z.qq z.qq (z.fliesV g ..) i) h
lemma xg(A){i}{x:t.Can.El ⊤}(h:((t.tail i).contains x)):((t.tail i).contains (t.lane t.s .canon A x)):=t.bD i ((z.ok_fromInt _).integralAt _) h
lemma tail_anti{i j}(h:i<=j):t.tail j<=t.tail i:=z.tailY_anti t.live t.has z.qq h
end
abbrev negative:(Arr z.L<|nF ℤ):=(by refine(im (w0 z.L t.k) _).pick ?_;exact(λρ i=> -ρ.2 i))
abbrev back:=z.spin t.f t.label t.negative
abbrev gw(s):(t.sep s).End:=z.brY s t.p .sep .sep t.spin
abbrev hw(s):(t.sep s).End:=z.brY s t.p .sep .sep t.back
open Classical
variable[Pages z]
lemma fA(s k):z.FliesB s t.p .sep .sep (z.spin t.f t.label k):=by
 apply z.flies_sep _ vF _ vF
 ·exact z.whirl_ok t.label k t.tensor
 ·exact vF
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Pin27
set_option maxHeartbeats 510000 in
private lemma ce{j:NSA.ShelfModel.Stage}{a:Sample->StationField}{b:Sample->Type}{d:∀i,DecidableEq<|b i}{c:Pas.Swatch z.L}{x:∀i,b i->Bool}(g:Rep j z.k a)(i:Rep j z.L b)(h:Rep j (idxDec (I:=z.L)) d)(u:Rep j c x):Rep j (z.front<|zMask c) (λm=>letI:=d m;(Matrix.diagonal λr=>if x m r then (1:ℤ) else 0).map<|Int.castRingHom (a m).K):=by
 let M(m:Sample):= @Matrix.diagonal (b m) ℤ (d m) _ λr=>if x m r then 1 else 0
 have l:Rep j (zMask c) M:=by
  exact rep_read _ _ _ _ _ _ _<|models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model i) h) u
 have s:Rep j (z.JQ<|zMask c) M:=by
  exact rep_read _ _ _ _ _ _ _<|models_push _ _ _ _ _ _ _ (model i) l
 exact rep_read _ _ _ _ _ _ _<|models_push _ _ _ _ _ _ _ (model₂ i g) s
section
variable{K:StationField}{L J:Type}{q:Nat.Primes}
 {f:J->Gal(K.K/ℚ)->K.K} (l:L->J) (k:L->ℤ) (d:Finite L)
lemma qod(h:∀j,Square.TensorUnit q<|f j):FlightRep.prod K L q d (λ _=>Cabin.whirl f l λi=>-k i) (λ _=>Cabin.whirl f l k) = λ _ _=> (1:Matrix L L K.K):=by
 letI:=@vl L d;funext v σ;simp only[FlightRep.prod,Cabin.whirl,Pi.mul_apply,Matrix.diagonal_mul_diagonal,zpow_neg];ext i j;rw[Matrix.diagonal_apply,Matrix.one_apply]
 split
 · apply inv_mul_cancel₀
   refine zpow_ne_zero _ λe=> ?_;apply one_ne_zero (α:=ℝ);rw[<-(h<|l i).2 σ v,e,map_zero,norm_zero]
 ·rfl
lemma qoa(e:DecidableEq L)(x:L->Bool):let X:=λ(_:FinEmb K.K q) (_:Gal(K.K/ℚ))=> (@Matrix.diagonal L ℤ e _ λr=>if x r then 1 else 0).map (Int.castRingHom K.K)
  FlightRep.prod K L q d (λ _=>Cabin.whirl f l k) X = FlightRep.prod K L q d X (λ _=>Cabin.whirl f l k):=by
 rw[HV e<|Classical.typeDecidableEq L];letI:=@vl L d;funext v σ;ext i j;simp only[FlightRep.prod,Cabin.whirl,Pi.mul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.map_apply,Matrix.diagonal_apply]
 split
 · rename_i h;subst j;exact vs ..
 ·simp
end
set_option maxHeartbeats 1000000 in
private lemma spin_eq(c:Pas.Swatch z.L):z.atPrime t.p t.back*z.atPrime t.p t.spin=1 /\ z.atPrime t.p t.back*z.vertical t.p (z.front<|zMask c) = z.vertical t.p (z.front<|zMask c)*z.atPrime t.p t.back:=by
 let g:=adLand (adLand (adLand (adLand start z.k) t.p) z.L) t.J
 let m:=pT g t.f<|z.twistAxisVal (D:=g) (J:=t.J) (G:=λt=>t.1.1.1.2) (j:=λt=>t.2) ⟨λw=>w.1.1.1.2⟩ ⟨λw=>w.2⟩
 let Q:=pT m t.label<|Params.arrowAxisVal (D:=m) (I:=z.L) (J:=t.J) (i:=λt=>t.1.1.2) (j:=λt=>t.1.2) ⟨λw=>w.1.1.2⟩ ⟨λw=>w.1.2⟩
 let D:=pT Q t.k<|Params.arrowAxisVal (D:=Q) (I:=z.L) (J:=nF ℤ) (i:=λt=>t.1.1.1.2) (j:=λ _=>ℤ) ⟨λw=>w.1.1.1.2⟩<|vM (x:=ℤ);have v: Val D z.k (a:=λ _=>StationField) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩;have q: Val D t.p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩;have s: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩;have y: Val D t.J (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have d: Val D t.f (a:=λt=>t.1.1.1.2->Gal(t.1.1.1.1.1.1.2.K/ℚ)->t.1.1.1.1.1.1.2.K)
    (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have E: Val D t.label (a:=λt=>t.1.1.1.1.2->t.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩;have R: Val D t.k (a:=λt=>t.1.1.1.1.2->ℤ) (λt=>t.2):=⟨λw=>w.2⟩
 have Z: Val D t.negative (a:=λt=>t.1.1.1.1.2->ℤ) (λt i=>-t.2 i):=by
   apply vL
   ·exact w4 s R
   all_goals rfl
 obtain⟨j,S,r⟩:=D.ok;obtain⟨e,_,A⟩:=(rep_DecEqObj<|s.get r).exists_rep<|idxDec (I:=z.L);obtain⟨o,_,u⟩:=(TQ ((s.get r).reidx e)<|rep_std e.stage Bool).exists_rep c;have T:=D.ext (D.ext r e) o;obtain⟨a,_,l⟩:=reindex_of_eventually<|(rep_finite<|s.get T).mp z.finite.out;have b:=D.ext T a;have G:=v.get b;have P:=q.get b;have I:=s.get b;have H:=(z.spinAtVal v q s y d E Z).get b;have U:=(z.spinAtVal v q s y d E R).get b
 have V:=rep_iconst (NF.rep_fin G P) (TQ (NF.rep_Gal G)<|NF.rep_mat G I I)
   (rep_iconst (NF.rep_Gal G) (NF.rep_mat G I I)<|NF.rep_matrixOne G I)
 constructor
 · apply((FlightRep.loc G I P H U z.finite.out l).eq_iff V).mpr
   apply((z.twistAllVal v q y d).get b |>.mp t.tensor).mono
   exact λn h=>qod _ _ (l n) h
 · have W:=rep_iconst (NF.rep_fin G P) (TQ (NF.rep_Gal G)<|NF.rep_mat G I I)
    (rep_iconst (NF.rep_Gal G) (NF.rep_mat G I I)<|ce (z:=z) G I ((A.reidx o).reidx a)<|u.reidx a)
   apply((FlightRep.loc G I P H W z.finite.out l).eq_iff<|FlightRep.loc G I P W H z.finite.out l).mpr;exact .of_forall λn=>qoa _ _ (l n) _ _
section
variable{s:Slot}(hs:z.Live s)
include hs
lemma Ye:(t.hw s).comp (t.gw s)=vZ _:=by
 unfold hw gw Plates.brY spin back
 rw[<-z.fly_mul hs t.has z.qp z.qp z.qp (t.fA ..) (t.fA ..),<-z.fly_one hs t.has z.qp];exact vW _ (t.spin_eq<|iconst z.L<|std true).1
lemma qI0:(t.hw s).Bijective:=Hom.Bijective.of_comp_outer (g:=t.gw s) (by rw[t.Ye hs];exact(1:(t.sep s).Aut).bijective)
lemma qGq:(t.gw s).Bijective:=dd8 (f:=t.hw s) (by rw[t.Ye hs];exact(1:(t.sep s).Aut).bijective)
lemma qI2(c):(t.hw s).comp (t.proj s .sep c)=(t.proj s .sep c).comp (t.hw s):=by
 unfold proj lane vv Plates.verY hw Plates.brY back
 rw[<-z.fly_mul hs t.has z.qp z.qp z.qp (t.fA ..) (t.flies ..),<-z.fly_mul hs t.has z.qp z.qp z.qp (t.flies ..) (t.fA ..)];exact vW _ (t.spin_eq c).2
end
abbrev tilt(s):=(t.R s).comp<|(t.hw s).comp<|t.change s
lemma Iq(i):(t.trim i).comp (t.tilt t.s)=(t.tilt<|t.cut i).comp (t.trim i):=by
 have h:=t.cut_le i;unfold trim tilt R hw Plates.brY change Plates.changeY back
 rw[<-vX,z.resY_fly t.live h t.has z.qp z.qq<|t.eE vF,vX,<-vX (z.resY ..),z.resY_fly t.live h t.has z.qp z.qp (t.fA ..),vX,z.resY_fly t.live h t.has z.qq z.qp (t.fE ..)];simp only[vX]
variable{s:Slot}(h:s<=t.s)
include h
lemma zH7(c):(t.tilt s).comp (t.proj s .canon c)=(t.proj s .canon c).comp (t.tilt s):=by rw[tilt,vX,vX,t.qmV h,<-vX (t.hw _),t.qI2<|t.live.mono h,vX,<-vX,t.fM h,vX]
lemma zH8(c):((t.proj s .canon c).comp<|t.walk s).rank <= ((t.proj s .canon c).comp<|t.tilt s).rank:=by
 rw[<-t.XY h,tilt,<-vX,<-vX (t.proj ..) (t.R s),<-t.fM h];simp only[Hom.rank,Hom.range,vc];let M:=t.proj s .sep c;let V:=M.image (t.change s).range;let U:=M.image<|(t.hw s).image (t.change s).range
 have e:U.dim=V.dim:=by
  rw[<-(t.qI0<|t.live.mono h).1.dim_image V];unfold U V M;rw[<-vc,<-vc,t.qI2<|t.live.mono h]
 have k:U⊓(t.R s).ker<=V⊓(t.R s).ker:=by
  refine le_inf ?_ inf_le_right;rw[Obj.Sub.le_iff];intro x hx;obtain⟨u,r⟩:=Obj.Sub.mem_inf.mp hx;refine ql.mpr ⟨x,t.qMB h<|t.qcr h r,?_⟩;obtain⟨y,_,rfl⟩:=ql.mp u;rw[<-vS,t.n2 (t.live.mono h) z.qp]
 change((t.R s).image V).dim<=((t.R s).image U).dim
 linarith only[e,Obj.Sub.dim_mono k,(t.R s).dim_inf_ker_add_image U,(t.R s).dim_inf_ker_add_image V]
end Deck
lemma uc(z:Params):z.d<=z.G:=by
 have e:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2<|X3 z.on_r.2 l
 exact(e.trans<|z.on_h.2.trans z.on_G.2.1).le
namespace Deck
section
variable{plain:Bool}{z:Plates plain}[HIdx z.L](t:Deck z)
abbrev out(a:Stencil)(i:a.I):=t.cut<|a.l4 i
abbrev spot(a:Stencil)(i:a.I):=t.can<|t.out a i
abbrev twist:=t.lane t.s .sep t.B
abbrev pull:=t.twist.comp<|t.hw t.s
abbrev push:=(t.gw t.s).comp t.encode
section
variable(a:Stencil)
abbrev row(f:t.Can.End)(i:a.I):(hH t.Can<|t.spot a i):=(t.trim<|a.l4 i).comp<|(t.P a t.s .canon i).comp f
private lemma xp:lL a.l4:=vD λ _ _ i=>(vf a.time).map<|legal_hval.map i
lemma legal_out:lL (t.out a):=vD λ _ _ i=>t.legal_cut.map<|(xp a).map i
lemma r8:lL (t.spot a):=vD λ _ _ i=>t.am.map<|(t.legal_out a).map i
lemma ww:lL (t.row a):=by
 refine vD λ _ _ f=>vB λT r _ i=> ?_;have X:=v2 t.Can T;have Y:=(t.r8 a).map i
 exact((((Hom.legal_comp.map X).app X).app Y).app<|t.legal_trim.map<|(xp a).map i).app
  (((((Hom.legal_comp.map X).app X).app X).app<|(t.rg a t.s .canon).map i).app<|f.reindex r)
variable[wc z.G a.I]
def K:t.Can.Sub:=(Hom.pi<|t.row a 1).ker
def Q:t.xh.Sub:=(t.R t.s).preimage<|t.K a
def scan(f:t.Can.End):z.G.R:=f.range.leak<|t.K a
abbrev vol:=t.scan a 1
abbrev cost:=t.scan a<|t.walk t.s
abbrev gated(s):=(t.lane s .canon t.B).comp<|t.tilt s
abbrev fee:=t.scan a<|t.gated t.s
lemma GG{x:t.Can.El ⊤}:((t.K a).contains x)↔∀i,((t.tail<|a.l4 i).contains (t.P a t.s .canon i x)):=by rw[K,Qh (t.r8 a)<|(t.ww a).app<|legal_all 1];simp[row,tail,Plates.tailY,trim,cut]
lemma RE(f):t.scan a f=(Hom.pi<|t.row a f).rank:=by
 have ker:(Hom.pi<|t.row a f).ker=f.preimage (t.K a):=by
  apply Obj.Sub.ext;intro x;rw[Qh (t.r8 a)<|(t.ww a).app<|legal_all f,qh,t.GG];simp[row,tail,Plates.tailY,trim,cut]
 rw[scan,Hom.range,Hom.leak_image,<-ker,Obj.Sub.top_leak];exact sub_eq_of_eq_add' (BO _).symm
lemma kd:(t.K a).dim+t.vol a=t.Can.dim:=by rw[vol,t.RE];exact BO _
variable[Pages z]
lemma Oh{x:t.xh.El ⊤}:((t.Q a).contains x)↔∀i,((t.tail<|a.l4 i).contains<|t.R t.s (t.P a t.s .sep i x)):=by rw[Q,qh,t.GG];refine forall_congr' λi=> ?_;rw[<-vS,<-t.fM vF,vS]
lemma NY{b:Stencil}[wc z.G b.I](h:∀k,a.depth k<=b.depth k):t.K b<=t.K a:=by
 rw[Obj.Sub.le_iff];intro x hx;rw[t.GG] at hx ⊢;intro i;apply t.YU b t.live z.qq;intro j
 rcases le_or_gt (a.l4 i) (b.l4 j) with le | gt
 ·exact t.tail_anti le<|t.xg _<|hx j
 suffices(t.P a t.s .canon i).comp (t.P b t.s .canon j)=0 by
   rw[<-vS,this];simp
 have p(k):t.tile a i k=std true->t.tile b j k≠std true:=by
   intro r l;rw[<-t.depth a r,<-t.depth b l] at gt;exact gt.not_ge<|h _
 unfold P proj;rw[<-t.F6 t.live z.qq,<-t.DU t.live z.qq];congr 1
 generalize t.tile a i=u,t.tile b j=v at p ⊢
 revert p;refine(w5 (ad (w1 z.L idxFin idxDec u) v) _) ?_;rintro⟨⟨⟨⟨_,f⟩,d⟩,u⟩,v⟩ h;letI:=f;letI:=d;change ∀i,u i=true->v i≠true at h;ext k l;simp[Matrix.diagonal_apply];grind
lemma Q_mono{b:Stencil}[wc z.G b.I](h:∀k,a.depth k<=b.depth k):t.Q b<=t.Q a:=Hom.preimage_mono _<|t.NY a h
lemma Ln{b:Stencil}[wc z.G b.I](h:∀k,a.depth k<=b.depth k)(f):t.scan a f<=t.scan b f:=Obj.Sub.leak_anti_right _<|t.NY a h
lemma kR{b:Stencil}[wc z.G b.I](h:∀k,a.depth k<=b.depth k):(t.Q a).dim-(t.Q b).dim<=t.vol b-t.vol a:=by
 have d:(t.Q a).leak (t.Q b)<=(t.K a).leak (t.K b):=Hom.leak_preimage_le ..
 rw[Obj.Sub.leak,Obj.Sub.leak,inf_eq_right.mpr<|t.Q_mono a h,inf_eq_right.mpr<|t.NY a h] at d;linarith only[d,t.kd a,t.kd b]
lemma sr{M}(g:z.k.IntegralAt t.p M)(h:(t.vert M).Bijective) (l:∀i,(t.P a t.s .canon i).comp (t.vv t.s .canon M) = (t.vv t.s .canon M).comp (t.P a t.s .canon i)):(t.vert M).image (t.Q a)=t.Q a:=by
 refine Ff h ?_;rw[G6];intro x
 rw[Q,qh,qh,t.GG,t.GG,<-vS (t.R t.s),t.R_v vF g,vS];intro j i;rw[<-vS,l,vS];exact t.bD _ g<|j i
lemma W_Q:(t.lane t.s .sep t.W).image (t.Q a)=t.Q a:=t.sr a ((z.ok_fromInt _).integralAt _) (t.bI t.live z.qp) λ _=>(t.jZ t.live z.qq _).symm
lemma U_Q:(t.lane t.s .sep t.U).image (t.Q a)=t.Q a:=by
 refine Ff (t.qde t.live z.qp) ?_;rw[G6];intro x
 rw[Q,qh,qh,t.GG,t.GG,<-vS (t.R t.s),t.fM vF,vS];intro h i;rw[<-vS];apply t.YU a t.live z.qq;intro j
 rcases lt_or_ge (hval j) (hval i) with d | d
 · rw[<-vS,vX,t.qdf t.live z.qq a d]
   simp
 · rw[vS]
   exact t.xg _<|t.xg _<|t.tail_anti (a.qf9 d)<|h j
lemma pull_push:t.pull.image (t.push.image<|t.Q a)=t.Q a:=by
 nth_rw 1 [<-t.U_Q a]
 change((t.lane _ _ _).comp _).image (((t.gw _).comp<|t.lane _ _ _).image _)=_
 rw[vc<|t.gw _,<-vc (t.lane ..),t.EU t.live z.qp,<-vc _ (t.gw _),vX,t.Ye t.live,Hom.comp_id,<-vc,t.BN t.live z.qp,t.W_Q a]
lemma cost_eq:t.cost a=t.wall.leak (t.Q a):=by rw[cost,scan,<-t.XY vF,Hom.range,vc,Hom.leak_image];rfl
lemma qz9:t.fee a=(t.pull.image t.wall).leak (t.Q a):=by
 have e:t.gated t.s=(t.R t.s).comp (t.pull.comp<|t.change t.s):=by
  rw[gated,tilt,<-vX,<-t.fM vF,vX,pull,vX]
 rw[fee,scan,e,Hom.range,vc,vc,Hom.leak_image];rfl
lemma nJ:(t.Q a).leak t.wall=t.cost a+(t.Q a).dim-t.wall.dim:=by rw[t.cost_eq,Obj.Sub.leak,Obj.Sub.leak,inf_comm];ring
lemma qEX:(t.push.image<|t.Q a).leak t.wall=t.fee a+(t.Q a).dim-t.wall.dim:=by
 have h:t.pull.Injective:=(t.qal t.live z.qp).1.comp (t.qI0 t.live).1
 rw[t.qz9,<-h.leak_image,t.pull_push,Obj.Sub.leak,Obj.Sub.leak,inf_comm,h.dim_image];ring
end
section
variable[Pages z](a:Stencil)
lemma Wm(i)(f){g:(t.spot a i).End}(h:(t.trim<|a.l4 i).comp f=g.comp (t.trim<|a.l4 i)):(t.row a f i).rank=((t.P a _ .canon i).comp g).rank:=by rw[row,<-vX,t.YQ,vX,h,<-vX,Hom.rank,Hom.range,vc,Hom.image_top,(t.trim_surj _).range];rfl
lemma hE[wc z.G a.I](f:t.Can.End)(h:∀i,f.comp (t.P a t.s .canon i)=(t.P a t.s .canon i).comp f):t.scan a f=va (λi=>(t.row a f i).rank):=by
 rw[t.RE];refine vt (zlL (t.r8 a)<|(t.ww a).app<|legal_all f) ?_
 refine le_trans ?_ (qM2 (m:=t.P a t.s .canon) (t.r8 a) ((t.ww a).app<|legal_all f) (t.rg a t.s .canon) λi j hij=> ?_)
 · apply le_of_eq
   congr 1;funext i
   rw[row,vX,vX,h i,<-vX (t.P ..),t.UY a t.live z.qq]
 · rw[row,vX,vX,h j,
    <-vX (t.P ..),t.P_zero a t.live z.qq hij.ne]
   apply Hom.ext;intro;simp
abbrev weight(i):=z.G.res<|density<|t.tile a i
omit [Pages z] in
lemma dN(i):0<=density (t.tile a i)/\density (t.tile a i)<=1:=by
 have k:=z.nonempty
 generalize t.tile a i=c
 (revert k;refine(w5 (ad (w0 z.L idxFin) c) _) ?_;rintro⟨⟨_,h⟩,c⟩ k)
 letI:=h;constructor
 ·exact qd (dd2 (by intros;split <;> norm_num)) (by positivity)
 · apply(div_le_one (by positivity)).mpr
   simpa using(dci (g:=λ _=>1) (s:=Finset.univ) (f:=λj=>if c j then (1:ℝ) else 0) (by intros;split <;> norm_num))
omit [Pages z] in
lemma legal_tile:lL (t.tile a):=by
 have H:lL a.switch:=legal_switch a
 refine vD λT _ i=> ?_;dsimp only[tile,select,Image.pick,ad,extend]
 refine vm ((ρ:(_:(_:Unit)×Type)×(ℕ->Bool))×(ρ.1.2->ℕ))
  (λρ=>ρ.1.1.2->Bool) (λρ=>ρ.1.2 ∘ ρ.2) ?_
 exact vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 z.L T)<|H.map i)<|v2 t.index T
omit [Pages z] in
lemma legal_density:lL (λi=>density<|t.tile a i):=vD λT _ i=>vm _ _ _<|vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 z.L T)<|v2 (idxFin (I:=z.L)) T)<|(t.legal_tile a).map i
omit [Pages z] in
lemma legal_weight:lL (t.weight a):=z.G.legal_res_of_mod (t.legal_density a) λi=>by(exact q4 ((dN t a i).1) (dN t a i).2)
omit [Pages z] in
lemma aj:lL (λi=>z.G.res (t.out a i).mu):=z.G.legal_res_of_mod (vD λ _ _ i=>let x:=(t.legal_out a).map i;G2 (λa b:ℝ=>a*b) (U2 Stamp.t x)<|U2 Band.ell<|U2 Stamp.toBand x) (λi=>by
 have h:z.Live (t.out a i):=t.QF _
 exact h.mu.2.mono<|uc z.toParams)
variable[wc z.G a.I]
lemma sk(h:Thin z):t.vol a=va (λi=>(z.B*z.unit)*z.G.res (t.out a i).mu*t.weight a i):=by
 rw[vol,t.hE]
 · congr 1;funext i
   rw[t.Wm a i 1 (g:=vZ _) (by apply Hom.ext;intro;simp),Hom.comp_id,t.zjP (t.QF _) z.qq h,(t.bO<|t.cut_le _).dim,<-AK]
 ·intro;apply Hom.ext;intro;simp
lemma cost_sum:t.cost a=va (λi=>((t.P a (t.out a i) .canon i).comp<|t.walk _).rank):=by rw[cost,t.hE a _ λ _=>t.sy vF _];congr 1;funext i;exact t.Wm a i _<|z.resY_powY t.live t.has z.qq (t.cut_le _) _
lemma JS(j:Thin z):t.cost a=z.unit*va (λi=>(z.B*z.G.res (t.out a i).mu-z.G.res (z.fare t.p t.steps*(t.out a i).nu)) * t.weight a i):=by
 rw[t.cost_sum,<-dcy]
 · congr 1;funext i
   have h:t.out a i<=t.s:=t.cut_le _
   rw[t.zjQ (t.live.mono h) z.qq j _ λ _=>(t.sy h _).symm,Hom.rank,z.dim_powY (t.live.mono h) t.has z.qq t.Ah,AK]
 · have nu:lL (λi=>z.G.res (z.fare t.p t.steps*(t.out a i).nu)):=
    z.G.legal_res_of_mod (vD λT _ i=>
     let x:=(t.legal_out a).map i;let y:=U2 Stamp.toBand x
     G2 (λa b:ℝ=>a*b) (v2 (z.fare t.p t.steps) T)
      (G2 (λa b:ℝ=>a*b) (U2 Stamp.t x)<|G2 (λa b:ℝ=>a-b) (U2 (λa:ℝ=>a⁻¹)<|U2 Band.a y)<|U2 (λa:ℝ=>a⁻¹)<|U2 Band.b y)) (λi=>by
     have h:z.Live (t.out a i):=t.QF _
     exact((z.fare29 t.has t.Ah).mul<|z.nu29 h).mono (uc z.toParams))
   exact vD λT _ i=> (Scale.legal_mul.map<|(Scale.legal_sub.map<|(Scale.legal_mul.map<|wR z.B).app<|(t.aj a).map i).app<|nu.map i).app
    ((t.legal_weight a).map i)
omit [wc z.G a.I] in
lemma zsf(i):t.row a (t.gated t.s) i=(t.P a (t.out a i) .canon i).comp ((t.lane _ .canon t.B).comp<|(t.tilt<|t.out a i).comp<|t.trim<|a.l4 i):=by rw[row,gated,<-vX,t.YQ,vX,<-vX (t.trim _),t.YQ,vX,t.Iq]
lemma qEY{i j:a.I}(h:hval i<=hval j)(x:t.Can.El ⊤):(t.row a (t.gated t.s) i).comp (t.P a t.s .canon j) x=0 ↔ ((t.P a (t.out a i) .canon i).comp (t.P a _ .canon j)) (t.tilt (t.out a i)<|t.trim (a.l4 i) x)=0:=by
 have l:t.out a i<=t.s:=t.cut_le _
 rw[t.zsf,vX,vX,vX,t.YQ,<-vX (t.tilt _),t.zH7 l];simp only[vS];apply t.qam (t.live.mono l) z.qq a;intro k hk;rw[<-vS,t.P_zero a (t.live.mono l) z.qq (hk.trans_le h).ne];simp
lemma qAd:t.cost a<=t.fee a:=by
 rw[cost_sum,fee,t.RE]
 refine le_trans ?_ (qM2 (m:=t.P a t.s .canon) (t.r8 a) ((t.ww a).app<|legal_all<|t.gated t.s) (t.rg a t.s .canon) λi j h=> ?_)
 swap
 · apply Hom.ext;intro x
   simp only[Hom.zero_apply,t.qEY a h.le,t.P_zero a (t.QF _) z.qq h.ne]
 refine dbZ ?_ ?_ (λi=>(t.zH8 (t.cut_le _) _).trans ?_)
 · refine vD λT _ i=>?_
   have X:=(t.r8 a).map i;have y:=(t.legal_out a).map i
   exact((Hom.legal_rank.map X).app X).app (((((Hom.legal_comp.map X).app X).app X).app<|(wb ((t.p6 a).map y) Mode.canon).app i).app<|t.qQ1.map y)
 · refine vD λT _ i=>?_
   have X:=v2 t.Can T;have Y:=(t.r8 a).map i
   exact((Hom.legal_rank.map X).app Y).app (((((Hom.legal_comp.map X).app X).app Y).app<|((t.ww a).map<|wR<|t.gated t.s).app i).app<|(t.rg a t.s .canon).map i)
 rw[<-t.Wm a _ _ (t.Iq _)];apply le_of_eq
 suffices(t.row a (t.tilt t.s) i).ker = ((t.row a (t.gated t.s) i).comp (t.P a t.s .canon i)).ker by
   apply add_left_cancel (a:=(t.row a (t.tilt t.s) i).ker.dim);rw[BO,this,BO]
 apply Obj.Sub.ext;intro x
 rw[Hom.mem_ker,Hom.mem_ker,t.qEY a vF,t.UY a (t.QF _) z.qq,row,<-vX,t.YQ,vX,t.Iq];simp only[vS]
end
lemma qNb{G:sC}{j:Sig G}{C:HX G j}{X:C.Obj}{U V W:X.Sub}(h:U<=V⊔W):U.leak W<=V.leak W:=by apply(Obj.Sub.leak_mono_left h W).trans;rw[Obj.Sub.sup_leak,sup_idem,Obj.Sub.leak_self,add_zero]
variable[Pages z](a:Stencil)[wc z.G a.I]
lemma Ls(f:t.xh.End)(V:t.xh.Sub) (h:∀i, ∃T:t.xh.Sub,T<=t.YI (a.l4 i) /\ T.Free z.B (t.UX<|a.l4 i) /\ (f.comp (t.P a t.s .sep i)).image T<=V):(f.image<|t.Q a).leak t.wall<=V.leak t.wall:=by
 apply qNb;rw[G6];intro x hx;rw[t.Oh] at hx;apply t.YU a t.live z.qp;intro i;obtain⟨T,g,r,k⟩:=h i
 obtain⟨y,j,w,l,e⟩:=Obj.Sub.mem_sup.mp
  (t.zqk g r<|qh.mpr<|hx i)
 rw[show t.P a t.s .sep i x=t.P a t.s .sep i (y+w) by
   rw[e,<-vS,t.UY a t.live z.qp],<-vS,Hom.apply_add]
 exact Obj.Sub.mem_sup.mpr ⟨_,dbP.mp k j,_,t.qMC<|Hom.apply_mem_rollIm _ l,rfl⟩
lemma my(V:t.xh.Sub):(t.encode.image V).leak t.wall=V.leak t.wall:=by
 have h:t.encode.Bijective:=t.Zr t.live z.qp
 simpa only[show t.encode.image t.wall=t.wall from t.Qq ((z.ok_fromInt _).integralAt _) h] using h.1.leak_image V t.wall
section
variable{g:z.branch}{M:z.mat}(piv:t.Pivot g M)
include piv
lemma zfC:(t.vert M).image (t.Q a)=t.Q a:=by
 refine t.sr a piv.integral piv.bij λi=> ?_;unfold P proj lane vv tile
 rw[<-z.verY_mul t.live t.has z.qq z.qq z.qq (t.flies ..) (z.fliesV piv.integral ..),piv.mask,z.verY_mul t.live t.has z.qq z.qq z.qq (z.fliesV piv.integral ..) (t.flies ..)]
omit [wc z.G a.I] in
lemma zfE:((t.br g).comp t.encode).comp (t.vert M)=(t.vert M).comp t.push:=by
 have e:t.encode.comp (t.vert M)=(t.vert M).comp t.encode:=by
  unfold encode vert
  rw[<-z.verY_mul t.live t.has z.qp z.qp z.qp (t.flies ..) (z.fliesV piv.integral ..),piv.encode,z.verY_mul t.live t.has z.qp z.qp z.qp (z.fliesV piv.integral ..) (t.flies ..)]
 have f:(t.br g).comp (t.vert M)=(t.vert M).comp (t.gw t.s):=by
  have v:z.FliesB t.s t.p .sep .sep (z.vert M):=z.fliesV piv.integral ..
  rw[show t.vert M=z.brY _ _ .sep .sep (z.vert M) by rfl,br,
    <-z.brY_mul t.live t.has z.qp z.qp z.qp piv.flies v,piv.cross]
  exact z.brY_mul t.live t.has z.qp z.qp z.qp v (t.fA ..)
 rw[vX,e,<-vX,f,vX]
lemma zfD:(((t.br g).comp t.encode).image<|t.Q a).leak t.wall = (t.push.image<|t.Q a).leak t.wall:=by
 nth_rw 1 [<-t.zfC a piv]
 nth_rw 1 [<-t.Qq piv.integral piv.bij]
 rw[<-vc,t.zfE piv,vc,piv.bij.1.leak_image]
end
lemma zzJ(b:Stencil)[wc z.G b.I](s:∀k,a.depth k<=b.depth k)(u:t.fee a<=t.cost b){g:z.branch}{M:z.mat}(v:t.Pivot g M){p q:Line z.L}{V W}(w:t.xR p q V W)(y:∀i,a.depth (t.index i)<=q i)(c:∀i,p i<=b.depth (t.index i)):((t.br g).image<|t.encode.image W).leak t.wall <= (t.encode.image V).leak t.wall+(t.vol b-t.vol a):=by
 have l:W<=t.Q a:=by
  rw[Obj.Sub.le_iff];intro x hx;rw[t.Oh];intro i;apply dbP.mp<|t.ZY _
  exact dbP.mp (w.high (a.switch i) _ λj r=>(t.depth a r).symm.trans_le<|y j) hx
 have h:(t.Q b).leak t.wall<=V.leak t.wall:=by
  simpa only[show(vZ _).image (t.Q b)=t.Q b by apply Obj.Sub.ext;intro;simp[ql]] using
    t.Ls b (vZ _) V (λi=>by
     simpa using w.low (b.switch i) (b.l4 i) (λj r=>(c j).trans_eq<|t.depth b r))
 rw[<-vc,t.my];apply(Obj.Sub.leak_mono_left (Hom.image_mono _ l) _).trans;rw[t.zfD a v,t.qEX];rw[t.nJ] at h;linarith only[t.kR a s,u,h]
end
variable{z:Plates true}[Pages z][HIdx z.L](t:Deck z)
lemma qDf(h:Gauges z)(i):(t.YI i).Free z.B (t.UX i):=by rw[<-top_inf_eq (a:=t.YI i)];refine Obj.Sub.Free.kernel (t.ST vF) (z.resY _ (t.cut i) _ _) ?_;rw[Hom.image_top,(h.sep_surj t.live t.has<|t.cut_le i).range];exact t.ST<|t.cut_le i
lemma qE4(g:Gauges z)(a b:Stencil)[wc z.G a.I][wc z.G b.I](m:∀i j,a.depth i<=b.depth j+(i-j)):t.fee b-t.cost a<=t.vol b-t.vol a:=by
 have s:∀i,a.depth i<=b.depth i:=by
  intro i;have:=m i i
  generalize a.depth i=x,b.depth i=y at *;(revert this;refine(w5 (ad (w0 x y) i) _) ?_;rintro⟨⟨⟨_,x⟩,y⟩,i⟩ this);omega
 obtain⟨u,wall,correct⟩:=g.correct t.f t.label t.k t.live t.has t.tensor;let f:=t.decode.comp u.hom
 have v:f.Injective:=(t.As t.live z.qp).1.comp u.bijective.1
 have h:f.image t.wall=t.wall:=by
  rw[vc,wall];exact t.Qq ((z.ok_fromInt _).integralAt _)<|t.As t.live z.qp
 suffices(t.push.image<|t.Q b).leak t.wall<=(t.Q a).leak t.wall by
  rw[t.qEX,t.nJ] at this;linarith only[this,t.kR a s]
 rw[<-v.leak_image,h,<-vc];apply t.Ls b;intro j;refine⟨_,vF,t.qDf g _,?_⟩;rw[G6];intro x hx;rw[t.Oh];intro i;apply dbP.mp<|t.ZY _;let d:=a.l4 i-b.l4 j
 apply z.tailY_anti t.live t.has z.qp
  (show a.l4 i<=b.l4 j+d by unfold d;(refine(w5 (w2 a.time a.n i b.time b.n j) _) ?_;rintro⟨⟨⟨⟨⟨⟨_,p⟩,q⟩,i⟩,w⟩,c⟩,j⟩);omega)
 rw[<-vS]
 change((t.YI _).contains<|((t.lane _ _ _).comp<|(((t.lane _ _ _).comp _).comp<|(t.gw _).comp<|t.lane _ _ _).comp<|t.lane _ _ _) x);simp only[vX];rw[<-vX,<-t.F6 t.live z.qp,<-t.F6 t.live z.qp]
 refine dbP.mp
  (correct (t.order (a.switch i) (b.switch j) d ?_) _) hx
 intro l r hl hr;have e:=m (t.index l)<|t.index r;rw[t.depth a hl,t.depth b hr] at e;unfold d;(revert e;refine(w5 (ad (ad (ad (ad (w2 a.time a.n i b.time b.n j) z.L) t.index) l) r) _) ?_;rintro _ e);omega
end Square.ws.Deck
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.Scale.sum-> va
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
namespace RankCircuits.Square.ws
section
open RankCircuits.NSA.Pin21 NSA Growth HX Pas
namespace Deck
variable{plain:Bool}{z:Plates plain}[HIdx z.L](t:Deck z)
abbrev span:=t.s.m z.n
lemma weight_nonneg(a:Stencil)(i:a.I):0<=t.weight a i:=by
 unfold weight
 (exact Scale.res_weak_pos z.G (dN t a i).1)
lemma qtd{L:Type}[Fintype L][Nonempty L](n:ℕ)[Fintype<|Fin n](b:L->ℕ)(h:∀k,b k<n):(∑ i:Fin n,(∑ k,if b k=i then (1:ℝ) else 0)/Fintype.card L)=1:=by
 rw[<-Finset.sum_div,div_eq_one_iff_eq (by positivity),Finset.sum_comm]
 suffices ∀k,(∑ i:Fin n,if b k=i then (1:ℝ) else 0)=1 by simp[this]
 intro k;rw[Finset.sum_eq_single (⟨b k,h k⟩:Fin n)]
 ·simp
 · intros;split;exact False.elim (by simp_all)
   rfl
 ·simp
lemma weight_sum(a:Stencil)[wc z.G a.I]:va (t.weight a)=1:=by
 unfold weight;rw[Scale.sum_res (t.legal_density a) λi=>by(exact q4 ((dN t a i).1) (dN t a i).2),<-z.G.res_one];apply vW;have h:=z.nonempty;have b:=a.bound;revert b;revert h;let C:=ad (w1 z.L a.bucket a.n t.index)<|idxFin (I:=z.L);have l: Val C z.L (a:=λ _=>Type) (λs=>s.1.1.1.1.2):= ⟨λw=>w.1.1.1.1.2⟩;have u: Val C a.bucket (a:=λ _=>ℕ->ℕ) (λs=>s.1.1.1.2):= ⟨λw=>w.1.1.1.2⟩;have r: Val C a.n (a:=λ _=>ℕ) (λs=>s.1.1.2):= vJ;have v: Val C t.index (a:=λs=>s.1.1.1.1.2->ℕ) (λs=>s.1.2):= vI;have y: Val C (idxFin (I:=z.L)) (a:=λs=>Fintype s.1.1.1.1.2) (λs=>s.2):= here
 have g:Pin21.Rel C (∀k:qw,a.bucket k<a.n) (λs=>∀k,s.1.1.1.2 k<s.1.1.2):=by
  refine everyV (C:=C) (a:=λ _=>ℕ) (p:=λk:qw=>a.bucket k<a.n)
   (q:=λs=>s.1.1.1.1.2 s.2<s.1.1.1.2) (vM (x:=ℕ)) ?_
  intro x;exact ltV (Y5 (vM (x:=ℕ)) (vM (x:=ℕ)) (prev u) here)<|prev r
 have w:Val C (hsum λi:a.I=>density<|t.tile a i) (a:=λ _=>ℝ)
   (λs=>(FMeasure.count<|@Finset.univ (Fin s.1.1.2)<|vl _).eval (λi=>letI:=s.2;(∑ j,if decide (s.1.1.1.2 (s.1.2 j)=i.val)=true then (1:ℝ) else 0)/ Fintype.card s.1.1.1.1.2)):=by
   refine tu r (g:=λs=>letI:=s.1.2;(∑ j,if decide (s.1.1.1.1.2 (s.1.1.2 j)=s.2.val)=true then (1:ℝ) else 0)/ Fintype.card s.1.1.1.1.1.2) ?_;intro x;apply vL
   · apply v0
     ·exact w4 (prev l)<|prev y
     · apply vL
       · apply v0
         · apply v0
           ·exact w3<|prev l
           · apply vL
             ·exact v0 (w4 (prev u)<|prev r) here
             all_goals rfl
         ·exact prev v
       all_goals rfl
   all_goals rfl
 refine Claim.use (C:=C) ⟨_,impV (inhabitedV l)<|impV g<|eqV w<|vM (x:=(1:ℝ))⟩ ?_;rintro⟨⟨⟨⟨⟨_,L⟩,w⟩,n⟩,id⟩,c⟩ h b;letI:=c;rw[ddO];simp only[decide_eq_true_eq];exact @qtd _ _ h _ (vl _) _ λ _=>b _
abbrev YB:=((t.span:qt)+1)/z.n
lemma qZn:z.G.Mod t.YB:=by
 unfold YB span;have h:=z.on_n.1
 have j:(1:qt)<=z.n:=by
   have u:=z.n_pos
   generalize z.n=N at u ⊢
   (revert u;refine(w5 (ad pS N) _) ?_;rintro _ u);exact_mod_cast u
 apply((t.live.mod.2.2.mono<|uc z.toParams).add<|z.G.mod_one.add z.G.mod_one).by_upper
 ·exact qd (dco (daK _) q3) h.le
 · rw[dbb h]
   linarith only[(t.s.m_bounds z.n).2,j]
section
variable(p:Profile t.span){n:qw}(hn:0<n)
lemma qX8(i:HFin n):(t.out (p.high hn) i).mu-(t.out (p.low hn) i).mu<=t.YB/n:=by
 unfold out cut Slot.mu Slot.ell;rw[z.notch_t,z.notch_t,z.notch_I,z.notch_I,<-sub_mul];have r:=p.width hn i;have h:0<(n:(fixed ℝ)):=by (have u:=hn;revert u;refine(w5 (ad start n) _) ?_;rintro ⟨_,n⟩ hn);exact_mod_cast hn
 have j:0<=t.YB/n:=qd (qd (by(refine(w5 (w0 t.s z.n) _) ?_;intro K);positivity) (by(exact le_of_lt (ddZ z.toSettings).left))) h.le
 apply le_trans _ (show t.YB/n*t.s.I.ell<=t.YB/n by
  exact mul_le_of_le_one_right j t.s.ell_lt.le)
 apply dau _ t.s.ell_pos.le;rw[sub_le_iff_le_add,<-min_add_add_left];apply min_le_min (by simpa using j)
 rw[YB,div_right_comm _ (z.n:qt),<-add_div,<-max_add_add_left]
 exact daA
  (max_le_max (r.trans_eq (dcJ ..))<|dbm<|qd (by(refine(w5 (w0 t.s z.n) _) ?_;intro _);positivity) h.le)
  (by(exact le_of_lt (ddZ z.toSettings).left))
variable[Pages z]
omit [Pages z]in
lemma NU(a:Stencil):lL (λi=>(z.B*z.unit)*z.G.res (t.out a i).mu*t.weight a i):=vD λT _ i=> (Scale.legal_mul.map<|(Scale.legal_mul.map<|wR (z.B*z.unit)).app<|(t.aj a).map i).app<|(t.legal_weight a).map i
lemma width[wc z.G (p.low hn).I][wc z.G (p.high hn).I](s:z.G.Mod n)(u:Thin z):t.vol (p.high hn)-t.vol (p.low hn)≤ (z.B*z.unit)*(z.G.res t.YB/z.G.res n):=by
 rw[t.sk _ u,t.sk _ u];refine le_trans (ddR (t.NU<|p.high hn)<|t.NU<|p.low hn).ge ?_;let c:=(z.B*z.unit)*(z.G.res t.YB/z.G.res n)
 have e:va (λi=>c*t.weight (p.high hn) i)=c:=by
   rw[dcy c<|t.legal_weight _,t.weight_sum,dbH]
 refine le_trans (dbZ ?_ (vD λT _ i=>(Scale.legal_mul.map<|wR c).app<|(t.legal_weight<|p.high hn).map i) ?_) e.le
 · exact vD λ _ _ i=>(Scale.legal_sub.map<|(t.NU<|p.high hn).map i).app
    ((t.NU<|p.low hn).map i)
 · intro i
   rw[show t.weight (p.low hn) i=t.weight (p.high hn) i from rfl,<-sub_mul,<-mul_sub];apply dau _ (t.weight_nonneg ..)
   apply dae _
    (vj (by unfold Params.B;(exact Scale.res_weak_pos z.G z.gaps.2.2.1.le)) z.unit_nonneg)
   have g:z.Live (t.out (p.high hn) i):=t.QF _;have f:z.Live (t.out (p.low hn) i):=t.QF _;have k:(1:(fixed ℝ))≤n:=by (have l:=hn;revert l;refine(w5 (ad start n) _) ?_;rintro ⟨_,n⟩ hn);exact_mod_cast hn
   have aux{x y c:qt} (hx:z.G.Mod x) (hy:z.G.Mod y) (hc:z.G.Mod c)
     (h:x-y<=c/n):z.G.res x-z.G.res y<=z.G.res c/z.G.res n:=by
    have j:¬ z.G.Tiny n:=λr=>r<|q4 q3 k;rw[<-Scale.res_sub hx hy,<-Scale.res_div hc s j];exact(dbD (hx.sub hy)<|hc.div_nz j).mpr (vz h)
   exact aux (g.mu.2.mono<|uc z.toParams) (f.mu.2.mono<|uc z.toParams) t.qZn<|t.qX8 p hn i
private lemma big{G:sC}(x:G.R):∃n:qw,0<n/\G.Mod n/\x<=G.res n:=by
 obtain⟨n,h,l,u⟩:∃n:qw,0<n/\x.val<=n/\(n:qt)<=max x.val 1+1:=by
  generalize x.val=y
  (refine(w5 (ad pS y) _) ?_;rintro⟨_,y⟩)
  exact⟨_,Nat.ceil_pos.mpr<|lt_max_of_lt_right daS,le_trans (q8 ..)<|Nat.le_ceil<|max y 1,(Nat.ceil_lt_add_one<|le_max_of_le_right q3).le⟩
 have mod:G.Mod n:=((x.mod.max G.mod_one).add G.mod_one).by_upper (daK _) u;exact⟨n,h,mod,by simpa only[deh]using Scale.res_compare x.mod mod l⟩
lemma fine(q:Thin z){ε:z.G.R}(h:0<ε):∃a b:Stencil,∃ _:wc z.G a.I,∃ _:wc z.G b.I,(∀k,a.depth k<=p.target k)/\(∀k,p.target k<=b.depth k)∧ t.vol b-t.vol a<=ε:=by obtain⟨k,g,l,v⟩:=big (z.B*z.unit*z.G.res t.YB/ε);have s:(1:qt)<=k:=(by(revert g;refine(w5 (ad pS k) _) ?_;rintro⟨_,k⟩ g);exact_mod_cast g);have j:0<z.G.res k:=(by(apply lt_of_lt_of_le daS;rw[<-dc7];exact Scale.res_compare z.G.mod_one l s));have r:wc z.G (p.low g).I:=dbz l;have u:wc z.G (p.high g).I:=dbz l;refine⟨_,_,r,u,p.below g,p.above g,(t.width p g l q).trans ?_⟩;rwa[<-mul_div_assoc,dbb j,vs ε,<-dbb h]
end
def FR:Prop:=∀(p:Profile t.span) (a b:Stencil) [wc z.G a.I] [wc z.G b.I],(∀k,a.depth k<=p.target k)->(∀k,p.target k<=b.depth k) → t.fee a<=t.cost b
lemma zNu{z:Plates plain}[Pages z](v:Thin z)(h:∀ [HIdx z.L] (t:Deck z),t.FR):Wear z:=by
 intro _ t g M piv lo hi V W sw;obtain⟨p,q⟩:=Profile.zC5 t.index lo hi sw.slope sw.bound;apply le_of_forall_pos_le_add;intro u e;obtain⟨a,b,l,r,j,s,w⟩:=t.fine p v e
 exact(t.zzJ a b (λk=>(j k).trans<|s k) (h t p a b j s) piv sw (λi=>(j _).trans (q i).2) λi=>(q i).1.trans<|s _).trans
   (qa vF w)
abbrev path(a:Stencil)(i:a.I):=z.vertical t.p (z.front<|zMask<|t.tile a i) * (z.vertical t.p (z.front t.B)*(t.clear*z.atPrime t.p t.back))
open NSA.Transfer.Prog in
lemma legal_path(a):lL (t.path a):=by
 have m:lL (λc:Pas.Swatch z.L=>zMask c):=vD λT _ i=>YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (v2 qQ T)<|v2 z.L T)<|v2 (idxDec (I:=z.L)) T) i;have q:lL z.JQ:=vD λT _ i=>YY3 _ _ _<|YY2 _ _ (YY2 _ _ (v2 qQ T)<|v2 z.L T) i;have u:lL z.fromInt:=vD λT _ i=>YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (v2 qQ T)<|v2 z.L T)<|v2 z.k T) i;have v:lL z.vert:=vD λT _ i=>YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (v2 qQ T)<|v2 z.k.Gal T)<|v2 z.mat T) i;have w:lL (z.atPrime t.p):=vD λT _ i=>YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (v2 qQ T)<|v2 (z.k.fin t.p) T)<|v2 z.branch T) i;let M:=z.vertical t.p (z.front t.B)*(t.clear*z.atPrime t.p t.back)
 have R:lL (λx:z.localMat t.p=>x*M):=vD λT _ i=>YY3 _ _ _
  (plot_assumeProof _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (YY2 _ _ (YY2 _ _ (YY2 _ _ (v2 qQ T)<|v2 z.k T)<|v2 (z.k.fin t.p) T)<|v2 z.k.Gal T)<|v2 z.L T) i)<|v2 M T)
 exact vD λ _ _ i=>R.map<|w.map<|v.map<|u.map<|q.map<|m.map<|(t.legal_tile a).map i
variable[Pages z]
lemma sR(a)(i):z.Flies t.s t.p .canon .canon (t.path a i):=z.flies_mul (t.flies ..)<|z.flies_mul (t.flies ..)<|z.flies_mul (t.eE vF)<|z.flies_from_sub (t.fA ..)<|t.fE _
lemma MT(a)[wc z.G a.I]:t.fee a=z.fluency t.s t.p (t.out a) (t.path a):=by
 rw[fee,t.RE]
 have e:t.row a (t.gated t.s)= λi=>z.rayCanon t.s t.p (t.out a i) (t.path a i):=by
  funext i;unfold row gated tilt hw Plates.brY change;have h:=z.flies_from_sub (t.fA t.s t.negative)<|t.fE _;have k:=z.flies_mul (t.eE vF) h
  rw[z.fly_changeY t.live t.has z.qq z.qp z.qp (t.fA ..)<|t.fE _,<-z.fly_mul t.live t.has z.qq z.qp z.qq (t.eE vF) h,<-z.fly_mul t.live t.has z.qq z.qq z.qq (t.flies ..) k,<-z.fly_mul t.live t.has z.qq z.qq z.qq (t.flies ..) (z.flies_mul (t.flies ..) k)];rfl
 rw[e];rfl
end Deck
namespace Split
variable{z:Plates true}[Rooted z][HIdx z.L]{r:Rolling z}{b:Span z}
local instance (r:Rolling z) (b:Span z):HIdx (r.trial b).L:=inferInstanceAs<|HIdx z.L
variable(t:Deck (r.trial b).toPlates)
def side(c:Span z):Deck (r.trial c).toPlates:={ t with }
def root:Deck z:={t with
 charge:=by
  have h:z.sharp<=(r.trial b).sharp:=(by rw[Rooted.sharp];exact(r.trial b).sharp_ge)
  have g:=t.charge;change(Much z.sharp.v ((r.trial b).fare t.p _) 1)
  exact Much.shrink g h}
variable(a:Stencil)[wc z.G a.I]
local instance (r:Rolling z) (b:Span z) (I:NSA.Obj.{0}) [wc z.G I]:(r.trial b).G.Small I:=inferInstanceAs<|wc z.G I
omit [HIdx z.L]in
lemma thin(h:Thin z)(r:Rolling z)(c:Span z):Thin (r.trial c).toPlates:=⟨h.mod,h.test⟩
abbrev tri(G:sC)(x y z:G.R):=x+y+z
lemma cost_split(h:Thin z)(c d:Span z)(j:z.unit=b.amount+c.amount+d.amount):tri z.G (t.cost a) ((side t c).cost a) ((side t d).cost a)= (root t).cost a:=by rw[t.JS _ (thin h ..),(side t c).JS _ (thin h ..),(side t d).JS _ (thin h ..),(root t).JS _ h,j,deL,deL];rfl
lemma qAh(j:r.SoundScan):∃c d:Span z,z.unit=b.amount+c.amount+d.amount ∧ tri z.G (t.fee a) ((side t c).fee a) ((side t d).fee a)<=(root t).fee a:=by
 obtain⟨c,d,h,k⟩:=j b;refine⟨c,d,h,?_⟩;rw[t.MT,(side t c).MT,(side t d).MT,(root t).MT]
 exact k t.s t.live t.live t.p t.has a.I ((root t).out a) ((root t).path a)
  ((root t).legal_out a) ((root t).legal_path a) (λi=>t.cut_le _) ((root t).sR _)
  (λe=>(side t e).sR _)
private lemma peel{G:sC}{P Q x y z l m n ε:G.R}(u:tri G x y z<=P)(v:tri G l m n=Q)(h:m<=y)(k:n<=z)(w:P-Q<=ε):x<=l+ε:=by unfold tri at *;linarith
lemma bridge(q:Gauges z)(x:Thin z)(y:r.SoundScan)(l u:Stencil)[wc z.G l.I][wc z.G u.I](p:Profile t.span)(g:∀k,l.depth k<=p.target k)(f:∀k,p.target k<=u.depth k){ε:(r.trial b).G.R}(w:(root t).vol u-(root t).vol l<=ε):t.fee u<=t.cost l+ε:=by
 obtain⟨c,d,h,k⟩:=qAh t u y
 have s (e:Span z):(side t e).cost l<=(side t e).fee u:=((side t e).Ln l (λi=>(g i).trans<|f i) _).trans<|(side t e).qAd u
 exact peel (G:=z.G) k (cost_split t l x c d h) (s c) (s d)
  (((root t).qE4 q l u λi j=>(g i).trans<|(p.slope i j).trans (by have v:=f j;(revert v;refine(w5 (ad (ad (ad (ad (ad start p.target) j) u.time) u.bucket) i) _) ?_;rintro _ v);omega)).trans w)
lemma balance(v:Gauges z)(q:Thin z)(x:r.SoundScan):t.FR:=by
 intro p l u _ _ below above;apply le_of_forall_pos_le_add;intro s h;obtain⟨m,n,_,_,k,j,w⟩:=(root t).fine p q h
 exact(t.Ln l (λi=>(below i).trans<|j i) _).trans
  ((bridge t v q x m n p k j w).trans<|qa (t.Ln m (λi=>(k i).trans<|above i) _) vF)
end Split
end
open NSA Growth HX Pas EllipticRank Low
lemma Deck.rA{h:Bool}{z:Plates h}[HIdx z.L](d:Deck z)(a:Stencil)(f:d.Can.End):lL (d.row a f):=(d.ww a).app<|legal_all f
namespace rv
variable{z:Plates false}{s:Scope z.toParams}{b:KitParts s.drop}[HIdx z.L]
local instance (s:Scope z.toParams) (b:KitParts s.drop):HIdx b.out.L:=inferInstanceAs<|HIdx z.L
variable(t:Deck b.out)
def up:Deck z:={ t with }
variable(F:Render z s b)(a:Stencil)[wc z.G a.I][b.out.G.Small a.I]
lemma cost:F.tune.Span ((up t).cost a) (t.cost a):=by
 rw[Deck.cost,Deck.cost,(up t).RE,t.RE];let:s.L.Small a.I:=inferInstanceAs<|b.out.G.Small a.I
 refine Portal.Qj (a:=F.Y t.s t.p .canon)
  (b:=λi=>F.Y (t.out a i) t.p .canon) (λi=>?_)
  ((up t).r8 a) (t.r8 a)
  ((up t).rA a<|(up t).walk t.s) (t.rA a<|t.walk t.s)
 exact(F.resY _ _ _ _).comp ((F.fly _ _ _ _ _).comp<|F.fly _ _ _ _ _)
lemma fee:F.tune.Span ((up t).fee a) (t.fee a):=by
 rw[Deck.fee,Deck.fee,(up t).RE,t.RE];let:s.L.Small a.I:=inferInstanceAs<|b.out.G.Small a.I
 refine Portal.Qj (a:=F.Y t.s t.p .canon)
  (b:=λi=>F.Y (t.out a i) t.p .canon) (λi=>?_)
  ((up t).r8 a) (t.r8 a)
  ((up t).rA a<|(up t).gated t.s) (t.rA a<|t.gated t.s)
 exact(F.resY _ _ _ _).comp
  ((F.fly _ _ _ _ _).comp<|(F.fly _ _ _ _ _).comp<|(F.fly _ _ _ _ _).comp<|(F.fly _ _ _ _ _).comp<|F.fly _ _ _ _ _)
include F in
lemma balance(h:(up t).FR):t.FR:=by intro p lo hi i j below above;have k:wc z.G lo.I:=i.mono s.le;have l:wc z.G hi.I:=j.mono s.le;exact(fee t F lo).le (cost t F hi) (h p lo hi below above)
end rv
lemma wear{y:Trial true}(h:History y):Wear y.toPlates:=by obtain⟨z,w,r,u,s,b,F,p,rfl,q,k,v,j⟩:=h;refine Deck.zNu (z:=b.out) ⟨v,j⟩ ?_;intro l t;let:HIdx z.L:=l;let:HIdx (r.trial u).L:=l;apply rv.balance _ F;exact Split.balance _ q ⟨v.mono s.le,j⟩ k
end RankCircuits.Square.ws
end OAI.NumberTheory
end
