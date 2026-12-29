import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F009
section
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB119
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA Growth ScaleSeq Square
open Growth.Grow renaming of_abs_le→ ga9,trans_much→ gt9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open Lift renaming plot_map₂→lp2
open NSA.Transfer.Prog renaming models_push→mpu
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→ Gm,AlmostLE→ Gl,AlmostEq→ Geq9
namespace EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.ANG.Mask.Flight
section
open DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex
namespace Mask
variable {t:Theater}{A:t.Item}
abbrev space(t:Theater):=t.spaceAt zero_lt_one zero_lt_one
structure Flight (t:Theater) where
 Y:Sec t
 Z:Sec t
 rect: ∃c w,Z.carrier=rect c w
 lower:t.eps^100≤Z.mass
 good:Huge.Good t.toDial Y Z
abbrev len(t:Theater):=Huge.l t.toDial
abbrev Src(t:Theater):=Huge.source t.toDial
def a(t:Theater):=(1-t.s^20)*t.eps^6
def b(t:Theater):=(1+t.s^20)*t.eps^6
def claim(t:Theater):=(1-t.s^10)*len t*(Src t).mass*Real.log 2
lemma lim(t:Theater):(t.k:ℝ)≤t.s⁻¹^2:=by
 have l:1/2≤Real.log 2:=by have u:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num); rw[Real.log_inv] at u; linarith
 have u:=(mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) t.k)).trans (width t)
 have v:2*t.s⁻¹≤t.s⁻¹^2:=by simpa using t.b38 (by decide:1<2) (by norm_num:(2:ℝ)≤1000000)
 linarith only [u,v]
lemma small(t:Theater):(Nat.card t.Lane:ℝ)*t.k≤t.eps⁻¹^100:=by
 apply (mul_le_mul (lanes t) (lim t) (Nat.cast_nonneg _) (sq_nonneg _)).trans
 rw[←sq]
 exact (pow_le_pow_left₀ (sq_nonneg _) t.b29 2).trans (pow_le_pow_right₀ t.b26 (by decide))
lemma a_pos(t:Theater):0<a t:=by
 exact mul_pos (sub_pos.mpr (t.b31 (by decide))) (pow_pos t.eps_pos _)
lemma a_le(t:Theater):a t≤b t:=by
 unfold a b
 gcongr
 linarith only [show 0≤t.s^20 by positivity]
lemma b_le(t:Theater):b t≤t.eps:=by
 apply (mul_le_mul_of_nonneg_right (show 1+t.s^20≤2 by linarith only [t.b30 (by decide:1≤20)]) (pow_pos t.eps_pos 6).le).trans
 simpa using t.b19 (by decide:1<6) (by norm_num:(2:ℝ)≤1000000)
lemma gap(t:Theater):(b t-a t)*(2*t.k)≤t.s^10:=by
 have u:=(sub_le_self (b t) (a_pos t).le).trans (b_le t)
 have w:=mul_le_mul u (mul_le_mul_of_nonneg_left (lim t) (by norm_num:(0:ℝ)≤2)) (by positivity) t.eps_pos.le
 apply w.trans
 rw[mul_left_comm,←mul_assoc,inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos t.s_pos _),←pow_add]
 exact t.b37 (by decide) (by norm_num)
namespace Flight
variable (F:Flight t)
open Drum
abbrev problem:=Huge.problem t.toDial F.Y F.Z
lemma ready:Drum.Ready F.problem t.k (a t) (b t) (t.eps⁻¹^100) (claim t) where
 cert:= .inl F.good.act
 range:=F.good.range
 a_pos:=a_pos _
 a_le:=a_le _
 b_le:=by exact (b_le t).trans (t.b21.trans (t.s_small.trans (by norm_num)))
 narrow:=by exact (gap t).trans (t.b31 (by decide)).le
 k_pos:=NeZero.pos _
lemma grazes:Grazes (Src t) F.Y F.Z t.eps:=by
 let x:Fin (len t):=0
 let z:Fin (Huge.m t.toDial F.Z):=0
 exact grazes_slice fun p m q n k e=>(F.ready.range x (z,x) z rfl p m q n k e).2.trans (b_le _)
lemma fee(r:Shard):((xCap (space t) F.problem r.label t.Lane t.k -
       val (space t) r.label t.Lane t.k (a t) (b t) (claim t)) +
       3*(2*b t*xCap (space t) F.problem r.label t.Lane t.k))≤
     t.s^5*(Nat.card r.label*len t):=by
 let X:=xCap (space t) F.problem r.label t.Lane t.k
 let g:=(b t-a t)*(2*t.k)
 have xeq:X=Nat.card r.label*Nat.card t.Lane*(t.k*Real.log 2)
     * (len t*(Src t).mass):=by
   have e:(∑ᶠ x,(F.problem.sx x).mass)=len t*(Src t).mass:=by
     change (∑ᶠ _:Fin (len t),(Src t).mass)=_
     rw[FSum.const,Nat.card_fin]
   unfold X xCap
   rw[e,show (space t).D/(space t).Z=1 by change (1:ℝ)/1=1; norm_num]
   ring
 have xnn:0≤X:=by rw[xeq]; have:=(Src t).mass_pos; positivity
 have eq:val (space t) r.label t.Lane t.k (a t) (b t) (claim t)= (1-g)*(1-t.s^10)*X:=by
   rw[xeq]
   unfold g val claim
   rw[show (space t).D/(space t).Z=1 by change (1:ℝ)/1=1; norm_num]
   ring
 rw[eq]
 change X-_+3*(2*b t*X)≤_
 calc
   _=(g+(1-g)*(t.s^10)+6*b t)*X:=by ring
   _≤t.s^9*X:=mul_le_mul_of_nonneg_right (by
       have gnn:0≤g:=mul_nonneg (sub_nonneg.mpr (a_le t)) (by positivity)
       have k:=(b_le t).trans (t.b20 (by decide:10≤1000000))
       linarith only [k,show g≤t.s^10 from gap t,mul_nonneg gnn (pow_pos t.s_pos 10).le,t.b34 (by decide:9<10) (by norm_num:(8:ℝ)≤1000000)]) xnn
   _≤_:=by
     rw[xeq]
     have hs:=t.s_pos
     have a:=mul_le_mul (lanes t) (width t) (by positivity) (sq_nonneg _)
     have h:=mul_le_mul a (Src t).mass_le (Src t).mass_pos.le (by positivity)
     have b:=mul_le_mul_of_nonneg_left h (pow_pos hs 9).le
     have e:t.s^9*(t.s⁻¹^2*t.s⁻¹*1)≤t.s^5:=by
       rw[mul_one,←pow_succ]
       exact t.b32 (by decide)
     have v:=mul_le_mul_of_nonneg_left (b.trans e) (show (0:ℝ)≤Nat.card r.label*(len t:ℝ) by positivity)
     linarith only [v]
end Flight
end Mask
end
end EllipticRank.ANG
namespace EllipticRank.Desk
-- OAI.NumberTheory.EllipticRank.Desk.Redeem
section
open HX Casting
namespace Roost
open FQ
variable (z:Roost){x y:(fixed Real)}{s:Slot}
open Flux
open Low XTR
namespace Hit
variable {z}{p:Concert} [Rooted z.M] (d:z.Hit p)
variable {r:Rolling z.M}{h:r.Sound}(o:Outcome (d.file h))
lemma low_dim:(o.b.out.V 1).dim=1:=by
 have:=o.pages
 rw[o.b.out.dim_V_mass ⟨zero_le_one,Scale.mod_one _⟩,Scale.res_one,o.render.one,mul_one]
abbrev cut(i:d.t.N):=o.b.out.restrict (o.menu i) 1
set_option synthInstance.maxSize 2048 in
lemma legal_cut:Legal (d.cut o):=by
 exact legal_fun fun J _ h=>Plot.app (o.b.out.legal_restrict.map (o.legal_menu.map h)) (legal_auto (1:fixed Real) J)
lemma matches_cut(i:d.t.N):(o.render.V 1).Matches (d.seat (d.t.emit d.x i)) (d.cut o i):=
 o.menu_matches i 1
private lemma b90{H G L:Scale}{x y:H.R}{a b:G.R}{c:L.R}
  {t:Tune G L}(h:Carry x a)(g:Carry y b)(q:t.unit=b)
  (v:t.Span a c):Carry (x/y) c:=by
 subst b
 exact Carry.transit t.le (Carry.div h g t.pos.ne') v
set_option maxHeartbeats 55000 in
private lemma trial9{M:Plates true} [Rooted M] (r:Rolling M)(b:Span M)
 {H:Scale}{y:H.R}(g:Carry y b.amount):
 Carry y (r.trial b).unit:=g
set_option maxHeartbeats 55000 in
lemma ratio{U:d.room.obj.Sub} {u}
  (e:(o.render.V 1).Matches (d.seat U) u):
  Carry (U.dim/d.room.obj.dim) u.dim:=
 b90 (t:=o.render.tune) (d.seat_dim U) (trial9 r d.b d.amountCarry)
  o.render.unit e.dim
private lemma flip{v x y:fixed ℝ}(h:AlmostEq v x y):AlmostEq v y x:=AlmostEq.symm h
lemma forwards:Forwards (d.t.emit d.x) (d.cut o) where
 bot {i} e:=(d.matches_cut o i).eq (o.render.V 1).bot (by rw[e,d.seat_bot]; rfl)
 top {i} e:=(d.matches_cut o i).eq (o.render.V 1).top (by rw[e,d.seat_top]; rfl)
 mono e:=(d.matches_cut o _).le (d.matches_cut o _) (d.seat_mono e)
 dim i j:=by
  rw[d.low_dim,div_one]
  apply flip
  refine d.ratio o ?_
  rw[d.seat_inf]
  exact (d.matches_cut o i).inf (d.matches_cut o j)
private lemma net9{M:Plates true} [Rooted M] {q:QuoteSheet}
 (b:Span M)(s:Scope b.sheets.toParams)(k:KitParts s.drop)
 (g:M.Net q):k.out.Net q:=g
set_option maxHeartbeats 80000 in
private lemma price9{M:Plates true} [Rooted M] (b:Span M)
  (s:Scope b.sheets.toParams)(k:KitParts s.drop)(pg:Pages k.out)
  (one:k.out.unit=1)(e:s.L=SlackS 600000000)
  (q:QuoteSheet)(n:M.Net q)(m:MeshSale k.out q):PricePage k.out:=
 haveI:=pg
 k.out.upgrade e rfl rfl one q (net9 b s k n) m
set_option maxHeartbeats 80000 in
lemma price:PricePage o.b.out:=price9 d.b d.scope o.b o.pages o.render.one rfl z.sheet z.net
  (o.meshSale _ (d.meshSale h) rfl)
variable (ok: ∀p,Anchorage (o.factory p))
abbrev dock:Dock z.finish:= ⟨⟨o.b.engine,o.b.paper,o.b.ink⟩,o.pages,o.render.one,o.discount,d.price o,ok _,o.grid⟩
lemma album:Nonempty (Album (d.dock o ok).station p):=by
 obtain⟨b,s,hs,e⟩:=d.reads d.x d.legal d.size d.cheap (d.cut o) (d.legal_cut o)
  (d.low_dim o) (d.forwards o)
 refine⟨⟨b,fun v l a=>o.menu (s v l a),?_,fun _ _ _=>o.good _ (d.good_menu h _),e⟩⟩
 exact legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ t _ k=>
  o.legal_menu.map (Plot.app (Plot.app (hs.map ((x.reindex r).reindex t)) (y.reindex t)) k)
lemma history(scan:r.SoundScan)(g:Gauges z.M):History (d.dock o ok).station.toTrial:=
 ⟨z.M,inferInstance,r,d.b,d.scope,o.b,o.render,o.pages,rfl,g,scan,z.lane_bound,z.sound.test_L⟩
include d in
lemma redeemed(lux:Luxury)(h:r.Sound)(scan:r.SoundScan)(g:Gauges z.M):
  ∃a:Dock z.finish,Nonempty (Album a.station p)∧History a.station.toTrial:=by
 have pocket:d.scope.L.Pocket:=(inferInstanceAs Igneous.Camp.main.G.Pocket)
 obtain⟨b,k⟩:=lux (d.file h) pocket
 exact⟨d.dock b k,d.album b k,d.history b k scan g⟩
end Hit
end Roost
end
end EllipticRank.Desk
namespace EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.ANG.Mask.Takeoff
section
open DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex
namespace Mask
variable {t:Theater}{A:t.Item}
namespace Flight
variable (F:Flight t)
open Drum
open LEX LEX.Env LEX.Env.Trace
variable {r:Shard}{P:Source A r}
abbrev crate(P:Source A r):=piSt (fun _:Fin (len t)=>Kit.st P.desk)
abbrev tray(P:Source A r):(space t).lex.Seat (crate P):=⟨0⟩
abbrev tank(r:Shard):(space t).lex.Seat (fuel (space t) F.problem r.label):=⟨1⟩
variable (P)
abbrev letter(i:r.label)(x:Fin (len t))(u:(space t).Ω):=P.x ((tray P).sym u x) i
def f:(space t).Ω→X F.problem r.label t.Lane t.k:=fun u i a x=>letter P i x u a
abbrev trace0:=start {(tray P).root}
abbrev τ:=(trace0 P).enlarge {(F.tank r).root}
abbrev test:=Env.tap (tray P).sym+Env.tap (F.tank r).sym
lemma apart:(F.tank r).root≠(tray P).root:=fun e=>Nat.noConfusion (congrArg Root.index e)
lemma new:(F.tank r).root ∉ (trace0 P).roots:=by simpa using F.apart P
lemma good_test:(F.τ P).Good (F.test P):=(F.tank r).add_good ((tray P).good 0) (F.new P) 0
lemma left:(F.τ P).Live (F.test P) (tray P).sym:= .le Flow.Test.fst_le
lemma right:(F.τ P).Live (F.test P) (F.tank r).sym:= .le Flow.Test.snd_le
lemma typed:XTyped (F.f P):=fun i a x=>((hue_pi _ (fun _:Fin (len t)=>Kit.st P.desk) x _).mpr (P.hue i a)).seat (tray P)
lemma clear [WAPI] (h:t.House)(i:r.label)(x:Fin (len t)):Clear (Src t) A.sku 0 (Real.exp 0) (letter P i x):=by
 let z (_:Fin (len t)):=Kit.st P.desk
 have c:=(P.costume i).carry _ (carry_pi h.estate.traffic z x)
 refine Clear.seat h.estate.traffic (tray P) ((hue_pi _ z x (fun u=>P.x u i)).mpr ?_) c.lit c.fits
 have rec' (u):=recover (by unfold room; positivity) ((P.costume i).fit.1 u)
 refine Hue.pi fun j=>(P.hue i j).by_eq fun u v e=> ?_
 calc
   _=_:=(rec' u j).symm
   _=_:=(congrArg ZMod.valMinAbs e).trans (rec' v j)
lemma ht:(∑ root∈(F.τ P).roots,root.ht)≤len t*P.desk.ht:=by
 simp only[τ,trace0,start_enlarge]
 rw[Finset.union_comm,Finset.singleton_union]
 change (∑ root∈({(F.tank r).root,(tray P).root}:Finset _),root.ht)≤_
 rw[Finset.sum_insert (Finset.mem_singleton.not.mpr (F.apart P)),Finset.sum_singleton,(tray P).ht,(F.tank r).ht,Env.ht,Env.ht,(fuel_open (space t) F.problem r.label).height,zero_div,zero_add]
 change _/(1:ℝ)≤_
 rw[div_one]
 have k:=Reel.ht_pi (fun _:Fin (len t)=>(Kit.st P.desk).ready)
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k
 rw[Kit.ht_eq P.desk]
 exact k
lemma live_f:(trace0 P).Live (Env.tap (tray P).sym) (F.f P):=Live.map (f:=(tray P).sym) .refl fun u i a x=>(P.x (u x) i a:t.R)
lemma input:len t*P.desk.e≤ (trace0 P).H (Env.tap (tray P).sym) (F.f P):=by
 have j (u v) (e:F.f P u=F.f P v):(tray P).sym u=(tray P).sym v:=by
  funext x
  apply P.inj
  funext i a
  exact congrFun (congrFun (congrFun e i) a) x
 apply le_trans _ (((tray P).good 0).H_mono (F.live_f P) j)
 rw[H_self,Env.rate]
 have e:=Reel.H_tuple (fun _:Fin (len t)=>(Kit.st P.desk).ready.roll) (fun _=>id)
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
 change _≤_*((1:ℝ)/1)
 rw[div_one,mul_one]
 rw[Kit.e_eq P.desk]
 exact e.ge
abbrev out0:=output F.problem (F.f P) (F.tank r).sym
abbrev m:=Huge.m t.toDial F.Z
abbrev shards(r:Shard):Shard:= {label:=r.label × Fin F.m}
def out(u)(j:(F.shards r).label) (i):=F.out0 P u j.1 i j.2
lemma live_out:(F.τ P).Live (F.test P) (F.out P):=(output_live (F.typed P) (fuel_typed _) ((F.live_f P).enlarge_left _ _) (F.right P)).map
  fun g (j:(F.shards r).label) i=>g j.1 i j.2
lemma transfer [WAPI] (h:t.House):len t*P.desk.e≤ (F.τ P).H (F.test P) (F.out P) +
   t.s^5*(Nat.card r.label*len t):=by
 apply (F.input P).trans
 apply (liftH (h.spirit _ _) F.ready (small t) (F.tank r) (F.typed P) ((tray P).good 0)
  (F.live_f P) (F.new P)).trans
 refine add_le_add ((F.good_test P).H_mono (F.live_out P) fun _ _ e=> ?_) (F.fee r)
 funext i a z
 exact congrFun (congrFun e (i,z)) a
end Flight
end Mask
end
end EllipticRank.ANG
namespace EllipticRank.Desk
-- OAI.NumberTheory.EllipticRank.Desk.Finale
section
open HX Casting
open RankCircuits.XTR
def RebaseDone:=
 ∀(z:Plates true) [Rooted z],∃r:Rolling z,r.Sound∧r.SoundScan
variable (flux:Flux.Theorem)(music:SheetMusic)(lux:Luxury)(roll:RebaseDone)
include flux music lux roll
theorem at_roost(z:Roost)(h:z.piece.Premiere)(g:Gauges z.M)(p:Concert):
  ∃d:Dock z.finish,Nonempty (Album d.station p)∧History d.station.toTrial:=by
 have:Rooted z.M:=z.ready.watered.rooted
 obtain⟨u⟩:=z.setup h
 obtain⟨d⟩:=z.hit music (flux.2 _ _ z.valid_ask u) p
 obtain⟨_,sound,scan⟩:=roll z.M
 exact d.redeemed lux sound scan g
theorem at_playhouse(z:Playhouse)(b:Showpiece z)
  (h:b.Premiere)(g:Gauges (b.plates .mid .big))(p:Concert):
  ∃d:Dock z.finish,Nonempty (Album d.station p)∧History d.station.toTrial:=by
 obtain⟨t,k⟩:=h.souvenirs
 exact at_roost flux music lux roll ⟨z,b,h.toReady,t,k⟩ h g p
theorem arranges(raw:Delivered):Arranges:=by
 obtain⟨k,big,give⟩:=raw
 refine⟨k,big,fun z e p=> ?_⟩
 have bound:10^12≤z.K0:=by rw[e,←std_ofNat,←std_pow,std_le]; exact big
 obtain⟨y,b,u,h,g⟩:=give (z.stage bound) e (by
  obtain⟨j,a,t⟩:=er9 z.k
  have u:=Transfer.Prog.models_push Unit (fun _=>StationField) (fixed _) _ _ _ _ Transfer.Prog.models_empty t
  have i:=Igneous.field_i z.E
  let F:(Σ _:Unit,StationField)→Prop:=by rintro⟨_,k⟩; exact∃i:k.K,i^2= -1
  have r:=Transfer.Prog.tr_readProp _ F _ _ u
  have v:=r.mp i
  exact (rep_truth (mHR t (fun k=>∃i:k.K,i^2= -1))).mpr v)
 rw[←z.finish_stage bound,←u]
 exact at_playhouse flux music lux roll y b h g p
end
end EllipticRank.Desk
namespace EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.ANG.Mask.Trail
section
open DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex
namespace Mask
variable {t:Theater}{A:t.Item}
open Real
lemma side(t:Theater):len t*(exp 0*exp (t.N/2))≤exp (room t):=by
 rw[Real.exp_zero,one_mul]
 have e:(0:ℝ)<len t:=by exact_mod_cast NeZero.pos _
 rw[←Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_mul e.ne' (exp_pos _).ne',Real.log_exp,Real.log_exp]
 have m:=Real.log_le_log e (Huge.l_upper _)
 rw[Real.log_mul (by positivity) (by have:=t.eps_pos; positivity),Real.log_pow] at m
 have h:log 2≤1:=by exact (Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)).trans (by norm_num)
 have q:log t.eps⁻¹≤ (t.N:ℝ):=by
   rcases le_total (log t.eps⁻¹) 1 with h|h
   · exact h.trans t.b14
   · exact (le_self_pow₀ h (by decide:(10000:ℕ)≠0)).trans t.eps_N
 have v:10000*(t.N:ℝ)≤room t:=by unfold room; linarith only [t.b17 (by decide:1<10) (by norm_num:(40000:ℝ)≤1000000)]
 linarith only [h,m,q,v,t.N_large]
lemma narrow(i):exp 0*exp (A.sku.width i)≤exp t.eps⁻¹:=by
 rw[Real.exp_zero,one_mul,Real.exp_le_exp]
 have hg:(t.I.G:ℝ)≤ (t.N:ℝ):=by
  simpa only [pow_one] using t.b12 (k:=1) (by decide)
 have hn:(t.N:ℝ)≤t.I.H:=by
  simpa only [pow_one] using t.b15 (k:=1) (by decide)
 have hw:(t.n:ℝ)*t.width≤t.I.H^2:=by
  rw[mul_comm,sq]
  exact mul_le_mul (t.width_le.trans (hg.trans hn)) t.n_H (Nat.cast_nonneg _)
   (zero_le_one.trans t.b13)
 have hs:=(pow_le_pow_right₀ t.b13 (by decide:(2:ℕ)≤10000)).trans t.H_s
 exact (A.width i).trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
  (Nat.cast_nonneg _)).trans (hw.trans (hs.trans (inv_anti₀ t.eps_pos t.b21))))
def fog(t:Theater):=len t*t.eps^100000
namespace Flight
variable (F:Flight t)
open Drum
open LEX LEX.Env LEX.Env.Trace
variable {r:Shard}{P:Source A r}
variable (P)(j:(F.shards r).label)
abbrev bit(x:Fin (len t))(u:(space t).Ω):ℤ:=((F.tank r).sym u j.1 (j.2,x)).val
abbrev strokeAt(x):=stroke F.Z (2^t.k) (letter P j.1 x) (F.bit j x)
private lemma applySum{I M N:Type} [Finite I] [AddCommMonoid N] (f:I→M→N)(x:M):(∑ᶠ i,f i) x= ∑ᶠ i,f i x:=by
 have:=Fintype.ofFinite I
 simp[finsum_eq_sum_of_fintype,Finset.sum_apply]
lemma out_eq:(fun u=>F.out P u j)= ∑ᶠ x,F.strokeAt P j x:=by
 funext u i
 unfold out out0 output Problem.slot
 rw[applySum (F.strokeAt P j),applySum (fun x=>F.strokeAt P j x u),applySum]
 apply finsum_congr
 intro x
 rw[finsum_eq_single _ (show F.problem.Y from (j.2,x)),ite_eq_left (by rfl)]
 · simp only[strokeAt,stroke,bit,Int.cast_natCast]
   rfl
 · exact fun _ h=>ite_eq_right h
lemma trail [WAPI] [PrismAPI] (h:t.House):Shaded (F.τ P) (F.test P) F.Z A.sku (cut t) (exp (room t)) (fog t)
   (fun u=>F.out P u j):=by
 have q:=Shaded.finsum (F.good_test P) (F.strokeAt P j) (fun x=>
  dye (d:=t.toDial) h.estate (F.good_test P)
   (x:=letter P j.1 x) (y:=F.bit j x)
   ((F.left P).map fun u=>P.x (u x) j.1)
   ((F.right P).map fun u=>((u j.1 (j.2,x)).val:ℤ))
   (clear P h j.1 x) (fuel_flake h.estate (F.tank r) j.1 (j.2,x))
   F.rect F.grazes (by exact (lanes t).trans t.b29) (exp_pos _).le
   (narrow (A:=A)) _)
 rw[Nat.card_fin,show (space t).D/(space t).Z=1 by change (1:ℝ)/1=1; norm_num,mul_one] at q
 rw[out_eq]
 exact q.mono (by unfold cut; linarith only [t.b37 (by decide:5<1000000) (by norm_num:(8:ℝ)≤1000000)]) (side t) le_rfl
end Flight
end Mask
end
end EllipticRank.ANG
namespace EllipticRank.Desk
-- OAI.NumberTheory.EllipticRank.Desk.Exit
section
open HX Casting
lemma rebase_done:RebaseDone:=fun z _=>⟨roll z,roll_sound z,roll_soundScan z⟩
end
end EllipticRank.Desk
namespace EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.ANG.Mask.Land
section
open DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex
namespace Mask
variable {t:Theater}{A:t.Item}
namespace Flight
variable (F:Flight t)
open Drum
open LEX LEX.Env LEX.Env.Trace
variable {r:Shard}{P:Source A r}
lemma cards(r):(Nat.card (F.shards r).label:ℝ)=Nat.card r.label*F.m:=by
 rw[Nat.card_prod,Nat.cast_mul,Nat.card_fin]
def raw(r):=t.base*(Nat.card (F.shards r).label*F.Z.mass)
lemma raw_lb(r):t.base*Nat.card r.label*len t≤F.raw r:=by
 rw[raw,cards,mul_assoc _ (F.m:ℝ),←mul_assoc]
 exact mul_le_mul_of_nonneg_left (Huge.m_lower ..) (by have:=base_ge t; positivity)
lemma raw_ub(r):F.raw r≤t.base*Nat.card r.label*((1+t.s^10)*len t):=by
 rw[raw,cards,mul_assoc _ (F.m:ℝ),←mul_assoc]
 exact mul_le_mul_of_nonneg_left (Huge.m_upper ..) (by have:=base_ge t; positivity)
lemma cost(s:CheapSource P):len t*P.desk.ht≤A.h*t.n*F.raw r:=calc
   _≤_:=mul_le_mul_of_nonneg_left s.cost (Nat.cast_nonneg _)
   _=A.h*t.n*(t.base*Nat.card r.label*len t):=by ring
   _≤_:=mul_le_mul_of_nonneg_left (F.raw_lb r) (mul_nonneg s.nn t.n_pos.le)
lemma rate [WAPI] (h:t.House)(s:CheapSource P):(A.e-slack t)*F.raw r≤
   (F.τ P).H (F.test P) (F.out P)-Nat.card (F.shards r).label*fog t:=by
 let v:=t.base*Nat.card r.label*len t
 have vn:0≤v:=by unfold v; have:=base_ge t; positivity
 have input:(A.e-t.s^10)*v≤len t*P.desk.e:=by
  apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_left s.rate (Nat.cast_nonneg (α:=ℝ) (len t)))
  unfold v; ring
 have top:A.e*F.raw r≤A.e*((1+t.s^10)*v):=mul_le_mul_of_nonneg_left ((F.raw_ub r).trans (by unfold v; exact le_of_eq (by ring))) A.e_lo
 have b:t.s^5*(Nat.card r.label*len t)≤t.s^5*v:=by
  unfold v
  rw[mul_assoc t.base]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (base_ge t)) (pow_pos t.s_pos 5).le
 have a:Nat.card (F.shards r).label*fog t≤t.s^5*v:=by
  rw[cards,fog]
  have hs:t.s≤1:=t.s_small.trans (by norm_num)
  have es:t.eps≤t.s:=t.eps_s.trans
   (pow_le_of_le_one t.s_pos.le hs (by decide))
  have fm:(F.m:ℝ)≤t.eps⁻¹^5000:=Huge.m_bdd _ _ F.lower
  exact b33 (b22 t.eps_pos es hs fm 100000 5 (by decide))
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) b
 have small:A.e*t.s^10+t.s^10+t.s^5+t.s^5≤ slack t:=by
  have p:=zero_lt_one.trans_le t.b14
  have h:=A.e_le.trans (t.b12 (by decide))
  have k:A.e*t.s^10≤t.s^5:=by
   have hh:(t.N:ℝ)*t.s≤1:=by simpa using t.b18 (by decide:1≤10000)
   linarith only [mul_le_mul_of_nonneg_right h (pow_pos t.s_pos 10).le,mul_le_mul_of_nonneg_right hh (pow_pos t.s_pos 9).le,t.b35 (by decide:5≤9)]
  unfold slack
  have w:16*(t.N:ℝ)*t.s^5≤1:=by
   have u:16*(t.N:ℝ)≤ (t.N:ℝ)^2:=by simpa using t.b17 (by decide:1<2) (by norm_num:(16:ℝ)≤1000000)
   exact (mul_le_mul u (t.b36 (by decide)) (pow_pos t.s_pos 5).le (by positivity)).trans (t.b18 (by decide))
  rw[←one_div,div_right_comm,le_div_iff₀ p]
  linarith only [w,mul_le_mul_of_nonneg_right k p.le,mul_le_mul_of_nonneg_right (t.b35 (by decide:5≤10)) p.le]
 have m:slack t*v≤ slack t*F.raw r:=mul_le_mul_of_nonneg_left (F.raw_lb r) (by unfold slack; positivity)
 linarith only [input,F.transfer P h,top,a,b,m,mul_le_mul_of_nonneg_right small vn]
lemma land [WAPI] [PrismAPI] (h:t.House)(A:t.Item):InStock A F.Z:=by
 obtain⟨r,P,s⟩:=source h A
 obtain⟨α,d,z,c,e,inj,k⟩:=mint_shaded h.estate (F.good_test P) (F.live_out P)
   (k:=fun _=>F.Z) (fun i=>F.trail P i h)
 have coat (i):Costume t.frame F.Z A.sku (room t) (cut t) (t.kit.box d)
     (fun u=>z u i):=⟨(k i).2.1,(k i).2.2⟩
 refine⟨F.shards r,⟨α,t.kit.box d,z,coat,fun i j=>
   (k i).1.by_eq (fun _ _=>congrArg (fun x:t.Lane→ℤ=>(x j:t.R))),
   recover_inj le_rfl (fun i=>(coat i).fit.1) inj⟩,?_,?_⟩
 · rw[Kit.ht_eq]
   unfold Env.ht at c
   rw[show (space t).lex.Z=1 from rfl,div_one] at c
   exact c.trans ((F.ht P).trans (F.cost s))
 · rw[Kit.e_eq]
   unfold Env.rate at e
   rw[show (space t).lex.D=1 from rfl,show (space t).lex.Z=1 from rfl,div_one,mul_one] at e
   exact (F.rate h s).trans e
end Flight
end Mask
end
end EllipticRank.ANG
end OAI.NumberTheory
end
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB120
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA HX Growth ScaleSeq Square
open ShelfModel renaming Stage→J9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→Gm,AlmostLE→Gl,AlmostEq→Geq9
namespace EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.ANG.Mask.Initial
section
open DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex
namespace Mask
variable {t:Theater}{A:t.Item}
theorem initial [WAPI] [PrismAPI] (h:t.House)(A:t.Item):A.Initial:=by
 apply pool h.estate.traffic
 intro p
 let T:Huge.Target t.toDial (site p):=Huge.targetCell _ (t.goodNode _ _)
 let F:Flight t:=⟨_,site p,⟨_,_,T.eq⟩,t.site_lower _ _,T.good⟩
 exact F.land h A
end Mask
end
end EllipticRank.ANG
namespace EllipticRank.Casting
open Gate Gems FQ
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Tide.Bullhorn
section
namespace Production.Panel
variable {P:Production}{S:P.Shape}(F:P.Panel S)
def wind:(P.Path→F.Line)→+ F.Sock.Label where
 toFun s i:=F.tape.symm (fun a=>F.record (s a) i)
 map_zero':=by funext i; apply F.tape.injective; simp; rfl
 map_add' x y:=by funext i; apply F.tape.injective; simp; rfl
lemma wind_spool(s:P.Path→F.Line) (a i):F.spool a (F.wind s i)=F.record (s a) i:=
 congrFun (F.tape.apply_symm_apply _) a
abbrev bull:Voice F.Sock where
 Band:=P.Path→F.Line
 code u a:=F.replay (fun i=>F.spool a (u i))
 cast:=F.wind
 cast_code v:=by funext i; apply F.spool_ext; intro a; rw[wind_spool,F.record_replay]
abbrev music(a:P.Path):F.bull.Band→+ F.Line:=Pi.evalAddMonoidHom _ a
lemma music_code(u a):F.music a (F.bull.code u)=F.replay (fun i=>F.spool a (u i)):=
 rfl
open Real
lemma audible{f:Flyer P.toScenery}{k:P.U}
  (cover:P.Curtained)(h:f.Print (P.item k).sku P.tix)
  (le:∀a,P.n*(f.span a-P.fold)+4≤P.n*P.dial.width):
  P.Audible (F.lot k) F.bull:=by
 let x:=F.lot k
 let t:=x.prod x
 intro u v e
 funext a
 let w:=P.n*(f.span a-P.fold)
 have r:2*exp (max w w+1)< (2:ℝ)^P.dial.k:=by
  rw[←log_lt_log_iff (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp,log_pow,max_self]
  have b:=le a
  rw[Dial.width,mul_div_cancel₀ _ (show (P.n:ℝ)≠0 from P.stage.n_pos.ne')] at b
  unfold w; linarith only [b,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
 have box (s):F.Box (max w w+1) (P.diffSong F.bull (P.call t s) a):=by
  rw[diffSong,sub_eq_add_neg]
  exact ((F.released_blend (Projects.fst x x) h cover a).range s).add
   ((F.released_blend (Projects.snd x x) h cover a).range s).neg
 apply(box u).eq_of_record (box v) r
 funext i
 simpa only [hear,delta,LinearMap.sub_apply,diffSong,
  bull,Pi.sub_apply,map_sub,F.record_replay] using!
  congrArg (F.spool a) (congrFun e i)
end Production.Panel
namespace Run
variable (z:Run)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter Bench
private lemma hr120{j:J9}{a:Sample→Production}
   {R:z.feed.sig.Wire}{u:∀i,(a i).Shape}(h:Rep j z.p a)(k:Rep j R.val u):
   Rep j (z.Horn R) (fun i=>FQ.Voice (u i)):=by
 have f:Rep j z.feed.f (fun i=>(a i).frame):=mHR h (fun P=>P.frame)
 apply tyT
 · exact pu9 (pu9 models_empty f) k
 · rfl
private lemma hB120:z.Horn z.Sock=mapH (pnT z) (fun t=>FQ.Voice t.2.Sock):=by
 obtain⟨j,a,h⟩:=er9 (pnT z)
 obtain⟨p,_,r⟩:=boR h
 exact pi9 ((z.hr120 p r).trans (mHR h (fun t=>FQ.Voice t.2.Sock)).symm)
def bull:z.Horn z.Sock:=valH (pnT z) (fun t=>⟨_,t.2.bull⟩) z.hB120
private lemma span120{j:J9}{a:Sample→Production}(p:Rep j z.p a)
  {f:Advert z.toPlayhouse}{F:∀i,Flyer (a i).toScenery}(u:Rep j f F):
  Tr j (∀b,z.n*(f.width b-z.fold)+4≤z.n*z.widthTape)
   (fun i=>∀b,(a i).n*((F i).span b-(a i).fold)+4≤(a i).n*(a i).dial.width):=by
 refine tr_all z.Path (fun i=>(a i).Path) _ _ (mHR p (fun t=>t.Path)) ?_
 intro b l y r
 have h:=p.reidx l
 have n:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHR h (fun t=>t.toScenery))
 rw[Lift.map_eq] at n
 have N:=phnat (α:=ℝ) n
 have v:=atR (fun t=>Flyer t.toScenery) h (u.reidx l)
 have wr:=mHR (atR (fun t=>t.1.Path) v r) (fun t=>t.1.2.span t.2)
 exact ple (pa (pm N (ps wr (mHR h (fun t=>t.fold)))) (rep_std _ (4:ℝ)))
  (pm N (mHR h (fun t=>t.dial.width)))
variable [z.toPlayhouse.OffBook]
set_option maxRecDepth 19000 in
set_option maxHeartbeats 1650000 in
lemma horn_on{k}{f:Advert z.toPlayhouse}(b:f.Fit)(h:f.Print k):z.Cued (z.lot k) z.bull:=by
 refine⟨z.feed_lot k,z.clear (z.feed_lot k) ?_⟩
 have cover:=z.curtain
 have l (a):z.n*(f.width a-z.fold)+4≤z.n*z.widthTape:=by
  have d:0≤f.width a∧f.width a≤z.master:=b.nominal a
  have w:=mul_le_mul_of_nonneg_left (d.2.trans ((le_mul_of_one_le_left (sq_nonneg z.bar) one_le_two).trans z.masterFits)) (trop_hnatCast z.n)
  rw[mul_sub]
  linarith only [w,z.foldBound123]
 obtain⟨j,a,r⟩:=er9 (pnT z)
 have p:=(boR r).1
 obtain⟨i,_,k'⟩:=(mHR p (fun t=>t.U)).exists_rep k
 obtain⟨v,_,e⟩:=((mHR p (fun t=>Flyer t.toScenery)).reidx i).exists_rep f
 have H:=(r.reidx i).reidx v
 obtain⟨P,_,R⟩:=boR H
 have K:=k'.reidx v
 have A:=atR (fun t=>t.1.U) (atR (fun t=>Flyer t.toScenery) P e) K
 have B:=(rep_truth (mHR A (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))).mp h
 have C:=(rep_truth (mHR P (fun t=>t.Curtained))).mp cover
 have O:=rdB (atR (fun t=>t.1.1.U) H K) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) (poT123 P R)
 have G:=rHR (fun t=>FQ.Voice t.2.Sock) (fun t=>t.2.bull) z.hB120 H
 have X:=atR (fun t=>FQ.Voice t.2) (atR (fun t=>t.Shape) P R) G
 have Y:=atR (fun t=>t.1.1.Ore t.1.2) X O
 apply(rep_truth (mHR Y (fun t=>t.1.1.1.Audible t.2 t.1.2))).mpr
 filter_upwards [C,B,(z.span120 P e).mp l] with t c d y
 exact (a (i (v t))).2.audible c d y
end Run
end
end EllipticRank.Casting
end OAI.NumberTheory
end
end
