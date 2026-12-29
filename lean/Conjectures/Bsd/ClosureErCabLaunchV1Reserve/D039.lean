import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D038
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D037
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Square
open NSA Growth HX
open ScaleSeq
namespace Params
variable (z:Params)
def liftBill (s p m n):=z.sepBill s p+z.gapBill s p n m
theorem seat_liftBill {s p m n} (hs:z.Live s) (hp:z.Has p)
  (hm:z.Valid m) (hn:z.Valid n):z.Seat (z.liftBill s p m n):=by
 rw [Seat,liftBill,hnatCast_add,z.load_add]
 refine Scale.Mod.add ?_ (z.mod_gapBill hs hp hn hm)
 have g:=(z.gapBill_fare s p m m).2.1
 rw [show z.toll s p+z.fare p m.shift-z.fare p m.shift=z.toll s p by ring,toll] at g
 have y:=(le_add_of_nonneg_left (z.fare_nonneg p (z.ratioBill s))).trans g
 have x:=z.fare_nonneg p (z.sepBill s p)
 rw [fare_eq,fare_eq] at y
 rw [fare_eq] at x
 have l:=(mul_nonneg_iff_of_pos_right p.log_pos).mp x
 have r:=(mul_le_mul_iff_left₀ p.log_pos).mp y
 refine Grow.trans (Grow.of_abs_le ?_) (z.mod_gapBill hs hp hm hm)
 rwa [abs_of_nonneg l,abs_of_nonneg (l.trans r)]
end Params
namespace Plates
variable (z:Plates true) [Rooted z]
structure Sky (s p a):Prop where
 flies:z.Flies s p .canon .canon a
 keeps {U} (u:Sync z U):
  (z.air.fly₂ s p a).image (z.knot₂ U s p)≤z.knot₂ U s p
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
theorem sky_cleared {a} (h:z.OkLocal a):
  z.Sky s p (z.vertical p (z.powMat p (z.sepBill s p))*a):=
 ⟨z.flies_cleared h s,fun u=>u.cleared hs hp h⟩
theorem sky_pow (e:(NSA.fixed ℕ)):z.Sky s p (z.vertical p (z.powMat p e)):=
 ⟨z.flies_pow ..,fun u=>by
  rw [z.air_power hs hp]
  exact u.ver₂ hs hp (z.ok_powMat ..)⟩
theorem sky_res {a} (h:z.Sky s p a) {t} (ht:t≤ s):z.Sky t p a:=by
 refine ⟨z.flies_res hs ht h.flies,fun u=> ?_⟩
 rw [←u.res₂ hs hp ht,←Hom.image_comp,
  ←z.breeze.fly₂_res hs hp ht h.flies,Hom.image_comp]
 exact Hom.image_mono _ (h.keeps u)
theorem climb {m n a} (h:z.Flies s p m n a):
  let e:=z.liftBill s p m n;z.Sky s p (z.vertical p (z.powMat p e)*a):=by
 let g:=z.gapBill s p n m
 unfold Params.liftBill
 dsimp only
 rw [hnatCast_add,z.powMat_add,z.vertical_mul,z.mul_assocL]
 apply z.sky_cleared hs hp
 have ok:=z.flies_ok (z.flies_to_sub (z.sub_gapBill ..)
  (z.flies_mul (z.flies_twist s p n g) h))
 rwa [sub_self,z.powMat_zero,z.vertical_one,z.one_mulL] at ok
end Plates
open HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
theorem fly_sky {m n a} (hm:z.Valid m) (hn:z.Valid n) (h:z.Flies s p m n a)
  (k:z.Sky s p a):
  (z.fly s p m n a).image (z.knot U s p m)≤z.knot U s p n:=
 (z.breeze.pour_fly hs hp z.zero_seat hm hn k.flies h).drip_le (k.keeps u)
theorem twist_pow {m} {e:(NSA.fixed ℕ)} (hm:z.Valid m) (hn:z.Valid (m.twist e)):
  (z.verY s p m (m.twist e) (z.powMat p e)).image (z.knot U s p m)=
   z.knot U s p (m.twist e):=by
 apply Sub.eq_of_le_of_dim_ge (u.fly_sky hs hp hm hn (z.flies_twist ..) (z.sky_pow hs hp e))
 rw [(z.verY_twist hs hp hm hn).1.dim_image,
  (u.free_knot hs hp _).dim,(u.free_knot hs hp _).dim]
theorem fly {m n a} (hm:z.Valid m) (hn:z.Valid n) (h:z.Flies s p m n a):
  (z.fly s p m n a).image (z.knot U s p m)≤z.knot U s p n:=by
 have k:=z.climb hs hp h
 have hv:=hn.twist (z.seat_liftBill hs hp hm hn)
 let e:=z.liftBill s p m n
 rw [←(z.verY_twist hs hp hn hv).1.preimage_image (z.knot U s p n),
  u.twist_pow hs hp hn hv,←Hom.image_le,←Hom.image_comp]
 have f:=u.fly_sky hs hp hm hv (z.flies_mul (z.flies_twist ..) h) k
 rwa [z.fly_mul hs hp hm hn hv (z.flies_twist ..) h] at f
end Sync
end Square
namespace Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom (X) (Y))} {f':(HX.Hom (X') (Y'))}
section
open Classical
def tablet (h:L≤U):Σ Y,Trace X Y:=
 let s:X.Sector:=⟨L,U,h⟩
 ⟨s.obj,stone s⟩
def emptyTablet (X:C.Obj):Σ Y,Trace X Y:=
 ⟨(⊥ :X.Sub).obj,⊥⟩
theorem legal_tablet:Legal (@tablet G κ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ a _ l=>plot_fun fun _ b _ u=>plot_fun fun _ c _ h=>?_
 have i:=((x.reindex a).reindex b).reindex c
 have j:=((Sector.legal_mk.map i).app ((l.reindex b).reindex c)).app (u.reindex c)
 exact plot_sigma_mk ((Sector.legal_obj.map i).app (j.app h)) ((legal_stone.map i).app (j.app h))
theorem legal_emptyTablet:Legal (@emptyTablet G κ C):=by
 refine legal_fun fun _ _ h=>?_
 have a:=(Sub.legal_obj.map h).app (Sub.legal_bot.map h)
 exact plot_sigma_mk a (Sub.legal_bot.map ((legal_prod.map h).app a))
theorem tablet_frames (h:L≤U):Frames (tablet h).2 L U:=
 stone_frames (X:=X) ⟨L,U,h⟩
theorem dim_empty:(emptyTablet X).1.dim=0:=
 Sub.dim_bot
end
open ScaleSeq NSA.Transfer.Prog NSA.Transfer NSA.ShelfModel
namespace Params
variable (z:Params)
private theorem lpLive:Legal z.Live:=by
 refine legal_fun fun _ _ h=>(legal_and.map ?_).app ((legal_and.map ?_).app ?_)
 all_goals refine legal_truth.map (Lift.plot_map₂ _ ?_ (legal_auto z.slotCap).plot)
 · exact Lift.plot_map Band.b (Lift.plot_map Stamp.toBand h)
 · exact Lift.plot_map Inv.inv (Lift.plot_map Band.a (Lift.plot_map Stamp.toBand h))
 · exact Lift.plot_map Stamp.t h
private theorem lpHas:Legal z.Has:=
 legal_fun fun _ _ h=>plot_readProp _ _ (plot_push _ _ (legal_auto _).plot h)
private theorem lpMu:Legal Slot.mu:=
 legal_fun fun _ _ h=>Lift.plot_map₂ _ (Lift.plot_map Stamp.t h)
  (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand h))
private theorem lpBoard:Legal z.Board:=by
 refine legal_fun fun _ _ h=>legal_truth.map (Lift.plot_map₂ _ (legal_abs.map ?_) (legal_auto z.ledge).plot)
 refine Lift.plot_map₂ _ (Lift.plot_map _ ?_) (legal_auto (z.n:fixed ℝ)).plot
 exact Lift.plot_map Gauge.shift h
private theorem lpSit:Legal z.Sit:=by
 refine legal_fun fun _ _ h=>legal_truth.map (Lift.plot_map₂ _ (legal_abs.map ?_) (legal_auto z.ledge).plot)
 refine Lift.plot_map₂ _ (Lift.plot_map _ ?_) (legal_auto (z.n:fixed ℝ)).plot
 exact Lift.plot_map _ h
private theorem lpLe:Legal (fun s t:Slot=>s≤ t):=
 legal_fun fun _ _ h=>plot_fun fun _ r _ k=>
  legal_truth.map (Lift.plot_map₂ _ (h.reindex r) k)
private theorem lpList:Legal z.ListB:=by
 refine legal_fun fun _ _ h=>legal_truth.map (Lift.plot_map₂ _ ?_ (legal_auto z.ledge).plot)
 refine Lift.plot_map₂ _ ?_ (legal_auto (z.n:fixed ℝ)).plot
 refine plot_read _ _ _ ?_
 repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
private theorem lpOK:Legal z.OK:=by
 refine legal_fun fun _ _ h=>?_
 refine plot_readProp _ _ ?_
 repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
private theorem lpPos:Legal (fun a:fixed ℝ=>0<a):=
 legal_fun fun _ _ h=>legal_truth.map (Lift.plot_map₂ _ (legal_auto (0:fixed ℝ)).plot h)
private theorem lpOffset (c:fixed ℝ):Legal (fun x y:fixed ℝ=>x≤y+c):=
 legal_fun fun _ _ h=>plot_fun fun _ r _ k=>legal_truth.map
  (Lift.plot_map₂ _ (h.reindex r) (Lift.plot_map₂ _ k (legal_auto c).plot))
private theorem plotByRep {I:Probe} {P:I→Prop}
  {j:Stage} {A:Sample→Type 3} (a:Rep j I.obj A)
  (Q:∀ i,A i→Prop)
  (f:∀ (x:I) (r:Reidx j) (y:∀ i,A (r i)),Rep r.stage x y→
   Tr r.stage (P x) (fun i=>Q (r i) (y i))):Plot P:=by
 obtain ⟨d,h⟩:=(rep_arr a (rep_std j Prop)).exists_represented Q
 refine (plot_prop _).mpr ⟨d,fun x=>?_⟩
 obtain ⟨r,y,k⟩:=a.exists_rep x
 exact (f x r y k).trans (rep_truth (rep_ieval (a.reidx r) (rep_std r.stage Prop) (h.reidx r) k)).symm
private def pairAt (c:ℝ) (P:Finset Nat.Primes) (s t:Stamp) (p:Nat.Primes) (k:ℕ):=
 (s.b≤c∧s.a⁻¹≤c∧s.t≤c)∧(t.b≤c∧t.a⁻¹≤c∧t.t≤c)∧p∈P∧0<k∧
  t.a=(p.val:ℝ)^k*s.a∧t.b=(p.val:ℝ)^k*s.b
section
variable {j:Stage} {s t:Slot} {p:HPrime} {k:NSA.fixed ℕ}
 {S T:Sample→Stamp} {P:Sample→Nat.Primes} {K:Sample→ℕ}
 {C:Sample→ℝ} {D:Sample→Finset Nat.Primes}
set_option maxHeartbeats 480000 in
private theorem slotRep (a:Rep j s S):
  Rep j s.a (fun i=>(S i).a)∧Rep j s.b (fun i=>(S i).b)∧Rep j s.t (fun i=>(S i).t):=by
 have g:=Lift.rep_map Stamp.toBand a
 exact ⟨Lift.rep_map Band.a g,Lift.rep_map Band.b g,Lift.rep_map Stamp.t a⟩
private theorem primeRep (a:Rep j p P):Rep j p.nat (fun i=>(P i).val):=
 Lift.rep_map Subtype.val a
private theorem slotLeRep (a:Rep j s S) (b:Rep j t T):
  Tr j (s≤t) (fun i=>S i≤T i):=
 rep_truth (Lift.rep_map₂ (fun u v:Stamp=>u≤v) a b)
set_option maxHeartbeats 650000 in
private theorem pairRep (c:Rep j z.slotCap C) (d:Rep j z.primes D)
  (a:Rep j s S) (b:Rep j t T) (l:Rep j p P) (n:Rep j k K):
  Tr j (z.Pairing s t p k) (fun i=>pairAt (C i) (D i) (S i) (T i) (P i) (K i)):=by
 obtain ⟨sa,sb,st⟩:=slotRep a
 obtain ⟨ta,tb,tt⟩:=slotRep b
 have q:Rep j p.num (fun i=>((P i).val:ℝ)):=phnat (primeRep l)
 have r:=ppow q n
 exact tr_and _ _ _ _ (tr_and _ _ _ _ (ple sb c) (tr_and _ _ _ _ (ple (pii sa) c) (ple st c)))
  (tr_and _ _ _ _ (tr_and _ _ _ _ (ple tb c) (tr_and _ _ _ _ (ple (pii ta) c) (ple tt c)))
   (tr_and _ _ _ _ (HFinset.rep_mem (rep_std j Nat.Primes) d l)
    (tr_and _ _ _ _ (plt (pz j) n) (tr_and _ _ _ _ (ta.eq_iff (pm r sa)) (tb.eq_iff (pm r sb))))))
end
set_option maxHeartbeats 2400000 in
private theorem pairPlot {I:Probe} {s t r u:I→Slot} {p:I→HPrime}
  (hs:Plot s) (ht:Plot t) (hr:Plot r) (hu:Plot u) (hp:Plot p):
  Plot fun i=>∃ k,z.Pairing (s i) (t i) (p i) k∧r i≤ s i∧u i≤t i∧
    z.Pairing (r i) (u i) (p i) k:=by
 obtain ⟨s,rfl⟩:=hs.internal
 obtain ⟨t,rfl⟩:=ht.internal
 obtain ⟨r,rfl⟩:=hr.internal
 obtain ⟨u,rfl⟩:=hu.internal
 obtain ⟨p,rfl⟩:=hp.internal
 obtain ⟨j,C,c⟩:=exists_rep_hy z.slotCap
 obtain ⟨e,D,d⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
 obtain ⟨f,A,a⟩:=(rep_std e.stage (Type 3)).exists_rep I.obj
 obtain ⟨rs,S,gs⟩:=(rep_arr a (rep_std f.stage Stamp)).exists_rep s
 obtain ⟨rt,T,gt⟩:=(rep_arr (a.reidx rs) (rep_std rs.stage Stamp)).exists_rep t
 obtain ⟨rr,R,gr⟩:=(rep_arr ((a.reidx rs).reidx rt) (rep_std rt.stage Stamp)).exists_rep r
 obtain ⟨ru,U,gu⟩:=(rep_arr (((a.reidx rs).reidx rt).reidx rr) (rep_std rr.stage Stamp)).exists_rep u
 obtain ⟨rp,P,gp⟩:=(rep_arr ((((a.reidx rs).reidx rt).reidx rr).reidx ru) (rep_std ru.stage Nat.Primes)).exists_rep p
 have c:=(((((((c.reidx e).reidx f).reidx rs).reidx rt).reidx rr).reidx ru).reidx rp)
 have d:=((((((d.reidx f).reidx rs).reidx rt).reidx rr).reidx ru).reidx rp)
 have a:=(((((a.reidx rs).reidx rt).reidx rr).reidx ru).reidx rp)
 have gs:=((((gs.reidx rt).reidx rr).reidx ru).reidx rp)
 have gt:=(((gt.reidx rr).reidx ru).reidx rp)
 have gr:=((gr.reidx ru).reidx rp)
 have gu:=(gu.reidx rp)
 refine plotByRep a (fun i x=>∃ k:ℕ,pairAt (C (e (f (rs (rt (rr (ru (rp i)))))))) (D (f (rs (rt (rr (ru (rp i))))))) (S (rt (rr (ru (rp i)))) x) (T (rr (ru (rp i))) x) (P i x) k∧(R (ru (rp i)) x)≤(S (rt (rr (ru (rp i)))) x)∧(U (rp i) x)≤(T (rr (ru (rp i))) x)∧pairAt (C (e (f (rs (rt (rr (ru (rp i)))))))) (D (f (rs (rt (rr (ru (rp i))))))) (R (ru (rp i)) x) (U (rp i) x) (P i x) k) ?_
 intro x b y u
 have ws:=rep_ieval (a.reidx b) (rep_std b.stage Stamp) (gs.reidx b) u
 have wt:=rep_ieval (a.reidx b) (rep_std b.stage Stamp) (gt.reidx b) u
 have wr:=rep_ieval (a.reidx b) (rep_std b.stage Stamp) (gr.reidx b) u
 have wu:=rep_ieval (a.reidx b) (rep_std b.stage Stamp) (gu.reidx b) u
 have wp:=rep_ieval (a.reidx b) (rep_std b.stage Nat.Primes) (gp.reidx b) u
 refine tr_ex (fixed ℕ) _ _ _ (rep_std b.stage ℕ) ?_
 intro k l K v
 exact tr_and _ _ _ _ (pairRep z ((c.reidx b).reidx l) ((d.reidx b).reidx l) (ws.reidx l) (wt.reidx l) (wp.reidx l) v)
  (tr_and _ _ _ _ (slotLeRep (wr.reidx l) (ws.reidx l)) (tr_and _ _ _ _ (slotLeRep (wu.reidx l) (wt.reidx l))
   (pairRep z ((c.reidx b).reidx l) ((d.reidx b).reidx l) (wr.reidx l) (wu.reidx l) (wp.reidx l) v)))
end Params
private theorem Plates.lpFlies (z:Plates true):Legal z.Flies:=by
 intro I
 refine plot_fun fun _ _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ q _ c=>plot_fun fun _ u _ d=>plot_fun fun _ v _ e=>?_
 have j:=(((a.reindex r).reindex q).reindex u).reindex v
 have k:=((b.reindex q).reindex u).reindex v
 have l:=(c.reindex u).reindex v
 have m:=d.reindex v
 refine plot_readProp _ _ ?_
 repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
def Params.Wraps (z:Params) (s t p):= ∃k,z.Pairing s t p k
theorem Params.legal_wraps (z:Params):Legal z.Wraps:=by
 intro I
 refine plot_fun fun _ _ s h=>plot_fun fun _ a t g=>plot_fun fun J b p f=>?_
 have m:=(h.reindex a).reindex b
 have n:=g.reindex b
 have eq (x y:Slot) (p:HPrime):(∃k,z.Pairing x y p k∧x≤x∧y≤y∧
   z.Pairing x y p k)↔z.Wraps x y p:=by
  have r (u:Slot):u≤u:=(Slot.le_def _ _).mpr ⟨(HB.subset.mpr ⟨le_rfl,le_rfl⟩),le_rfl⟩
  simp only [r,true_and,and_self,Params.Wraps]
 simpa only [eq] using (Params.pairPlot z m n m n f)
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
open Classical
def yTab (s p m):Σ W,Trace (z.Y s p m) W:=
 if z.Live s then
  if z.Has p then tablet (z.knot_mono b.le ..) else emptyTablet _
 else ⟨b.sheets.Vy s.mu p,⊥⟩
def y₂Tab (s p):Σ W,Trace (z.Y₂ s p) W:=
 if z.Live s∧z.Has p then tablet (z.knot₂_mono b.le ..) else emptyTablet _
def lensTab (s t p):Σ W,Trace (z.Lens s t p) W:=
 if z.Wraps s t p then tablet (z.glaze_mono b.le ..) else emptyTablet _
abbrev hot (s p m):=(b.yTab s p m).1
abbrev hot₂ (s p):=(b.y₂Tab s p).1
abbrev lens (s t p):=(b.lensTab s t p).1
abbrev ry (s p m):Trace (z.Y s p m) (b.hot s p m):=(b.yTab s p m).2
abbrev ry₂ (s p):Trace (z.Y₂ s p) (b.hot₂ s p):=(b.y₂Tab s p).2
abbrev rl (s t p):Trace (z.Lens s t p) (b.lens s t p):=(b.lensTab s t p).2
set_option synthInstance.maxSize 2048 in
theorem legal_yTab:Legal b.yTab:=by
 refine legal_fun fun _ _ _x=>plot_fun fun _ r _ i=>plot_fun fun _ q _ c=>?_
 have a:=(_x.reindex r).reindex q
 have i:=i.reindex q
 have o:=((z.legal_Y.map a).app i).app c
 have t:=(((legal_tablet.map o).app ((((z.legal_knot.map (legal_auto b.L).plot).app a).app i).app c)).app ((((z.legal_knot.map (legal_auto b.U).plot).app a).app i).app c))
 refine plot_ite (z.lpLive.map a) (plot_ite (z.lpHas.map i) (t.app (plot_proof _)) (legal_emptyTablet.map o)) ?_
 have v:=(b.sheets.legal_Vy.map (Params.lpMu.map a)).app i
 exact plot_sigma_mk v (Sub.legal_bot.map ((legal_prod.map o).app v))
set_option synthInstance.maxSize 2048 in
theorem legal_y₂Tab:Legal b.y₂Tab:=by
 refine legal_fun fun _ _ _x=>plot_fun fun _ r _ i=>?_
 have a:=_x.reindex r
 have o:=(z.legal_Y₂.map a).app i
 have t:=(((legal_tablet.map o).app (((z.legal_knot₂.map (legal_auto b.L).plot).app a).app i)).app (((z.legal_knot₂.map (legal_auto b.U).plot).app a).app i))
 exact plot_ite ((legal_and.map (z.lpLive.map a)).app (z.lpHas.map i)) (t.app (plot_proof _)) (legal_emptyTablet.map o)
set_option synthInstance.maxSize 2048 in
theorem legal_lensTab:Legal b.lensTab:=by
 refine legal_fun fun _ _ _x=>plot_fun fun _ r _ i=>plot_fun fun _ q _ c=>?_
 have a:=(_x.reindex r).reindex q
 have i:=i.reindex q
 have o:=((z.legal_Lens.map a).app i).app c
 have t:=(((legal_tablet.map o).app ((((z.legal_glaze.map (legal_auto b.L).plot).app a).app i).app c)).app ((((z.legal_glaze.map (legal_auto b.U).plot).app a).app i).app c))
 exact plot_ite (((z.legal_wraps.map a).app i).app c) (t.app (plot_proof _)) (legal_emptyTablet.map o)
theorem legal_hot:Legal b.hot:=legal_fun fun _ _ a=>plot_fun fun _ r _ b₁=>plot_fun fun _ q _ c=>plot_sigma_fst (((b.legal_yTab.map ((a.reindex r).reindex q)).app (b₁.reindex q)).app c)
theorem legal_ry:Legal b.ry:=legal_fun fun _ _ a=>plot_fun fun _ r _ b₁=>plot_fun fun _ q _ c=>plot_sigma_snd (((b.legal_yTab.map ((a.reindex r).reindex q)).app (b₁.reindex q)).app c)
theorem legal_hot₂:Legal b.hot₂:=legal_fun fun _ _ a=>plot_fun fun _ r _ b₁=>plot_sigma_fst ((b.legal_y₂Tab.map (a.reindex r)).app b₁)
theorem legal_ry₂:Legal b.ry₂:=legal_fun fun _ _ a=>plot_fun fun _ r _ b₁=>plot_sigma_snd ((b.legal_y₂Tab.map (a.reindex r)).app b₁)
theorem legal_lens:Legal b.lens:=legal_fun fun _ _ a=>plot_fun fun _ r _ b₁=>plot_fun fun _ q _ c=>plot_sigma_fst (((b.legal_lensTab.map ((a.reindex r).reindex q)).app (b₁.reindex q)).app c)
theorem legal_rl:Legal b.rl:=legal_fun fun _ _ a=>plot_fun fun _ r _ b₁=>plot_fun fun _ q _ c=>plot_sigma_snd (((b.legal_lensTab.map ((a.reindex r).reindex q)).app (b₁.reindex q)).app c)
theorem fy {s p} (hs:z.Live s) (hp:z.Has p) (m):
  Frames (b.ry s p m) (z.knot b.L s p m) (z.knot b.U s p m):=by
 unfold ry hot yTab
 rw [ite_eq_left hs,ite_eq_left hp]
 exact tablet_frames _
theorem fy₂ {s p} (hs:z.Live s) (hp:z.Has p):
  Frames (b.ry₂ s p) (z.knot₂ b.L s p) (z.knot₂ b.U s p):=by
 unfold ry₂ hot₂ y₂Tab
 rw [ite_eq_left (And.intro hs hp)]
 exact tablet_frames _
theorem fl {s t p k} (h:z.Pairing s t p k):
  Frames (b.rl s t p) (z.glaze b.L s t p) (z.glaze b.U s t p):=by
 unfold rl lens lensTab
 rw [ite_eq_left (show z.Wraps s t p from ⟨_,h⟩)]
 exact tablet_frames _
end Span
end Square
namespace Assembly
open NSA Growth Square
theorem Strip.sector_I (q:Strip) (D:Dial) (ε:(NSA.fixed ℝ)) (a:D.Arc):
  ((q.slot ε).sector a).I=q.arc D a:=by
 rw [Slot.sector_I,Slot.rim,Slot.threadWidth,q.slot_ell,q.slot_a,
  show hlog (std q.s)=std q.x by
   apply ((Lift.rep_map Real.log (rep_std ShelfModel.Stage.first q.s)).eq_iff
    (rep_std ShelfModel.Stage.first q.x)).mpr
   exact Filter.Eventually.of_forall fun _=>Real.log_exp q.x,add_comm]
 rfl
theorem Strip.sector_eq (q:Strip) (D:Dial) (ε:(NSA.fixed ℝ)) (a:D.Arc)
  (s:Slot) (h:s.I=q.arc D a) (w:s.t=(q.slot ε).t):
  s=(q.slot ε).sector a:=
 Slot.ext (h.trans (q.sector_I D ε a).symm) (w.trans (Slot.sector_t ..).symm)
end Assembly
namespace QPrice
open Transcendence.Tensor ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
variable {X Y:Type} [Fintype X] [Fintype Y]
 {L:Layout S X} {M:Layout S Y} {T:X→K} {U:Y→K}
 {f:X×Y→K}
lemma column_entry {g:Y→K} {c:ℝ} (h:ColumnBound v na c g) (y):
   v (g y)≤c:=by
 cases na
 · exact (Finset.single_le_sum (f:=fun y=>v (g y))
    (fun _ _=>v.nonneg _) (Finset.mem_univ y)).trans (ColumnBound.false_iff.mp h)
 · exact ColumnBound.true_iff.mp h y
lemma bounded_kernel (c:K) (hf:(L.prod M).Pure f)
   (hi: ∀x,ColumnBound v na (v c) (fun y=>f (x,y)))
   (h: ∀y,U y= ∑x,T x*f (x,y)):
   p.val M U≤ scaleBot k (logBot (v c))+p.val L T:=by
 by_cases hc:c=0
 · have h0 x y:f (x,y)=0:=by
     have:=column_entry (hi x) y
     rw [hc,map_zero] at this
     exact v.eq_zero.mp (le_antisymm this (v.nonneg _))
   rw [show U=0 from funext fun y=>by simp [h,h0],p.val_zero]
   exact bot_le
 rw [←p.val_smul]
 refine p.mono_kernel (((L.prod M).pure_const c⁻¹).mul hf) ?_ ?_
 · intro x
   cases na
   · rw [ColumnBound.false_iff]
     simp only [map_mul,map_inv₀,←Finset.mul_sum]
     rw [inv_mul_le_iff₀ (v.pos hc),mul_one]
     exact ColumnBound.false_iff.mp (hi x)
   · rw [ColumnBound.true_iff]
     intro y
     rw [map_mul,map_inv₀,inv_mul_le_iff₀ (v.pos hc),mul_one]
     exact ColumnBound.true_iff.mp (hi x) y
 · intro y
   rw [h]
   refine Finset.sum_congr rfl fun x _=> ?_
   rw [Pi.smul_apply,smul_eq_mul,mul_mul_mul_comm,mul_inv_cancel₀ hc,one_mul]
lemma na_kernel (p:QPrice S v true k) {b:WithBot ℝ} (hf:(L.prod M).Pure f)
   (hi: ∀i,scaleBot k (logBot (v (f i)))≤b)
   (h: ∀y,U y= ∑x,T x*f (x,y)):
   p.val M U≤b+p.val L T:=by
 rcases isEmpty_or_nonempty (X×Y) with hem | hn
 · rw [show U=0 from funext fun y=>by
    rw [h,Finset.sum_eq_zero (fun x _=>isEmptyElim (x,y))]
    rfl,p.val_zero]
   exact bot_le
 · obtain ⟨i,_,hmax⟩:=Finset.exists_max_image Finset.univ (fun i=>v (f i))
    Finset.univ_nonempty
   exact (p.bounded_kernel (f i) hf (fun x=>ColumnBound.true_iff.mpr
    (fun y=>hmax (x,y) (Finset.mem_univ _))) h).trans (add_le_add (hi i) le_rfl)
private lemma pair_value (a:S):
  p.val (Layout.atom a Bool) (fun _=>1)= ↑(p.width {a}*Real.log 2):=by
 rw [p.val_atom,soft_const]
 simp
private lemma singleton_upper (a:S) (c:K)
  (h:ColumnBound v na (v c) (fun _:Bool=>(1:K))):
  ↑(p.width {a}*Real.log 2)≤ scaleBot k (logBot (v c)):=by
 let L:=Layout.subsingle S Unit
 rw [←pair_value,←add_zero (scaleBot ..),←p.val_one L]
 exact p.bounded_kernel c ((L.prod (Layout.atom a Bool)).pure_const 1)
  (fun _=>h) (by simp)
lemma width_singleton_na (p:QPrice S v true k) (a:S):p.width {a}=0:=by
 apply le_antisymm _ (p.width_nonneg _)
 rw [←mul_le_mul_iff_of_pos_right (Real.log_pos one_lt_two),zero_mul]
 have h:=p.singleton_upper a 1 (by simp)
 rw [map_one,logBot_one,scaleBot_zero,←WithBot.coe_zero,WithBot.coe_le_coe] at h
 exact h
lemma width_singleton_arch (p:QPrice S v false k) (hv:v 2=2) (a:S):
   p.width {a}=k:=by
 have e:scaleBot k (logBot (v 2))= ↑(k*Real.log 2):=by
   rw [hv,logBot_of_ne_zero (by norm_num),scaleBot_coe]
 rw [←mul_left_inj' (Real.log_pos one_lt_two).ne',←WithBot.coe_eq_coe,←e]
 apply le_antisymm
 · exact p.singleton_upper a 2 (by simp [hv])
 · rw [←p.pair_value,←p.val_const (Layout.subsingle S Unit)]
   exact p.val_le_of_push ((Layout.atom a Bool).local_const _ ())
    (by simp)
end QPrice
namespace QPrice
open Transcendence.Tensor ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
open Layout (atom)
variable {I X Y:Type} [Finite X] [Finite Y]
lemma via_wire (L:Layout S Y) (T:X×Y→K) (a b:S):
  p.val ((atom b X).prod L) T≤
   p.val ((atom a X).prod L) T+p.val (Layout.wire a b X) (wire X K):=by
 classical
 cases nonempty_fintype X
 rw [←p.val_tmul]
 exact p.val_le_of_pull_contract (atom a X)
  (fun q=>((q.2,q.1.2),(q.2,q.1.1))) (fun _=>1)
  (fun _ _ _ h=>⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩)
  (by rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩;simp;aesop) (Layout.pure_const ..) (by simp)
  (fun _=>by simp [wire])
lemma real_on_comap (L:Layout S X) (e:Y≃X) (T:Y→K):
  p.real (L.comap e) T=p.real L (T∘e.symm):=by
 simpa [Function.comp_def] using p.real_comap L (T∘e.symm) e
private lemma log_card_nonneg (X:Type):0≤Real.log (Nat.card X):=by
 by_cases h:Nat.card X=0
 · simp [h]
 exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
lemma move_leg_left (L:Layout S Y) (T:X×Y→K) (a b:S):
   |p.real ((atom a X).prod L) T-p.real ((atom b X).prod L) T| ≤
    p.dist a b*Real.log (Nat.card X):=by
 by_cases hT:T=0
 · rw [hT,p.real_zero,p.real_zero,sub_self,abs_zero]
   exact mul_nonneg (p.dist_nonneg ..) (log_card_nonneg _)
 have:Nonempty X:=⟨(Function.ne_iff.mp hT).choose.1⟩
 have h (c d:S):
    p.real ((atom d X).prod L) T-p.real ((atom c X).prod L) T≤
    p.dist c d*Real.log (Nat.card X):=by
   rw [sub_le_iff_le_add',←WithBot.coe_le_coe,WithBot.coe_add,←p.val_eq_real _ hT,
    ←p.val_eq_real _ hT,←p.val_wire]
   exact p.via_wire L T c d
 exact abs_sub_le_iff.mpr ⟨by rw [p.dist_comm];exact h ..,h ..⟩
lemma move_leg (L:Layout S X) (T:X×Y→K) (a b:S):
  |p.real (L.prod (atom a Y)) T-p.real (L.prod (atom b Y)) T| ≤
   p.dist a b*Real.log (Nat.card Y):=by
 have h c:L.prod (atom c Y)=((atom c Y).prod L).comap (Equiv.prodComm ..):=by
  apply Layout.ext;intros;exact and_comm
 rw [h,p.real_on_comap,h,p.real_on_comap]
 exact p.move_leg_left ..
lemma move_one (L:Layout I X) (T:X→K) (f g:I→S) (i:I)
  (h: ∀j≠i,f j=g j):
  |p.real (L.map f) T-p.real (L.map g) T| ≤
   p.dist (f i) (g i)*Real.log (Nat.card (L.Leg i)):=by
 cases isEmpty_or_nonempty X with
 | inl hX=>
  rw [show T=0 from funext fun x=>isEmptyElim x,p.real_zero,p.real_zero,sub_self,abs_zero]
  exact mul_nonneg (p.dist_nonneg ..) (log_card_nonneg _)
 | inr hX=>
  obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩:=L.exists_split i
  rw [hA,hL]
  have hfg:R.map f=R.map g:=
   R.map_congr fun j hj=>h j (ne_of_mem_of_not_mem hj hR)
  simp only [Layout.map_comap,Layout.map_prod,Layout.map_atom,p.real_on_comap,hfg]
  exact p.move_leg_left ..
lemma move_on (L:Layout I X) (T:X→K) (f g:I→S) (s:Finset I)
  (h: ∀i∈L.supp,i∉s→f i=g i):
  |p.real (L.map f) T-p.real (L.map g) T| ≤
    ∑i∈s,p.dist (f i) (g i)*Real.log (Nat.card (L.Leg i)):=by
 classical
 induction s using Finset.induction_on generalizing f with
 | empty=>
  rw [L.map_congr (fun i hi=>h i hi (by simp)),sub_self,abs_zero,Finset.sum_empty]
 | @insert i s hi ih=>
  let k:=Function.update f i (g i)
  have ki:k i=g i:=Function.update_self ..
  have ko: ∀j≠i,f j=k j:=fun _ h=>(Function.update_of_ne h ..).symm
  have h': ∀j∈L.supp,j∉s→k j=g j:=by
    intro j hj hn
    obtain rfl|hne:=eq_or_ne j i
    · exact ki
    rw [←ko _ hne]
    exact h _ hj (by simpa [hne])
  rw [Finset.sum_insert hi]
  refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
  · rw [←ki];exact p.move_one L T f k i ko
  · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj=>
      by rw [←ko _ (ne_of_mem_of_not_mem hj hi)])
lemma move (L:Layout I X) (T:X→K) (f g:I→S):
  |p.real (L.map f) T-p.real (L.map g) T| ≤
   ∑i∈L.finite_supp.toFinset,p.dist (f i) (g i)*Real.log (Nat.card (L.Leg i)):=
 p.move_on L T f g _ fun _ hi hn=>
  (hn (L.finite_supp.mem_toFinset.mpr hi)).elim
lemma move_le (L:Layout I X) (T:X→K) (f g:I→S)
  {d:ℝ} (hd: ∀i∈L.supp,p.dist (f i) (g i)≤d):
  |p.real (L.map f) T-p.real (L.map g) T| ≤d*Real.log (Nat.card X):=by
 rw [←L.sum_log_card_leg,Finset.mul_sum]
 exact (p.move ..).trans <| Finset.sum_le_sum fun i hi=>
  mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)
open View (push)
variable [DecidableEq S]
lemma width_insert (s:Finset S) {a:S} (ha:a∈s) (b:S):
  p.width (insert b s)≤p.width s+p.dist a b:=by
 let L:=Layout.shared (Subtype.val:s→S) Bool
 let f (i:Bool):=(i,fun _:s=>i)
 have h x:p.val ((atom x Bool).prod L) (push f (fun _=>1))=
    ↑(p.width (insert x s)*Real.log (Fintype.card Bool)):=by
  refine p.val_uniform (by simp) f ?_
  intro y i j
  constructor
  · intro r hy
    rcases Finset.mem_insert.mp hy with e | hs
    · exact r.1 e
    · exact r.2 ⟨y,hs⟩ rfl
  · intro e
    exact ⟨fun hy=>e (Finset.mem_insert.mpr (.inl hy)),fun i h=>
      e (Finset.mem_insert.mpr (.inr (h.symm ▸ i.property)))⟩
 have w:=p.via_wire L (push f (fun _=>1)) a b
 rw [h,h,Finset.insert_eq_of_mem ha,p.val_wire,Nat.card_eq_fintype_card,
  ←WithBot.coe_add,WithBot.coe_le_coe,←add_mul,
  mul_le_mul_iff_of_pos_right (Real.log_pos (by simp))] at w
 exact w
omit [DecidableEq S] in
lemma dist_triangle (a b c:S):p.dist a c≤p.dist a b+p.dist b c:=by
 classical
 rw [dist_eq _ a c,dist_eq _ a b]
 refine (p.width_mono ?_).trans (p.width_insert {a,b} (by simp:b∈_) c)
 intro x hx
 simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
 tauto
omit [DecidableEq S] in
lemma width_le_star (a:S) (s:Finset S):
  p.width s≤p.dist a a+ ∑b∈s,p.dist a b:=by
 classical
 refine (p.width_mono (Finset.subset_insert a s)).trans ?_
 induction s using Finset.induction_on with
 | empty=>simp [dist_eq]
 | insert b s hb ih=>
  rw [Finset.insert_comm,Finset.sum_insert hb,add_comm (p.dist a b),←add_assoc]
  exact (p.width_insert _ (Finset.mem_insert_self ..) _).trans (add_le_add ih le_rfl)
end QPrice
namespace QPrice
open Transcendence.Tensor ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
variable {X:Type} [Finite X]
section
variable {S':Type} (f:S'→S)
def pull:QPrice S' v na k where
 val L:=p.val (L.map f)
 val_eq_bot:=p.val_eq_bot
 val_tmul:=by intros;rw [Layout.map_prod,p.val_tmul]
 val_smul:=by intros;rw [p.val_smul]
 mono_kernel hf hi h:=
  p.mono_kernel (by rw [←Layout.map_prod];exact hf.map f) hi h
 binary s hs:=by
  classical
  obtain ⟨c,h⟩:=p.binary (s.image f) (hs.image f)
  refine ⟨c,fun L hL=>h (L.map f) ?_⟩
  rw [L.supp_map,Finset.coe_image]
  exact Set.image_mono hL
lemma pull_val (L:Layout S' X) (T):(p.pull f).val L T=p.val (L.map f) T:=rfl
lemma pull_real (L:Layout S' X) (T):(p.pull f).real L T=p.real (L.map f) T:=rfl
lemma pull_width [DecidableEq S] (s:Finset S'):
   (p.pull f).width s=p.width (s.image f):=by
 rcases s.eq_empty_or_nonempty with rfl | hs
 · rw [Finset.image_empty,width_empty,width_empty]
 have:Nonempty (↥s):=hs.to_subtype
 rw [←mul_left_inj' (Real.log_pos (show (1:ℝ)< Fintype.card Bool by simp)).ne',
   ←WithBot.coe_eq_coe,←val_shared,pull_val,←push_shared]
 refine p.val_uniform (hs.image f) _ (fun a i j=>⟨?_,?_⟩)
 · intro h ha
   obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ha
   exact h b rfl ⟨b,hb⟩ rfl
 · intro e b hb c hc
   subst b
   exact e (Finset.mem_image.mpr ⟨_,c.property,hb⟩)
lemma pull_dist (a b:S'):(p.pull f).dist a b=p.dist (f a) (f b):=by
 classical
 simp [dist_eq,pull_width]
end
section
variable {r:ℝ}
def scale (hr:0≤r):QPrice S v na (r*k) where
 val L T:=scaleBot r (p.val L T)
 val_eq_bot:=scaleBot_eq_bot.trans p.val_eq_bot
 val_tmul:=by intros;rw [p.val_tmul,scaleBot_add]
 val_smul:=by intros;rw [p.val_smul,scaleBot_add,scaleBot_scaleBot]
 mono_kernel hf hi h:=scaleBot_mono hr (p.mono_kernel hf hi h)
 binary s hs:=by
  obtain ⟨c,h⟩:=p.binary s hs
  refine ⟨r*c,fun L hL T U=> ?_⟩
  rw [←scaleBot_coe,←(scaleBot_mono hr).map_max,←scaleBot_add]
  exact scaleBot_mono hr (h L hL T U)
variable (hr:0≤r)
lemma scale_val (L:Layout S X) (T):
 (p.scale hr).val L T=scaleBot r (p.val L T):=rfl
lemma scale_real (L:Layout S X) (T):
   (p.scale hr).real L T=r*p.real L T:=by
 unfold real
 rw [scale_val]
 cases p.val L T
 · exact (mul_zero _).symm
 · rfl
lemma scale_width (s:Finset S):(p.scale hr).width s=r*p.width s:=by
 unfold width
 rw [scale_real,mul_div_assoc]
lemma scale_dist (a b:S):(p.scale hr).dist a b=r*p.dist a b:=p.scale_width hr _
end
end QPrice
namespace Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def J:= ⌈20*s.R⌉₊
lemma Jlo:20*s.R≤ s.J:=Nat.le_ceil _
lemma Jhi:(s.J:ℝ)≤21*s.R:=
 (Nat.ceil_lt_add_one (show 0≤20*s.R by linarith [s.R0])).le.trans
  (by linarith [s.highR])
def fine:=s.W-s.J*log 2
lemma fine_big:79*s.R≤ s.fine:=by
 have h:=(mul_le_of_le_one_right (Nat.cast_nonneg s.J) ln2_up).trans s.Jhi
 unfold fine
 linarith [s.wide]
lemma fine_small:s.fine≤ s.W-10*s.R:=by
 unfold fine
 have h:=mul_le_mul_of_nonneg_left ln2_dn (Nat.cast_nonneg s.J)
 linarith [s.Jlo]
def loss:=exp (-3*s.g)
def side:=exp (s.fine-s.loss)+2*HR.rad K
def roundErr:=dim K*(s.J*HR.rad K)
lemma err_nonneg:0≤ s.roundErr:=by
 have hr:=HR.rad_pos K
 have hd:0<dim K:=by linarith [dim_ge (K:=K)]
 unfold roundErr
 positivity
lemma room:s.roundErr+s.side/2<exp s.fine/2:=by
 have hr:=HR.rad_pos K
 have hh:s.H≤exp s.R:=
  s.HR_le.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
 have herr:s.roundErr≤exp (23*s.R):=by
  have hj:(s.J:ℝ)≤exp (21*s.R):=by
   linarith [s.Jhi,add_one_le_exp (21*s.R)]
  calc
   s.roundErr≤exp s.R*(exp (21*s.R)*exp s.R):=
    mul_le_mul (s.highD.trans hh)
     (mul_le_mul hj (s.highRad.trans hh) hr.le (exp_pos _).le) (by positivity) (exp_pos _).le
   _=_:=by rw [←exp_add,←exp_add];ring_nf
 have hup:s.loss≤1:=exp_le_one_iff.mpr (by linarith [s.g0])
 have hgap:exp (40*s.R)+exp (s.fine-s.loss)≤exp s.fine:=by
  have h:exp (40*s.R)≤ s.loss*exp (s.fine-s.loss):=by
   change _≤exp (-3*s.g)*_
   rw [←exp_add,exp_le_exp]
   linarith [s.fine_big,s.gP,s.PR,s.highR]
  calc
   _≤(s.loss+1)*exp (s.fine-s.loss):=by linarith
   _≤exp s.loss*_:=mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
   _=_:=by rw [←exp_add];ring_nf
 have h1:5*exp (23*s.R)≤exp (40*s.R):=soak (by linarith [s.highR])
 have h2:5*exp s.R≤exp (40*s.R):=soak (by linarith [s.highR])
 unfold side
 linarith [exp_pos (40*s.R),s.highRad.trans hh]
def alphabet:=HR.ball (K:=K) 0 s.side
lemma abundant:s.alphabet.Nonempty∧
  dim K*(s.fine-s.loss)-dim K*rdLog K/2≤log s.alphabet.card:=by
 simpa only [alphabet,HR.ball,Finset.sum_const,Finset.card_univ,
  nsmul_eq_mul,arch_count,dim] using HR.box_lower (K:=K) 0
  (fun _=>s.side) (fun _=>s.fine-s.loss) (fun _=>le_refl _)
instance:Nonempty s.alphabet:=s.abundant.1.to_subtype
lemma little (y:s.alphabet) (σ:Arch K):
 |har σ y| ≤ s.side/2:=by simpa using HR.mem_ball.mp y.prop σ
open scoped Classical in
def target (τ:Arch K) (i:Fin s.J) (b:Bool) (σ:Arch K):=
 if τ=σ then step s.W i.val b else 0
def stone (τ:Arch K) (i:Fin s.J) (b:Bool):𝓞 K:=
 HR.approx (s.target τ i b)
abbrev Map:=Arch K→Fin s.J→Bool
def boost (a:s.Map) (y:s.alphabet):=
 (∑τ,∑i,s.stone τ i (a τ i))+y.val
lemma in_tile (a:s.Map) (y:s.alphabet) (σ:Arch K):
  Inside s.W (a σ) (har σ (s.boost a y)):=by
 classical
 have ax:axis s.W (a σ)= ∑τ,∑i,s.target τ i (a τ i) σ:=by
  rw [Finset.sum_comm]
  simp [axis,target]
 unfold Inside boost
 rw [map_add,add_sub_right_comm,ax]
 apply (abs_add_le ..).trans_lt
 apply lt_of_le_of_lt _ s.room
 refine add_le_add ?_ (s.little y σ)
 have h:s.roundErr= ∑_τ:Arch K,∑_i:Fin s.J,HR.rad K:=by
  simp [roundErr,arch_count]
 simp only [map_sum,←Finset.sum_sub_distrib,h]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun τ _=>
  (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _=>HR.approx_close ..))
lemma boost_cube (a:s.Map) (y:s.alphabet):Cube s.W (s.boost a y):=
 fun σ=>(s.in_tile a y σ).small.le
lemma boost_inj {a a':s.Map} {y y':s.alphabet} (h:s.boost a y=s.boost a' y'):
  a=a'∧y=y':=by
 have:a=a':=by
  funext σ
  exact (s.in_tile a y σ).unique (by rw [h];exact s.in_tile a' y' σ)
 subst a'
 exact ⟨rfl,Subtype.ext (add_left_cancel h)⟩
end Stage
end Sharp.Encoder.Payload
namespace Square
open NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
open Classical
def allot (z:Plates true) (q:(NSA.fixed ℕ)) (m:Mode):(NSA.fixed ℕ):=
 if z.Board m∧z.Sit q then q else 0
theorem legal_allot (z:Plates true):Legal (allot z):=by
 refine legal_fun fun _ _ q=>plot_fun fun _ r _ m=>plot_ite ?_ (q.reindex r) (legal_auto _).plot
 exact (legal_and.map (z.lpBoard.map m)).app (z.lpSit.map (q.reindex r))
theorem allot_seat (q m):z.Seat (allot z q m):=by
 unfold allot
 split
 · exact z.seat ‹_∧_›.2
 · exact z.zero_seat
theorem allot_eq {q m} (hq:b.sheets.Seat q) (hm:b.sheets.Valid m):
  allot z q m=q:=
 ite_eq_left ⟨b.board hm,b.sit hq⟩
theorem drip_allot {s p U} (u:Sync z U) (hs:z.Live s) (hp:z.Has p) (q m):
   drip (z.pour s p (allot z q m) m) (z.knot₂ U s p)=z.knot U s p m:=by
 unfold allot
 by_cases h:z.Board m∧z.Sit q
 · rw [ite_eq_left h];exact u.drip_pour hs hp (z.seat h.2) (z.valid h.1)
 · rw [ite_eq_right h];rfl
set_option synthInstance.maxSize 2048 in
def basin (s p q m):=
 (b.ry₂ s p).down (z.tray s p (allot z q m) m)
set_option synthInstance.maxSize 2048 in
def spill (s p q m):(HX.Hom ((b.basin s p q m).obj) (b.hot s p m)):=
 etch ((b.ry₂ s p).on (z.tray s p (allot z q m) m) _) (b.ry s p m)
  (z.pour s p (allot z q m) m) (z.Live s∧z.Has p) (by
   rintro ⟨hs,hp⟩
   exact Preserves.between ((b.fy₂ hs hp).on_frames rfl) (b.fy hs hp m)
    (drip_allot b.syncL hs hp q m).le (drip_allot b.syncU hs hp q m).le)
set_option synthInstance.maxSize 2048 in
def flood (s p m):=
 if z.Live s∧z.Has p then
  (b.basin s p 0 m).dim-(3/4)*(b.hot₂ s p).dim
 else 0
section
variable {G:Scale} {κ:Sig G} {C:HX G κ}
variable {I:Probe} {A A' B B':I→C.Obj}
variable {r:∀ i,Trace (A i) (A' i)} {s:∀ i,Trace (B i) (B' i)}
variable {f:∀ i,HX.Hom (A i) (B i)} {P:I→Prop}
private theorem pe {h:∀ i,P i→Preserves (r i) (s i) (f i)}
 (a:Plot A∧Plot A'∧Plot r) (b:Plot B∧Plot B'∧Plot s) (c:Plot f) (d:Plot P):
 Plot (fun i=>etch (r i) (s i) (f i) (P i) (h i)):=
 ((((((((legal_etch.map a.1).app b.1).app a.2.1).app b.2.1).app a.2.2).app b.2.2).app c).app d).app (plot_proof h)
end
set_option synthInstance.maxSize 2048 in
theorem legal_basin:Legal b.basin:=by
 refine legal_fun fun _ _ _x=>plot_fun fun _ r _ i=>plot_fun fun _ q _ c=>plot_fun fun _ u _ d=>?_
 have a:=((_x.reindex r).reindex q).reindex u
 have i:=(i.reindex q).reindex u
 have c:=c.reindex u
 have p:=(z.legal_Y₂.map a).app i
 have h:=(b.legal_hot₂.map a).app i
 have t:=(b.legal_ry₂.map a).app i
 have q:=((legal_allot z).map c).app d
 have u:=(((z.legal_tray.map a).app i).app q).app d
 exact (((Trace.legal_down.map p).app h).app t).app u
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
theorem legal_spill:Legal b.spill:=by
 refine legal_fun fun _ _ _x=>plot_fun fun _ r _ i=>plot_fun fun _ q _ c=>plot_fun fun _ u _ d=>?_
 have a:=((_x.reindex r).reindex q).reindex u
 have i:=(i.reindex q).reindex u
 have c:=c.reindex u
 have p:=(z.legal_Y₂.map a).app i
 have h:=(b.legal_hot₂.map a).app i
 have t:=(b.legal_ry₂.map a).app i
 have q:=((legal_allot z).map c).app d
 have u:=(((z.legal_tray.map a).app i).app q).app d
 have v:=(((b.legal_basin.map a).app i).app c).app d
 have r:=((((Trace.legal_on.map p).app h).app t).app u).app v
 exact pe ⟨(Sub.legal_obj.map p).app u,(Sub.legal_obj.map h).app v,r⟩
  ⟨((z.legal_Y.map a).app i).app d,((b.legal_hot.map a).app i).app d,((b.legal_ry.map a).app i).app d⟩
  ((((z.legal_pour.map a).app i).app q).app d) ((legal_and.map (z.lpLive.map a)).app (z.lpHas.map i))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
theorem legal_flood:Legal b.flood:=by
 refine legal_fun fun _ _ _x=>plot_fun fun _ r _ i=>plot_fun fun _ q _ c=>?_
 have a:=(_x.reindex r).reindex q
 have i:=i.reindex q
 have v:=(((b.legal_basin.map a).app i).app (legal_auto (0:fixed ℕ)).plot).app c
 have h:=(b.legal_hot₂.map a).app i
 refine plot_ite ((legal_and.map (z.lpLive.map a)).app (z.lpHas.map i)) ?_ (legal_auto _).plot
 exact (Scale.legal_sub.map ((Sub.legal_dim.map h).app v)).app ((Scale.legal_mul.map (legal_auto (3/4:z.G.R)).plot).app (legal_dim.map h))
theorem pour_port {s p} (hs:z.Live s) (hp:z.Has p) (q m):
  Ported (b.ry₂ s p) (b.ry s p m) (z.pour s p (allot z q m) m) (b.spill s p q m):=
 ⟨rfl,etch_spec ⟨hs,hp⟩⟩
end Span
end Square
namespace Square
open NSA Growth HX ScaleSeq HX.Obj
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} [C.Rolls]
variable {X Y:C.Obj} {U:X.Sub} {V:Y.Sub}
theorem tilt
  {B k m} (fx:X.Free B k) (fy:Y.Free B k) (fu:U.Free B m) (fv:V.Free B m)
  {f:(HX.Hom (X) (X))} {g:(HX.Hom (Y) (Y))} {a:(HX.Hom (X) (Y))}
  (e:g.comp a=a.comp f)
  (a':a.image U≤V) (g':g.image V≤V)
  (hf:X.rollIm (B/2)≤f.range)
  (hg:Y.rollIm (B/2)≤g.range) (ha:Y.rollIm (B/2)≤a.range):
  V.leak g.range=U.leak f.range:=by
 have e':g.image a.range=a.image f.range:=by
  rw [Hom.range,←Hom.image_comp,e,Hom.image_comp,Hom.image_top]
 have h:=Hom.tiling fy fy fv fv hg g'
  (show Y.rollIm (B-B/2)≤a.range by rwa [show B-B/2=B/2 by ring])
 rw [e',Hom.tiling fx fy fu fv ha a'
  (show X.rollIm (B-B/2)≤f.range by rwa [show B-B/2=B/2 by ring])] at h
 linarith
end
private lemma dg70 (z:Plates true):z.d≤z.G:=by
 have dr:z.d<z.r:=lt_of_not_ge fun h=>z.gaps_d.2 (z.on_r.2.mono h)
 exact dr.le.trans (z.on_h.2.le.trans z.on_G.2.1.le)
private lemma bar70 (z:Plates true):z.G.Mod z.bar:=
 z.on_r.2.mono (z.on_h.2.le.trans z.on_G.2.1.le)
private lemma bound70 {z:Plates true} {x} (m:z.d.Mod x):x≤z.bar:=by
 apply le_of_not_gt
 intro t
 apply z.gaps_d.2
 refine Grow.trans (Grow.of_abs_le ?_) m
 rw [abs_of_pos z.gaps.2.2.1,abs_of_pos (z.gaps.2.2.1.trans t)]
 exact t.le
private lemma fare70 {z:Plates true} {p e} (hp:z.Has p) (he:z.Seat e):
  z.d.Mod (z.fare p e):=by
 rw [Params.fare_eq]
 exact Scale.Mod.mul he ((z.on_p p hp).mono z.gaps_d.1.le)
private lemma bInv70 {z:Plates true} {s} (hs:z.Live s):z.d.Mod s.b⁻¹:=by
 refine Grow.trans (Grow.of_abs_le ?_) hs.mod.2.1
 rw [abs_of_pos (inv_pos.mpr s.b_pos),abs_of_pos (inv_pos.mpr s.a_pos)]
 exact inv_anti₀ s.a_pos s.lt.le
private lemma nu70 {z:Plates true} {s} (hs:z.Live s):z.d.Mod s.nu:=by
 have h:=s.nu_bounds.2
 rw [div_eq_mul_inv] at h
 refine Grow.trans (Grow.of_abs_le ?_) (hs.mu.2.mul hs.mod.2.1)
 rwa [abs_of_pos s.nu_pos,abs_of_pos (s.nu_pos.trans_le h)]
private lemma pos70 {G:Scale} {x} (m:G.Mod x) (h:0≤x):0≤G.res x:=by
 rw [←G.res_zero]
 exact (Scale.res_le_iff G.mod_zero m).mpr (AlmostLE.of_le h)
namespace Plates
variable (z:Plates true) [Rooted z]
variable {s p m n} (hs:z.Live s) (hp:z.Has p)
variable (hm:z.Valid m) (hn:z.Valid n)
include hs hp hm
theorem pow_half {e} (he:z.Seat e):
  (z.Y s p m).rollIm (z.B/2)≤(z.powY s p m e).range:=by
 have mf:m.flag≤1:=by rw [Mode.flag];split<;>norm_num
 have d:z.G.Mod (z.bar/2):=by
  refine Grow.trans (Grow.of_abs_le ?_) (bar70 z)
  have p:=z.gaps.2.2.1
  rw [abs_of_pos (half_pos p),abs_of_pos p]
  exact (half_lt_self p).le
 have e0:=Scale.res_add d d
 rw [add_halves] at e0
 rw [show z.B/2=z.G.res (z.bar/2) by unfold Params.B;rw [e0];ring]
 apply z.le_powY_range hs hp hm d
 apply AlmostLE.of_le
 have r:=((fare70 (z:=z) hp he).add (hs.mod.2.2.mul ((z.on_p p hp).mono z.gaps_d.1.le))).mul hs.mod.2.1
 have l:=bound70 (z:=z) (r.add r)
 rw [←two_mul,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ s.a_pos] at l
 linarith only [l,mul_le_mul_of_nonneg_left mf (mul_pos s.t_pos p.log_pos).le]
theorem res_pow {t} (ht:t≤ s) (e):
  (z.resY s t p m).image (z.powY s p m e).range≤(z.powY t p m e).range:=by
 rw [Hom.range,←Hom.image_comp,z.resY_powY hs hp hm ht,Hom.image_comp]
 exact Hom.image_le_range ..
include hn
theorem change_half (j:z.Sub s p m n):
  (z.Y s p n).rollIm (z.B/2)≤(z.changeY s p m n).range:=by
 let d:=z.gapBill s p n m
 apply le_trans (z.pow_half hs hp hn (e:=d) (z.mod_gapBill hs hp hn hm))
 have t:z.FliesV s p n m (z.powMat p d):=
  z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)
 have h:_=z.powY s p n d:=z.changeY_fly hs hp hn hm hn j t
 rw [←h,Hom.range,Hom.image_comp]
 exact Hom.image_le_range ..
end Plates
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
theorem ratio_bound {s p m} (hs:z.Live s) (hp:z.Has p)
   (hm:z.Valid m) (r:m.IsRatio)
   {e} (he:z.Seat e):
   b.amount*z.G.res (z.fare p e*s.nu)≤b.spread (z.powY s p m e).range:=by
 have g:=dg70 z
 have fm:=fare70 (z:=z) hp he
 have mg:=fm.mono g
 rw [Scale.res_mul mg ((nu70 (z:=z) hs).mono g),←mul_assoc]
 have legal_bound:Legal (fun t=>b.spread (z.powY t p m e).range):=by
  refine legal_fun fun I _ a=>?_
  have i:=legal_auto p I
  have j:=legal_auto m I
  have y:=((z.legal_Y.map a).app i).app j
  have f:=(((z.legal_powY.map a).app i).app j).app (legal_auto e I)
  exact (((b.legal_spread.map a).app i).app j).app (((Hom.legal_range.map y).app y).app f)
 refine Slot.tighten ⟨hs.mod.1.mono g,hs.mod.2.1.mono g,hs.mod.2.2.mono g⟩
   (fun t=>b.spread (z.powY t p m e).range)
   (mul_nonneg b.amount_nonneg (pos70 mg (z.fare_nonneg p e))) ?_ ?_ legal_bound
 · intro t l r i j
   have ht:=hs.mono i.le
   exact b.split_spread ht hp hm j
     (z.res_pow ht hp hm j.left.le e) (z.res_pow ht hp hm j.right.le e)
 intro t i
 have ht:=hs.mono i.le
 have im:=bInv70 (z:=z) ht
 have f:=fm.mul im
 have mu:=ht.mu.2.mono g
 have sfx:(z.powY t p m e).range≤
     (z.Y t p m).rollIm (z.G.res (z.fare p e*t.b⁻¹)):=
   z.powY_range_le ht hp hm (f.mono g) (by
     rw [Mode.flag,ite_eq_left r,mul_zero,sub_zero,mul_assoc,
      inv_mul_cancel₀ t.b_pos.ne',mul_one]
     exact AlmostLE.refl _)
 rw [show b.amount*z.G.res (z.fare p e)*z.G.res (t.mu/t.b)=
     z.G.res (z.fare p e*t.b⁻¹)*(z.mass b.U*z.G.res t.mu-z.mass b.L*z.G.res t.mu) by
   rw [div_eq_mul_inv,Scale.res_mul mu (im.mono g),Scale.res_mul mg (im.mono g)]
   unfold amount
   ring]
 exact spread_roll (z.knot_mono b.le ..) (z.free_Y_mass ht hp hm)
   (b.syncL.free_knot ht hp _) (b.syncU.free_knot ht hp _)
   (mul_le_mul_of_nonneg_right (z.mass_mono b.le) (pos70 mu t.mu_pos.le))
   ((Scale.res_le_iff (f.mono g) (bar70 z)).mpr (AlmostLE.of_le (bound70 (z:=z) f)))
   (inf_le_right.trans sfx)
end Span
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p m} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
include u hs hp hm
theorem pow_cost {e} (he:z.Seat e):
  (z.knot U s p m).leak (z.powY s p m e).range=z.mass U*z.G.res (z.fare p e*s.nu):=by
 have hr:=z.valid_ratio.twist (z.mod_gapBill hs hp z.valid_ratio hm)
 have j:=z.sub_gapBill s p .ratio m
 refine (tilt (z.free_Y_mass hs hp hr) (z.free_Y_mass hs hp hm)
  (u.free_knot hs hp _) (u.free_knot hs hp _)
  (z.powY_fly hs hp hr hm j e) (u.fly hs hp hr hm j)
  (u.fly hs hp hm hm (z.flies_pow ..))
  (z.pow_half hs hp hr he) (z.pow_half hs hp hm he) (z.change_half hs hp hr hm j)).trans ?_
 refine u.exact_if_spread (z.powY s p _ e).range ?_
  (fun b=>b.ratio_bound hs hp hr (by simp [Mode.IsRatio]) he)
 rw [Sub.top_leak,z.dim_powY hs hp hr he,(z.free_Y_mass hs hp hr).dim]
 ring
end Sync
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
namespace Params
variable (z:Params)
open NSA.Transfer.Prog NSA.Transfer NSA.ShelfModel
def Sight (s t r u p):=
 ∃k,z.Pairing s t p k∧r≤ s∧u≤t∧z.Pairing r u p k
theorem legal_sight:Legal z.Sight:=
 fun _=>plot_fun fun _ _ _ h=>plot_fun fun _ a _ g=>plot_fun fun _ b _ k=>
  plot_fun fun _ c _ l=>plot_fun fun _ d _ m=>pairPlot z ((((h.reindex a).reindex b).reindex c).reindex d)
   (((g.reindex b).reindex c).reindex d) ((k.reindex c).reindex d) (l.reindex d) m
def Shines (s t p) (A B:z.localMat p):=
 ∃k,z.Pairing s t p k∧z.OkLocal A∧z.OkLocal B∧
  z.Coherent A∧z.Coherent B∧
  ∀v σ,A v σ=B v (z.k.asHigh v k σ)
private theorem localPlot {I:Probe} {p:I→HPrime} (hp:Plot p)
  {A:∀ i,z.localMat (p i)} (a:Plot A):
  Plot fun i=>z.OkLocal (A i):=by
 unfold OkLocal
 refine plot_readProp _ _ ?_
 repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
private theorem coPlot {I:Probe} {p:I→HPrime} (hp:Plot p)
  {A:∀ i,z.localMat (p i)} (a:Plot A):
  Plot fun i=>z.Coherent (A i):=
 by
  unfold Coherent NF.coherentCore
  exact plot_readProp _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto _ I) hp) (legal_auto z.L I)) a)
open NumberField
private theorem matRep {j:Stage} {p:HPrime} {k:Sample→StationField}
  {P:Sample→Nat.Primes} {L:Sample→Type} (a:Rep j z.k k) (b:Rep j p P)
  (c:Rep j z.L L):Rep j (z.localMat p) (fun i=>
   FinEmb (k i).K (P i)→((k i).K≃ₐ[ℚ] (k i).K)→Matrix (L i) (L i) (k i).K):=
 rep_arr (NF.rep_fin a b) (rep_arr (NF.rep_Gal a) (NF.rep_mat a c c))
private theorem highRep {j:Stage} {p:HPrime} {k:Sample→StationField}
  {P:Sample→Nat.Primes} (a:Rep j z.k k) (b:Rep j p P)
  {v:z.k.fin p} {V:∀ i,FinEmb (k i).K (P i)} (c:Rep j v V)
  {n:fixed ℕ} {N:Sample→ℕ} (d:Rep j n N)
  {g:z.k.Gal} {G:∀ i,(k i).K≃ₐ[ℚ] (k i).K} (e:Rep j g G):
  Rep j (z.k.asHigh v n g) (fun i=>(frobeniusAt (V i))^(N i)*G i):=by
 unfold NF.asHigh
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ models_empty a) b) c) d) e)
private abbrev MAt (f:StationField) (L:Type) (p:Nat.Primes):=
 FinEmb f.K p→(f.K≃ₐ[ℚ] f.K)→Matrix L L f.K
private def linkAt {f:StationField} {L:Type} {p:Nat.Primes}
 (A B:MAt f L p) (k:ℕ):=∀ v σ,A v σ=B v ((frobeniusAt v)^k*σ)
set_option maxHeartbeats 1600000 in
private theorem linkRep {j:Stage} {p:HPrime} {k:Sample→StationField}
  {P:Sample→Nat.Primes} {L:Sample→Type} (a:Rep j z.k k) (b:Rep j p P)
  (c:Rep j z.L L) {A B:z.localMat p}
  {X Y:∀ i,MAt (k i) (L i) (P i)} (u:Rep j A X) (w:Rep j B Y)
  {n:fixed ℕ} {N:Sample→ℕ} (d:Rep j n N):
  Tr j (∀v σ,A v σ=B v (z.k.asHigh v n σ)) (fun i=>linkAt (X i) (Y i) (N i)):=by
 have g:=NF.rep_Gal a
 have m:=NF.rep_mat a c c
 have l:=NF.rep_fin a b
 refine tr_all _ _ _ _ l ?_
 intro v r V t
 refine tr_all _ _ _ _ (g.reidx r) ?_
 intro σ s S x
 have F:=(l.reidx r).reidx s
 have G:=(g.reidx r).reidx s
 have M:=(m.reidx r).reidx s
 have h:=highRep z ((a.reidx r).reidx s) ((b.reidx r).reidx s) (t.reidx s) ((d.reidx r).reidx s) x
 exact (rep_ieval G M (rep_ieval F (rep_arr G M) ((u.reidx r).reidx s) (t.reidx s)) x).eq_iff
  (rep_ieval G M (rep_ieval F (rep_arr G M) ((w.reidx r).reidx s) (t.reidx s)) h)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 5000000 in
theorem legal_shines:Legal z.Shines:=by
 intro I
 refine plot_fun fun J _ s a=>plot_fun fun K r t b=>plot_fun fun L u p d=>
  plot_fun fun M v A e=>plot_fun fun N w B f=>?_
 have hs:=(((a.reindex r).reindex u).reindex v).reindex w
 have ht:=((b.reindex u).reindex v).reindex w
 have hp:=(d.reindex v).reindex w
 have hA:=e.reindex w
 have hB:=f
 have lift:∀ {I:Probe} {s t:I→Slot} {p:I→HPrime} {A B:∀ i,z.localMat (p i)},
   Plot s→Plot t→Plot p→Plot A→Plot B→Plot fun i=>z.Shines (s i) (t i) (p i) (A i) (B i):=by
  intro I s t p A B hs ht hp hA hB
  have e:(fun i=>z.Shines (s i) (t i) (p i) (A i) (B i))=
     fun i=>(z.OkLocal (A i)∧z.OkLocal (B i))∧(z.Coherent (A i)∧z.Coherent (B i))∧
      ∃k,z.Pairing (s i) (t i) (p i) k∧∀x y,A i x y=B i x (z.k.asHigh x k y):=by
   funext i
   apply propext
   constructor
   · rintro ⟨k,a,b,c,d,e,h⟩
     exact ⟨⟨b,c⟩,⟨d,e⟩,k,a,h⟩
   · rintro ⟨⟨b,c⟩,⟨d,e⟩,k,a,h⟩
     exact ⟨k,a,b,c,d,e,h⟩
  rw [e]
  refine (legal_and.map ((legal_and.map (localPlot z hp hA)).app (localPlot z hp hB))).app
   ((legal_and.map ((legal_and.map (coPlot z hp hA)).app (coPlot z hp hB))).app ?_)
  obtain ⟨s,rfl⟩:=hs.internal
  obtain ⟨t,rfl⟩:=ht.internal
  obtain ⟨p,rfl⟩:=hp.internal
  obtain ⟨a,ha⟩:=hA
  obtain ⟨b,hb⟩:=hB
  suffices m:Plot (fun i=>∃ X Y:z.localMat (p i),ibox X=a i∧ibox Y=b i∧
     ∃k,z.Pairing (s i) (t i) (p i) k∧∀x y,X x y=Y x (z.k.asHigh x k y)) by
   convert m using 1
   funext i
   rw [←congrFun ha i,←congrFun hb i]
   exact propext ⟨fun h=>⟨_,_,rfl,rfl,h⟩,by
     rintro ⟨_,_,c,d,v⟩
     rwa [←ibox_inj c,←ibox_inj d]⟩
  obtain ⟨j,C,c⟩:=exists_rep_hy z.slotCap
  obtain ⟨rD,D,d⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
  obtain ⟨rF,F,g⟩:=(rep_std rD.stage StationField).exists_rep z.k
  obtain ⟨rL,L,l⟩:=(rep_std rF.stage Type).exists_rep z.L
  obtain ⟨rJ,J,m⟩:=(rep_std rL.stage (Type 3)).exists_rep I.obj
  obtain ⟨rS,S,gs⟩:=(rep_arr m (rep_std rJ.stage Stamp)).exists_rep s
  obtain ⟨rT,T,gt⟩:=(rep_arr (m.reidx rS) (rep_std rS.stage Stamp)).exists_rep t
  obtain ⟨rP,P,gp⟩:=(rep_arr ((m.reidx rS).reidx rT) (rep_std rT.stage Nat.Primes)).exists_rep p
  obtain ⟨rU,U,ga⟩:=(rep_arr (((m.reidx rS).reidx rT).reidx rP) (rep_std rP.stage GermKit.D)).exists_rep a
  obtain ⟨rV,V,gb⟩:=(rep_arr ((((m.reidx rS).reidx rT).reidx rP).reidx rU) (rep_std rU.stage GermKit.D)).exists_rep b
  have c:=(((((((((c.reidx rD).reidx rF).reidx rL).reidx rJ).reidx rS).reidx rT).reidx rP).reidx rU).reidx rV)
  have d:=((((((((d.reidx rF).reidx rL).reidx rJ).reidx rS).reidx rT).reidx rP).reidx rU).reidx rV)
  have g:=(((((((g.reidx rL).reidx rJ).reidx rS).reidx rT).reidx rP).reidx rU).reidx rV)
  have l:=((((((l.reidx rJ).reidx rS).reidx rT).reidx rP).reidx rU).reidx rV)
  have m:=(((((m.reidx rS).reidx rT).reidx rP).reidx rU).reidx rV)
  have gs:=((((gs.reidx rT).reidx rP).reidx rU).reidx rV)
  have gt:=(((gt.reidx rP).reidx rU).reidx rV)
  have gp:=((gp.reidx rU).reidx rV)
  have ga:=(ga.reidx rV)
  refine plotByRep m (fun i y=>∃ X Y:MAt (F (rL (rJ (rS (rT (rP (rU (rV i)))))))) (L (rJ (rS (rT (rP (rU (rV i))))))) (P (rU (rV i)) y),GermKit.D.mk _ X=(U (rV i) y)∧GermKit.D.mk _ Y=(V i y)∧∃k,pairAt (C (rD (rF (rL (rJ (rS (rT (rP (rU (rV i)))))))))) (D (rF (rL (rJ (rS (rT (rP (rU (rV i))))))))) (S (rT (rP (rU (rV i)))) y) (T (rP (rU (rV i))) y) (P (rU (rV i)) y) k∧linkAt X Y k) ?_
  intro i r Y h
  have gs:=rep_ieval (m.reidx r) (rep_std r.stage Stamp) (gs.reidx r) h
  have gt:=rep_ieval (m.reidx r) (rep_std r.stage Stamp) (gt.reidx r) h
  have gp:=rep_ieval (m.reidx r) (rep_std r.stage Nat.Primes) (gp.reidx r) h
  have ga:=rep_ieval (m.reidx r) (rep_std r.stage GermKit.D) (ga.reidx r) h
  have gb:=rep_ieval (m.reidx r) (rep_std r.stage GermKit.D) (gb.reidx r) h
  have T:=matRep z (g.reidx r) gp (l.reidx r)
  refine tr_ex _ _ _ _ T ?_
  intro x u X aX
  refine tr_ex _ _ _ _ (T.reidx u) ?_
  intro y v Y aY
  refine tr_and _ _ _ _ ((rep_ibox ((T.reidx u).reidx v) (aX.reidx v)).eq_iff ((ga.reidx u).reidx v)) ?_
  refine tr_and _ _ _ _ ((rep_ibox ((T.reidx u).reidx v) aY).eq_iff ((gb.reidx u).reidx v)) ?_
  refine tr_ex (fixed ℕ) _ _ _ (rep_std v.stage ℕ) ?_
  intro k w K aK
  have c:=((((c.reidx r).reidx u).reidx v).reidx w)
  have d:=((((d.reidx r).reidx u).reidx v).reidx w)
  have g:=((((g.reidx r).reidx u).reidx v).reidx w)
  have l:=((((l.reidx r).reidx u).reidx v).reidx w)
  have gs:=(((gs.reidx u).reidx v).reidx w)
  have gt:=(((gt.reidx u).reidx v).reidx w)
  have gp:=(((gp.reidx u).reidx v).reidx w)
  exact tr_and _ _ _ _ (pairRep z c d gs gt gp aK) (linkRep z g gp l ((aX.reidx v).reidx w) (aY.reidx w) aK)
 exact lift hs ht hp hA hB
end Params
namespace Sync
variable {z:Plates true} [Rooted z] {U} (w:Sync z U)
include w
theorem focus {s t r u p} (v:z.Sight s t r u p):
  (z.focus s t r u p).image (z.glaze U s t p)≤z.glaze U r u p:=by
 obtain ⟨_,h,a,b,j⟩:=v
 rw [Plates.glaze,←Hom.image_comp,(z.focus_comm h a b j).1,Hom.image_comp]
 exact Hom.image_mono _ (w.resY h.low h.has a z.valid_canon)
theorem beam {s t p A B} (v:z.Shines s t p A B):
  (z.beam s t p A B).image (z.glaze U s t p)≤z.glaze U s t p:=by
 obtain ⟨_,h,a,b,c,d,e⟩:=v
 rw [Plates.glaze,←Hom.image_comp,(z.beam_comm h a b c d e).1,Hom.image_comp]
 exact Hom.image_mono _ (w.fly h.low h.has z.valid_canon z.valid_canon
  (z.flies_coherent a c le_rfl le_rfl s))
end Sync
end Square
namespace QPrice
open Transcendence.Tensor ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
lemma width_ge_arch (p:QPrice S v false k) (hv:v 2=2)
  {s:Finset S} (hs:s.Nonempty):k≤p.width s:=by
 obtain ⟨a,ha⟩:=hs
 exact (p.width_singleton_arch hv a).ge.trans (p.width_mono (by simpa))
lemma soft_charge {I:Type} [Fintype I] (hk:0<k) {w:ℝ} (hw:0<w)
   (t:I→K):
   soft w (fun i=>scaleBot k (logBot (v (t i))))=
    scaleBot w (logBot (∑i,v (t i)^(k/w))):=by
 rw [soft,ite_eq_right hw.ne']
 refine congrArg _ (congrArg _ (Finset.sum_congr rfl (fun i _=> ?_)))
 rw [scaleBot_scaleBot]
 rcases (v.nonneg (t i)).eq_or_lt with h | h
 · rw [←h,logBot_zero,scaleBot_bot,Real.zero_rpow (by positivity)]
   rfl
 · rw [Real.rpow_def_of_pos h,logBot_of_ne_zero h.ne',scaleBot_coe,expBot_coe,
    div_eq_inv_mul,mul_comm (Real.log _)]
lemma atom_arch {X:Type} [Fintype X] (p:QPrice S v false k)
  (hk:0<k) (hv:v 2=2) (a:S) (T:X→K):
  p.val (Layout.atom a X) T=scaleBot k (logBot (∑x,v (T x))):=by
 rw [p.val_atom,p.width_singleton_arch hv,soft_charge hk hk,div_self hk.ne']
 simp
lemma complex_kernel {X Y:Type} [Fintype X] [Fintype Y]
  {L:Layout S X} {M:Layout S Y} {T:X→ℂ} {U:Y→ℂ}
  (p:QPrice S (NormedField.toAbsoluteValue ℂ) false k)
  {c:ℝ} (hc:0≤c) {f:X×Y→ℂ} (hf:(L.prod M).Pure f)
  (hi: ∀x,∑y,‖f (x,y)‖ ≤c)
  (h: ∀y,U y= ∑x,T x*f (x,y)):
  p.val M U≤ scaleBot k (logBot c)+p.val L T:=by
 have e:NormedField.toAbsoluteValue ℂ (c:ℂ)=c:=by
  change ‖(c:ℂ)‖ =_
  simp [abs_of_nonneg hc]
 rw [←e]
 refine p.bounded_kernel _ hf (fun x=> ?_) h
 rw [e,ColumnBound.false_iff]
 exact hi x
end QPrice
namespace QPrice
open Transcendence.Tensor ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
variable {w:AbsoluteValue K ℝ} {W:Finset S→ℝ}
def toPrice (p:QPrice S v true k) (hw:IsNonarchimedean w)
  (e: ∀c,scaleBot k (logBot (v c))=logBot (w c)):
  Price p.width w where
 val:=p.val
 ultra:=hw
 val_eq_bot:=p.val_eq_bot
 val_tmul:=p.val_tmul
 val_smul L c T:=by rw [p.val_smul,e]
 mono_kernel:=by
  intro X Y _ _ L M T U f hf hi h
  let:=Fintype.ofFinite Y
  refine (p.na_kernel (b:=0) hf ?_ h).trans (zero_add _).le
  intro i
  rw [e,←logBot_one]
  exact logBot_mono (w.nonneg _) (hi i)
 width_nonneg s _:=p.width_nonneg s
 width_singleton:=p.width_singleton_na
 direct:=p.direct
def ofPrice (q:Price W w) (hk:0≤k)
  (e: ∀c,scaleBot k (logBot (v c))=logBot (w c)):
  QPrice S v true k where
 val:=q.val
 val_eq_bot:=q.val_eq_bot
 val_tmul:=q.val_tmul
 val_smul L c T:=by rw [q.val_smul,e]
 mono_kernel hf hi h:=by
  refine q.mono_kernel hf ?_ h
  rintro ⟨x,y⟩
  rw [←logBot_le_logBot (w.nonneg _) zero_le_one,←e]
  simpa using scaleBot_mono hk
   (logBot_mono (v.nonneg _) (ColumnBound.true_iff.mp (hi x) y))
 binary s hs:=⟨_,fun _ hL=>q.val_add_le hs hL⟩
lemma ofPrice_width (q:Price W w) (hk:0≤k)
  (e: ∀c,scaleBot k (logBot (v c))=logBot (w c))
  {s:Finset S} (hs:s.Nonempty):(ofPrice q hk e).width s=W s:=by
 classical
 have:Nonempty (↥s):=hs.to_subtype
 rw [←mul_left_inj' (Real.log_pos (show (1:ℝ)< Fintype.card Bool by simp)).ne',
  ←WithBot.coe_eq_coe,←val_shared]
 simpa [ofPrice,Nat.card_eq_fintype_card] using
  q.val_shared (Subtype.val:s→S) Bool
def toUnitPrice (p:QPrice S v true 1) (hv:IsNonarchimedean v):
 Price p.width v:=toPrice p hv (by simp)
def ofUnitPrice (q:Price W v):QPrice S v true 1:=
 ofPrice q zero_le_one (by simp)
lemma exists_target (hv:IsNonarchimedean v) (hk:0≤k):
  ∃w:AbsoluteValue K ℝ,IsNonarchimedean w∧
   ∀c,scaleBot k (logBot (v c))=logBot (w c):=by
 let f x:=expBot (scaleBot k (logBot (v x)))
 have m {x y} (h:v x≤v y):f x≤f y:=
  expBot_le_expBot.mpr (scaleBot_mono hk (logBot_mono (v.nonneg _) h))
 have hu:IsNonarchimedean f:=fun x y=>
  le_max_iff.mpr ((le_max_iff.mp (hv x y)).imp m m)
 have hpos x:0≤f x:=expBot_nonneg _
 let w:AbsoluteValue K ℝ:={
  toFun:=f
  map_mul':=by intros;simp only [f,map_mul,logBot_mul,scaleBot_add,expBot_add]
  nonneg':=hpos
  eq_zero':=by intro x;simp [f]
 ,add_le':=fun x y=>(hu x y).trans
   (max_le (le_add_of_nonneg_right (hpos y)) (le_add_of_nonneg_left (hpos x)))
 }
 exact ⟨w,hu,fun _=>(logBot_expBot _).symm⟩
end QPrice
namespace Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def n:= ⌈200*s.R⌉₊
lemma nhi:(s.n:ℝ)≤201*s.R:=
 (Nat.ceil_lt_add_one (show 0≤200*s.R by linarith [s.R0])).le.trans
  (by linarith [s.highR])
def tail:Strip (.wide (K:=K)) s.n s.fine:=
 (Strip.peel _ _ (fun _=>0)).choose
lemma tail_exact (y:s.alphabet):s.tail.error y.val=0:=by
 have hwidth:exp (s.fine-s.n)<1:=by
  apply exp_lt_one_iff.mpr
  have:200*s.R≤ s.n:=Nat.le_ceil _
  linarith [s.narrow,s.fine_small,s.R0]
 have hy:Zoom.Bound .wide s.fine (y.val:K):=by
  refine ⟨⟨y.val,rfl⟩,fun σ _=> ?_⟩
  apply (norm_le_har (s.little y σ) (s.little y _)).trans
  linarith [s.room,s.err_nonneg,exp_pos s.fine]
 have he:Zoom.Bound .wide (s.fine-s.n) (s.tail.error y.val):=
  ((Strip.peel _ _ (fun _=>0)).choose_spec _ hy).1
 obtain ⟨z,e⟩:=he.integral
 rw [e] at he ⊢
 exact tiny_zero z (fun σ=>(he.norm σ trivial).trans_lt hwidth)
abbrev Key:=(Arch K×Fin s.J×Bool)⊕(Fin s.n×Chip (.wide (K:=K)))
lemma key_count:(Fintype.card s.Key:ℝ)≤ s.tokens:=by
 have hh:=s.H0
 have hr:=s.R0
 simp [Key,arch_count]
 calc
  _≤ s.H*(21*s.R*2)+201*s.R*s.H:=by
   gcongr
   · exact s.highD
   · exact s.Jhi
   · exact s.nhi
   · exact s.highN
  _≤ s.tokens:=by unfold tokens;nlinarith [mul_pos hh hr]
def coeff:s.Key→K
 | .inl (τ,i,b)=>s.stone τ i b
 | .inr (i,j)=>s.tail.c i j
def bit (a:s.Map) (y:s.alphabet):s.Key→ℤ
 | .inl (τ,i,b)=>if b=a τ i then 1 else 0
 | .inr (i,j)=>s.tail.bit i j y.val
lemma bits (a y t):s.bit a y t=0∨s.bit a y t=1:=by
 rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
 · rw [bit];split<;> simp
 · exact s.tail.bits ..
lemma coeff_half (t):Half (s.coeff t):=by
 rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
 · exact Half.integral _
 · obtain ⟨x,h⟩:=(s.tail.size i j).integral
   rw [coeff,h]
   exact Half.integral _
lemma repr (a y): ∑t,s.coeff t*s.bit a y t=s.boost a y:=by
 simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,bit,
  s.tail.repr (s.tail_exact y)]
 simp [boost]
open scoped Classical in
def fare (v:Row K):s.Key→ℝ
 | .inl (τ,i,_)=>if row τ=v then i.val/(32*s.M) else s.P
 | .inr _=>s.P
lemma fare_nonneg (v t):0≤ s.fare v t:=by
 have hp:=s.P0
 have hm:0< s.M:=by linarith [s.hM]
 rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
 · rw [fare]
   split<;> positivity
 · exact hp.le
lemma fare_le (v t):s.fare v t≤ s.P:=by
 rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
 · rw [fare]
   split
   · rw [div_le_iff₀ (by linarith [s.hM])]
     calc
      _≤(s.J:ℝ):=by exact_mod_cast i.isLt.le
      _≤32*s.R:=by linarith [s.Jhi,s.R0]
      _=_:=by unfold R;ring
   · exact le_rfl
 · exact le_rfl
lemma posted (v t) (ht:s.fare v t≤100*s.g)
   (a a':s.Map) (y y') (ha: ∀σ,row σ=v→a σ=a' σ):
   s.bit a y t=s.bit a' y' t:=by
 have h:100*s.g< s.P:=by linarith [s.gP,s.g0]
 rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
 · rw [fare] at ht
   split at ht
   · rename_i e
     rw [bit,bit,ha _ e]
   · exact (h.not_ge ht).elim
 · exact (h.not_ge ht).elim
lemma coeff_small (σ:Arch K) (t):
   ‖σ (s.coeff t)‖ ≤exp (s.W-4*s.M*s.fare (row σ) t):=by
 let q:=s.W-4*s.M*s.fare (row σ) t
 have hm:0< s.M:=by linarith [s.hM]
 have hq:s.fine≤q:=by
   have h:=mul_le_mul_of_nonneg_left (s.fare_le (row σ) t)
    (show 0≤4*s.M by positivity)
   rw [mul_assoc 4 s.M s.P] at h
   change _≤4*s.R at h
   unfold q
   linarith [s.fine_small,s.R0]
 change _≤exp q
 rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
 · have hr:HR.rad K≤exp q/2:=by
    linarith [s.highRad,s.HR_le,s.fine_big,s.R0,add_one_le_exp q]
   rw [coeff]
   suffices hh: ∀γ,row γ=row σ→ |har γ (s.stone τ i b)| ≤exp q from
    norm_le_har (hh _ rfl) (hh _ (row_star _))
   intro γ hg
   have ht: |s.target τ i b γ| ≤exp q/4:=by
    rw [target]
    split
    · subst γ
      unfold q
      rw [fare,ite_eq_left hg,step_abs,jump]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [exp_le_exp,sub_le_sub_iff_left]
      calc
       _=i.val*(1/8:ℝ):=by field_simp;ring
       _≤_:=mul_le_mul_of_nonneg_left (by linarith [ln2_dn]) (Nat.cast_nonneg _)
    · rw [abs_zero];positivity
   rw [←sub_add_cancel (har γ (s.stone τ i b)) (s.target τ i b γ)]
   apply (abs_add_le ..).trans
   have step: |har γ (s.stone τ i b)-s.target τ i b γ| ≤exp q/2:=
    (HR.approx_close ..).trans hr
   linarith [exp_pos q]
 · rw [coeff]
   apply ((s.tail.size i j).norm σ trivial).trans
   rw [exp_le_exp]
   exact (sub_le_self _ (Nat.cast_nonneg _)).trans hq
lemma fares [IsTotallyComplex K] (v:Row K):
  ∑t,exp (-(s.fare v t))≤ s.L*exp s.g:=by
 classical
 let bonus:s.Key→ℝ
  | .inl (τ,i,_)=>if row τ=v then exp (0-i.val/(32*s.M)) else 0
  | .inr _=>0
 have bound t:exp (-(s.fare v t))≤exp (-s.P)+bonus t:=by
  rcases t with ⟨τ,i,b⟩ | ⟨i,j⟩
  · by_cases e:row τ=v<;> simp [bonus,fare,e,(exp_pos _).le]
  · simp [bonus,fare]
 have bs: ∑t,bonus t≤4*(1+32*s.M):=by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,bonus,Finset.sum_const,
    Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,mul_zero]
  rw [add_zero,Finset.sum_comm]
  simp only [←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,row_filter,
    nsmul_eq_mul]
  have h:=geometric s.J 0 (show 0<32*s.M by linarith [s.hM])
  rw [exp_zero] at h
  push_cast
  linarith
 apply (Finset.sum_le_sum (fun t _=>bound t)).trans
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 have tv:Fintype.card s.Key*exp (-s.P)≤(s.L:ℝ):=by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact s.key_count.trans s.tokens_bound
 apply (add_le_add tv bs).trans
 calc
  _≤ s.L*(5+128*s.A):=by unfold M;linarith [s.hL]
  _≤_:=by
    gcongr
    linarith [s.hg,s.largeC,s.hA,add_one_le_exp s.g]
end Stage
end Sharp.Encoder.Payload
namespace Square
open NSA Growth HX ScaleSeq HX.Obj
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} [C.Rolls]
variable {X Y:C.Obj} {S L U:X.Sub}
theorem crop_gap
  {f:(HX.Hom (X) (X))} {g:(HX.Hom (Y) (Y))} {p:(HX.Hom (S.obj) (Y))}
  (mount:Mounts f g p p)
  {d B k m} (e:S=X.rollIm d) (fx:X.Free B k) (fu:U.Free B m)
  (h:L≤U):
  (drip p U).leak g.range-(drip p L).leak g.range≤
   U.leak (L⊔f.range):=by
 have pre:S.inc.preimage (U.roll d)=S.inc.preimage U:=by
  rw [←fu.inf_rollIm fx,←e]
  apply Obj.Sub.ext
  intro x
  simp
 have post:
   p.image (S.inc.preimage ((L⊔f.range).roll d))≤drip p L⊔g.range:=by
  apply Hom.image_le.mpr
  intro s a ha
  obtain ⟨_,v,av⟩:=Sub.mem_roll.mp (Hom.mem_preimage.mp ha)
  obtain ⟨x,xl,_,fy,rfl⟩:=Sub.mem_sup.mp v
  obtain ⟨y,rfl⟩:=Hom.mem_range.mp fy
  have v (z:X.El s):((S).contains (z.roll d)):=by rw [e];exact mem_rollIm.mpr ⟨_,rfl⟩
  obtain ⟨t,i,j⟩:=mount.lift (S.inObj _ (v y))
  have:a=S.inObj _ (v x)+t:=S.inc_injective (by simpa [i] using av.symm)
  rw [Hom.mem_preimage,this,Hom.apply_add,j]
  exact Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨_,Hom.mem_preimage.mpr
   (by simpa using L.roll_mem d xl),rfl⟩,_,Hom.mem_range.mpr ⟨_,rfl⟩,rfl⟩
 refine le_trans ?_ (Sub.leak_roll_le _ _ d)
 refine le_trans ?_ (S.inc.leak_preimage_le ..)
 rw [pre]
 refine le_trans ?_ (p.leak_image_le ..)
 refine le_trans ?_ (Sub.leak_anti_right _ post)
 change _≤(drip p U).leak _
 rw [Sub.leak_eq,Sub.leak_eq,Sub.leak_eq,←sup_assoc,
  sup_eq_left.mpr (drip_mono p h)]
 linarith
end
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
theorem wind_gap {s p} (hs:z.Live s) (hp:z.Has p) {e} (he:z.Seat e):
  z.G.res (z.fare p e*s.nu)*b.amount≤
   (z.knot₂ b.U s p).leak (z.knot₂ b.L s p⊔(z.wind₂ s p e).range):=by
 have h:Mounts (z.wind₂ s p e) (z.powY s p .canon e) _ _:=
  z.pour_ver hs hp z.zero_seat z.valid_canon z.valid_canon (z.ok_powMat p e) (z.flies_pow ..)
 unfold amount
 rw [mul_comm,sub_mul,←b.syncU.pow_cost hs hp z.valid_canon he,
  ←b.syncL.pow_cost hs hp z.valid_canon he]
 exact crop_gap h (z.tray_base hs hp) (z.free_Y₂_mass hs hp)
  (b.syncU.free_knot₂ hs hp) (z.knot₂_mono b.le ..)
end Span
end Square
namespace Square
open NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
theorem fx_mu {s} (hs:z.Live s):
  Frames (b.rx s.mu) (z.restrict b.L s.mu) (z.restrict b.U s.mu):=
 b.fx ⟨s.mu_pos.le,by
  have h:z.basic.Mod z.floorWide:=(show z.u.mid z.basic<z.basic from (Scale.mid_gap z.gaps_basic.1).2).le
  refine hs.lt.le.trans (le_of_not_gt fun t=>z.ledge_gaps.2.2.1 ?_)
  refine Grow.trans (Grow.of_abs_le ?_) h
  rw [abs_of_pos (one_pos.trans z.ledge_gaps.1),abs_of_pos (one_pos.trans z.gaps_floorWide.1)]
  exact t.le⟩
def etch_vx (x y:fixed ℝ) (A:z.mat):HX.Hom (b.sheets.V x) (b.sheets.V y):=
 etch (b.rx x) (b.rx y) (z.vx x y A)
  (z.Hatch x y A) (by
   intro hj
   exact Preserves.between
    (b.fx hj.1) (b.fx hj.2.1)
    (b.syncL.vx (z.hatch_pass hj))
    (b.syncU.vx (z.hatch_pass hj)))
set_option synthInstance.maxSize 2048 in
def etch_vy (p:HPrime) (x y:fixed ℝ) (A:z.mat):HX.Hom (b.sheets.Vy x p) (b.sheets.Vy y p):=
 etch (b.rf x p) (b.rf y p) (z.vy p x y A)
  (z.Has p∧z.Hatch x y A) (by
   rintro ⟨hp,hj⟩
   exact Preserves.between
    (b.ff hj.1 hp) (b.ff hj.2.1 hp)
    (b.syncL.vy hp (z.hatch_pass hj))
    (b.syncU.vy hp (z.hatch_pass hj)))
set_option synthInstance.maxSize 2048 in
def etch_vy₂ (p:HPrime) (x y:fixed ℝ) (A:z.mat):HX.Hom (b.sheets.V₂ x p) (b.sheets.V₂ y p):=
 etch (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A)
  (z.Has p∧z.Hatch x y A) (by
   rintro ⟨hp,hj⟩
   exact Preserves.between
    (b.ff₂ hj.1 hp) (b.ff₂ hj.2.1 hp)
    (b.syncL.vy₂ hp (z.hatch_pass hj))
    (b.syncU.vy₂ hp (z.hatch_pass hj)))
def etch_ev (s:Slot) (x:fixed ℝ):HX.Hom (b.sheets.V x) (b.sheets.X s):=
 etch (b.rx x) (b.rx s.mu) (z.ev s x)
  (z.Live s∧z.Slim x) (by
   rintro ⟨hs,hx⟩
   exact Preserves.between
    (b.fx hx) (b.fx_mu hs)
    (b.syncL.ev hs (z.slim_width hx))
    (b.syncU.ev hs (z.slim_width hx)))
def etch_br (s:Slot) (A:z.branch):HX.Hom (b.sheets.X s) (b.sheets.X s):=
 etch (b.rx s.mu) (b.rx s.mu) (z.br s A)
  (z.Live s∧z.ListB A) (by
   rintro ⟨hs,hd⟩
   exact Preserves.between
    (b.fx_mu hs) (b.fx_mu hs)
    (b.syncL.br hs (z.listed hd))
    (b.syncU.br hs (z.listed hd)))
def etch_res (s t:Slot):HX.Hom (b.sheets.X s) (b.sheets.X t):=
 etch (b.rx s.mu) (b.rx t.mu) (z.res s t)
  (z.Live s∧t≤ s) (by
   rintro ⟨hs,ht⟩
   exact Preserves.between
    (b.fx_mu hs) (b.fx_mu (hs.mono ht))
    ((b.syncL.res hs ht).le)
    ((b.syncU.res hs ht).le))
def etch_rad (s:Slot) (r:fixed ℝ):HX.Hom (b.sheets.X s) (b.sheets.X s):=
 etch (b.rx s.mu) (b.rx s.mu) (z.rad s r)
  (z.Live s) (by
   intro hs
   exact Preserves.between
    (b.fx_mu hs) (b.fx_mu hs)
    ((b.syncL.cold hs).stable r)
    ((b.syncU.cold hs).stable r))
private abbrev etchedVy (x:fixed ℝ) (p:HPrime):z.H.Obj:=b.sheets.Vy x p
set_option synthInstance.maxSize 2048 in
def etch_ey (s:Slot) (p:HPrime) (x:fixed ℝ):HX.Hom (b.etchedVy x p) (b.hot s p .canon):=
 etch (b.rf x p) (b.ry s p .canon) (z.ey s p x)
  (z.Live s∧z.Has p∧z.Slim x) (by
   rintro ⟨hs,hp,hx⟩
   exact Preserves.between
    (b.ff hx hp) (b.fy hs hp .canon)
    (b.syncL.ey hs hp (z.slim_width hx))
    (b.syncU.ey hs hp (z.slim_width hx)))
set_option synthInstance.maxSize 2048 in
def etch_resY (s t p m):=
 etch (b.ry s p m) (b.ry t p m) (z.resY s t p m)
  (z.Live s∧z.Has p∧t≤ s∧z.Board m) (by
   rintro ⟨hs,hp,ht,hm⟩
   exact Preserves.between
    (b.fy hs hp m) (b.fy (hs.mono ht) hp m)
    (b.syncL.resY hs hp ht (z.valid hm))
    (b.syncU.resY hs hp ht (z.valid hm)))
set_option synthInstance.maxSize 2048 in
def etch_radY (s p m r):=
 etch (b.ry s p m) (b.ry s p m) (z.radY s p m r)
  (z.Live s∧z.Has p∧z.Board m) (by
   rintro ⟨hs,hp,hm⟩
   exact Preserves.between
    (b.fy hs hp m) (b.fy hs hp m)
    ((b.syncL.hot hs hp (z.valid hm)).stable r)
    ((b.syncU.hot hs hp (z.valid hm)).stable r))
set_option synthInstance.maxSize 2048 in
def etch_fly (s p m n A):=
 etch (b.ry s p m) (b.ry s p n) (z.fly s p m n A)
  (z.Live s∧z.Has p∧z.Board m∧z.Board n∧z.Flies s p m n A) (by
   rintro ⟨hs,hp,hm,hn,hf⟩
   exact Preserves.between
    (b.fy hs hp m) (b.fy hs hp n)
    (b.syncL.fly hs hp (z.valid hm) (z.valid hn) hf)
    (b.syncU.fly hs hp (z.valid hm) (z.valid hn) hf))
private abbrev etchedV₂ (x:fixed ℝ) (p:HPrime):z.H.Obj:=b.sheets.V₂ x p
set_option synthInstance.maxSize 2048 in
def etch_ey₂ (s:Slot) (p:HPrime) (x:fixed ℝ):HX.Hom (b.etchedV₂ x p) (b.hot₂ s p):=
 etch (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x)
  (z.Live s∧z.Has p∧z.Slim x) (by
   rintro ⟨hs,hp,hx⟩
   exact Preserves.between
    (b.ff₂ hx hp) (b.fy₂ hs hp)
    (b.syncL.ey₂ hs hp (z.slim_width hx))
    (b.syncU.ey₂ hs hp (z.slim_width hx)))
set_option synthInstance.maxSize 2048 in
def etch_ver₂ (s p A):=
 etch (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A)
  (z.Live s∧z.Has p∧z.OK A) (by
   rintro ⟨hs,hp,ho⟩
   exact Preserves.between
    (b.fy₂ hs hp) (b.fy₂ hs hp)
    (b.syncL.ver₂ hs hp ho)
    (b.syncU.ver₂ hs hp ho))
set_option synthInstance.maxSize 2048 in
def etch_res₂ (s t p):=
 etch (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p)
  (z.Live s∧z.Has p∧t≤ s) (by
   rintro ⟨hs,hp,ht⟩
   exact Preserves.between
    (b.fy₂ hs hp) (b.fy₂ (hs.mono ht) hp)
    ((b.syncL.res₂ hs hp ht).le)
    ((b.syncU.res₂ hs hp ht).le))
def etch_cut (p:HPrime) (x y:fixed ℝ):HX.Hom (b.sheets.Vy x p) (b.sheets.Vy y p):=
 etch (b.rf x p) (b.rf y p) (z.cut p x y)
  (z.Has p∧z.Slim x∧z.Slim y∧Params.Near y x) (by
   rintro ⟨hp,hx,hy,hk⟩
   exact Preserves.between
    (b.ff hx hp) (b.ff hy hp)
    (b.syncL.cut hp (z.slim_width hy) (z.slim_width hx) (z.near hk)).le
    (b.syncU.cut hp (z.slim_width hy) (z.slim_width hx) (z.near hk)).le)
def etch_arc (p:HPrime) (x a r:fixed ℝ):HX.Hom (b.sheets.Vy x p) (b.sheets.Vy x p):=
 etch (b.rf x p) (b.rf x p) (z.arc p x a r)
  (z.Has p∧z.Slim x∧0<(a:(NSA.fixed ℝ))) (by
   rintro ⟨hp,hx,ha⟩
   exact Preserves.between
    (b.ff hx hp) (b.ff hx hp)
    (b.syncL.arc hp hx ha r)
    (b.syncU.arc hp hx ha r))
set_option synthInstance.maxSize 2048 in
def etch_lo (s t p):=
 etch (b.ry s p .canon) (b.rl s t p) (z.lo s t p)
  (z.Wraps s t p) (by
   intro hw
   exact Preserves.between
    (b.fy hw.choose_spec.low hw.choose_spec.has .canon) (b.fl hw.choose_spec)
    (le_rfl)
    (le_rfl))
set_option synthInstance.maxSize 2048 in
def etch_hi (s t p):=
 etch (b.ry t p .canon) (b.rl s t p) (z.hi s t p)
  (z.Wraps s t p) (by
   intro hw
   exact Preserves.between
    (b.fy hw.choose_spec.high hw.choose_spec.has .canon) (b.fl hw.choose_spec)
    ((b.syncL.hi hw.choose_spec).le)
    ((b.syncU.hi hw.choose_spec).le))
set_option synthInstance.maxSize 2048 in
def etch_focus (s t r u p):=
 etch (b.rl s t p) (b.rl r u p) (z.focus s t r u p)
  (z.Sight s t r u p) (by
   intro hsight
   exact Preserves.between
    (b.fl hsight.choose_spec.1) (b.fl hsight.choose_spec.2.2.2)
    (b.syncL.focus hsight)
    (b.syncU.focus hsight))
set_option synthInstance.maxSize 2048 in
def etch_beam (s t p A B):=
 etch (b.rl s t p) (b.rl s t p) (z.beam s t p A B)
  (z.Shines s t p A B) (by
   intro hbeam
   exact Preserves.between
    (b.fl hbeam.choose_spec.1) (b.fl hbeam.choose_spec.1)
    (b.syncL.beam hbeam)
    (b.syncU.beam hbeam))
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 2048 in
private theorem allE:Legal b.etch_vx∧Legal b.etch_vy∧Legal b.etch_vy₂∧Legal b.etch_ev∧Legal b.etch_br∧Legal b.etch_res∧Legal b.etch_rad∧Legal b.etch_ey∧Legal b.etch_resY∧Legal b.etch_radY∧Legal b.etch_fly∧Legal b.etch_ey₂∧Legal b.etch_ver₂∧Legal b.etch_res₂∧Legal b.etch_cut∧Legal b.etch_arc∧Legal b.etch_lo∧Legal b.etch_hi∧Legal b.etch_focus∧Legal b.etch_beam:=by
 have rx {I:Probe} {u:I→fixed ℝ} (j:Plot u):=And.intro (z.legal_V.map j) (And.intro (b.sheets.legal_V.map j) (b.legal_rx.map j))
 have rf {I:Probe} {u:I→fixed ℝ} {v:I→HPrime} (j:Plot u) (k:Plot v):=And.intro ((z.legal_Vy.map j).app k) (And.intro ((b.sheets.legal_Vy.map j).app k) ((b.legal_rf.map j).app k))
 have rf₂ {I:Probe} {u:I→fixed ℝ} {v:I→HPrime} (j:Plot u) (k:Plot v):=And.intro ((z.legal_V₂.map j).app k) (And.intro ((b.sheets.legal_V₂.map j).app k) ((b.legal_rf₂.map j).app k))
 have ry {I:Probe} {u:I→Slot} {v:I→HPrime} {w:I→Mode} (j:Plot u) (k:Plot v) (l:Plot w):=And.intro (((z.legal_Y.map j).app k).app l) (And.intro (((b.legal_hot.map j).app k).app l) (((b.legal_ry.map j).app k).app l))
 have ry₂ {I:Probe} {u:I→Slot} {v:I→HPrime} (j:Plot u) (k:Plot v):=And.intro ((z.legal_Y₂.map j).app k) (And.intro ((b.legal_hot₂.map j).app k) ((b.legal_ry₂.map j).app k))
 have rl {I:Probe} {u:I→Slot} {v:I→Slot} {w:I→HPrime} (j:Plot u) (k:Plot v) (l:Plot w):=And.intro (((z.legal_Lens.map j).app k).app l) (And.intro (((b.legal_lens.map j).app k).app l) (((b.legal_rl.map j).app k).app l))
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals
  refine legal_fun fun _ _ x=>plot_fun fun _ r _ i=>?_
  have a:=x.reindex r
  try
   refine plot_fun fun _ q _ c=>?_
   have a:=a.reindex q
   have i:=i.reindex q
   try
    refine plot_fun fun _ u _ d=>?_
    have a:=a.reindex u
    have i:=i.reindex u
    have c:=c.reindex u
    try
     refine plot_fun fun _ v _ e=>?_
     have a:=a.reindex v
     have i:=i.reindex v
     have c:=c.reindex v
     have d:=d.reindex v
 · exact pe (rx a) (rx i) (((z.legal_vx.map a).app i).app c) (((z.legal_hatch.map a).app i).app c)
 · exact pe (rf i a) (rf c a) ((((z.legal_vy.map a).app i).app c).app d) ((legal_and.map (z.lpHas.map a)).app (((z.legal_hatch.map i).app c).app d))
 · exact pe (rf₂ i a) (rf₂ c a) ((((z.legal_vy₂.map a).app i).app c).app d) ((legal_and.map (z.lpHas.map a)).app (((z.legal_hatch.map i).app c).app d))
 · exact pe (rx i) (rx (Params.lpMu.map a)) ((z.legal_ev.map a).app i) ((legal_and.map (z.lpLive.map a)).app (z.legal_slim.map i))
 · exact pe (rx (Params.lpMu.map a)) (rx (Params.lpMu.map a)) ((z.legal_br.map a).app i) ((legal_and.map (z.lpLive.map a)).app (z.lpList.map i))
 · exact pe (rx (Params.lpMu.map a)) (rx (Params.lpMu.map i)) ((z.legal_res.map a).app i) ((legal_and.map (z.lpLive.map a)).app ((Params.lpLe.map i).app a))
 · exact pe (rx (Params.lpMu.map a)) (rx (Params.lpMu.map a)) ((z.legal_rad.map a).app i) (z.lpLive.map a)
 · exact pe (rf c i) (ry a i (legal_auto Mode.canon).plot) (((z.legal_ey.map a).app i).app c) ((legal_and.map (z.lpLive.map a)).app ((legal_and.map (z.lpHas.map i)).app (z.legal_slim.map c)))
 · exact pe (ry a c d) (ry i c d) ((((z.legal_resY.map a).app i).app c).app d) ((legal_and.map (z.lpLive.map a)).app ((legal_and.map (z.lpHas.map c)).app ((legal_and.map ((Params.lpLe.map i).app a)).app (z.lpBoard.map d))))
 · exact pe (ry a i c) (ry a i c) ((((z.legal_radY.map a).app i).app c).app d) ((legal_and.map (z.lpLive.map a)).app ((legal_and.map (z.lpHas.map i)).app (z.lpBoard.map c)))
 · exact pe (ry a i c) (ry a i d) (((((z.legal_fly.map a).app i).app c).app d).app e) ((legal_and.map (z.lpLive.map a)).app ((legal_and.map (z.lpHas.map i)).app ((legal_and.map (z.lpBoard.map c)).app ((legal_and.map (z.lpBoard.map d)).app (((((z.lpFlies.map a).app i).app c).app d).app e)))))
 · exact pe (rf₂ c i) (ry₂ a i) (((z.legal_ey₂.map a).app i).app c) ((legal_and.map (z.lpLive.map a)).app ((legal_and.map (z.lpHas.map i)).app (z.legal_slim.map c)))
 · exact pe (ry₂ a i) (ry₂ a i) (((z.legal_ver₂.map a).app i).app c) ((legal_and.map (z.lpLive.map a)).app ((legal_and.map (z.lpHas.map i)).app (z.lpOK.map c)))
 · exact pe (ry₂ a c) (ry₂ i c) (((z.legal_res₂.map a).app i).app c) ((legal_and.map (z.lpLive.map a)).app ((legal_and.map (z.lpHas.map c)).app ((Params.lpLe.map i).app a)))
 · exact pe (rf i a) (rf c a) (((z.legal_cut.map a).app i).app c) ((legal_and.map (z.lpHas.map a)).app ((legal_and.map (z.legal_slim.map i)).app ((legal_and.map (z.legal_slim.map c)).app (((Params.lpOffset (Ej 30)⁻¹).map c).app i))))
 · exact pe (rf i a) (rf i a) ((((z.legal_arc.map a).app i).app c).app d) ((legal_and.map (z.lpHas.map a)).app ((legal_and.map (z.legal_slim.map i)).app (Params.lpPos.map c)))
 · exact pe (ry a c (legal_auto Mode.canon).plot) (rl a i c) (((z.legal_lo.map a).app i).app c) (((z.legal_wraps.map a).app i).app c)
 · exact pe (ry i c (legal_auto Mode.canon).plot) (rl a i c) (((z.legal_hi.map a).app i).app c) (((z.legal_wraps.map a).app i).app c)
 · exact pe (rl a i e) (rl c d e) (((((z.legal_focus.map a).app i).app c).app d).app e) (((((z.legal_sight.map a).app i).app c).app d).app e)
 · exact pe (rl a i c) (rl a i c) (((((z.legal_beam.map a).app i).app c).app d).app e) (((((z.legal_shines.map a).app i).app c).app d).app e)
theorem legal_etch_vx:Legal b.etch_vx:=(allE b).1
theorem legal_etch_vy:Legal b.etch_vy:=(allE b).2.1
theorem legal_etch_vy₂:Legal b.etch_vy₂:=(allE b).2.2.1
theorem legal_etch_ev:Legal b.etch_ev:=(allE b).2.2.2.1
theorem legal_etch_br:Legal b.etch_br:=(allE b).2.2.2.2.1
theorem legal_etch_res:Legal b.etch_res:=(allE b).2.2.2.2.2.1
theorem legal_etch_rad:Legal b.etch_rad:=(allE b).2.2.2.2.2.2.1
theorem legal_etch_ey:Legal b.etch_ey:=(allE b).2.2.2.2.2.2.2.1
theorem legal_etch_resY:Legal b.etch_resY:=(allE b).2.2.2.2.2.2.2.2.1
theorem legal_etch_radY:Legal b.etch_radY:=(allE b).2.2.2.2.2.2.2.2.2.1
theorem legal_etch_fly:Legal b.etch_fly:=(allE b).2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_ey₂:Legal b.etch_ey₂:=(allE b).2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_ver₂:Legal b.etch_ver₂:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_res₂:Legal b.etch_res₂:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_cut:Legal b.etch_cut:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_arc:Legal b.etch_arc:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_lo:Legal b.etch_lo:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_hi:Legal b.etch_hi:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_focus:Legal b.etch_focus:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem legal_etch_beam:Legal b.etch_beam:=(allE b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end Span
end Square
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical
variable {S T U K X:Type} [Field K] {v:AbsoluteValue K ℝ}
 {W:Finset S→ℝ}
open OAI.NumberTheory.RankCircuits
lemma minorant (q:FlexPrice T v) [Finite X] (L:Layout T X)
  (t:X→K) {w:ℝ} (hw:0<w)
  (hsoft: ∀(n:ℕ) (I:Type) (_:Fintype I) (f:I→(Fin n→X)→K),
   q.val (L.pow n) (∑i,f i)≤ soft w (fun i=>q.val (L.pow n) (f i))):
  ∃W':Finset T→ℝ,∃r:Price W' v,
   (∀{Y:Type} [Finite Y] (M:Layout T Y) u,r.val M u≤q.val M u)∧
   r.val L t=q.val L t:=by
 obtain ⟨m,hle,hfold,hpin⟩:=Envelope.exists_minorant q hw L t
 let r:QPrice T v true 1:={
  val:=m.val
  val_eq_bot:=m.val_eq_bot
  val_tmul:=m.val_tmul
  val_smul:=by simp [m.val_smul]
  mono_kernel hf hi:=m.mono_kernel hf (fun ⟨x,y⟩=>ColumnBound.true_iff.mp (hi x) y)
  binary _ _:=by
   refine ⟨w*Real.log (Fintype.card Bool),?_⟩
   intro Y _ L _ t u
   let f (b:Bool):=if b then t else u
   rw [show t+u= ∑b,f b by simp [f]]
   exact (hfold L f).trans (soft_le_add_log_card hw.le (by rintro (_|_)<;> simp [f]))
 }
 refine ⟨_,r.toUnitPrice m.ultra,hle,(hle _ _).antisymm ?_⟩
 by_contra! hlt
 obtain ⟨n,I,_,f,hf,hh⟩:=(hpin _ hlt).exists
 have h:=hsoft n I inferInstance f
 rw [hf,q.val_tpow] at h
 exact h.not_gt hh
variable [Nonempty S] (p:Price W v) (q:FlexPrice T v) (a:S→T)
structure Pin (S K:Type) [Field K] where
 X:Type
 [fin:Finite X]
 lay:Layout S X
 t:X→K
 nz:t≠0
local instance cabLaunchInst1225x1:(fun {t:Sort _} (_:t)=>t) (@Pin.fin):= @Pin.fin
def Pin.holds (i:Pin S K):Prop:=
 q.val (i.lay.map a) i.t=p.val i.lay i.t
def Minor (q r:FlexPrice T v):Prop:=
 ∀{X:Type} [Finite X] (L:Layout T X) t,r.val L t≤q.val L t
variable (he: ∀{X:Type} [Finite X] (L:Layout S X) t,
 q.val (L.map a) t=p.val L t)
include he
lemma minor_one (i:Pin S K):
  ∃W':Finset T→ℝ,∃r:Price W' v,Minor q r.toFlexPrice∧i.holds p r.toFlexPrice a:=by
 let s:=insert (Classical.arbitrary S) i.lay.finite_supp.toFinset
 have hs:s.Nonempty:=Finset.insert_nonempty ..
 let w:=if W s=0 then 1 else W s
 have hw:0<w:=by
  unfold w
  split
  · exact zero_lt_one
  · exact lt_of_le_of_ne (p.width_nonneg _ hs) (Ne.symm ‹_›)
 obtain ⟨W',r,h1,h2⟩:=minorant q (i.lay.map a) i.t hw (by
  intro n I _ f
  rw [show (i.lay.map a).pow n=(i.lay.pow n).map a from (Layout.map_pi ..).symm]
  simp only [he]
  refine (p.val_sum_le_soft hs ((i.lay.supp_pow n).trans (by simp [s])) f).trans ?_
  unfold w
  split
  · rename_i h
    rw [h,soft_zero]
    exact Finset.sup_le fun j _=>le_soft zero_le_one (fun k=>p.val _ (f k)) j
  · exact le_rfl)
 exact ⟨W',r,h1,h2.trans (he _ _)⟩
lemma minor_finite (s:Finset (Pin S K)):
  ∃W':Finset T→ℝ,∃r:Price W' v,
   Minor q r.toFlexPrice∧ ∀i∈s,i.holds p r.toFlexPrice a:=by
 have claim: ∃i:Pin S K,∀r:FlexPrice T v,Minor q r→i.holds p r a→
   ∀j∈s,j.holds p r a:=by
  induction s using Finset.induction_on with
  | empty=>
   exact ⟨⟨Unit,Layout.atom (Classical.arbitrary S) Unit,1,one_ne_zero⟩,by simp⟩
  | @insert j s _ ih=>
   obtain ⟨i,ih⟩:=ih
   refine ⟨⟨_,i.lay.prod j.lay,_,tmul_ne_zero i.nz j.nz⟩,?_⟩
   intro r hr h
   simp only [Pin.holds,Layout.map_prod,r.val_tmul,p.val_tmul] at h
   have hi:=(hr _ _).trans_eq (he i.lay i.t)
   have hj:=(hr _ _).trans_eq (he j.lay j.t)
   rcases hi.eq_or_lt with hi'|hi'
   · rcases hj.eq_or_lt with hj'|hj'
     · intro k hk
       rcases Finset.mem_insert.mp hk with rfl|hk
       · exact hj'
       · exact ih r hr hi' _ hk
     · exact False.elim ((WithBot.add_lt_add_of_le_of_lt
         (mt r.val_eq_bot.mp i.nz) hi hj').ne h)
   · exact False.elim ((WithBot.add_lt_add_of_lt_of_le
       (mt r.val_eq_bot.mp j.nz) hi' hj).ne h)
 obtain ⟨i,hi⟩:=claim
 obtain ⟨_,r,hr,h⟩:=minor_one p q a he i
 exact ⟨_,r,hr,hi _ hr h⟩
lemma minor_ext:
   ∃W':Finset T→ℝ,∃r:Price W' v,Minor q r.toFlexPrice∧r.Extends a p:=by
 choose Ws ps hps hi using minor_finite p q a he
 let u:Ultrafilter (Finset (Pin S K)):=Ultrafilter.of atTop
 obtain ⟨_,r,hr,_⟩:=compact u ps (by
   intro x y
   refine ⟨q.real (Layout.wire x y (Fin 2)) (wire _ K)/Real.log 2,.of_forall fun s=> ?_⟩
   rw [le_div_iff₀ (Real.log_pos (by norm_num)),←WithBot.coe_le_coe]
   have hh:=(hps s (Layout.wire x y (Fin 2)) (wire _ K)).trans (q.val_le_real _ _)
   rw [(ps s).val_wire] at hh
   simpa [d] using hh)
 refine ⟨_,r,fun M u=>le_of_tendsto (hr M u) (.of_forall fun s=>hps s M u),?_⟩
 intro X _ L t
 rcases eq_or_ne t 0 with rfl|ht
 · simp
 let i:Pin S K:=⟨X,L,t,ht⟩
 refine tendsto_nhds_unique_of_eventuallyEq (hr _ _) tendsto_const_nhds ?_
 filter_upwards [show ∀ᶠ s:Finset (Pin S K) in u,{i}≤ s from Ultrafilter.of_le _ (eventually_ge_atTop ({i}:Finset (Pin S K)))]
   with s hs
 exact hi s i (hs (Finset.mem_singleton_self i))
omit he
def mix (c:ℝ) (x y:WithBot ℝ):=scaleBot (1-c) x+scaleBot c y
lemma mix_self (c:ℝ) (x:WithBot ℝ):mix c x x=x:=by
 induction x<;> simp [-WithBot.coe_mul,mix,scaleBot_coe,←WithBot.coe_add,←add_mul]
lemma mix_add (c:ℝ) (x y x' y':WithBot ℝ):
  mix c (x+x') (y+y')=mix c x y+mix c x' y':=by
 simp only [mix,scaleBot_add]
 exact add_add_add_comm ..
def blend (q r:FlexPrice T v) {c:ℝ} (hc:c∈Set.Icc 0 1):
  FlexPrice T v where
 val M u:=mix c (q.val M u) (r.val M u)
 ultra:=q.ultra
 val_eq_bot:=by simp [mix,q.val_eq_bot,r.val_eq_bot]
 val_tmul:=by intros;rw [q.val_tmul,r.val_tmul,mix_add]
 val_smul:=by intros;rw [q.val_smul,r.val_smul,mix_add,mix_self]
 mono_kernel hf hi h:=
  (add_le_add) (scaleBot_mono (sub_nonneg.mpr hc.2) (q.mono_kernel hf hi h))
   (scaleBot_mono hc.1 (r.mono_kernel hf hi h))
lemma insert_convex {W₁ W₂:Finset T→ℝ} {q:Price W₁ v} {r:Price W₂ v}
  (hq:q.Extends a p) (hr:r.Extends a p) {c:ℝ} (hc:c∈Set.Icc 0 1):
  ∃W':Finset T→ℝ,∃p':Price W' v,p'.Extends a p∧
   ∀x y,p'.d x y≤(1-c)*q.d x y+c*r.d x y:=by
 obtain ⟨_,p',hp,h⟩:=minor_ext p (blend q.toFlexPrice r.toFlexPrice hc) a (by
  intros
  change mix c _ _=_
  rw [hq _ _,hr _ _,mix_self])
 refine ⟨_,p',h,fun x y=> ?_⟩
 have hh:=hp (Layout.wire x y (Fin 2)) (wire _ K)
 change p'.val _ _≤ mix c _ _ at hh
 rw [p'.val_wire,q.val_wire,r.val_wire,mix,scaleBot_coe,scaleBot_coe,
  ←WithBot.coe_add,WithBot.coe_le_coe,←mul_assoc,←mul_assoc c,←add_mul] at hh
 exact le_of_mul_le_mul_right hh (Real.log_pos (by simp))
open WireGeometry
variable (l r:T→S) (t:T→ℝ) (ht: ∀i,t i∈Set.Icc 0 1)
include ht
lemma insert_finite (s:Finset T):
  ∃W':Finset (S⊕T)→ℝ,∃q:Price W' v,q.Extends Sum.inl p∧
    ∀i∈s,∀x,q.d (.inl x) (.inr i)≤
     (1-t i)*p.d x (l i)+t i*p.d x (r i):=by
 induction s using Finset.induction_on with
 | empty=>
  exact ⟨_,p.pull (Sum.elim id l),Extends.pull (Extends.refl p),by simp⟩
 | @insert i s hi ih=>
  obtain ⟨_,q,hq,hd⟩:=ih
  let f (x:S):S⊕T→S⊕T:=Sum.elim Sum.inl
    (fun j=>if j=i then .inl x else .inr j)
  have hh (x:S):(q.pull (f x)).Extends Sum.inl p:=Extends.pull (a:=f x) (b:=Sum.inl) hq
  obtain ⟨_,q',hq',hd'⟩:=insert_convex p Sum.inl (hh (l i)) (hh (r i)) (ht i)
  refine ⟨_,q',hq',fun j hj x=>(hd' _ _).trans ?_⟩
  rcases Finset.mem_insert.mp hj with rfl|hj
  · simp [f,hq.d]
  · simpa [f,ne_of_mem_of_not_mem hj hi,←add_mul] using hd j hj x
lemma insert_full:
  ∃W':Finset (S⊕T)→ℝ,∃q:Price W' v,q.Extends Sum.inl p∧
   ∀i,Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i):=by
 choose Ws qs hq hd using insert_finite p l r t ht
 let u:Ultrafilter (Finset T):=Ultrafilter.of atTop
 have hh (i:T): ∀ᶠ s:Finset T in u,i∈s:=
  ((eventually_ge_atTop ({i}:Finset T)).filter_mono (Ultrafilter.of_le _)).mono
   fun _ h=>h (Finset.mem_singleton_self i)
 obtain ⟨_,q,hv,hqd,_⟩:=compact u qs (by
  let x:=Classical.arbitrary S
  have hb (y): ∃C,∀ᶠ s in u,(qs s).d (.inl x) y≤C:=by
   cases y with
   | inl y=>exact ⟨_,.of_forall fun s=>(Extends.d (hq s) x y).le⟩
   | inr i=>exact ⟨_,(hh i).mono fun s hi=>hd s _ hi _⟩
  intro y z
  obtain ⟨_,hy⟩:=hb y
  obtain ⟨_,hz⟩:=hb z
  exact ⟨_,(hy.and hz).mono fun s h=>
   ((qs s).d_triangle ..).trans (add_le_add ((qs s).d_comm .. ▸ h.1) h.2)⟩)
 have he:q.Extends Sum.inl p:=
  fun L t=>tendsto_nhds_unique_of_eventuallyEq (hv _ _) tendsto_const_nhds
   (.of_forall fun s=>hq s L t)
 refine ⟨_,q,he,fun i=> ?_⟩
 have h (x):=le_of_tendsto (hqd _ _) ((hh i).mono fun s hi=>hd s _ hi x)
 have tri:=q.d_triangle (.inl (l i)) (.inr i) (.inl (r i))
 have h₁:=h (l i)
 have h₂:=h (r i)
 rw [q.d_comm,p.d_comm] at h₂
 rw [p.d_self] at h₁ h₂
 rw [Between,he.d]
 rw [he.d] at tri
 constructor<;>linarith only [tri,h₁,h₂]
omit [Nonempty S] in
theorem insert_many:
   ∃W':Finset (S⊕T)→ℝ,∃q:Price W' v,q.Extends Sum.inl p∧
    ∀i,Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i):=by
 cases isEmpty_or_nonempty T
 · exact ⟨_,p.pull (Sum.elim id l),Extends.pull (Extends.refl p),isEmptyElim⟩
 · have:Nonempty S:=Nonempty.map l inferInstance
   exact insert_full p l r t ht
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
namespace OAI.NumberTheory.RankCircuits
namespace Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
abbrev Call:=Row K×s.Key
def focus (j:s.Call):Arch K:=j.1.embedding
def t (j:s.Call):=20*s.g+s.fare j.1 j.2
lemma precise (j):20*s.g≤ s.t j:=
 le_add_of_nonneg_right (s.fare_nonneg ..)
def thin (j:s.Call):Bool:=
 !s.soft && decide (s.fare j.1 j.2≤100*s.g)
lemma thin_iff (j):s.thin j=true↔s.soft=false∧s.fare j.1 j.2≤100*s.g:=by
 simp [thin]
lemma budget [IsTotallyComplex K]:
  ∑j,exp (-(s.t j))≤dim K*s.L*exp (-s.g)/2:=by
 have hrow (v:Row K): ∑i,exp (-(s.t (v,i)))≤ s.L*exp (-s.g)/2:=by
  simp only [t,neg_add,exp_add,←Finset.mul_sum]
  calc
   _≤exp (-(20*s.g))*(s.L*exp s.g):=
    mul_le_mul_of_nonneg_left (s.fares v) (exp_pos _).le
   _=s.L*exp (-19*s.g):=by rw [mul_left_comm,←exp_add];ring_nf
   _≤_:=by
    rw [mul_div_assoc]
    have:2*exp (-19*s.g)≤exp (-s.g):=soak (by linarith [s.huge])
    gcongr
    linarith
 rw [Fintype.sum_prod_type]
 apply (Finset.sum_le_sum (fun v _=>hrow v)).trans
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
  ←mul_div_assoc,←mul_assoc]
 gcongr
 exact row_count
def margin (special:Bool):=
 (s.L:ℝ)*(if s.soft && !special then s.C*s.g else exp (-s.g))
lemma useful (sp):s.L*exp (-s.g)≤ s.margin sp:=by
 unfold margin
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 split
 · apply (exp_le_one_iff.mpr (by linarith [s.g0])).trans
   exact one_le_mul_of_one_le_of_one_le (by linarith [s.largeC,s.hA]) (by linarith [s.huge])
 · exact le_rfl
lemma margin_pos (sp):0< s.margin sp:=
 lt_of_lt_of_le (mul_pos (by exact_mod_cast s.lpos) (exp_pos _)) (s.useful sp)
def allowance (sp:Bool) (j:s.Call):=
 tokError s.m s.A (s.t j) (sp || s.thin j)
lemma allowance_le (sp) (j:s.Call):
   s.allowance sp j≤
   s.margin sp/2-10*s.g+3*s.M*s.fare j.1 j.2:=by
 have hm:0< s.M:=by linarith [s.hM]
 have hf:=s.fare_nonneg j.1 j.2
 have hg:=s.g0
 unfold allowance tokError
 split
 · have em:2*exp (-(s.t j))≤exp (-s.g):=soak (by linarith [s.precise j,s.huge])
   have h:=(mul_le_mul s.mL em (by positivity) (by positivity)).trans (s.useful sp)
   linarith [mul_nonneg hm.le hf,s.precise j]
 · rename_i notThin
   have hsp:sp=false:=by cases sp<;> simp_all only [Bool.true_or,not_true_eq_false]
   have ha:=s.A0
   have htg:s.g≤ s.M*s.g:=le_mul_of_one_le_left hg.le s.hM
   have hc:100*s.M*s.g≤ s.margin sp∨100*s.g< s.fare j.1 j.2:=by
    cases hs:s.soft
    · right
      by_contra! he
      exact notThin (by rw [(s.thin_iff j).mpr ⟨hs,he⟩,Bool.or_true])
    · left
      simp [margin,hs,hsp]
      rw [M,mul_comm s.A,mul_left_comm,mul_assoc]
      gcongr
      linarith [s.largeC]
   calc
    _≤(s.A*s.L)*s.t j:=by
      have:0≤ s.t j:=by linarith [s.precise j]
      gcongr
      exact_mod_cast s.scale.lower
    _=s.M*(20*s.g+s.fare j.1 j.2):=rfl
    _≤_:=by
      rcases hc with h|h
      · linarith [mul_nonneg hm.le hf]
      · linarith [mul_le_mul_of_nonneg_left h.le hm.le,s.margin_pos sp]
def raw (e:s.Call→K) (v:Row K):=
 ∑i,s.coeff i*e (v,i)
lemma raw_half (e) (he: ∀j,Half (e j)) (v):Half (s.raw e v):=
 Half.sum (fun i _=>(s.coeff_half i).mul (he _))
lemma raw_small [IsTotallyComplex K] (sp) (e:s.Call→K)
  (he: ∀j,‖s.focus j (e j)‖ ≤exp (s.allowance sp j)) (σ:Arch K):
  ‖σ (s.raw e (row σ))‖ ≤ s.L*exp (s.W+s.margin sp/2-9*s.g):=by
 let z:=s.W+s.margin sp/2-10*s.g
 have bill (i):
   ‖σ (s.coeff i*e (row σ,i))‖ ≤exp z*exp (-(s.fare (row σ) i)):=by
  have hh:=he (row σ,i)
  rw [focus,InfinitePlace.norm_embedding_eq] at hh
  change ‖σ _‖ ≤_ at hh
  rw [map_mul,norm_mul]
  apply (mul_le_mul (s.coeff_small σ i) hh (norm_nonneg _) (exp_pos _).le).trans
  rw [←exp_add,←exp_add,exp_le_exp]
  have h:=s.allowance_le sp (row σ,i)
  have hM:=le_mul_of_one_le_left (s.fare_nonneg (row σ) i) s.hM
  dsimp [z] at h ⊢
  linarith
 rw [raw,map_sum]
 apply (norm_sum_le_of_le _ (fun i _=>bill i)).trans
 rw [←Finset.mul_sum]
 apply (mul_le_mul_of_nonneg_left (s.fares _) (exp_pos z).le).trans_eq
 rw [mul_left_comm,←exp_add]
 unfold z;ring_nf
end Stage
end Sharp.Encoder.Payload
namespace Square
open NSA Growth HX ScaleSeq HX.Obj
namespace Plates
variable (z:Plates true) [Rooted z]
omit [Rooted z] in
theorem onDouble_sup {x p} (hp:z.Has p) {U V:(z.V x).Sub}
  (h:z.onDouble p (U⊓V)=z.onDouble p U⊓z.onDouble p V):
  z.onDouble p (U⊔V)=z.onDouble p U⊔z.onDouble p V:=by
 symm
 apply Sub.eq_of_le_of_dim_ge (sup_le (z.onDouble_mono p le_sup_left)
  (z.onDouble_mono p le_sup_right))
 have d:=Sub.dim_inf_add_sup (z.onDouble p U) (z.onDouble p V)
 rw [←h,(z.free_onDouble hp _).dim,(z.free_onDouble hp _).dim,(z.free_onDouble hp _).dim,
  ←mul_add,←Sub.dim_inf_add_sup,mul_add] at d
 rw [(z.free_onDouble hp _).dim]
 exact (add_left_cancel d).ge
theorem vx_rebate {x y A p} (hp:z.Has p) (t:z.Pass x y A)
  {U:(z.V x).Sub} {D S:(z.V y).Sub}
  (h:(z.vx x y A).image U⊔D=S):
  (z.onDouble p S).leak ((z.vy₂ p x y A).image (z.onDouble p U)⊔z.onDouble p D)≤
   (1+z.Q.δ)*(z.height U.zone+z.height D.zone):=by
 subst S
 rw [Sub.leak_eq,sup_eq_left.mpr (sup_le (z.onDouble_vy t hp le_sup_left)
  (z.onDouble_mono p le_sup_right))]
 have g:
   2*z.B*((z.vx x y A).image U).leak D-
    ((z.vy₂ p x y A).image (z.onDouble p U)).leak (z.onDouble p D)≤
   (1+z.Q.δ)*(z.height U.zone+z.height D.zone):=by
  obtain ⟨i,xi⟩:=z.vx_desc t
  obtain ⟨j,yj⟩:=z.vy₂_desc hp t
  rw [←Sub.leak_zone,xi,i.zone_image,Zone.leak_eq,sup_assoc,
   sup_eq_right.mpr D.lo,←Zone.leak_eq,
   ←Sub.leak_zone,yj,j.zone_image,Zone.leak_eq _ (z.onDouble p D).zone,sup_assoc,
   sup_eq_right.mpr (z.onDouble p D).lo,←Zone.leak_eq,
   z.zone_onDouble,z.zone_onDouble]
  exact z.Q.rebate_one hp _ _ _
 rw [Sub.leak_eq,mul_sub,Sub.leak_eq,(z.free_onDouble hp _).dim] at g
 rw [(z.free_onDouble hp _).dim]
 linarith only [g]
end Plates
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel in
theorem Params.full_powMat (z:Params) (p e):z.Full (z.powMat p e):=by
 unfold powMat
 apply z.full_scalar
 obtain ⟨j,K,k⟩:=exists_rep_hy z.k
 obtain ⟨r,P,f⟩:=(rep_std j Nat.Primes).exists_rep p
 obtain ⟨u,E,g⟩:=(rep_std r.stage ℤ).exists_rep e
 have t:=models_push _ (fun _=>StationField) _ _ _ _ _ models_empty ((k.reidx r).reidx u)
 have a:=models_push _ (fun _=>Nat.Primes) _ _ _ _ _ t (f.reidx u)
 have b:=models_push _ (fun _=>ℤ) _ _ _ _ _ a g
 refine finish _ _ (tr_not _ _ (Rep.eq_iff (rep_read _ _ _ _ _ _ _ b) (rep_read _ _ _ _ _ _ _ t))) ?_
 intro i
 exact zpow_ne_zero _ (by exact_mod_cast (P (u i)).prop.ne_zero)
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
include u
theorem flat_restrict (x):z.height (z.restrict U x).zone=0:=by
 rw [z.zone_restrict]
 exact z.Q.ht_zero_inf u.ht (z.ht_v x)
theorem ev_red {s p y} (hs:z.Live s) (hp:z.Has p) (hy:z.Wide y):
  z.onDouble p ((z.ev s y).preimage (z.restrict U s.mu))=
   (z.ey₂ s p y).preimage (z.knot₂ U s p):=by
 rw [←u.ev_eq hs hy.width (AlmostLE.of_le (hs.lt.le.trans hy.2)),←u.ey₂_eq hs hp hy,
  Hom.preimage_image,Hom.preimage_image]
 have e:z.onDouble p (z.ev s y).ker=(z.ey₂ s p y).ker:=by
  rw [←Sub.zone_inj,z.zone_onDouble,(z.ey₂_wide hs hp hy).2]
 rw [sup_comm,z.onDouble_sup hp (by rw [e];exact (u.kernel_eye hs hp hy).1.symm),e,sup_comm]
 rfl
end Sync
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
def guard (s y):=
 (z.ev s y).preimage (z.restrict b.L s.mu)⊓z.restrict b.U y
theorem guard_gen {s y A} (hs:z.Live s) (hy:z.Width y)
  (t:z.Pass s.mu y A) (f:z.Full A):
  (z.vx s.mu y A).image (z.restrict b.U s.mu)⊔b.guard s y=z.restrict b.U y:=by
 have j:=b.syncU.vx t
 have i:(z.ev s y).image ((z.vx s.mu y A).image (z.restrict b.U s.mu))=z.restrict b.U s.mu:=by
  refine Sub.eq_of_le_of_dim_ge ((Hom.image_mono _ j).trans (b.syncU.ev hs hy)) ?_
  rw [←Hom.image_comp,z.ev_vx hs t,z.ev_self hs,Hom.comp_id,
   (z.ver_full hs t.cheap f).1.dim_image]
 rw [guard,←sup_inf_assoc_of_le _ j,inf_eq_right]
 have k:=Hom.image_le.mp (b.syncU.ev hs hy)
 rw [←i,Hom.preimage_image,sup_comm] at k
 exact k.trans (sup_le_sup le_rfl (Hom.ker_le_preimage ..))
theorem guard_floor {s y} (hs:z.Live s) (hy:z.Wide y):
  z.G.res ((y-s.mu)*s.nu)*b.amount≤(1+z.rate)*z.height (b.guard s y).zone:=by
 obtain ⟨p,hp⟩: ∃p,z.Has p:=⟨_,z.q_mem⟩
 let e:=z.step p (y-s.mu)
 have m:=hy.width.2.sub hs.mu.2
 have n:=sub_nonneg.mpr (hs.lt.le.trans hy.2)
 have a:=z.step_approx hp n
 have d:z.G.Tiny (z.fare p e-(y-s.mu)):=a
 have j:=(d.mono (dg70 z)).mod.add m
 rw [sub_add_cancel] at j
 have he:z.Seat e:=by
  have q:z.d.Mod 2:=by simpa only [one_add_one_eq_two] using z.d.mod_one.add z.d.mod_one
  have i:z.d.Mod p.log⁻¹:=by
   refine Grow.trans (Grow.of_abs_le ?_) q
   rw [abs_of_pos (inv_pos.mpr p.log_pos),abs_of_pos zero_lt_two,inv_le_comm₀ p.log_pos zero_lt_two]
   simpa only [one_div] using p.log_bounds.1
  have r:=j.mul i
  rw [Params.fare_eq,mul_assoc,mul_inv_cancel₀ p.log_pos.ne',mul_one] at r
  exact r
 have ng:=(nu70 (z:=z) hs).mono (dg70 z)
 have mg:=m.mono (dg70 z)
 have jg:=j.mono (dg70 z)
 rw [Scale.res_mul mg ng,(Scale.res_eq_iff mg jg).mpr (AlmostEq.symm a),←Scale.res_mul jg ng]
 have t:z.Pass s.mu y (z.powMat p e):=z.pass_power hs.mu hy.width (by
  have t:=AlmostEq.add (AlmostEq.refl s.mu) (z.step_sharp hp n)
  rw [show s.mu+(y-s.mu)=y by ring] at t
  exact AlmostEq.le t)
 have r:=z.vx_rebate hp t (b.guard_gen hs hy.width t (z.full_powMat ..))
 rw [b.syncU.flat_restrict _,zero_add] at r
 apply le_trans (b.wind_gap hs hp he)
 refine le_trans ?_ r
 refine le_trans ?_ ((z.ey₂ s p y).leak_image_le ..)
 rw [←b.syncU.ey₂_eq hs hp hy]
 apply Sub.leak_anti_right
 rw [Hom.image_sup,←Hom.image_comp,z.ey₂_vy₂ hs hp t,Hom.image_comp]
 refine sup_le ((Hom.image_le_range ..).trans le_sup_right) (le_trans ?_ le_sup_left)
 rw [Hom.image_le,←b.syncL.ev_red hs hp hy]
 exact z.onDouble_mono p inf_le_left
end Span
end Square
namespace Square
open NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
def printing:Printing b.sheets where
 permit:=z.permit
 Y:=b.hot
 legal_Y:=b.legal_hot
 Y₂:=b.hot₂
 legal_Y₂:=b.legal_hot₂
 Lens:=b.lens
 legal_Lens:=b.legal_lens
 tray:=b.basin
 legal_tray:=b.legal_basin
 pour:=b.spill
 legal_pour:=b.legal_spill
 cost:=b.flood
 legal_cost:=b.legal_flood
 vx:=b.etch_vx
 legal_vx:=b.legal_etch_vx
 vy:=b.etch_vy
 legal_vy:=b.legal_etch_vy
 vy₂:=b.etch_vy₂
 legal_vy₂:=b.legal_etch_vy₂
 ev:=b.etch_ev
 legal_ev:=b.legal_etch_ev
 br:=b.etch_br
 legal_br:=b.legal_etch_br
 res:=b.etch_res
 legal_res:=b.legal_etch_res
 rad:=b.etch_rad
 legal_rad:=b.legal_etch_rad
 ey:=b.etch_ey
 legal_ey:=b.legal_etch_ey
 resY:=b.etch_resY
 legal_resY:=b.legal_etch_resY
 radY:=b.etch_radY
 legal_radY:=b.legal_etch_radY
 fly:=b.etch_fly
 legal_fly:=b.legal_etch_fly
 ey₂:=b.etch_ey₂
 legal_ey₂:=b.legal_etch_ey₂
 ver₂:=b.etch_ver₂
 legal_ver₂:=b.legal_etch_ver₂
 res₂:=b.etch_res₂
 legal_res₂:=b.legal_etch_res₂
 cut:=b.etch_cut
 legal_cut:=b.legal_etch_cut
 arc:=b.etch_arc
 legal_arc:=b.legal_etch_arc
 lo:=b.etch_lo
 legal_lo:=b.legal_etch_lo
 hi:=b.etch_hi
 legal_hi:=b.legal_etch_hi
 focus:=b.etch_focus
 legal_focus:=b.legal_etch_focus
 beam:=b.etch_beam
 legal_beam:=b.legal_etch_beam
abbrev paper:Plates false:=⟨b.sheets,b.printing⟩
theorem sends_vx {x y A} (hj:b.paper.Pass x y A):
  Sends (b.rx x) (b.rx y) (z.vx x y A) (b.paper.vx x y A):=by
 change Sends (b.rx x) (b.rx y) (z.vx x y A) (b.etch_vx x y A)
 unfold etch_vx
 exact etch_spec (b.hatch hj)
theorem sends_vy {p x y A} (hp:z.Has p) (hj:b.paper.Pass x y A):
  Sends (b.rf x p) (b.rf y p) (z.vy p x y A) (b.paper.vy p x y A):=by
 change Sends (b.rf x p) (b.rf y p) (z.vy p x y A) (b.etch_vy p x y A)
 unfold etch_vy
 exact etch_spec ⟨hp,b.hatch hj⟩
theorem sends_vy₂ {p x y A} (hp:z.Has p) (hj:b.paper.Pass x y A):
  Sends (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A) (b.paper.vy₂ p x y A):=by
 change Sends (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A) (b.etch_vy₂ p x y A)
 unfold etch_vy₂
 exact etch_spec ⟨hp,b.hatch hj⟩
theorem sends_ev {s x} (hs:z.Live s) (hx:b.paper.Width x):
  Sends (b.rx x) (b.rx s.mu) (z.ev s x) (b.paper.ev s x):=by
 change Sends (b.rx x) (b.rx s.mu) (z.ev s x) (b.etch_ev s x)
 unfold etch_ev
 exact etch_spec ⟨hs,b.slim hx⟩
theorem sends_br {s A} (hs:z.Live s) (hd:b.paper.CheapB A):
  Sends (b.rx s.mu) (b.rx s.mu) (z.br s A) (b.paper.br s A):=by
 change Sends (b.rx s.mu) (b.rx s.mu) (z.br s A) (b.etch_br s A)
 unfold etch_br
 exact etch_spec ⟨hs,b.listB hd⟩
theorem sends_res {s t} (hs:z.Live s) (ht:t≤ s):
  Sends (b.rx s.mu) (b.rx t.mu) (z.res s t) (b.paper.res s t):=by
 change Sends (b.rx s.mu) (b.rx t.mu) (z.res s t) (b.etch_res s t)
 unfold etch_res
 exact etch_spec ⟨hs,ht⟩
theorem sends_rad {s} (hs:z.Live s) (r):
  Sends (b.rx s.mu) (b.rx s.mu) (z.rad s r) (b.paper.rad s r):=by
 change Sends (b.rx s.mu) (b.rx s.mu) (z.rad s r) (b.etch_rad s r)
 unfold etch_rad
 exact etch_spec hs
theorem sends_ey {s p x} (hs:z.Live s) (hp:z.Has p) (hx:b.paper.Width x):
  Sends (b.rf x p) (b.ry s p .canon) (z.ey s p x) (b.paper.ey s p x):=by
 change Sends (b.rf x p) (b.ry s p .canon) (z.ey s p x) (b.etch_ey s p x)
 unfold etch_ey
 exact etch_spec ⟨hs,hp,b.slim hx⟩
theorem sends_resY {s t p m} (hs:z.Live s) (hp:z.Has p) (ht:t≤ s) (hm:b.paper.Valid m):
  Sends (b.ry s p m) (b.ry t p m) (z.resY s t p m) (b.paper.resY s t p m):=by
 change Sends (b.ry s p m) (b.ry t p m) (z.resY s t p m) (b.etch_resY s t p m)
 unfold etch_resY
 exact etch_spec ⟨hs,hp,ht,b.board hm⟩
theorem sends_radY {s p m} (hs:z.Live s) (hp:z.Has p) (hm:b.paper.Valid m) (r):
  Sends (b.ry s p m) (b.ry s p m) (z.radY s p m r) (b.paper.radY s p m r):=by
 change Sends (b.ry s p m) (b.ry s p m) (z.radY s p m r) (b.etch_radY s p m r)
 unfold etch_radY
 exact etch_spec ⟨hs,hp,b.board hm⟩
theorem sends_fly {s p m n A} (hs:z.Live s) (hp:z.Has p) (hm:b.paper.Valid m)
  (hn:b.paper.Valid n) (hf:z.Flies s p m n A):
  Sends (b.ry s p m) (b.ry s p n) (z.fly s p m n A) (b.paper.fly s p m n A):=by
 change Sends (b.ry s p m) (b.ry s p n) (z.fly s p m n A) (b.etch_fly s p m n A)
 unfold etch_fly
 exact etch_spec ⟨hs,hp,b.board hm,b.board hn,hf⟩
theorem sends_ey₂ {s p x} (hs:z.Live s) (hp:z.Has p) (hx:b.paper.Width x):
  Sends (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x) (b.paper.ey₂ s p x):=by
 change Sends (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x) (b.etch_ey₂ s p x)
 unfold etch_ey₂
 exact etch_spec ⟨hs,hp,b.slim hx⟩
theorem sends_ver₂ {s p A} (hs:z.Live s) (hp:z.Has p) (ho:z.OK A):
  Sends (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A) (b.paper.ver₂ s p A):=by
 change Sends (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A) (b.etch_ver₂ s p A)
 unfold etch_ver₂
 exact etch_spec ⟨hs,hp,ho⟩
theorem sends_res₂ {s t p} (hs:z.Live s) (hp:z.Has p) (ht:t≤ s):
  Sends (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p) (b.paper.res₂ s t p):=by
 change Sends (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p) (b.etch_res₂ s t p)
 unfold etch_res₂
 exact etch_spec ⟨hs,hp,ht⟩
theorem sends_cut {p x y} (hp:z.Has p) (hx:b.paper.Width x) (hy:b.paper.Width y)
  (hk:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.paper.sharp.v) (y) (x))):
  Sends (b.rf x p) (b.rf y p) (z.cut p x y) (b.paper.cut p x y):=by
 change Sends (b.rf x p) (b.rf y p) (z.cut p x y) (b.etch_cut p x y)
 unfold etch_cut
 exact etch_spec ⟨hp,b.slim hx,b.slim hy,b.near hk⟩
theorem sends_arc {p x a} (hp:z.Has p) (hx:b.paper.Width x) (ha:0<(a:(NSA.fixed ℝ))) (r):
  Sends (b.rf x p) (b.rf x p) (z.arc p x a r) (b.paper.arc p x a r):=by
 change Sends (b.rf x p) (b.rf x p) (z.arc p x a r) (b.etch_arc p x a r)
 unfold etch_arc
 exact etch_spec ⟨hp,b.slim hx,ha⟩
theorem sends_lo {s t p} (hw:z.Wraps s t p):
  Sends (b.ry s p .canon) (b.rl s t p) (z.lo s t p) (b.paper.lo s t p):=by
 change Sends (b.ry s p .canon) (b.rl s t p) (z.lo s t p) (b.etch_lo s t p)
 unfold etch_lo
 exact etch_spec hw
theorem sends_hi {s t p} (hw:z.Wraps s t p):
  Sends (b.ry t p .canon) (b.rl s t p) (z.hi s t p) (b.paper.hi s t p):=by
 change Sends (b.ry t p .canon) (b.rl s t p) (z.hi s t p) (b.etch_hi s t p)
 unfold etch_hi
 exact etch_spec hw
theorem sends_focus {s t r u p} (hsight:z.Sight s t r u p):
  Sends (b.rl s t p) (b.rl r u p) (z.focus s t r u p) (b.paper.focus s t r u p):=by
 change Sends (b.rl s t p) (b.rl r u p) (z.focus s t r u p) (b.etch_focus s t r u p)
 unfold etch_focus
 exact etch_spec hsight
theorem sends_beam {s t p A B} (hbeam:z.Shines s t p A B):
  Sends (b.rl s t p) (b.rl s t p) (z.beam s t p A B) (b.paper.beam s t p A B):=by
 change Sends (b.rl s t p) (b.rl s t p) (z.beam s t p A B) (b.etch_beam s t p A B)
 unfold etch_beam
 exact etch_spec hbeam
theorem port {s p q m} (hs:z.Live s) (hp:z.Has p)
  (hq:b.paper.Seat q) (hm:b.paper.Valid m):
  Ported (b.ry₂ s p) (b.ry s p m) (z.pour s p q m) (b.paper.pour s p q m):=by
 have i:=b.pour_port hs hp q m
 rw [b.allot_eq hq hm] at i
 exact i
end Span
end Square
namespace PF
open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor
structure State (S:Scene) {L:Type} [Field L] (v:AbsoluteValue L ℝ)
  (na:Bool) (k:ℝ) where
 t:ℕ
 pos:0< t
 price:QPrice S.Site v na (k/t)
structure Good {S:Scene} {L:Type} [Field L] {v:AbsoluteValue L ℝ}
  {na:Bool} {k:ℝ} (f:Filter (State S v na k)):Prop where
 temp:Tendsto State.t f atTop
 step {x y:S.Site} {d:ℝ} (h:Scene.Step x y d):
  Tendsto (fun i=>i.price.dist x y) f (𝓝 d)
 core (h:na=true) (R:ℝ):
  ∀ᶠ i in f,∀x∈Icc (-R) R,∀y∈Icc (-R) R,
   i.price.dist (S.core x) (S.core y)=dist x y
 core_fast (x y:ℝ):
  Tendsto (fun i=>(i.price.dist (S.core x) (S.core y)-dist x y)*Real.log i.t) f (𝓝 0)
structure Rep (S:Scene) {L:Type} [Field L] (v:AbsoluteValue L ℝ)
  (na:Bool) (k:ℝ) where
 u:Ultrafilter (State S v na k)
 good:Good u.toFilter
abbrev Cold (S:Scene):=Rep S (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
abbrev Hot (S:Scene) (p:Nat.Primes):=Rep S (NormedField.toAbsoluteValue (Cp p)) true
abbrev Warm (S:Scene):=Rep S (NormedField.toAbsoluteValue ℂ) false
variable {S:Scene} {L:Type} [Field L] {v:AbsoluteValue L ℝ} {na:Bool} {k:ℝ}
abbrev Rep.f (P:Rep S v na k):=P.u.toFilter
section Flatten
variable {I:Type*} (u:Ultrafilter I) (p:I→Rep S v na k)
def Rep.bind:Rep S v na k where
 u:=u.bind fun i=>(p i).u
 good:=by
  change Good (u.toFilter.bind fun i=>(p i).f)
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    rw [mem_map,mem_bind']
    exact Eventually.of_forall fun i=>(p i).good.temp hs
  · intro x y d h s hs
    rw [mem_map,mem_bind']
    exact Eventually.of_forall fun i=>(p i).good.step h hs
  · intro h R
    exact eventually_bind.mpr (.of_forall fun i=>(p i).good.core h R)
  · intro x y s hs
    rw [mem_map,mem_bind']
    exact Eventually.of_forall fun i=>(p i).good.core_fast x y hs
lemma Rep.bind_eventually {q:State S v na k→Prop}:
  (∀ᶠ i in (Rep.bind u p).f,q i)↔ ∀ᶠ j in u,∀ᶠ i in (p j).f,q i:=
 eventually_bind
variable {X:Type*} [TopologicalSpace X] [RegularSpace X]
 {w:State S v na k→X} {f:Rep S v na k→X}
lemma Rep.tendsto_bind (h: ∀r,Tendsto w r.f (𝓝 (f r))):
  Tendsto (f∘p) u (𝓝 (f (Rep.bind u p))):=by
 intro s hs
 obtain ⟨t,ht,hc,sub⟩:=exists_mem_nhds_isClosed_subset hs
 have: ∀ᶠ j in u,∀ᶠ i in (p j).f,w i∈t:=
  (Rep.bind_eventually u p).mp ((h _).eventually ht)
 exact this.mono fun j hj=>sub (hc.mem_of_tendsto (h _) hj)
lemma Rep.range_compact (h: ∀r,Tendsto w r.f (𝓝 (f r))):
  IsCompact (range f):=by
 apply isCompact_iff_ultrafilter_le_nhds.mpr
 intro l hl
 have hh: ∀ᶠ x in l,∃y,f y=x:=le_principal_iff.mp hl
 obtain ⟨x,y,_⟩:=hh.exists
 have:Nonempty (Rep S v na k):=⟨y⟩
 choose! p hp using fun x (hx: ∃y,f y=x)=>hx
 exact ⟨_,mem_range_self _,tendsto_id'.mp
  ((Rep.tendsto_bind l p h).congr' (hh.mono hp))⟩
end Flatten
section Zoom
variable (c:ℝ) (hc:0<c) (k':ℝ) (e:k'=k/c)
def State.zoom (i:State S v na k):State S v na k' where
 t:=i.t
 pos:=i.pos
 price:=
  have h:c⁻¹*(k/i.t)=k'/i.t:=by
   rw [e];simp only [div_eq_mul_inv];ring
  h ▸ ((i.price.pull (c• ·)).scale (inv_nonneg.mpr hc.le))
private lemma cast_price {a b:ℝ} (p:QPrice S.Site v na a) (h:a=b):
  let p':QPrice S.Site v na b:=h ▸ p
  p'.dist=p.dist∧ ∀{X:Type} [Finite X] (L:Layout S.Site X) (t),
   p'.real L t=p.real L t:=by
 subst b
 exact ⟨rfl,fun _ _=>rfl⟩
lemma State.zoom_dist (i:State S v na k) (x y):
  (i.zoom c hc k' e).price.dist x y=c⁻¹*i.price.dist (c•x) (c•y):=by
 dsimp only [State.zoom]
 rw [(cast_price _ _).1,QPrice.scale_dist,QPrice.pull_dist]
lemma State.zoom_real {X:Type} [Finite X] (i:State S v na k)
  (L:Layout S.Site X) (t):
  (i.zoom c hc k' e).price.real L t=c⁻¹*i.price.real (L.map (c• ·)) t:=by
 dsimp only [State.zoom]
 rw [(cast_price _ _).2,QPrice.scale_real,QPrice.pull_real]
@[simp] lemma State.zoom_t (i:State S v na k):(i.zoom c hc k' e).t=i.t:=rfl
def Rep.zoom (P:Rep S v na k):Rep S v na k' where
 u:=P.u.map (State.zoom c hc k' e)
 good:=by
  have d (x y:ℝ):c⁻¹*dist (c*x) (c*y)=dist x y:=by
    rw [show dist (c*x) (c*y)=_ from dist_smul₀ c x y,
     Real.norm_of_nonneg hc.le,inv_mul_cancel_left₀ hc.ne']
  change Good (Filter.map (State.zoom c hc k' e) P.f)
  constructor
  · exact tendsto_map'_iff.mpr P.good.temp
  · intro x y r h
    rw [tendsto_map'_iff]
    cases h with
    | apt a p q=>
     simpa only [dist_smul₀,Scene.Apt.site_smul a hc.le,
      Real.norm_of_nonneg hc.le,inv_mul_cancel_left₀ hc.ne',
      Function.comp_def,State.zoom_dist] using
      (P.good.step (.apt a (c•p) (c•q))).const_mul c⁻¹
  · intro h R
    have f:MapsTo (c* ·) (Icc (-R) R) (Icc (-(c*R)) (c*R)):=by
     rw [←mul_neg]
     exact (monotone_id.const_mul hc.le).mapsTo_Icc
    rw [eventually_map]
    filter_upwards [P.good.core h (c*R)] with i hi
    intro x hx y hy
    rw [State.zoom_dist,Scene.smul_core hc.le,Scene.smul_core hc.le,hi _ (f hx) _ (f hy),d]
  · intro x y
    rw [tendsto_map'_iff]
    have h:=(P.good.core_fast (c*x) (c*y)).const_mul c⁻¹
    rw [mul_zero] at h
    refine h.congr (fun i=> ?_)
    rw [←mul_assoc,mul_sub,d,Function.comp_apply,State.zoom_dist,
     Scene.smul_core hc.le,Scene.smul_core hc.le,State.zoom_t]
lemma Rep.zoom_f (P:Rep S v na k):
 (P.zoom c hc k' e).f=Filter.map (State.zoom c hc k' e) P.f:=rfl
end Zoom
end PF
namespace Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
abbrev vol (X:Type):ℝ:=log (Nat.card X)
abbrev Quad (X Y:Type):=(X×X)×(Y×Y)
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
variable {X Y R I:Type}
def flipY (q:Quad X Y):Quad X Y:=(q.1,q.2.swap)
structure Cut (v:AbsoluteValue K ℝ) (X Y R:Type) where
 left:X→Y→R→K
 right:X→Y→R→K
 vle_left: ∀i s r,v (left i s r)≤1
 vle_right: ∀i s r,v (right i s r)≤1
def Cut.eval [Fintype R] (f:Cut v X Y R) (q:Quad X Y):K:=
 ∑r,f.left q.1.1 q.2.1 r*f.right q.1.2 q.2.2 r
def charge (d:S→S→ℝ) (x y z w a b:S) (t u s:ℝ):ℝ:=
 t*(d x a+d y b)+u*(d z a+d w b)+s*d a b
variable (p:QPrice S v na k)
variable [Fintype X] [Fintype Y]
section estimate
variable [Fintype R] [Nonempty X] [Nonempty Y] [Nonempty R]
lemma estimate (f:Cut v X Y R) (x y z w a b:S):
   p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) f.eval≤
     ↑(charge p.dist x y z w a b (vol X) (vol Y) (vol R)):=by
 classical
 rw [charge,mul_comm (vol X),mul_comm (vol Y),mul_comm (vol R),
     (add_mul),add_mul]
 unfold vol
 simp only [WithBot.coe_add,←p.val_wire,←p.val_tmul]
 let A:=X×Y×R
 refine p.val_le_of_pull_contract (Layout.wire a b A)
   (fun (q,s,t)=>
     ((((q.1.1,s.1),(q.1.2,t.1)),((q.2.1,s.2.1),(q.2.2,t.2.1))),s.2.2,t.2.2))
   (fun h=>f.left h.2.1.1 h.2.1.2.1 h.2.1.2.2*f.right h.2.2.1 h.2.2.2.1 h.2.2.2.2)
   (fun _ _ _ h=>⟨⟨⟨⟨h.1.1.1,fun e=>congrArg Prod.fst (h.2.1 e)⟩,
     h.1.1.2,fun e=>congrArg Prod.fst (h.2.2 e)⟩,
     ⟨h.1.2.1,fun e=>congrArg (fun s:A=>s.2.1) (h.2.1 e)⟩,
     h.1.2.2,fun e=>congrArg (fun s:A=>s.2.1) (h.2.2 e)⟩,
     fun e=>congrArg (fun s:A=>s.2.2) (h.2.1 e),
     fun e=>congrArg (fun s:A=>s.2.2) (h.2.2 e)⟩)
   ?_ ?_ ?_ ?_
 · refine Function.LeftInverse.injective (g:=fun ((((i,r),(j,s)),(k,t),(l,u)),α,β)=>
       (((i,j),(k,l)),(r,t,α),s,u,β)) (fun _=>rfl)
 · refine Layout.Pure.mul (Layout.At.pure (s:=a) ?_) (Layout.At.pure (s:=b) ?_)
   · intro _ _ e;dsimp only;rw [e.2.1 rfl]
   · intro _ _ e;dsimp only;rw [e.2.2 rfl]
 · intro i;rw [map_mul]
   exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (f.vle_left ..) (v.nonneg _) (f.vle_right ..)
 · intro q
   simp [A,Fintype.sum_prod_type,wire,Cut.eval,Finset.sum_ite_irrel]
lemma estimate_flip (f:Cut v X Y R) (x y z w a b:S):
  p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) (f.eval∘flipY)≤
   ↑(charge p.dist x y w z a b (vol X) (vol Y) (vol R)):=by
 refine le_trans ?_ (estimate p f x y w z a b)
 exact p.val_pull_le _ (f:=flipY) (fun _ _ _ h=>⟨h.1,h.2.2,h.2.1⟩)
  (Function.LeftInverse.injective (g:=flipY) (fun _=>rfl))
end estimate
omit [Fintype Y] in
def join (T:X×I→K) (V:Quad X Y→K)
  (r:(X×I)×Y×Y):K:=
 ∑j,T (j,r.1.2)*V ((r.1.1,j),r.2)
omit [Fintype Y] in
lemma join_add {V V':Quad X Y→K} (T:X×I→K)
  (h:V+V'=tmul (wire X K) (wire Y K)):
  join T V+join T V'=tmul T (wire Y K):=by
 classical
 funext r
 simp only [Pi.add_apply,join,←Finset.sum_add_distrib,←mul_add]
 simp only [←Pi.add_apply,h]
 simp [wire]
lemma val_join [Finite I] (L:Layout S I) (T:X×I→K)
  (V:Quad X Y→K) (x y z w:S):
  p.val (((Layout.atom x X).prod L).prod (Layout.wire z w Y)) (join T V)≤
   p.val ((Layout.atom y X).prod L) T+
   p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) V:=by
 rw [←p.val_tmul]
 exact p.val_le_of_pull_contract (Layout.atom y X)
  (fun (r,j)=>((j,r.1.2),(r.1.1,j),r.2)) (fun _=>1)
  (fun _ _ _ h=>⟨⟨h.2,h.1.1.2⟩,⟨h.1.1.1,h.2⟩,h.1.2⟩)
  (Function.LeftInverse.injective (g:=fun ((j,i),(k,_),s)=>(((k,i),s),j)) (fun _=>rfl))
  (Layout.pure_const ..) (by simp) (by simp [join])
end Geo
namespace Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def tolerance (v:ℝ) (sp:Bool):=
 s.L*exp (v+s.margin sp/2-9*s.g)
lemma tolerant (v sp):exp (v-9*s.g)≤ s.tolerance v sp:=by
 unfold tolerance
 calc
  _≤exp (v+s.margin sp/2-9*s.g):=
   exp_le_exp.mpr (by linarith [s.margin_pos sp])
  _≤_:=le_mul_of_one_le_left (exp_pos _).le s.hL
lemma slack (v sp):exp v+12*s.tolerance v sp≤exp (v+s.margin sp):=by
 have h:12*(s.L*exp (-9*s.g))≤ s.margin sp/2:=by
  have e:24*exp (-9*s.g)≤exp (-s.g):=soak (by linarith [s.huge])
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg s.L),s.useful sp]
 let z:=v+s.margin sp/2
 have hz:exp v≤exp z:=exp_le_exp.mpr (by unfold z;linarith [s.margin_pos sp])
 calc
  _=exp v+(12*(s.L*exp (-9*s.g)))*exp z:=by
   unfold tolerance z;rw [sub_eq_add_neg,exp_add];ring_nf
  _≤exp z+(s.margin sp/2)*exp z:=by gcongr
  _≤exp (s.margin sp/2)*exp z:=by
   linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (s.margin sp/2)) (exp_pos z).le]
  _=_:=by rw [←exp_add];unfold z;ring_nf
lemma tol_scale (k sp):
  s.tolerance (s.v k) sp=(2:ℝ)^(k*s.L)*s.tolerance s.W sp:=by
 simp only [tolerance,sub_eq_add_neg,exp_add,v_exp]
 ring
lemma cube_mix (k sp) (x r:𝓞 K) (e:K)
   (hx: ∀σ:Arch K,‖σ x‖ ≤exp (s.L*s.z k+s.B*s.L*(s.g+log s.L)))
   (hr:Cube s.W r)
   (he: ∀σ:Arch K,‖σ e‖ ≤2*s.tolerance s.W sp)
   (hi: ∃y:𝓞 K,2^(k*s.L)*e=y):
   ∃y:𝓞 K,(y:K)=x+2^(k*s.L)*(r+e)∧Cube (s.v k+s.margin sp) y:=by
 obtain ⟨z,hz⟩:=hi
 refine ⟨x+(2^(k*s.L)*r+z),?_,fun σ=> ?_⟩
 · rw [mul_add,hz];rfl
 have bx: |har σ x| ≤2*s.tolerance (s.v k) sp:=by
   apply (abs_har_le ..).trans
   gcongr
   exact (hx σ).trans ((exp_le_exp.mpr (s.room_x k)).trans (s.tolerant _ _))
 have bz: |har σ z| ≤4*s.tolerance (s.v k) sp:=by
   apply (abs_har_le ..).trans
   rw [←hz,map_mul,map_pow,map_ofNat,norm_mul,norm_pow,Complex.norm_ofNat,
    tol_scale]
   linarith [mul_le_mul_of_nonneg_left (he σ)
    (show 0≤(2:ℝ)^(k*s.L) by positivity)]
 have br: |har σ (2^(k*s.L)*r)| ≤exp (s.v k)/2:=by
   rw [har_pow,abs_mul,abs_of_pos (show 0<(2:ℝ)^(k*s.L) by positivity),
    v_exp,mul_div_assoc]
   gcongr
   exact hr σ
 rw [map_add,map_add]
 apply (abs_add_le ..).trans
 apply (add_le_add bx ((abs_add_le ..).trans (add_le_add br bz))).trans
 linarith [s.slack (s.v k) sp]
structure Mixer (answer:s.Call→Finset K) (k:ℕ) where
 coeff:s.Call→K
 repr (a y): ∑j,coeff j*s.bit a y j.2=s.boost a y
 output (x:𝓞 K)
   (hx: ∀σ:Arch K,‖σ x‖ ≤exp (s.L*s.z k+s.B*s.L*(s.g+log s.L)))
   (a y sp) (e:s.Call→K)
   (he: ∀j,e j∈answer j∧Half (e j))
   (he': ∀j,‖s.focus j (e j)‖ ≤exp (s.allowance sp j)):
  ∃z:𝓞 K,
   (z:K)=x+2^(k*s.L)*(s.boost a y+ ∑j,coeff j*e j)∧
   Cube (s.v k+s.margin sp) z
lemma mixers [IsTotallyComplex K] (answer): ∀ᶠ k in atTop,Nonempty (s.Mixer answer k):=by
 let E:=(j:s.Call)→{x:answer j // Half x.val}
 let val (e:E) (j):K:=(e j).val
 obtain ⟨h,hsum,leak,clear⟩:=mix
   (fun e=>s.raw (val e))
   (fun e=>s.raw_half _ (fun j=>(e j).property))
   (exp_pos (s.W-9*s.g))
 have lim:Tendsto (fun k:ℕ=>k*s.L) atTop atTop:=
   tendsto_atTop_mono (fun k=>Nat.le_mul_of_pos_right k s.lpos) tendsto_id
 filter_upwards [lim.eventually clear] with k hk
 refine ⟨⟨fun j=>h j.1*s.coeff j.2,?_,?_⟩⟩
 · intro a y
   simp only [Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum,s.repr]
   rw [←Finset.sum_mul,hsum,one_mul]
 intro x hx a y sp e he he'
 let t:E:=fun j=>⟨⟨_,(he j).1⟩,(he j).2⟩
 have eqn:(∑j:s.Call,h j.1*s.coeff j.2*e j)= ∑v,h v*s.raw (val t) v:=by
   simp only [Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum,raw]
   rfl
 rw [eqn]
 apply s.cube_mix _ _ _ _ _ hx (s.boost_cube a y) _ (hk t)
 intro σ
 apply (leak t σ).trans
 rw [two_mul]
 exact add_le_add (s.raw_small sp e he' σ) (s.tolerant ..)
end Stage
end Sharp.Encoder.Payload
namespace Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def overhead (A H:ℝ):=
 1+H*(1000*H*(A*H))*(3000*A)+H
namespace Stage
variable [NumberField K] (s:Stage K)
abbrev Sensor:=(Fin s.L)⊕(s.Call×Fin s.samples)
def spot:s.Sensor→s.Spot
 | .inl _=>s.central
 | .inr (_,i)=>s.sample i
lemma roster_hard (h:s.soft=false):
  (Fintype.card s.Sensor:ℝ)≤overhead s.A s.H*s.L*(s.g+log s.L):=by
 let b:=s.g+log s.L
 have hb:1≤b:=by unfold b;linarith [s.huge,s.log0]
 have hh:=s.H0
 have ha:=s.A0
 have rt:=row_count.trans s.highD
 have ht:0≤ s.tokens:=(Nat.cast_nonneg _).trans s.key_count
 rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
  Fintype.card_fin,Fintype.card_fin]
 push_cast
 calc
  _≤ s.L*b+s.H*s.tokens*(3000*s.A):=add_le_add
   (le_mul_of_one_le_right (by positivity) hb)
   (mul_le_mul (mul_le_mul rt s.key_count (by positivity) hh.le)
    (s.samples_hard h) (by positivity) (by positivity))
  _=(1+s.H*(1000*s.H*(s.A*s.H))*(3000*s.A))*s.L*b:=by
   unfold tokens R M P deep b
   ring
  _≤overhead s.A s.H*s.L*b:=by
   have:0<b:=by linarith
   gcongr
   exact le_add_of_nonneg_right hh.le
def initial:Fin s.m ↪ s.Sensor where
 toFun i:= .inl (Fin.castLE s.scale.lower i)
 inj':=by
  intro i j he
  have hv:=congrArg Fin.val (Sum.inl.inj he)
  exact Fin.ext hv
def bare:=Finset.univ.map s.initial
open scoped Classical in
def pad:=Finset.univ \ s.bare
lemma pad_prefix (j:Fin s.L) (h:Sum.inl j∈s.pad): ¬j.val< s.m:=by
 classical
 intro hj
 exact (Finset.mem_sdiff.mp h).2 (Finset.mem_map.mpr ⟨⟨_,hj⟩,Finset.mem_univ _,rfl⟩)
lemma bare_cost (b:Band):
  ∑i∈s.bare,((s.spot i).band b).ell=s.m*(b.ell+4*s.dust):=by
 rw [bare,Finset.sum_map]
 change ∑_i:Fin s.m,(s.central.band b).ell=_
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul,s.central.width]
 rfl
def far (j:s.Call):=2*s.t j+dim K
open scoped Classical in
def sensitivity (j:s.Call) (σ:Arch K):=
 if row σ=j.1 then 2*s.t j else s.far j
lemma at_focus (j:s.Call):s.sensitivity j (s.focus j)=2*s.t j:=by
 rw [sensitivity]
 exact ite_eq_left (InfinitePlace.mk_embedding j.1)
def precision:s.Sensor→Arch K→ℝ
 | .inl _=>fun _=>2*s.g
 | .inr (j,_)=>s.sensitivity j
lemma sensitivity_ge (j σ):10≤ s.sensitivity j σ:=by
 unfold sensitivity far
 split<;>linarith [s.precise j,s.huge,dim_ge (K:=K)]
lemma precision_ge (i σ):10≤ s.precision i σ:=by
 rcases i with _|⟨j,_⟩
 · rw [precision];linarith [s.huge]
 · exact s.sensitivity_ge j σ
lemma precision_star (i σ):s.precision i (star σ)=s.precision i σ:=by
 rcases i with _|⟨j,_⟩
 · rfl
 · simp only [precision,sensitivity]
   rw [row_star]
variable [IsTotallyComplex K]
lemma errors_single (j:s.Call):
  ∑σ,exp (-(s.sensitivity j σ))≤3*exp (-(2*s.t j)):=by
 classical
 have bound σ:exp (-(s.sensitivity j σ))≤
    (if row σ=j.1 then exp (-(2*s.t j)) else 0)+exp (-(s.far j)):=by
  unfold sensitivity
  split
  · exact le_add_of_nonneg_right (exp_pos _).le
  · simp
 apply (Finset.sum_le_sum (fun σ _=>bound σ)).trans
 rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
  row_filter,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,arch_count]
 have:dim K*exp (-(s.far j))≤exp (-(2*s.t j)):=soak (by unfold far;linarith)
 push_cast
 linarith
lemma errors_call (j:s.Call):
  s.samples* ∑σ,exp (-(s.sensitivity j σ))≤exp (-(s.t j)):=by
 apply (mul_le_mul s.samples_all (s.errors_single j) (by positivity) (exp_pos _).le).trans
 rw [mul_left_comm,←exp_add]
 exact soak (by linarith [s.precise j,s.huge])
lemma errors:
   ∑i,∑σ,exp (-(s.precision i σ))≤dim K*s.L*exp (-s.g):=by
 rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
 simp only [precision,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   nsmul_eq_mul,arch_count]
 nth_rw 1 [←add_halves (dim K*s.L*exp (-s.g))]
 apply add_le_add
 · have h:2*exp (-(2*s.g))≤exp (-s.g):=soak (by linarith [s.huge])
   have hd:0<dim K:=by linarith [dim_ge (K:=K)]
   linarith [mul_le_mul_of_nonneg_left h (show 0≤dim K*s.L by positivity)]
 · exact (Finset.sum_le_sum (fun j _=>s.errors_call j)).trans s.budget
end Stage
end Sharp.Encoder.Payload
end OAI.NumberTheory.RankCircuits
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square Square.Shield HX Pas Assembly
open NSA.Pin21
namespace Prism.Rotor
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 350000 in
def riseMatrix (z:Archive) (U:zMat z.Spect):zMat z.main.L:=by
 refine (im (ad (ad (ad start z.Spect) (Rest z)) U) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,L⟩,U⟩
 exact Pas.strand L U
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 350000 in
def fan (z:Archive) (i:Line z.Spect):Line z.main.L:=by
 refine (im (ad (ad (ad start z.Spect) (Rest z)) i) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,L⟩,i⟩
 exact fun u=>i u.1
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 350000 in
lemma fan_apply (z:Archive) (i) (l):fan z i l= i (ifst l):=by
 refine (Pin21.ask (ad (ad (ad (ad start z.Spect) (Rest z)) i) l) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,L⟩,i⟩,l⟩
 rfl
set_option synthInstance.maxSize 2048 in
def laneIdx (z:Archive):HIdx z.main.L:=
 letI:=HIdx.classical (Rest z)
 (inferInstance:HIdx ((ProdObj z.Spect (Rest z))))
set_option synthInstance.maxSize 2048 in
local instance (z:Archive):HIdx z.main.L:=laneIdx z
variable (z:Archive)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 350000 in
lemma square_rise (U):z.main.squareInt (riseMatrix z U)= mast z U:=by
 refine (Pin21.ask (ad (ad (ad start z.Spect) (Rest z)) U) _).use ?_
 rintro ⟨⟨⟨_,S⟩,L⟩,U⟩
 rfl
set_option synthInstance.maxSize 2048 in
lemma front_rise (U):z.main.front (riseMatrix z U)=z.hawser.map U:=by
 unfold Square.Params.front;rw [square_rise,mast_cast]
lemma weight_posNat:0< mahDenom span:=by
 refine (Pin21.ask (ad start span) _).use ?_
 rintro ⟨_,k⟩
 exact Int.natAbs_pos.mpr (Pas.denom_pos k).ne'
lemma weight_ok (p):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (z.main.sharp.v) (z.main.fare p (Plates.hdigit p (mahDenom span))) (1):=by
 have a:=z.main.mah_digit_le p span_pos
 have log:hlog span=hlog pencilWidthN+hlog pencilWidthN:=by
  have h:0<(pencilWidthN:Hy ℝ):=by rw [pencilWidthN_cast];exact Q_pos _
  revert h
  refine (Pin21.ask (ad start pencilWidthN) _).use ?_
  rintro ⟨_,n⟩ h
  change 0<(n:ℝ) at h
  change Real.log ((n*n:ℕ):ℝ)=Real.log (n:ℝ)+Real.log (n:ℝ)
  rw [Nat.cast_mul,Real.log_mul h.ne' h.ne']
 have b:z.main.sharp.Mod (hlog pencilWidth):=(VF.N36.logM _).mono
  ((QS_strictMono.monotone (Nat.zero_le _)).trans (VF.N36.camp.trans z.main.sharp_ge))
 have n:=B35.nLarge z.main.bounds.1 z.main.bounds.2 (trop_hnatCast _)
 have size:z.main.sharp.Tiny (z.main.logSize span):=by
  unfold Params.logSize
  rw [log,pencilWidthN_cast,div_eq_mul_inv,mul_comm]
  exact n.mul_mod (b.add b)
 exact Grow.trans_much (K36.rise ((z.main.ht_nonneg _).trans (z.main.ht_powMat p _)) a) size
variable {z} {m:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
def rankLine (D:Rotor z.Spect m):Line z.Spect:=by
 refine (im (ad (ad (ad start z.Spect) m) D) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,D⟩
 exact fun i=>(D.rail.index i).val
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 350000 in
lemma rankLine_apply D i:rankLine (z:=z) (m:=m) D i=hval (D.index i):=by
 refine (Pin21.ask (ad (ad (ad (ad start z.Spect) m) D) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,D⟩,i⟩
 rfl
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq75, AlmostLE → Le75, Much → Much75
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
variable (d q m K)
set_option synthInstance.maxSize 2048 in
def radius (x:ℝ):=q.δ d*(q.C+5*x)
set_option synthInstance.maxSize 2048 in
def rate:=K*q.premium d+16*m*(100*room d q K)
set_option synthInstance.maxSize 2048 in
def toll (x:ℝ):=2*q.δ d*(q.C+x)*rate d q m K
set_option synthInstance.maxSize 2048 in
def bill:=
 2*toll d q m K q.C+(m/2)*(41*room d q K*(K*q.δ d))
set_option synthInstance.maxSize 2048 in
def factor:=8*K+12800*m*K+(41/2)*m*K^2
lemma radius_mono:Monotone (radius d q):=
 fun _ _ _=>by unfold radius;gcongr;exact (q.δ_pos d).le
lemma radius_final:radius d q q.C≤8*(1+q.C)*q.δ d:=by
 unfold radius
 rw[mul_comm];gcongr
 · exact (q.δ_pos d).le
 · linarith [q.clip]
variable {m K} (mp:0< m) (kp:1≤K)
include mp kp
lemma rate_pos:0<rate d q m K:=by
 (simp-failIfUnchanged only [rate] at*; first | nlinarith [q.premium_pos d,(room_bounds d q kp).1] | positivity | ring1)
lemma toll_mono:Monotone (toll d q m K):=
 fun _ _ _=>by
  have:=rate_pos d q mp kp
  have:=q.δ_pos d
  unfold toll;gcongr
set_option synthInstance.maxSize 2048 in
lemma factor_one:1≤factor m K:=by (simp-failIfUnchanged only [factor] at*; first | nlinarith | positivity | ring1)
theorem total_bill:d.N*bill d q m K≤factor m K*q.loss d:=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.sticky_budget d)
  (le_trans zero_le_one (factor_one mp kp)))
 rw[mul_assoc (d.N:ℝ),mul_left_comm (factor m K)]
 refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
 unfold bill toll rate room factor
 have:=q.premium_pos d
 have:=q.clip
 have:=q.δ_pos d
 have:0<1+q.C+d.N*q.tail:=by have:=q.tail_pos;positivity
 generalize 1+q.C+d.N*q.tail=L at*
 have:0<K:=by linarith
 apply sub_nonneg.mp
 ring_nf
 positivity
end OAI.NumberTheory.RankCircuits.Ballet
end
end
end
