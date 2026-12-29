import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D048
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D050
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Por Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V:C.Obj} {W:D.Obj}
variable {f:CutMap V W} (h:Proportional f)
namespace Defect
include h
lemma self (X:V.Flag):
  (f.map X).nnorm^2=X.nnorm^2:=by
 obtain ⟨k,t⟩:=h.scale
 rw [←Flag.npair_self,←Flag.npair_self,Flag.npair_eq,Flag.npair_eq,t.pair_self]
 field_simp [V.volumeUnit_pos.ne',W.volumeUnit_pos.ne']
 rw [h.src,h.tgt,t.total];ring
lemma cross (X Y:V.Flag):
  X.npair Y≤(f.map X).npair (f.map Y):=by
 obtain ⟨k,t⟩:=h.scale
 rw [Flag.npair_eq,Flag.npair_eq]
 apply (div_le_div_iff₀ V.volumeUnit_pos W.volumeUnit_pos).mpr
 exact le_trans (by rw [h.src,h.tgt,t.total];ring_nf;exact le_refl _)
  (mul_le_mul_of_nonneg_right (t.pair X Y) V.volumeUnit_pos.le)
lemma defect (X Y:V.Flag):
  (f.map (X+Y)).nd (f.map X+f.map Y)^2≤
   2*((f.map X).npair (f.map Y)-X.npair Y):=by
 have z:=((f.map (X+Y)).unitPt).pair_superadd_right
  (f.map X).unitPt (f.map Y).unitPt
 have k:=le_trans (add_le_add (cross h (X+Y) X) (cross h (X+Y) Y)) z
 rw [Flag.nd,Flag.unitPt_add,Pt.d_sq,self h,Pt.norm_add_sq,self h,self h]
 unfold Flag.nnorm Flag.npair at*
 rw [Flag.unitPt_add X Y] at*
 rw [Pt.norm_add_sq]
 have e:(X.unitPt+Y.unitPt).pair X.unitPt+(X.unitPt+Y.unitPt).pair Y.unitPt=
   X.unitPt.norm^2+Y.unitPt.norm^2+2*X.unitPt.pair Y.unitPt:=by
  have u:=(X.unitPt+Y.unitPt).pair_superadd_right X.unitPt Y.unitPt
  have l:=X.unitPt.pair_superadd Y.unitPt X.unitPt
  have r:=X.unitPt.pair_superadd Y.unitPt Y.unitPt
  rw [Pt.pair_self,Pt.norm_add_sq] at u
  rw [Pt.pair_self,Pt.pair_comm Y.unitPt X.unitPt] at l
  rw [Pt.pair_self] at r
  linarith only [u,l,r]
 rw [e] at k
 linear_combination 2*k
end Defect
set_option synthInstance.maxSize 2048 in
def adjoin (X:V.Flag) (t:ℝ) (P:V.Flag):V.Flag:=
 X+P.scale (std t) (G.mod_std t)
lemma legal_adjoin (t:ℝ):
  Legal (fun (X:V.Flag) (P:V.Flag)=>adjoin X t P):=by
 refine legal_fun fun I x hx=>plot_fun fun J m p hp=> ?_
 exact (((Flag.legal_add J).app (legal_auto V J)).app (hx.reindex m)).app
  (((((Flag.legal_scale J).app (legal_auto V J)).app hp).app
   (legal_auto (std t) J)).app (plot_proof fun _=>G.mod_std t))
set_option synthInstance.maxSize 2048 in
lemma adjoin_unit (X:V.Flag) (t:ℝ) (P:V.Flag):
  (adjoin X t P).unitPt=X.unitPt+G.ofReal t•P.unitPt:=by
 rw [adjoin,Flag.unitPt_add,Flag.unitPt_scale,Scale.res_std]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 680000 in
lemma adjoin_near (X Y:V.Flag) (t:ℝ) (P Q:V.Flag)
  (e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (X.nd Y) (1)) (g:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (P.nd Q) (1)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((adjoin X t P).nd (adjoin Y t Q)) (1):=by
 rw [Flag.nd,adjoin_unit,adjoin_unit]
 have k:=X.unitPt.d_add Y.unitPt (G.ofReal t•P.unitPt) (G.ofReal t•Q.unitPt)
 rw [Pt.d_smul] at k
 have m:Grow 2 (max (G.ofReal t) 0) 1:=by
  rcases le_total 0 (G.ofReal t) with a|a
  · rw [max_eq_left a];exact (HasSt.ofReal G t).bdd
  · rw [max_eq_right a];exact Grow.zero _
 rw [mul_comm (max _ _)] at k
 apply Grow.trans_much _ (Much.add e (Much.mul_bounded g m))
 apply Grow.of_abs_le
 rw [abs_of_nonneg (Pt.d_nonneg ..)]
 exact k.trans (le_abs_self _)
namespace Slope
open Stairs
variable (S:Slope V) (R:Slope W)
include h
set_option synthInstance.maxSize 2048 in
private lemma add_law (X P:V.Flag) (t:ℝ)
  (b:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (P.npair X-(f.map P).npair (f.map X)) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((f.map (adjoin X t P)).nd (adjoin (f.map X) t (f.map P))) (1):=by
 have m:G.Mod (std t):=G.mod_std t
 have k:=Defect.defect h X (P.scale _ m)
 rw [CutMap.map_scale] at k
 simp only [Flag.npair,Flag.unitPt_scale,Pt.pair_smul,Scale.res_std,←mul_sub] at k
 rw [Flag.npair_comm P,Flag.npair_comm (f.map P)] at b
 unfold adjoin
 have l:Grow 2 (max (G.ofReal t) 0) 1:=by
  rcases le_total 0 (G.ofReal t) with a|a
  · rw [max_eq_left a];exact (HasSt.ofReal G t).bdd
  · rw [max_eq_right a];exact Grow.zero _
 have u:Much 2 ((f.map X).npair (f.map P)-X.npair P) 1:=by
  rw [←neg_sub]
  exact Grow.trans_much (Grow.of_abs_le (abs_neg _).le) b
 have v:=u.mul_bounded l
 rw [mul_comm] at v
 rw [two_mul] at k
 intro e
 apply v.add v
 have p:=e.pow 2
 rw [one_pow] at p
 exact p.trans (Grow.of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)];exact k.trans (le_abs_self _)))
set_option maxHeartbeats 680000 in
lemma adjoin_lift
  (lift: ∀r,StairFrac r→f (S.tail r)=R.tail r)
  (X:V.Flag)
  (sig: ∀i,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (frac i)→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (S.signal X i-R.signal (f.map X) i) (1))
  (t:ℝ):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((f.map (adjoin X t S.flag)).nd (adjoin (f.map X) t R.flag)) (1):=by
 obtain ⟨u,p,q,b⟩:=S.compare R X (f.map X) (by rw [h.ntr,sub_self];exact Grow.zero _) sig
 rw [←S.shelf_lift u R lift] at b
 have k:=add_law h X _ t b
 rw [S.shelf_lift u R lift] at k
 let A:=adjoin X t S.flag
 let B:=adjoin X t (S.shelf u)
 let Y:=f.map X
 let C:=adjoin Y t (R.shelf u)
 let D:=adjoin Y t R.flag
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((f.map A).nd D) (1)
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((f.map B).nd C) (1) at k
 have l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (A.nd B) (1):=by
  rw [Flag.nd_comm]
  exact adjoin_near X X _ _ _ (by rw [Flag.nd_self];exact fun e=>one_ne_zero e.eq_zero) (S.shelf_small _ p q)
 have r:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (C.nd D) (1):=
  adjoin_near Y Y _ _ _ (by rw [Flag.nd_self];exact fun e=>one_ne_zero e.eq_zero) (R.shelf_small _ p q)
 apply Grow.trans_much _ (Much.add l (Much.add k r))
 apply Grow.of_abs_le
 rw [abs_of_nonneg (show 0≤(f.map A).nd D from Pt.d_nonneg ..)]
 exact ((f.map A).nd_triangle (f.map B) D).trans
  ((add_le_add (h.nd A B) ((f.map B).nd_triangle C D)).trans (le_abs_self _))
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
namespace Slope
open Stairs Por Velo MeasureTheory Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable (S:Slope V) (c:Car V)
private lemma unitBound77 (G:Scale) {x:NSA.fixed ℝ} (p:0≤x) (l:x≤1):
  Grow 2 (G.res x) 1:=by
 have m:G.Mod x:=Scale.mod_iff.mpr ⟨0,by rw [pow_zero,abs_of_nonneg p];exact l⟩
 have a:0≤ G.res x:=by
  rw [←G.res_zero]
  exact (Scale.res_le_iff G.mod_zero m).mpr (.of_le p)
 apply Grow.of_abs_le
 rw [abs_of_nonneg a,abs_one,←G.res_one]
 exact (Scale.res_le_iff m G.mod_one).mpr (.of_le l)
lemma ui:S.flag.unitPt.UI 0:=
 .of_box (S.box.unitPt (Scale.mod_iff.mpr ⟨0,by norm_num⟩))
  (unitBound77 G (by norm_num) (by norm_num))
set_option synthInstance.maxSize 2048 in
def Silent:= ∀{f},PL f→c.focus.beta S.flag.unitPt (c.plane.render f)=0
variable {S c} {f g:Label}
set_option synthInstance.maxSize 2048 in
lemma Silent.neutral (b:S.Silent c) {X Y} (a:c.Seen f X) (d:c.Seen g Y):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (Y.npair S.flag-X.npair S.flag) (1):=by
 have z:=d.seen.betaDiff a.seen (c.focus.norm_bdd S.ui)
 rw [b a.pl,b d.pl,sub_self] at z
 have u:=(z.eq HasSt.zero).mp rfl
 simp only [AlmostEq,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_zero] at u
 exact u
set_option synthInstance.maxSize 2048 in
lemma Silent.active (b:S.Silent c):
   c.plane.Active (c.focus.beta S.flag.unitPt):=by
 constructor
 · intro f g p q
   rw [b p,b q,b (p.add q),add_zero]
 · intro f p t
   rw [b p,b (p.scale t),mul_zero]
variable (S c)
set_option synthInstance.maxSize 2048 in
structure Tick (r:(NSA.fixed ℝ)) (b:Car W) (u:(HX.Hom (V) (W))):Prop where
 passes:c.Passes b u
 ker:S.tail r=u.ker
 law:b.law=c.law
variable {S c}
set_option synthInstance.maxSize 2048 in
lemma Tick.signal {i:index G} {b:Car W} {u:(HX.Hom (V) (W))}
  (h:S.Tick c (frac i) b u)
  {X Y} (a:c.Seen f X) (d:c.Seen g Y):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (S.signal X i-S.signal Y i) (1):=by
 have t:=(h.passes.seen a).ntr (h.passes.seen d)
 rw [h.law] at t
 have k:=(a.ntr d).sub t
 rw [sub_self] at k
 rw [S.signal_readout _ i c.volume b.volume h.passes.epi h.ker,
    S.signal_readout _ i c.volume b.volume h.passes.epi h.ker,
    ←mul_sub,sub_sub_sub_comm]
 have u:=(k.eq HasSt.zero).mp rfl
 simp only [AlmostEq,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_zero] at u
 rw [mul_comm]
 exact Much.mul_bounded u (unitBound77 G (part i).1.le (part i).2.le)
set_option synthInstance.maxSize 2048 in
lemma silent (S:Slope V) (c:Car V)
  (ticks: ∀r,StairFrac r→OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (r)→
   ∃(W:C.Obj) (b:Car W) (u:(HX.Hom (V) (W))),S.Tick c r b u):
  S.Silent c:=by
 intro f p
 have q:PL 0:=PL.const _
 obtain ⟨X,a⟩:=c.exists_seen p
 obtain ⟨Y,d⟩:=c.exists_seen q
 have n:=S.neutral_of_signal X Y (a.bdd d) fun i h=>
  let ⟨_,_,_,t⟩:=ticks _ (part i) h
  t.signal a d
 rw [S.flag.npair_comm X,S.flag.npair_comm Y] at n
 have m:=c.focus.norm_bdd S.ui
 have z:=a.seen.betaDiff d.seen m
 rw [show c.plane.render 0=0 from c.plane.render_zero,(c.focus.tilt_beta m).zero,sub_zero] at z
 apply z.unique
 apply HasSt.zero.of_approx
 simp only [AlmostEq,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_zero]
 exact n
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
namespace Slope
open Por Stairs Velo
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V W:C.Obj} {X Y:D.Obj}
set_option synthInstance.maxSize 2048 in
structure EchoTick (S:Slope V) (c:Car V) (R:Slope X) (x:Car X)
  (r:(NSA.fixed ℝ)) (w:Car W) (a:(HX.Hom (V) (W))) (y:Car Y) (b:(HX.Hom (X) (Y)))
  (f g:Label):Prop where
 source:S.Tick c r w a
 target:R.Tick x r y b
 replay: ∀A:W.Flag,w.Seen f A→ ∃B:Y.Flag,y.Seen g B∧A.ntr=B.ntr
variable (S:Slope V) (c:Car V) (R:Slope X) (x:Car X)
set_option synthInstance.maxSize 2048 in
lemma bridge {m:CutMap V X} (h:Proportional m)
  (lift: ∀r,StairFrac r→m (S.tail r)=R.tail r)
  {A f g} (p:c.Seen f A) (q:x.Seen g (m.map A))
  (ticks: ∀r,StairFrac r→OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (r)→
    ∃(W:C.Obj) (w:Car W) (a:(HX.Hom (V) (W)))
     (Y:D.Obj) (y:Car Y) (b:(HX.Hom (X) (Y))),
     EchoTick S c R x r w a y b f g)
  (t:ℝ):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((m.map (adjoin A t S.flag)).nd (adjoin (m.map A) t R.flag)) (1):=by
 refine adjoin_lift h S R lift A ?_ t
 intro i k
 obtain ⟨W,w,a,Y,y,b,z⟩:=ticks _ (part i) k
 obtain ⟨B,d,e⟩:=z.replay _ (z.source.passes.seen p)
 have r:=(z.target.passes.seen q).ntr d
 simp only [sub_self,MeasureTheory.integral_zero] at r
 rw [S.signal_readout A i c.volume w.volume z.source.passes.epi z.source.ker,
    R.signal_readout _ i x.volume y.volume z.target.passes.epi z.target.ker,
    h.ntr,e,←mul_sub,sub_sub_sub_cancel_left]
 have u:=(r.eq HasSt.zero).mp rfl
 simp only [AlmostEq,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_zero] at u
 rw [mul_comm]
 exact Much.mul_bounded u (unitBound77 G (part i).1.le (part i).2.le)
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Por Velo Stairs MeasureTheory
set_option synthInstance.maxSize 2048 in
def square (G:Scale):=sts (spread G)
namespace Slope
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable (S:Slope V) (c:Car V)
set_option synthInstance.maxSize 2048 in
structure Glint (f:Label) (t:ℝ) (X:V.Flag):Prop where
 pl:PL f
 nn:0≤ t
 seen:(c.focus.flow _ S.ui t (c.plane.render f)).Seen X.unitPt
variable {f g:Label} {X Y:V.Flag} {t r:ℝ}
set_option synthInstance.maxSize 2048 in
lemma base (h:c.Seen f X):S.Glint c f 0 X:=
 ⟨h.pl,le_rfl,by rw [Focus.flow_zero];exact h.seen⟩
set_option synthInstance.maxSize 2048 in
lemma glint (h:c.Seen f X) (p:0≤ t):
   S.Glint c f t (adjoin X t S.flag):=
 ⟨h.pl,p,by rw [adjoin_unit];exact h.seen.flow S.ui t⟩
include c in
set_option synthInstance.maxSize 2048 in
lemma shine:(sts S.flag.nnorm)^2= square G:=
 (((has_sts (c.focus.norm_bdd S.ui)).pow 2).sts_eq.symm.trans
  (congrArg sts (S.norm_sq c.volume)))
namespace Glint
variable {S c} (a:S.Glint c f t X)
include a
set_option synthInstance.maxSize 2048 in
lemma of_tiny (e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (Y.nd X) (1)):S.Glint c f t Y:=
 ⟨a.pl,a.nn,a.seen.of_tiny e⟩
set_option synthInstance.maxSize 2048 in
lemma shift (k:ℝ):S.Glint c (fun z=>f z+k) t (X.shift (std k) (G.mod_std k)):=by
 refine ⟨a.pl.add (.const k),a.nn,?_⟩
 rw [Flag.unitPt_shift,Scale.res_std,c.plane.render_shift a.pl,Focus.flow_shift]
 exact a.seen.shift k
variable (b:S.Glint c g r Y)
include b
set_option synthInstance.maxSize 2048 in
lemma ntr:HasSt (X.ntr-Y.ntr) (∫z,f z-g z ∂c.law):=by
 have i:=(c.plane.mean a.pl).sub (c.plane.mean b.pl)
 rw [i.val]
 have h:=a.seen.tr.sub b.seen.tr
 rw [sub_sub_sub_cancel_right,Focus.tr_flow _ a.nn,Focus.tr_flow _ b.nn] at h
 have k:sts S.flag.unitPt.tr=0:=by rw [show S.flag.unitPt.tr=0 from S.ntr];exact HasSt.zero.sts_eq
 simpa only [k,mul_zero,add_zero] using h
lemma nd_sq (s:S.Silent c):
  HasSt (X.nd Y^2) ((∫z,(f z-g z)^2 ∂c.law)+(t-r)^2*square G):=by
 have i:=(c.plane.distance a.pl b.pl).val
 have k:=a.seen.D b.seen
 rw [Focus.D_flow _ s.active a.nn b.nn a.pl b.pl,
   s a.pl,s b.pl,sub_self,mul_zero,add_zero] at k
 rw [i,←S.shine c]
 exact k
set_option synthInstance.maxSize 2048 in
lemma seg (s:S.Silent c) {p} (hp:UnitSeg p):
  S.Glint c (fun z=>(1-p)*f z+p*g z) ((1-p)*t+p*r)
   (X.seg Y (std p)):=by
 refine ⟨(a.pl.scale _).add (b.pl.scale _),add_nonneg (mul_nonneg hp.compl.1 a.nn) (mul_nonneg hp.1 b.nn),?_⟩
 rw [Flag.unitPt_seg X Y (G.mod_std p),Scale.res_std,
   ←Focus.flow_chord _ s.active a.nn b.nn a.pl b.pl hp]
 exact a.seen.seg b.seen p
set_option synthInstance.maxSize 2048 in
lemma gap (s:S.Silent c) {p} (hp:UnitSeg p)
  {l k Z} (d:S.Glint c l k Z):
  HasSt ((1-G.ofReal p)*Z.nd X^2+G.ofReal p*Z.nd Y^2-
      G.ofReal p*(1-G.ofReal p)*X.nd Y^2-Z.nd (X.seg Y (std p))^2) 0:=by
 have i:=((c.plane.distance d.pl a.pl).integrable.const_mul (1-p))
 have j:=((c.plane.distance d.pl b.pl).integrable.const_mul p)
 have k':=((c.plane.distance a.pl b.pl).integrable.const_mul (p*(1-p)))
 have e:(∫z,(l z-((1-p)*f z+p*g z))^2 ∂c.law)=
    (1-p)*(∫z,(l z-f z)^2 ∂c.law)+p*(∫z,(l z-g z)^2 ∂c.law)-
    p*(1-p)*(∫z,(f z-g z)^2 ∂c.law):=by
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,
     ←integral_add i j]
  exact Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (fun z=>by simp only;ring))) (integral_sub (i.add j) k')
 have h:=HasSt.ofReal G p
 have h':=HasSt.one.sub h
 convert ((((h'.mul (d.nd_sq a s)).add (h.mul (d.nd_sq b s))).sub
  ((h.mul h').mul (a.nd_sq b s))).sub (d.nd_sq (a.seg b s hp) s)) using 1
 rw [e];ring
end Glint
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Por Velo Stairs MeasureTheory Arena St
namespace Slope
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
set_option synthInstance.maxSize 2048 in
private lemma cross_bound (c:Car V) (S R:Slope V)
  (pos:0≤ S.flag.npair R.flag)
  {t r:ℝ} (pt:0≤ t) (pr:0≤r):
  (sts ((G.ofReal t•S.flag.unitPt).d (G.ofReal r•R.flag.unitPt)))^2≤
    (t^2+r^2)*square G:=by
 rw [add_mul,←S.shine c]
 nth_rw 2 [S.shine c]
 rw [←R.shine c]
 have pt:0≤ G.ofReal t:=by
  simpa only [St.cast_zero] using (St.cast_mono G).monotone pt
 have pr:0≤ G.ofReal r:=by
  simpa only [St.cast_zero] using (St.cast_mono G).monotone pr
 have u:=Focus.scaled S.ui t
 have w:=Focus.scaled R.ui r
 have d:=(u.trans w.symm).bdd (by rw [c.focus.mass];exact Grow.refl _)
 have h:=((HasSt.ofReal G t).pow 2).mul ((has_sts (c.focus.norm_bdd S.ui)).pow 2)
 have k:=((HasSt.ofReal G r).pow 2).mul ((has_sts (c.focus.norm_bdd R.ui)).pow 2)
 apply (((has_sts d).pow 2).le (h.add k)).mpr
 rw [Pt.d_sq,Pt.norm_smul,Pt.norm_smul,Pt.smul_pair,Pt.pair_smul,
    max_eq_left pt,max_eq_left pr,mul_pow,mul_pow]
 exact AlmostLE.of_le (sub_le_self _ (mul_nonneg (by norm_num)
  (mul_nonneg pt (mul_nonneg pr pos))))
namespace Glint
variable {S R:Slope V} {c:Car V} {f g:Label} {t r:ℝ} {X Y:V.Flag}
variable (a:S.Glint c f t X) (b:R.Glint c g r Y)
 (s:S.Silent c) (l:R.Silent c)
 (pos:0≤ S.flag.npair R.flag)
include a b s l pos
lemma cross:
  ∃v,HasSt (X.nd Y^2) v∧
   v≤(∫z,(f z-g z)^2 ∂c.law)+(t^2+r^2)*square G:=by
 refine ⟨_,a.seen.D b.seen,?_⟩
 apply (Focus.D_push_le _ _ _ _).trans
 rw [Focus.scaled_beta S.ui a.nn,Focus.scaled_beta S.ui a.nn,
   Focus.scaled_beta R.ui b.nn,Focus.scaled_beta R.ui b.nn,
   s a.pl,s b.pl,l a.pl,l b.pl,
   (c.plane.distance a.pl b.pl).val]
 simp only [mul_zero,sub_zero,add_zero]
 exact add_le_add le_rfl (cross_bound c S R pos a.nn b.nn)
set_option synthInstance.maxSize 2048 in
lemma polar {Z:V.Flag} (z:c.Seen 0 Z):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (G.ofReal (∫z,f z*g z ∂c.law)) (
    (Z.nd X^2+Z.nd Y^2-X.nd Y^2)/2):=by
 obtain ⟨v,h,k⟩:=a.cross b s l pos
 have h₁:=(S.base c z).nd_sq a s
 have h₂:=(R.base c z).nd_sq b l
 refine ((HasSt.ofReal _ _).le ((((h₁.add h₂).sub h).div (HasSt.ofNat 2) (by norm_num)))).mp ?_
 have i:=(c.plane.distance z.pl a.pl).integrable
 have j:=(c.plane.distance z.pl b.pl).integrable
 have k':=(c.plane.distance a.pl b.pl).integrable
 have e:=integral_sub (i.add j) k'
 have q:=integral_add i j
 have p:(∫z,(0-f z)^2+(0-g z)^2-(f z-g z)^2 ∂c.law)=
   2*(∫z,f z*g z ∂c.law):=by
  rw [←integral_const_mul];congr 1;ext;ring
 have e':=p.symm.trans (e.trans (congrArg (· -_) q))
 linear_combination (norm:=(apply le_of_eq;ring1!)) (k+e')/2
end Glint
set_option maxHeartbeats 650000 in
lemma pair_nonneg (S R:Slope V)
  (h: ∀r t,StairFrac r→StairFrac t→
   G.res r*G.res t*V.dim≤V.dim-(S.tail r⊔R.tail t).dim):
  0≤ S.flag.npair R.flag:=by
 rw [Flag.npair_eq,S.follows.pair]
 apply div_nonneg _ V.volumeUnit_pos.le
 refine (avg_const _).symm.le.trans
  (avg_mono ?_ (legal_fun fun W _ _=>legal_auto (0:G.R) W) (S.follows.profile_legal _))
 intro i
 rw [profile,R.fairFlag.tr,mul_zero,sub_zero,R.follows.moment]
 let u:=S.tail (frac i)
 have l:Legal (fun a:V.Sub=>(u⊓a).dim):=
  legal_fun fun W _ ha=>(Sub.legal_dim.map (legal_auto V W)).app
   (((Sub.legal_inf.map (legal_auto V W)).app (legal_auto u W)).app ha)
 have q:Legal (fun j:(grid G).cell=>(u⊓R.tail (frac j)).dim-wish j*u.dim):=by
  refine legal_fun fun W a ha=> ?_
  simp only [R.follows.used]
  have r:=Grain.plot_right (legal_auto (grid G) W) ha
  exact (Scale.legal_sub.map (l.map (R.flag.legal.map r))).app
   ((Scale.legal_mul.map (legal_wish.map ha)).app (legal_auto u.dim W))
 refine (avg_const _).symm.le.trans (avg_mono ?_ (legal_fun fun W _ _=>legal_auto (0:G.R) W) q)
 intro j
 have e:=(S.tail (frac i)).dim_inf_add_sup (R.tail (frac j))
 rw [S.fair (part i),R.fair (part j)] at e
 rw [wish_eq,S.fair (part i)]
 linear_combination h _ _ (part i) (part j)-e
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Arena
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
variable {X Y Z T:V.Flag}
set_option synthInstance.maxSize 2048 in
lemma bend_shift (X:V.Flag) {a b:(NSA.fixed ℝ)} (p:0≤a) (m:G.Mod a) (n:G.Mod b):
  (X.shift b n).scale a m=(X.scale a m).shift (a*b) (m.mul n):=by
 simp only [←Flag.plus_const,Flag.scale_add,Flag.const_scale,max_eq_left p]
set_option synthInstance.maxSize 2048 in
lemma adjoin_shift (X:V.Flag) (Y:V.Flag) {t:ℝ} (p:0≤ std t) {b} (n:G.Mod b):
  adjoin X t (Y.shift b n)=(adjoin X t Y).shift (std t*b) ((G.mod_std t).mul n):=by
 unfold adjoin
 rw [bend_shift _ p,Flag.plus_comm,Flag.shift_add,Flag.plus_comm]
set_option synthInstance.maxSize 2048 in
lemma duck {f:(HX.Hom (V) (W))} (s:f.Surjective)
   (vol:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (V.volumeUnit) (W.volumeUnit))
   {t} (p:0≤ t) (h:Unison Z (adjoin X t Y))
   {A:W.Flag} {b n} (v:Y.Via f (A.shift b n))
   {c} (m:G.Mod c) (l:std t*b≤c):
   ∃U,Unison (s.push Z) U∧U≤(adjoin (s.push X) t A).shift c m:=by
 refine ⟨s.push (adjoin X t Y),?_,?_⟩
 · have d:=(Por.push_gentle s vol).dist Z (adjoin X t Y)
   change Unison (s.cutMap.map _) (s.cutMap.map _)
   exact d.trans_much h
 refine (s.push_add_le _ _).trans ?_
 rw [s.push_scale]
 apply (Flag.add_mono le_rfl (Flag.scale_mono ((s.push_le ..).mpr v))).trans
 rw [←adjoin,adjoin_shift _ _ (std_le.mpr p)]
 exact Flag.shift_mono le_rfl l
set_option synthInstance.maxSize 2048 in
lemma Unison.owe_bound (h:Unison X Z) {a} (p:0≤a) {m:G.Mod a}
  (l:Z≤Y.shift a m):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (X.nowe Y 0) (G.res a):=by
 have n:0≤ G.res a:=by
  rw [←G.res_zero];exact (Scale.res_le_iff G.mod_zero m).mpr (.of_le p)
 have k:=Pt.owe_mono _ _ _ _ (Flag.unitPt_mono l) (le_refl Y.unitPt) (le_refl 0)
 rw [Flag.unitPt_shift,Pt.owe_shift,zero_add,Pt.owe_self,max_eq_left n] at k
 have e:AlmostEq 2 (X.nowe Y 0) (Z.nowe Y 0):=h.nowe (.refl Y) 0
 exact e.le.trans (.of_le
  (k.trans (mul_le_of_le_one_right n V.mass_unitView_le)))
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Stage
open NSA Growth HX HX.Obj Square
open scoped Square.CastFees Bounds
variable [PlaceAPI] [SQ.Passage]
 {z:Station} (S:Stage z)
variable {S} {g:Scale} {i:S.V.Aut}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 680000 in
theorem Free.symm (p:S.Free g i):S.Free g i.symm:=by
 let a:=S.k.body S.s 0
 have e:AlmostEq z.h.v (a.pole a i).val (a.pole a i.symm).val:=by
  have d:=a.pole_inverse a i i.symm
   (by apply Hom.ext;intro x;rw [Hom.comp_apply,Hom.id_apply];exact i.apply_symm_apply x)
   (by apply Hom.ext;intro x;rw [Hom.comp_apply,Hom.id_apply];exact i.symm_apply_apply x)
  simp only [AlmostEq,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_sub_sub_cancel_right] at d
  exact d
 have m:z.h.Mod S.D.mult.val:=Scale.Mod.mono S.D.mult_good.2.1 z.on_h.2.le
 refine ⟨p.1,?_⟩
 have h:z.h.Tiny ((S.D.mult*a.pole a i.symm).val-(S.D.mult*a.pole a i).val):=by
  rw [Scale.R.val_mul,Scale.R.val_mul]
  exact AlmostEq.mul_left (AlmostEq.symm e) m
 have b:g.Tiny (S.D.mult*a.pole a i).val:=p.2
 simpa only [sub_add_cancel] using (h.mono p.1).add b
namespace Lens
variable (h:S.Lens g)
variable {X Y:S.V.Flag}
set_option synthInstance.maxSize 2048 in
theorem invariant (p:S.Free g i) (x:h.view.Pt):
  h.loss (h.view.act i x)=h.loss x:=by
 obtain ⟨X,f,rfl⟩:=h.view.exists_project x
 rw [Arena.Obj.act_eq,Arena.Obj.move_project]
 obtain ⟨b,n,m,c⟩:=f.bound
 have a:=(h.shade (f.map i.cutMap)).le (h.shade f)
 refine le_antisymm (a.mpr (p.height c n m))
  (((h.shade f).le (h.shade (f.map i.cutMap))).mpr ?_)
 simpa using! p.symm.height (Flag.Within.move i c) n m
set_option synthInstance.maxSize 2048 in
theorem d₁ (x:X.Fits g) (y:Y.Fits g):
  Shade (X.d₁ Y/S.V.dim) ((h.view.project X x).d₁ (h.view.project Y y)):=by
 rw [Arena.Obj.d₁_project,S.dim,←h.unit]
 exact Shade.read h.below.le (h.view.small_d₁ x y)
set_option synthInstance.maxSize 2048 in
theorem pair (x:X.Fits g) (y:Y.Fits g):
  Shade (dot X Y) ((h.view.project X x).pair (h.view.project Y y)):=by
 rw [Arena.Obj.pair_project,dot,S.dim,←h.unit]
 exact Shade.read h.below.le (h.view.small_pair x y)
set_option synthInstance.maxSize 2048 in
theorem dist (x:X.Fits g) (y:Y.Fits g):
  Shade (sqDist X Y) ((h.view.project X x).d (h.view.project Y y)^2):=by
 rw [Arena.Pt.d_sq,←Arena.Pt.pair_self,←Arena.Pt.pair_self]
 exact ((h.pair x x).add (h.pair y y)).sub ((Shade.two h.below.le).mul (h.pair x y))
end Lens
end OAI.NumberTheory.RankCircuits.MW.Stage
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Params
open NSA Growth Glaze
open scoped Classical
variable (z:Params)
open ShelfModel Filter Transfer Transfer.Prog
private lemma sc74 (z:Params) {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  {M:z.intGrid} {A:∀ i,Matrix (D i) (D i) ℤ} (a:Rep j M A)
  {u:Hy ℝ} {x:Sample→ℝ} (b:Rep j u x):
  Tr j (z.Scoped u (z.gloss M)) (fun i=>Guard (x i) (pushZ (A i))):=by
 have q:Rep j (z.gloss M) (fun i=>pushZ (A i)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a)
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ models_empty h) b) q)
private theorem mulRep74 (z:Params) {j:Stage} {D:Sample→Type} (h:Rep j z.coords D)
  (ff:∀ i,Finite (D i)) {M N:z.intGrid} {A B:∀ i,Matrix (D i) (D i) ℤ}
  (a:Rep j M A) (b:Rep j N B):
  Rep j (M*N) (fun i=>letI:=ff i;letI:=Fintype.ofFinite (D i);A i*B i):=
 rep_read _ _ _ _ _ _ _ (models_assumeProof
  ((ρ:((ρ:((_:PUnit.{1})×(Type 0)))×(Matrix ρ.2 ρ.2 ℤ)))×(Matrix ρ.1.2 ρ.1.2 ℤ))
  (fun ρ=>Finite ρ.1.1.2) (IsHFinite z.coords) _ (inferInstance:HFinite z.coords).out _ ff (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) a) b))
private theorem rce {s:Stage} {I:Sample→Type} (h:Rep s z.coords I)
  {M:z.intGrid} {A:∀ k,Matrix (I k) (I k) ℤ} (m:Rep s M A)
  {i j:z.coords} {x y:∀ k,I k} (u:Rep s i x) (v:Rep s j y):
  Rep s (M i j) (fun k=>A k (x k) (y k)):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp zm h) m) u) v)
theorem grid_ext {M N:z.intGrid} (e:∀ i j,M i j=N i j):M=N:=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,A,m⟩:=(rep_gridAt (α:=ℤ) h).exists_rep M
 obtain ⟨q,B,n⟩:=(rep_gridAt (α:=ℤ) (zi h r)).exists_rep N
 have u:=zi (zi h r) q
 have v:=zi m q
 apply (v.eq_iff n).mpr
 have w:=tr_all _ _ (fun i=>∀ j,M i j=N i j) (fun k x=>∀ y,A (q k) x y=B k x y) u
  (fun i a x f=>tr_all _ _ (fun j=>M i j=N i j)
   (fun k y=>A (q (a k)) (x k) y=B (a k) (x k) y) (zi u a)
   (fun _ b _ g=>(z.rce (zi (zi u a) b) (zi (zi v a) b) (zi f b) g).eq_iff
    (z.rce (zi (zi u a) b) (zi (zi n a) b) (zi f b) g)))
 exact (w.mp e).mono fun _ l=>Matrix.ext l
set_option synthInstance.maxSize 2048 in
def slat (t:IPred z.coords):z.intGrid:=
 zv (zu (zu Prog.empty (fun _=>Type) z.coords) (fun ρ=>ρ.2→Prop) t)
  (fun ρ=>Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ=>Matrix.diagonal (fun i=>if ρ.2 i then 1 else 0)) z.intGrid
  (zc (fun _=>zx z.coords _ (zs Type) (fun _ h=>zd t _ (rep_arr h (zs Prop))
   (fun r _ k=>zb (zf (zp (zp zm (zi h r)) k) (rep_gridAt (α:=ℤ) (zi h r)))))))
set_option synthInstance.maxSize 2048 in
def prism (σ:HPerm z.coords):z.intGrid:=
 zv (zu (zu Prog.empty (fun _=>Type) z.coords) (fun ρ=>Equiv.Perm ρ.2) σ)
  (fun ρ=>Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ=>Matrix.of fun i j=>if ρ.2.symm i=j then 1 else 0) z.intGrid
  (zc (fun _=>zx z.coords _ (zs Type) (fun _ h=>zd σ _ (rep_equiv h h)
   (fun r _ k=>zb (zf (zp (zp zm (zi h r)) k) (rep_gridAt (α:=ℤ) (zi h r)))))))
private theorem rbit {s:Stage} {p:Prop} [Decidable p] {a:Sample→Prop} (t:Tr s p a):
   Rep s (if p then (1:fixed ℤ) else 0) (fun k=>if a k then (1:ℤ) else 0):=by
 by_cases h:p
 · rw [ite_eq_left h]
   refine rep_hy.mpr ((rep_hy.mp (rep_std s (1:ℤ))).trans (GermKit.geq.mpr ?_))
   exact (t.mp h).mono fun i u=>(ite_eq_left u).symm
 · rw [ite_eq_right h]
   refine rep_hy.mpr ((rep_hy.mp (rep_std s (0:ℤ))).trans (GermKit.geq.mpr ?_))
   exact ((tr_not _ _ t).mp h).mono fun i u=>(ite_eq_right u).symm
@[simp] theorem slat_val (t) (i j):
  z.slat t i j= if i=j∧i∈ t then 1 else 0:=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,T,t0⟩:=(rep_arr h (zs Prop)).exists_rep t
 obtain ⟨a,x,v⟩:=(zi h r).exists_rep i
 obtain ⟨b,y,k⟩:=(zi (zi h r) a).exists_rep j
 have u:=zi (zi (zi h r) a) b
 have w:=zi (zi t0 a) b
 have v:=zi v b
 have m:Rep b.stage (z.slat t) (fun l=>Matrix.diagonal (fun i=>if T (a (b l)) i then (1:ℤ) else 0)):=
  by unfold slat zv zu;exact rep_read _ _ _ _ _ _ _ (zp (zp zm u) w)
 apply ((z.rce u m v k).eq_iff (rbit (tr_and (i=j) (i∈ t) _ _ (tr_eq _ _ _ _ _ _ v k) (rep_truth (rep_ieval u (zs Prop) w v))))).mpr
 apply Eventually.of_forall
 intro l
 rw [Matrix.diagonal_apply];by_cases e:x (b l)=y l<;> simp [e]
@[simp] theorem prism_val (σ) (i j):
  z.prism σ i j= if i= σ j then 1 else 0:=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,T,t0⟩:=(rep_equiv h h).exists_rep σ
 obtain ⟨a,x,v⟩:=(zi h r).exists_rep i
 obtain ⟨b,y,k⟩:=(zi (zi h r) a).exists_rep j
 have u:=zi (zi (zi h r) a) b
 have w:=zi (zi t0 a) b
 have v:=zi v b
 have m:Rep b.stage (z.prism σ) (fun l=>Matrix.of fun i j=>if (T (a (b l))).symm i=j then (1:ℤ) else 0):=
  by unfold prism zv zu;exact rep_read _ _ _ _ _ _ _ (zp (zp zm u) w)
 apply ((z.rce u m v k).eq_iff (rbit (tr_eq _ _ _ _ _ _ v (rep_hevalEq u u w k)))).mpr
 apply Eventually.of_forall
 intro l
 simp [Equiv.symm_apply_eq]
theorem slat_thin (t):z.Thin (z.slat t):=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,T,t0⟩:=(rep_arr h (zs Prop)).exists_rep t
 obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite (h.reidx r)).mp (inferInstance:HFinite z.coords).out)
 have g:=(h.reidx r).reidx w
 have m:Rep w.stage (z.slat t) (fun i=>Matrix.diagonal (fun j=>if T (w i) j then (1:ℤ) else 0)):=
  rep_read _ _ _ _ _ _ _ (zp (zp zm g) (t0.reidx w))
 apply (sc74 z g m (NSA.pz _)).mpr
 apply Eventually.of_forall
 intro i
 letI:=ff i
 letI:=Fintype.ofFinite (I (r (w i)))
 simp [pushZ]
 exact Guard.diagonal _ le_rfl (by intro;split<;> simp)
theorem prism_thin (σ):z.Thin (z.prism σ):=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,T,t0⟩:=(rep_equiv h h).exists_rep σ
 obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite (h.reidx r)).mp (inferInstance:HFinite z.coords).out)
 have g:=(h.reidx r).reidx w
 have m:Rep w.stage (z.prism σ) (fun k=>Matrix.of fun i j=>if (T (w k)).symm i=j then (1:ℤ) else 0):=
  rep_read _ _ _ _ _ _ _ (zp (zp zm g) (t0.reidx w))
 apply (sc74 z g m (NSA.pz _)).mpr
 apply Eventually.of_forall
 intro i
 letI:=ff i
 letI:=Fintype.ofFinite (I (r (w i)))
 convert! Film.spin_guard (T (w i)).symm using 1
 ext;simp [Film.spin,pushZ]
@[simp] theorem slat_left (t) (M:z.intGrid) (i j):
   (z.slat t*M) i j= if i∈ t then M i j else 0:=by
 obtain ⟨s,I,g⟩:=exists_rep_hy z.coords
 obtain ⟨a,A,f⟩:=(rep_gridAt (α:=ℤ) g).exists_rep M
 have h:=g.reidx a
 obtain ⟨u,T,t0⟩:=(rep_arr h (rep_std a.stage Prop)).exists_rep t
 obtain ⟨b,x,v⟩:=(h.reidx u).exists_rep i
 obtain ⟨c,y,k⟩:=((h.reidx u).reidx b).exists_rep j
 have d:=((h.reidx u).reidx b).reidx c
 obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite d).mp (inferInstance:HFinite z.coords).out)
 have G:=d.reidx w
 have S:=((t0.reidx b).reidx c).reidx w
 have L:=(v.reidx c).reidx w
 have R:=k.reidx w
 have W:=(((f.reidx u).reidx b).reidx c).reidx w
 have P:Rep w.stage (z.slat t) (fun k=>Matrix.diagonal (fun i=>if T (b (c (w k))) i then (1:ℤ) else 0)):=
   rep_read _ _ _ _ _ _ _ (zp (zp zm G) S)
 have m:=z.rce G (mulRep74 z G ff P W) L R
 have q:=rep_truth (rep_ieval G (rep_std w.stage Prop) S L)
 by_cases hmem:i∈ t
 · rw [if_pos hmem]
   apply (m.eq_iff (z.rce G W L R)).mpr
   filter_upwards [q.mp hmem] with n e
   letI:=ff n
   letI:=Fintype.ofFinite (I (a (u (b (c (w n))))))
   simp [Matrix.diagonal_mul,e]
 · rw [if_neg hmem]
   apply (m.eq_iff (NSA.pz _)).mpr
   filter_upwards [(tr_not _ _ q).mp hmem] with n e
   letI:=ff n
   letI:=Fintype.ofFinite (I (a (u (b (c (w n))))))
   simp [Matrix.diagonal_mul,e]
@[simp] theorem slat_right (M:z.intGrid) (t) (i j):
   (M*z.slat t) i j= if j∈ t then M i j else 0:=by
 obtain ⟨s,I,g⟩:=exists_rep_hy z.coords
 obtain ⟨a,A,f⟩:=(rep_gridAt (α:=ℤ) g).exists_rep M
 have h:=g.reidx a
 obtain ⟨u,T,t0⟩:=(rep_arr h (rep_std a.stage Prop)).exists_rep t
 obtain ⟨b,x,v⟩:=(h.reidx u).exists_rep i
 obtain ⟨c,y,k⟩:=((h.reidx u).reidx b).exists_rep j
 have d:=((h.reidx u).reidx b).reidx c
 obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite d).mp (inferInstance:HFinite z.coords).out)
 have G:=d.reidx w
 have S:=((t0.reidx b).reidx c).reidx w
 have L:=(v.reidx c).reidx w
 have R:=k.reidx w
 have W:=(((f.reidx u).reidx b).reidx c).reidx w
 have P:Rep w.stage (z.slat t) (fun k=>Matrix.diagonal (fun i=>if T (b (c (w k))) i then (1:ℤ) else 0)):=
   rep_read _ _ _ _ _ _ _ (zp (zp zm G) S)
 have m:=z.rce G (mulRep74 z G ff W P) L R
 have q:=rep_truth (rep_ieval G (rep_std w.stage Prop) S R)
 by_cases hmem:j∈ t
 · rw [if_pos hmem]
   apply (m.eq_iff (z.rce G W L R)).mpr
   filter_upwards [q.mp hmem] with n e
   letI:=ff n
   letI:=Fintype.ofFinite (I (a (u (b (c (w n))))))
   simp [Matrix.mul_diagonal,e]
 · rw [if_neg hmem]
   apply (m.eq_iff (NSA.pz _)).mpr
   filter_upwards [(tr_not _ _ q).mp hmem] with n e
   letI:=ff n
   letI:=Fintype.ofFinite (I (a (u (b (c (w n))))))
   simp [Matrix.mul_diagonal,e]
@[simp] theorem prism_left (σ) (M:z.intGrid) (i j):
  (z.prism σ*M) i j=M (σ⁻¹ i) j:=by
 obtain ⟨s,I,g⟩:=exists_rep_hy z.coords
 obtain ⟨a,A,f⟩:=(rep_gridAt (α:=ℤ) g).exists_rep M
 have h:=g.reidx a
 obtain ⟨u,T,t0⟩:=(rep_equiv h h).exists_rep σ
 obtain ⟨b,x,v⟩:=(h.reidx u).exists_rep i
 obtain ⟨c,y,k⟩:=((h.reidx u).reidx b).exists_rep j
 have d:=((h.reidx u).reidx b).reidx c
 obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite d).mp (inferInstance:HFinite z.coords).out)
 have G:=d.reidx w
 have S:=((t0.reidx b).reidx c).reidx w
 have L:=(v.reidx c).reidx w
 have R:=k.reidx w
 have W:=(((f.reidx u).reidx b).reidx c).reidx w
 have P:Rep w.stage (z.prism σ) (fun k=>Matrix.of fun i j=>if (T (b (c (w k)))).symm i=j then (1:ℤ) else 0):=
  rep_read _ _ _ _ _ _ _ (zp (zp zm G) S)
 have m:=z.rce G (mulRep74 z G ff P W) L R
 apply (m.eq_iff (z.rce G W (rep_hevalEq G G (rep_hsymm G G S) L) R)).mpr
 apply Eventually.of_forall
 intro n
 letI:=ff n
 letI:=Fintype.ofFinite (I (a (u (b (c (w n))))))
 simp [Matrix.mul_apply]
@[simp] theorem prism_right (M:z.intGrid) (σ) (i j):
  (M*z.prism σ) i j=M i (σ j):=by
 obtain ⟨s,I,g⟩:=exists_rep_hy z.coords
 obtain ⟨a,A,f⟩:=(rep_gridAt (α:=ℤ) g).exists_rep M
 have h:=g.reidx a
 obtain ⟨u,T,t0⟩:=(rep_equiv h h).exists_rep σ
 obtain ⟨b,x,v⟩:=(h.reidx u).exists_rep i
 obtain ⟨c,y,k⟩:=((h.reidx u).reidx b).exists_rep j
 have d:=((h.reidx u).reidx b).reidx c
 obtain ⟨w,_,ff⟩:=reindex_of_eventually ((rep_finite d).mp (inferInstance:HFinite z.coords).out)
 have G:=d.reidx w
 have S:=((t0.reidx b).reidx c).reidx w
 have L:=(v.reidx c).reidx w
 have R:=k.reidx w
 have W:=(((f.reidx u).reidx b).reidx c).reidx w
 have P:Rep w.stage (z.prism σ) (fun k=>Matrix.of fun i j=>if (T (b (c (w k)))).symm i=j then (1:ℤ) else 0):=
  rep_read _ _ _ _ _ _ _ (zp (zp zm G) S)
 have m:=z.rce G (mulRep74 z G ff W P) L R
 apply (m.eq_iff (z.rce G W L (rep_hevalEq G G S R))).mpr
 apply Eventually.of_forall
 intro n
 letI:=ff n
 letI:=Fintype.ofFinite (I (a (u (b (c (w n))))))
 simp [Matrix.mul_apply,Equiv.symm_apply_eq]
@[simp] theorem intGrid_zero (i j):(0:z.intGrid) i j=0:=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨a,x,v⟩:=h.exists_rep i
 obtain ⟨b,y,k⟩:=(h.reidx a).exists_rep j
 have u:=(h.reidx a).reidx b
 have m:Rep b.stage (0:z.intGrid) (fun l=>(0:Matrix (I (a (b l))) (I (a (b l))) ℤ)):=
  rep_read _ _ _ _ _ _ _ (zp zm u)
 exact ((z.rce u m (v.reidx b) k).eq_iff (NSA.pz _)).mpr (.of_forall fun _=>rfl)
@[simp] theorem intGrid_one (i j):
  (1:z.intGrid) i j= if i=j then 1 else 0:=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨a,x,v⟩:=h.exists_rep i
 obtain ⟨b,y,k⟩:=(h.reidx a).exists_rep j
 have u:=(h.reidx a).reidx b
 have m:Rep b.stage (1:z.intGrid) (fun l=>letI:=Classical.typeDecidableEq (I (a (b l)));
  (1:Matrix (I (a (b l))) (I (a (b l))) ℤ)):=
  rep_read _ _ _ _ _ _ _ (zp zm u)
 apply ((z.rce u m (v.reidx b) k).eq_iff (rbit (tr_eq _ _ _ _ _ _ (v.reidx b) k))).mpr
 apply Eventually.of_forall
 intro l
 simp [Matrix.one_apply]
@[simp] theorem intGrid_add (M N:z.intGrid) (i j):(M+N) i j=M i j+N i j:=by
 obtain ⟨s,I,h⟩:=exists_rep_hy z.coords
 obtain ⟨a,A,hA⟩:=(rep_gridAt (α:=ℤ) h).exists_rep M
 obtain ⟨b,B,hB⟩:=(rep_gridAt (α:=ℤ) (h.reidx a)).exists_rep N
 obtain ⟨c,x,v⟩:=((h.reidx a).reidx b).exists_rep i
 obtain ⟨d,y,k⟩:=(((h.reidx a).reidx b).reidx c).exists_rep j
 have u:=(h.reidx a).reidx b
 have m:Rep b.stage (M+N) (fun l=>A (b l)+B l):=
  rep_read _ _ _ _ _ _ _ (zp (zp (zp zm u) (hA.reidx b)) hB)
 have g:=(u.reidx c).reidx d
 have a0:=z.rce g (((hA.reidx b).reidx c).reidx d) (v.reidx d) k
 have b0:=z.rce g ((hB.reidx c).reidx d) (v.reidx d) k
 exact ((z.rce g ((m.reidx c).reidx d) (v.reidx d) k).eq_iff (NSA.pa a0 b0)).mpr
  (.of_forall fun _=>rfl)
@[simp] theorem prism_one:z.prism 1=1:=z.grid_ext fun i j=>by simp
@[simp] theorem prism_mul (σ τ):z.prism (σ*τ)=z.prism σ*z.prism τ:=by
 refine z.grid_ext fun i j=> ?_
 rw [z.prism_right]
 simp
theorem prism_slat (σ:HPerm z.coords) (s t:IPred z.coords) (e: ∀j,j∈ s↔σ j∈ t):
  z.prism σ*z.slat s=z.slat t*z.prism σ:=by
 refine z.grid_ext fun i j=> ?_
 rw [z.slat_left,z.slat_right]
 by_cases h:i= σ j<;> simp [h,e]
end OAI.NumberTheory.RankCircuits.Square.Params
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
open scoped Classical
variable {z:Station} (p:z.Scope)
def shade (t:IPred z.coords):p.tape.End:=p.head (z.slat t)
def tintHom:(HPerm z.coords) →*p.tape.End where
 toFun σ:=p.head (z.prism σ)
 map_one':=by simp
 map_mul' σ τ:=by rw [z.prism_mul,p.head_mul (z.prism_thin _) (z.prism_thin _)]
def tint (σ:HPerm z.coords):p.tape.Aut:=
 ⟨p.head (z.prism σ),Hom.isUnit_iff.mp ((Group.isUnit σ).map p.tintHom)⟩
open NSA.Transfer.Prog in
theorem legal_shade:Legal p.shade:=by
 refine legal_fun fun I _ h=>?_
 apply p.legal_head.map
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) h)
open NSA.Transfer.Prog in
theorem legal_tint:Legal p.tint:=by
 refine legal_fun fun I _ h=>?_
 apply p.legal_head.map
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) h)
@[simp] theorem tint_one:p.tint 1=1:=Iso.hom_injective p.tintHom.map_one
theorem tint_mul (σ τ):p.tint (σ*τ)= p.tint σ*p.tint τ:=
 Iso.hom_injective (p.tintHom.map_mul σ τ)
theorem tint_inv (σ):p.tint σ⁻¹=(p.tint σ)⁻¹:=by
 apply eq_inv_of_mul_eq_one_left
 rw [←tint_mul,inv_mul_cancel,tint_one]
theorem tint_hom (σ):(p.tint σ).hom= p.head (z.prism σ):=rfl
@[simp] theorem other_mem {I:NSA.Obj} (t:IPred I) (i:I):
 i∈otherSide t↔i∉ t:=NSA.mem_other
theorem shade_all (t:IPred z.coords) (h: ∀i,i∈ t):p.shade t=1:=by
 have e:z.slat t=1:=z.grid_ext fun i j=>by simp [h]
 rw [shade,e,head_one]
theorem shade_none (t:IPred z.coords) (h: ∀i,i∉ t):p.shade t=0:=by
 have e:z.slat t=0:=z.grid_ext fun i j=>by simp [h]
 rw [shade,e,head_zero]
theorem shade_mul (s t u:IPred z.coords) (h: ∀i,i∈u↔i∈ s∧i∈ t):
  p.shade s*p.shade t= p.shade u:=by
 unfold shade
 rw [p.head_mul (z.slat_thin _) (z.slat_thin _)]
 exact congrArg _ (z.grid_ext fun i j=>by
  rw [z.slat_left];by_cases a:i∈ s<;> simp [a,h])
theorem shade_square (s):p.shade s*p.shade s= p.shade s:=
 p.shade_mul _ _ _ fun _=>by simp
theorem shade_proj (s):(p.shade s).Projector:=p.shade_square _
open NSA.Transfer NSA.ShelfModel Filter
open HFinset
private theorem maskAnd {I:NSA.Obj} [HFinite I] (s t:IPred I):
  ∃u:IPred I,∀i,i∈u↔i∈ s∧i∈ t:=by
 refine ⟨pred (HFinset.filter s (HFinset.filter t (univ I))),fun i=> ?_⟩
 rw [mem_pred,mem_filter,mem_filter,and_iff_right (mem_univ _),and_comm]
private theorem maskConst {I:NSA.Obj} (b:Prop):
  ∀i:I,i∈ iconst I (std b)↔b:=by
 intro i
 change Truth (ieval _ i)↔b
 rw [iconst_apply,truth_std]
set_option maxHeartbeats 1200000 in
private theorem permuteMask {I:NSA.Obj} (σ:HPerm I) (v:IPred I):
  ∃t:IPred I,∀i,i∈ t↔σ i∈v:=by
 obtain ⟨j,A,a⟩:=exists_rep_hy I
 obtain ⟨r,F,h⟩:=(rep_equiv a a).exists_rep σ
 obtain ⟨w,V,g⟩:=(rep_arr (a.reidx r) (rep_std r.stage Prop)).exists_rep v
 have m:=(a.reidx r).reidx w
 obtain ⟨t,q⟩:=(rep_arr m (rep_std w.stage Prop)).exists_represented
  (fun k x=>V k (F (w k) x))
 refine ⟨t,fun i=> ?_⟩
 obtain ⟨l,Y,b⟩:=m.exists_rep i
 have u:=m.reidx l
 exact (rep_truth (rep_ieval u (rep_std l.stage Prop) (q.reidx l) b)).trans
  (rep_truth (rep_ieval u (rep_std l.stage Prop) (g.reidx l)
   (rep_hevalEq u u ((h.reidx w).reidx l) b))).symm
theorem shade_comm (s t):p.shade s*p.shade t= p.shade t*p.shade s:=by
 obtain ⟨u,h⟩:=maskAnd s t
 rw [p.shade_mul s t u h,p.shade_mul t s u (fun i=>(h i).trans and_comm)]
theorem shade_add (s t u:IPred z.coords) (h: ∀i,i∈u↔i∈ s∨i∈ t)
  (g: ∀i,i∈ s→i∉ t):
  p.shade s+p.shade t= p.shade u:=by
 have e:z.slat s+z.slat t=z.slat u:=z.grid_ext fun i j=>by
  by_cases a:i∈ s
  · simp [h,a,g i a]
  · simp [h,a]
 unfold shade
 rw [←p.head_add (z.slat_thin _) (z.slat_thin _) (by rw [e];exact z.slat_thin _),e]
theorem shade_other (s):p.shade (otherSide s)=1-p.shade s:=by
 let u:IPred z.coords:=iconst _ (std True)
 have a: ∀i,i∈u:=fun i=>(maskConst True i).mpr trivial
 rw [eq_sub_iff_add_eq,p.shade_add _ _ u,p.shade_all _ a]
 · intro i;by_cases v:i∈ s<;> simp [a,v]
 · simp
theorem slide (σ:HPerm z.coords) (s t:IPred z.coords) (e: ∀i,i∈ s↔σ i∈ t):
  (p.tint σ).hom*p.shade s= p.shade t*(p.tint σ).hom:=by
 rw [tint_hom,shade,shade,p.head_mul (z.prism_thin _) (z.slat_thin _),
  p.head_mul (z.slat_thin _) (z.prism_thin _),z.prism_slat σ _ _ e]
open HFinset
def onSet {I:NSA.Obj} (s:HFinset I):IPred I:=HFinset.pred s
open NSA.Transfer.Prog
private theorem mem_onSet {I:NSA.Obj} (s:HFinset I) (i:I):
 i∈onSet s↔i∈ s:=HFinset.mem_pred
private theorem onSet_legal {I:NSA.Obj}:Legal (@onSet I):=
 legal_fun fun _ _ h=>plot_read _ _ _ (plot_push _ _ (legal_auto _).plot h)
private theorem onSet_all {I:NSA.Obj} [HFinite I] (i:I):i∈onSet (univ I):=
 (mem_onSet _ _).mpr (HFinset.mem_univ i)
private theorem onSet_union {I:NSA.Obj} (s t:HFinset I) (i:I):
  i∈onSet (s∪t)↔i∈onSet s∨i∈onSet t:=by
 rw [mem_onSet,mem_onSet,mem_onSet,HFinset.mem_union]
open NSA.Transfer NSA.ShelfModel Filter
open scoped Classical
private theorem separate_on {I:NSA.Obj} (s t:HFinset I)
  (h:readProp ((ρ:(ρ:(_:Unit)×Type)×Finset ρ.2)×Finset ρ.1.2)
   (fun ρ=>Disjoint ρ.1.2 ρ.2)
   (push _ _ (HFinset I) (push _ _ (HFinset I) (push _ _ (fixed Type) empty I) s) t))
  (i:I) (hs:i∈onSet s) (ht:i∈onSet t):False:=by
 obtain ⟨j,A,hI⟩:=exists_rep_hy I
 obtain ⟨r,S,hS⟩:=(rep_hFinset hI).exists_rep s
 obtain ⟨q,T,hT⟩:=(rep_hFinset (hI.reidx r)).exists_rep t
 obtain ⟨e,x,hx⟩:=((hI.reidx r).reidx q).exists_rep i
 have a:=((hI.reidx r).reidx q).reidx e
 have b:=(hS.reidx q).reidx e
 have c:=hT.reidx e
 have d: ∀ᶠ k in NSA.base e.stage,Disjoint (S (q (e k))) (T (e k)):=by
  refine (tr_readProp (j:=e.stage) ((ρ:(ρ:(_:Unit)×Type)×Finset ρ.2)×Finset ρ.1.2)
   (fun ρ=>Disjoint ρ.1.2 ρ.2) _ (fun k=>⟨⟨⟨(),A (r (q (e k)))⟩,S (q (e k))⟩,T (e k)⟩) ?_).mp h
  exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) c
 obtain ⟨k,hk,u,v⟩:=(d.and (((rep_mem a b hx).mp (mem_pred.mp hs)).and
  ((rep_mem a c hx).mp (mem_pred.mp ht)))).exists
 exact Finset.disjoint_left.mp hk u v
set_option maxHeartbeats 1600000 in
private theorem swap_on {I:NSA.Obj} (s t:HFinset I) (h:card s=card t):
  ∃σ:HPerm I,∀i,i∈onSet s↔σ i∈onSet t:=by
 obtain ⟨j,A,hI⟩:=exists_rep_hy I
 obtain ⟨r,S,hS⟩:=(rep_hFinset hI).exists_rep s
 obtain ⟨q,T,hT⟩:=(rep_hFinset (hI.reidx r)).exists_rep t
 have a:=(hI.reidx r).reidx q
 have b:=hS.reidx q
 have e:=((rep_card a b).eq_iff (rep_card a hT)).mp h
 refine (tr_ex (HPerm I) (fun k=>Equiv.Perm (A (r (q k))))
  (fun σ=> ∀i,i∈ s↔σ i∈ t)
  (fun k σ=> ∀i,i∈ S (q k)↔σ i∈T k) (rep_equiv a a) ?_).mpr
   (e.mono fun _ he=>(Glaze.swap_finset _ _ he).imp fun _ f i=>(f i).symm) |>.imp
    fun σ w i=>mem_pred.trans ((w i).trans mem_pred.symm)
 intro σ m X hm
 refine tr_all I _ _ _ (a.reidx m) ?_
 intro i n Y hn
 have u:=(a.reidx m).reidx n
 exact tr_iff _ _ _ _ (rep_mem u ((b.reidx m).reidx n) hn)
  (rep_mem u ((hT.reidx m).reidx n) (rep_hevalEq u u (hm.reidx n) hn))
theorem shade_rank (s:HFinset z.coords):
   (p.shade (onSet s)).rank=z.G.res (share s)*p.tape.dim:=by
 have:Nonempty z.coords:=z.coords_nonempty
 refine Hom.rank_uniform (fun s=>p.shade (onSet s)) (legal_fun fun _ _ h=>p.legal_shade.map (onSet_legal.map h))
   (p.shade_all _ onSet_all) (fun _=>p.shade_square _) ?_ ?_ ?_ s
 · intro u v h
   let n:IPred z.coords:=iconst _ (std False)
   rw [p.shade_mul _ _ n,p.shade_none n (fun i e=>(maskConst False i).mp e)]
   exact fun i=>⟨fun e=>((maskConst False i).mp e).elim,fun a=>(separate_on u v h i a.1 a.2).elim⟩
 · intro u v h
   exact (p.shade_add _ _ _ (onSet_union u v) (separate_on u v h)).symm
 · intro u v h
   obtain ⟨σ,e⟩:=swap_on u v h
   refine ⟨(p.tint σ⁻¹).hom,(p.tint σ).hom,?_⟩
   rw [←p.slide σ _ _ e,←mul_assoc,←Iso.hom_mul,←tint_mul,
    inv_mul_cancel,tint_one,Iso.hom_one,one_mul]
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
open scoped Classical
variable {z:Station} (p:z.Scope)
def Solid (s:IPred z.coords):=p.shade s=1
theorem solid_all (s:IPred z.coords) (h: ∀i,i∈ s):p.Solid s:=p.shade_all s h
theorem tint_slice {σ τ:HPerm z.coords} (s:IPred z.coords)
   (e: ∀i,i∈ s→σ i= τ i):
   (p.tint σ).hom*p.shade s=(p.tint τ).hom*p.shade s:=by
 simp only [tint_hom,shade,p.head_mul (z.prism_thin _) (z.slat_thin _)]
 refine congrArg _ (z.grid_ext fun i j=> ?_)
 rw [z.slat_right,z.slat_right]
 by_cases a:j∈ s
 · simp [a,e j a]
 · simp [a]
variable {p} {s:IPred z.coords} {I J:Type*} {U:p.tape.Sub} {key:z.coords→I}
theorem Solid.tint_eq (g:p.Solid s) {σ τ:HPerm z.coords}
  (e: ∀i,i∈ s→σ i= τ i):p.tint σ= p.tint τ:=
 Iso.hom_injective (by simpa only [(show p.shade s=1 from g),mul_one] using p.tint_slice s e)
theorem Solid.shade_eq (g:p.Solid s) {u v:IPred z.coords}
  (e: ∀i,i∈ s→(i∈u↔i∈v)):
  p.shade u= p.shade v:=by
 obtain ⟨n,f⟩:=maskAnd s u
 unfold Solid at g
 rw [←one_mul (p.shade u),←one_mul (p.shade v),←g,p.shade_mul _ _ _ f,p.shade_mul _ _ n]
 exact fun i=>by rw [f];exact and_congr_right (e i)
theorem Solid.slide (g:p.Solid s) (σ:HPerm z.coords) (u v:IPred z.coords)
  (e: ∀i,i∈ s→(i∈u↔σ i∈v)):
  (p.tint σ).hom*p.shade u= p.shade v*(p.tint σ).hom:=by
 obtain ⟨t,f⟩:=permuteMask σ v
 rw [←p.slide σ t v f,g.shade_eq (u:=u) (v:=t) (fun i a=>by rw [f];exact e i a)]
theorem Solid.test (g:p.Solid s)
   (h: ∀M,p.Affordable M→(∀i j,M i j≠0→key i=key j∧i∈ s∧j∈ s)→
    ∀b,(p.digit b M).image U≤U):p.Buttoned key U:=by
 intro M a e b
 unfold Solid shade at g
 have l:=a.mul_left (z.slat_thin s)
 rw [←one_mul (p.digit b M),←mul_one (1*_),←g,p.digit_left _ a,p.digit_right l]
 · refine h _ (l.mul_right (z.slat_thin s)) (fun i j=> ?_) b
   rw [z.slat_right,z.slat_left]
   split_ifs<;> simp_all only [ne_eq,not_true_eq_false,false_implies,and_true]
   exact e i j
 all_goals exact z.slat_thin s
namespace Buttoned
variable (h:p.Buttoned key U)
include h
theorem refineKey {key':z.coords→J}
  (e: ∀i j,key' i=key' j→key i=key j):
  p.Buttoned key' U:=
 fun M a q=>h M a fun i j n=>e _ _ (q i j n)
theorem onGood (g:p.Solid s) {key':z.coords→J}
  (e: ∀i j,i∈ s→j∈ s→key' i=key' j→key i=key j):
  p.Buttoned key' U:=
 g.test fun M a q=>h M a fun i j n=>
  (q i j n).elim fun ij gi=>e i j gi.1 gi.2 ij
theorem shade_le (t):(p.shade t).image U≤U:=by
 refine h _ (p.thin_affordable (z.slat_thin t)) (fun i j n=> ?_) false
 rw [z.slat_val] at n
 split at n
 next a=>rw [a.1]
 exact (n rfl).elim
theorem tint_fix (σ:HPerm z.coords) (e: ∀i,key (σ i)=key i):
  (p.tint σ).image U=U:=by
 refine Sub.eq_of_le_of_dim_ge ?_ ((p.tint σ).dim_image U).ge
 refine h _ (p.thin_affordable (z.prism_thin σ)) (fun i j n=> ?_) false
 rw [z.prism_val] at n
 split at n
 next a=>rw [a,e]
 exact (n rfl).elim
end Buttoned
variable {M:z.intGrid}
def tuneGrid (z:Station) (σ:HPerm z.coords) (M:z.intGrid):=
 z.prism σ⁻¹*(M*z.prism σ)
@[simp] theorem tuneGrid_val (σ) (M:z.intGrid) (i j):
 tuneGrid z σ M i j=M (σ i) (σ j):=by simp [tuneGrid]
theorem Affordable.tune (a:p.Affordable M) (σ):
  p.Affordable (tuneGrid z σ M):=
 (a.mul_right (z.prism_thin _)).mul_left (z.prism_thin _)
theorem digit_tune (a:p.Affordable M) (σ) (b):
  p.digit b M*(p.tint σ).hom=(p.tint σ).hom*p.digit b (tuneGrid z σ M):=by
 unfold tuneGrid
 rw [tint_hom,←p.digit_left (z.prism_thin _) (a.mul_right (z.prism_thin _)),
  ←mul_assoc,p.head_mul (z.prism_thin _) (z.prism_thin _),
  ←z.prism_mul,mul_inv_cancel,z.prism_one,p.head_one,one_mul,p.digit_right a (z.prism_thin _)]
theorem Buttoned.tint_key (h:p.Buttoned key U) (σ:HPerm z.coords)
  {key':z.coords→J}
  (e: ∀i j,key' (σ i)=key' (σ j)→key i=key j):
  p.Buttoned key' ((p.tint σ).image U):=by
 intro M a q b
 have d:(p.digit b M).comp _=_:=digit_tune a σ b
 change (p.digit b M).comp (p.tint σ)=
  (p.tint σ).hom.comp (p.digit b (tuneGrid z σ M)) at d
 rw [←Hom.image_comp,d,Hom.image_comp,Iso.image_le_image]
 exact h _ (a.tune _) (fun i j n=>e i j (q _ _ (by simpa using n))) b
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
variable {z:Station} {p:z.Scope} {s:IPred z.coords}
theorem Solid.slice (g:p.Solid s) (σ τ:HPerm z.coords) (t:IPred z.coords)
  (e: ∀i,i∈ t→i∈ s→σ i= τ i) (U):
  (p.tint σ).image ((p.shade t).image U)=(p.tint τ).image ((p.shade t).image U):=by
 obtain ⟨u,r⟩:=maskAnd t s
 rw [g.shade_eq (u:=t) (v:=u) (fun i a=>by simp [r,a]),←Hom.image_comp,←Hom.image_comp]
 exact congrArg (fun f:p.tape.End=>f.image U)
  (p.tint_slice (σ:=σ) (τ:=τ) u fun i a=>e i ((r i).mp a).1 ((r i).mp a).2)
theorem split_test {f:p.tape.End} {U V:p.tape.Sub} (t)
  (a:f.image ((p.shade t).image U)≤V)
  (b:f.image ((p.shade (otherSide t)).image U)≤V):
  f.image U≤V:=by
 apply (f.image_mono ((p.shade_proj t).le_sup_compl U)).trans
 rw [Hom.image_sup]
 rw [shade_other] at b
 exact sup_le a b
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous HX HX.Obj VF Pas Assembly
namespace Rate68
variable {z:Archive} {s:Slot} {p:HPrime} {i:fixed ℕ}
lemma pu (z:Archive):pin≤z.main.u:=QS_strictMono.monotone (by decide:30000000≤200000000)
lemma gp:gS≤pin:=gS_brisk.le.trans brisk_pin.le
lemma pd (z:Archive):pin≤z.main.d:=(pu z).trans z.main.gaps_d.1.le
lemma horizon (z:Archive):BelowHorizon (z.main.n:fixed ℝ):=by
 rw [z.main_n,pencilWidthN_cast]
 exact Q_below _
lemma lp (m:InPacket p):Grow (Q 20000000) p.log 1:=
 Grow.trans (K36.rise p.log_pos.le (p.log_bounds.2.trans m.1.2))
  (Grow.change (N36.mq (by decide:10000003≤20000000)) (QS_cmp _).1)
lemma pp (m:InPacket p):pin.Mod p.log:=Grow.change (lp m) (N36.mq (by decide:20000000≤30000000))
open NSA.Pin21 in
lemma belowN {n m:fixed ℕ}:(n:fixed ℝ)≤ m↔n≤ m:=by
 refine (ask (ad (ad start n) m) _).use ?_
 rintro ⟨⟨_,n⟩,m⟩
 exact Nat.cast_le (α:=ℝ)
lemma cheap (z:Archive) (l:(i:fixed ℝ)≤volLong)
  (p0:Grow (Q 20000000) p.log 1):pin.Mod (z.main.fare p i):=by
 have n:0<(z.main.n:fixed ℝ):=z.main.on_n.1
 have k:pin.Mod ((i:fixed ℝ)/(z.main.n:fixed ℝ)):=by
  have h:=div_le_div_of_nonneg_right l n.le
  rw [volLong_real,z.main_n,pencilWidthN_cast,mul_comm,mul_div_cancel_right₀ _ (Q_pos _).ne'] at h
  rw [z.main_n,pencilWidthN_cast]
  exact B35.down ((N36.mq (by decide:10000000≤30000000)).pow 20)
   (div_nonneg (trop_hnatCast _) (Q_pos _).le) h
 have v:=k.mul (show pin.Mod p.log from Grow.change p0 (N36.mq (by decide:20000000≤30000000)))
 unfold Params.fare
 rw [hintCast_hnatCast,mul_div_right_comm]
 exact v
lemma vaulted (z:Archive) (g:s.Good gS) (hp:z.main.Has p) (l:(i:fixed ℝ)≤volLong)
  (p0:Grow (Q 20000000) p.log 1) (f:Grow (Q 20000000) 1 (z.main.fare p i)):
  z.main.Vaulted pin s p i:=by
 have h:=Slot.good37 g gp
 have b:pin.Mod (Q 20000000):=N36.mq (by decide:20000000≤30000000)
 exact ⟨⟨pu z,h.1,hp,Grow.change p0 b,cheap z l p0,horizon z⟩,h,Grow.change f b⟩
section
variable {G:Scale} {a b c d q:G.R}
lemma equiv (x:AlmostEq q a b) (h:Grow q 1 a):Grow 2 a b∧Grow 2 b a:=by
 have j:Much 2 (a-b) a:=fun l=>x (h.trans l.weaken)
 have y:Much 2 (b-a) a:=by
   intro l
   apply j
   exact l.trans (Grow.of_abs_le (abs_sub_comm ..).le)
 constructor
 · by_contra v
   have m:=Much.add j (show Much 2 b a from v)
   rw [sub_add_cancel] at m
   exact m (Grow.refl _)
 · simpa only [sub_add_cancel] using (Grow.add y.grow (Grow.refl a))
lemma coins (h:Grow q 1 a) (p:0≤a):Grow q a⁻¹ 1:=by
 have n:a≠0:=fun e=>one_ne_zero (Grow.eq_zero (e ▸ h:Grow q 1 0))
 simpa only [mul_inv_cancel₀ n,one_mul] using Grow.mul h (Grow.refl a⁻¹)
lemma factor (m:Much q (a/b) 1) (p:0<b) (r:Grow 2 b c)
  (w:Grow q d 1) {u:G.R} (lo:0≤u) (hi:u≤a):Much q (d*u/c) 1:=by
 have n:c≠0:=by
  intro e
  rw [e] at r
  exact p.ne' (Grow.eq_zero r)
 have g:Grow q (b/c) 1:=by
  rw [div_eq_mul_inv]
  simpa only [mul_inv_cancel₀ n] using (Grow.mul r.weaken (Grow.refl c⁻¹))
 have e:Grow q (d*u/c) (d*a/c):=by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact Grow.mul (Grow.mul (Grow.refl d) (K36.rise lo hi)) (Grow.refl c⁻¹)
 apply Grow.trans_much e
 have f:=Much.mul_bounded (Much.mul_bounded m g) w
 rw [div_mul_div_cancel₀ p.ne',div_mul_eq_mul_div,mul_comm a] at f
 exact f
end
lemma compare (h:z.main.Vaulted pin s p i):
  Grow 2 (z.main.vault s p i).volumeUnit (z.main.G.res (z.main.fare p i*s.nu))∧
  Grow 2 (z.main.G.res (z.main.fare p i*s.nu)) (z.main.vault s p i).volumeUnit:=by
 have e:=h.volume
 rw [←Scale.res_mul (h.room.mf.mono (pin_G z)) ((Slot.nu35 h.good.1).mono (pin_G z))] at e
 exact equiv e h.volume_large
lemma frost (z:Archive):Grow (z.main.G.res (Q 1000000)) (z.main.G.res (Q 1600)) 1:=
 ((Foam.Matches.of_res _ _ ((N36.mq (by decide:1600≤1000000)).mono (gS_G z))).iff_grow
  (Foam.Matches.one _) (Foam.Matches.of_res _ _ ((N36.mq (le_refl 1000000)).mono (gS_G z)))
  (fun p=>p (Grow.refl _))).mpr (Grow.base_of_le
   ((abs_of_pos (Q_pos _)).le.trans ((Q_strictMono.monotone (by decide:1600≤1000000)).trans
    (le_abs_self _))))
lemma mult (z:Archive) {a:fixed ℝ} (m:Grow (Q 1000) a 1):
   z.main.G.Mod a∧Grow (z.main.G.res (Q 1600)) (z.main.G.res a) 1∧
   max a 0*amplitude≤Q 1200:=by
 have v:gS.Mod a:=Grow.change m (N36.mq (by decide:1000≤1000000))
 have r:(QS 1100).Mod a:=Grow.change m (N36.mq (by decide:1000≤1100))
 refine ⟨v.mono (gS_G z),?_,?_⟩
 · apply ((Foam.Matches.of_res _ _ (v.mono (gS_G z))).iff_grow (Foam.Matches.one _)
    (Foam.Matches.of_res _ _ ((N36.mq (by decide:1600≤1000000)).mono (gS_G z)))
    (fun p=>p (Grow.refl _))).mpr
   exact Grow.change m (Grow.change (N36.mq (by decide:1000≤1600)) (QS_cmp _).1)
 · exact (K36.cap (Grow.change ((r.max (Scale.mod_zero _)).mul (QS_cmp 1100).2) (QS_cmp 1100).1)
    (Q_gap (by decide:1100<1200)) (Q_pos _)).le
end Rate68
end OAI.NumberTheory.RankCircuits
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous HX HX.Obj VF Pas Assembly
namespace Rate68
open NSA.Pin35 in
lemma canon (z:Archive):z.main.PilotMode .canon:=by
 have e:Mode.canon.shift=0:=by
  refine (ask start _).use ?_
  rintro _
  rfl
 unfold Station.PilotMode
 rw [e,Params.load_zero,abs_zero]
 exact zero_le_two.trans z.main.d.two_le
section
variable {G:Scale} {v q x y:G.R}
lemma lower (h:AlmostLE v x y) (sc:Grow v q 1) (b:Much q y 1) (n:0≤x):Much q x 1:=by
 have m:Much q (max (x-y) 0) 1:=fun r=>h (Grow.change r sc)
 exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg n).le.trans
  ((sub_le_iff_le_add.mp (le_max_left (x-y) 0)).trans (le_abs_self _)))) (Much.add m b)
lemma mx (a:Grow v x 1):Grow v (max x 0) 1:=by
 rcases le_total 0 x with h|h
 · rwa [max_eq_left h]
 rw [max_eq_right h]
 exact Grow.zero _
lemma scaleBye (s:Grow v q 1) (m:Grow q x 1) (h:Much v y 1):Much v (max x 0*y) 1:=by
 rw [mul_comm]
 exact Much.mul_bounded h (Grow.change (mx m) s)
end
set_option maxHeartbeats 410000 in
lemma band (z:Station) (s:Slot):Grow 2 (z.band s) 1:=by
 have a:=B35.down (B35.twoMod z.G) (div_pos s.b_pos s.a_pos).le s.de37
 have h:z.band s≤2:=by
  simpa only [Station.band,Scale.res',Scale.res_ofNat] using!
   (Scale.res_le_iff a (B35.twoMod _)).mpr (AlmostLE.of_le s.de37)
 exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg (zero_le_one.trans (z.band_one s))).le.trans
  (h.trans (le_abs_self _)))) (Grow.base_of_le le_rfl)
lemma logs:gS.Mod packetLog:=by
 have h:=Grow.trans_much (K36.same packetLog) (logQ_large 10000003).2.2
 exact Grow.trans (Grow.of_abs_le h.abs_lt.le) (N36.mq (by decide:0≤1000000))
lemma logsPos:1<packetLog:=by
 have h:=(logQ_large 10000003).2.1.abs_lt
 rwa [abs_one,abs_of_pos (logQ_large _).1] at h
lemma iw:gS.Mod (hsqrt (hsqrt packetLog))⁻¹:=by
 have a (x:fixed ℝ) (h:1≤x):1≤hsqrt x:=by
  have e:=trop_hsqrt x
  nlinarith only [e.1,e.2.trans (max_eq_left (zero_le_one.trans h)),h]
 have w:=a _ (a _ logsPos.le)
 exact B35.down gS.mod_one (inv_nonneg.mpr (zero_le_one.trans w)) (inv_le_one_of_one_le₀ w)
lemma num {p:HPrime} (u:InPacket p):gS.Tiny p.num⁻¹:=by
 have h:Much gS.v 1 p.num:=by
  intro v
  have r:gS.Mod packetMax:=by
   have m:=B35.down v (trop_hsqrt packetMax).1 u.1.1.le
   have e:=m.pow 2
   rwa [(trop_hsqrt packetMax).2,max_eq_left (Q_pos _).le] at e
  exact Q_gap (by decide:1000000<10000003) (Grow.change r (QS_cmp _).1)
 intro e
 have f:=Grow.mul e (Grow.refl p.num)
 rw [one_mul,inv_mul_cancel₀ p.num_pos.ne'] at f
 exact h f
end Rate68
end OAI.NumberTheory.RankCircuits
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits.Assembly.Cab
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
variable [PlaceAPI] {z:Archive} {p:HPrime} {X:z.main.H.Obj}
set_option synthInstance.maxSize 2048 in
structure Boiler (F:Cab z) (K:Deck z p X) where
 s:Slot
 d:Landing z s p .canon
 good:s.Good gS
 e:(NSA.fixed ℕ)
 limit:e≤volLong
 depth:K.depth e=0
 logp:pinGrow (Q 20000000) (p.log) (1)
 fare:pinGrow (Q 20000000) (1) (z.main.fare p e)
 size:pinGrow (2) (z.main.G.res (z.main.fare p e*s.nu)) (X.dim)
 f:(HX.Hom (z.main.Y s p .canon) (X))
 surj:f.Surjective
 link:d.deck.Link K f
 q:HParam
 ns:NS q
 mult:(NSA.fixed ℝ)
 bound:pinGrow (Q 1000) (mult) (1)
namespace Boiler
variable {F:Cab z} {K:Deck z p X} (B:Boiler F K)
lemma mod:z.main.G.Mod B.mult:=(Rate68.mult z B.bound).1
def heat (Y:(z.main.X B.s).Flag):X.Flag:=
 (B.surj.push (z.main.dyHome B.s p .canon Y)).scale B.mult B.mod
def steam:X.Flag:=B.heat (F.lamp B.s B.q)
lemma heat_caravan {u w} (h:Caravan u w) (Y):
  B.heat (u B.s•Y)=w _ _ K•B.heat Y:=by
 rw [heat,(h.taxi B.d).dy,(h.across B.link).push,heat,Flag.smul_eq,Flag.smul_eq,Iso.move_scale]
lemma vaulted:z.main.Vaulted VF.pin B.s p B.e:=by
 exact Rate68.vaulted z B.good B.d.prime (Rate68.belowN.mpr B.limit) B.logp B.fare
lemma ratio:
  pinGrow (2) ((z.main.vault B.s p B.e).volumeUnit) (X.dim):=by
 exact Grow.trans (Rate68.compare B.vaulted).1 B.size
include B
lemma large:pinGrow (z.main.G.res VF.pin.v) (1) (X.dim):=by
 exact Grow.trans B.vaulted.volume_large (Grow.weaken B.ratio)
set_option maxHeartbeats 900000 in
lemma volume:X.volumeUnit=X.dim:=by
 apply volumeUnit_eq
 have r:=B.vaulted.room.gd.trans_lt B.vaulted.room.live.warm.2
 exact C38.unit (a:=X.dim) r X.dim_nonneg (fun h=>h ((C38.changeG (x:=1) (y:=X.dim) r.le).mp B.large))
private lemma fac:
  ∃g,Hom.comp g (z.main.vl B.s p B.e)=B.f:=by
 have k:(z.main.powY B.s p .canon B.e).range≤B.f.ker:=by
  rw [HX.Obj.Sub.le_iff,←B.d.depth]
  intro x hx
  obtain ⟨y,rfl⟩:=Hom.mem_range.mp hx
  rw [Hom.mem_ker,←Hom.comp_apply,B.link.depth,B.depth]
  simp
 exact ⟨B.f.desc _ k,by apply Hom.ext;intro x;exact (Hom.comp_apply (B.f.desc _ k) (z.main.powY B.s p .canon B.e).range.proj x).trans (B.f.desc_proj _ k x)⟩
lemma brew_d₁ (Y Z):((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) Y).d₁ ((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) Z)≤((z.main.engrave B.s p B.e) Y).d₁ ((z.main.engrave B.s p B.e) Z):=by
 obtain ⟨g,r⟩:=B.fac
 suffices h: ∀Y Z,((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) Y).over ((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) Z)≤((z.main.engrave B.s p B.e) Y).over ((z.main.engrave B.s p B.e) Z) from add_le_add (h ..) (h ..)
 intro Y Z
 unfold Station.engrave
 rw [Flag.over_layer,Flag.over_layer]
 apply Piece.integral_le
 intro t
 simp only [HX.Obj.Flag.overDensity_val]
 simp only [Hom.Surjective.cut_push]
 rw [←r,Hom.image_comp,Hom.image_comp]
 exact g.leak_image_le _ _
private lemma heat_d₁ {Y Z} (h:pinMuch ((z.main.G.res (Q 1600))) (((z.main.engrave B.s p B.e) Y).nd₁ ((z.main.engrave B.s p B.e) Z)) (1)):
  pinMuch ((z.main.G.res (Q 1600))) ((B.heat Y).nd₁ (B.heat Z)) (1):=by
 rw [Flag.nd₁_eq] at h
 rw [Flag.nd₁_eq,B.volume,heat,heat,Flag.d₁_scale]
 have r:=Rate68.mx (Rate68.mult z B.bound).2.1
 exact Rate68.factor h (volumeUnit_pos _) B.ratio r (Flag.d₁_nonneg ..) (B.brew_d₁ Y Z)
lemma box_brew:((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) (F.lamp B.s B.q)).box amplitude:=by
 unfold Station.dyHome Curve.Bundle.dy
 dsimp only
 rw [dite_eq_left (show p∈z.main.roof.primes from B.d.prime)]
 exact ((F.lamp_box B.s B.ns).map _).map B.surj.cutMap
lemma loft:Loft B.steam:=
 ⟨gS_G z,B.volume,(B.box_brew.scale B.mult B.mod).mono (Rate68.mult z B.bound).2.2⟩
lemma lift_mist {u v w t} (h:Caravan u w) (k:Caravan v t)
  (m:Mist (z.main.G.res (Q 1600)) (u B.s•F.lamp B.s B.q) (v B.s•F.lamp B.s B.q)):
  Mist (z.main.G.res (Q 1600)) (w _ _ K•B.steam) (t _ _ K•B.steam):=by
 apply Mist.of_d₁ (Q_strictMono.monotone (by decide:1300≤1600)) ((N36.mq (by decide:1600≤1000000)).mono (gS_G z)) (B.loft.move _) (B.loft.move _)
 rw [steam,←B.heat_caravan h,←B.heat_caravan k]
 apply B.heat_d₁
 let Y:=u B.s•F.lamp B.s B.q
 let Z:=v B.s•F.lamp B.s B.q
 have s:=F.lamp_stable (s:=B.s) (Slot.good37 B.good Rate68.gp) B.ns
 have y:=s.move B.d.slot (Rate68.pd z) (h.neat B.s)
 have z':=s.move B.d.slot (Rate68.pd z) (k.neat B.s)
 have t:=(B.vaulted.contract y z').nd₁ (B.vaulted.contract z' y)
 have l:pinMuch ((z.main.G.res (Q 1600))) (Y.nd₁ Z) (1):=by
  change Mist (z.main.G.res (Q 1600)) Y Z at m
  exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (Y.nd₁_nonneg Z)).le.trans
   ((Y.nd₁_le_nd Z).trans (le_abs_self _)))) m
 have hq:pin.Mod (Q 1600):=N36.mq (by decide:1600≤30000000)
 have sc:pinGrow (z.main.G.res VF.pin.v) (z.main.G.res (Q 1600)) 1:=
  (C38.changeG (pin_G z)).mpr (B35.resMod (pin_G z) hq)
 have bm:pinGrow (z.main.G.res (Q 1600)) (z.main.band B.s) 1:=Grow.weaken (Rate68.band z.main B.s)
 have lb:=Much.mul_bounded l bm
 rw [mul_comm] at lb
 exact Rate68.lower t sc lb (Flag.nd₁_nonneg ..)
set_option maxHeartbeats 1200000 in
lemma lift_bye {u:(z.main.X B.s).End} {v:(z.main.Y B.s p .canon).End} {w:X.End}
  (spec:(z.main.home B.s .canon).Spec (z.main.home B.s .canon) p u v)
  (link:B.f.comp v=w.comp B.f)
  (h: ∀t,(HX.LeAt (NSA.Scale.eye (pin) _) (u.image ((F.lamp B.s B.q).cut t)) ((F.lamp B.s B.q).cut t))):
  Bye B.steam w:=by
 obtain ⟨g,r⟩:=B.fac
 have key (t):(HX.LeAt (NSA.Scale.eye (pin) _) (w.image (((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) (F.lamp B.s B.q)).cut t)) (((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) (F.lamp B.s B.q)).cut t)):=by
  rw [Hom.Surjective.cut_push,z.main.cut_dyHome _ B.d.prime,←Hom.image_comp,
   ←link,Hom.image_comp]
  refine LeAt.trans (.of_le (B.f.image_mono (spec.red_image _))) ?_
  rw [←r,Hom.image_comp,Hom.image_comp]
  rw [Hom.image_leAt]
  exact LeAt.trans (B.vaulted.room.inclusion (h t)) (.of_le (g.gc.le_u_l _))
 have unscaled:Bye ((fun Y=>B.surj.push (z.main.dyHome B.s p Mode.canon Y)) (F.lamp B.s B.q)) w:=
  Bye.of_cut ⟨gS_G z,B.volume,B.box_brew.mono (Q_strictMono.monotone (by decide:1100≤1200))⟩ _
   (fun t=>by
    rw [B.volume]
    have b:pin.Mod X.dim.val⁻¹:=Grow.inv_bounded ((C38.changeG (x:=1) (y:=X.dim) (pin_G z)).mp B.large)
    have e:=(key t).tiny.mul_mod b
    intro y
    rw [RTrop.grow,Scale.R.val_one,Scale.R.val_div,div_eq_mul_inv] at y
    exact e (Grow.change y (B35.resMod (pin_G z) (N36.mq (by decide:1000000≤30000000)))))
 unfold Bye at*
 rw [unit_leak] at unscaled
 rw [unit_leak,steam,heat,Flag.leak_scale,mul_div_assoc]
 exact Rate68.scaleBye (Rate68.frost z) (Rate68.mult z B.bound).2.1 unscaled
lemma linen:Linen K.helm B.steam where
 toLoft:=B.loft
 fueled:=K.fueled
 log:=by
  have a:=Much.abs_lt (Scale.res_approx (N36.mq (le_refl 1000000) |>.mono (gS_G z)))
  have b:=Grow.add (Grow.of_abs_le a.le)
   (Grow.base_of_le (y:=(z.main.G.res (Q 1000000)).val) le_rfl)
  exact Grow.change (Grow.change z.spect_mod (QS_cmp _).1) (by simpa only [sub_add_cancel] using b)
 seat P h:=
  B.lift_bye (B.d.spec_seat h) (B.link.seat P)
   ((F.dawn_ret B.ns).seatY (Slot.good37 B.good Rate68.gp) h)
lemma slip:Pas.Slip (z.main.G.res (Q 1600)) (K.mast F.torch) B.steam:=by
 intro k l hk hl
 have m:=B.lift_mist
  ((Caravan.mast F.torch hk).mul (Caravan.mast F.torch hl))
  (Caravan.mast F.torch (hk.add hl)) (F.lamp_slip B.good B.ns hk hl)
 exact m
lemma skid:Skid (z.main.G.res (Q 1600)) K.helm (K.gun F.torch) B.steam:=
 (K.trio F.torch).skid B.linen (Rate68.frost z) B.slip
lemma skid_tag (j):
  Skid (z.main.G.res (Q 1600)) K.helm ((K.retag j).gun F.torch) B.steam:=by
 have h:=(K.retag j).trio F.torch
 rw [K.retag_helm,K.retag_mast] at h
 exact h.skid B.linen (Rate68.frost z) B.slip
end Boiler
end RankCircuits.Assembly.Cab
end
end
section
noncomputable section
namespace RankCircuits.Pas
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly
variable {z:Archive} {s:Slot} {p:HPrime} {e:(NSA.fixed ℕ)}
def Hold (z:Archive) (s:Slot) (p:HPrime) (e:(NSA.fixed ℕ)):=
 s.Good gS∧InPacket p∧(e:(NSA.fixed ℝ))≤volLong∧
  pinGrow (Q 20000000) (1) (z.main.fare p e)
lemma InPacket.landing (hp:InPacket p) (hs:z.main.Live s):
   Landing z s p .canon:=
 ⟨hs,hp.has _,hp.test _,Rate68.canon z⟩
namespace Hold
variable (h:Hold z s p e)
include h
lemma good:s.Good gS:=h.1
lemma packet:InPacket p:=h.2.1
lemma landing:Landing z s p .canon:=h.packet.landing (z.main.live (Slot.later35 h.good.1 ((Rate68.gp).trans (Rate68.pu z))))
lemma le:e≤volLong:=Rate68.belowN.mp h.2.2.1
lemma vaulted:z.main.Vaulted VF.pin s p e:=by
 exact Rate68.vaulted z h.good (h.packet.has z) h.2.2.1 (Rate68.lp h.packet) h.2.2.2
variable [PlaceAPI]
abbrev deck:=h.landing.vaultDeck e
variable (F:Cab z) {q:HParam} (hq:NS q)
set_option synthInstance.maxSize 2048 in
def boiler (h:Hold z s p e) (F:Cab z) {q:HParam} (hq:NS q):Cab.Boiler F h.deck where
 s:=s
 d:=h.landing
 good:=h.good
 e:=e
 limit:=h.le
 depth:=h.landing.vl_depth e
 logp:=Rate68.lp h.packet
 fare:=h.2.2.2
 size:=by
  rw [←h.vaulted.volume_eq]
  exact (Rate68.compare h.vaulted).2
 f:=z.main.vl s p e
 surj:=z.main.vl_surjective s p e
 link:=h.landing.link_vl e
 q:=q
 ns:=hq
 mult:=1
 bound:=Grow.refl _
lemma steam:(h.boiler F hq).steam=z.main.engrave s p e (F.lamp s q):=Flag.scale_one _
include hq
lemma skid:
  Skid (z.main.G.res (Q 1600)) h.deck.helm (h.deck.gun F.torch)
   (z.main.engrave s p e (F.lamp s q)):=
 h.steam F hq ▸ (h.boiler F hq).skid
end Hold
end RankCircuits.Pas
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer
noncomputable section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
namespace Pas
variable {K:Type} [Field K] [NumberField K] {S I:Type} {p:Nat.Primes}
set_option synthInstance.maxSize 2048 in
def MantleStd (A:FinEmb K p→Gal(K/ℚ)→Matrix (S×I) (S×I) K):Prop:=
 ∃M:FinEmb K p→Matrix S S K,
  (∀(w:FinEmb K p) i j,‖w (M w i j)‖ ≤1)∧
  (∀v w,SamePrime v w→M v=M w)∧
  (∀v σ,A v σ=strand I (M (verticalAt v σ)))
lemma MantleStd.ok {A} (h:MantleStd (K:=K) (S:=S) (I:=I) (p:=p) A):
   ∀(v:FinEmb K p) (σ:Gal(K/ℚ)) i j,‖v (σ (A v σ i j))‖ ≤1:=by
 obtain ⟨M,ok,_,r⟩:=h
 classical
 intro v σ i j
 rw [r,strand_apply,←verticalAt_apply]
 split
 · exact ok ..
 · simp
lemma MantleStd.lift [PlaceAPI] [Finite S] [Nonempty S] [Finite I]
   {A} (h:MantleStd (K:=K) (S:=S) (I:=I) (p:=p) A) (d:ℕ):
   let c:=adelicCost K+d*Real.log p.val+Real.log (Nat.card S)
   ∃M:Matrix S S K,Integral (strand I M)∧
     rowPrice M≤c∧rowPrice (strand I M)≤c∧
     (∀v σ i j,‖verticalAt v σ (strand I M i j-A v σ i j)‖ ≤(p.val:ℝ)⁻¹^d):=by
 obtain ⟨N,ok,b,r⟩:=h
 obtain ⟨M,m,c,e⟩:=small_lift_matrix d N ok b
 have m':=integral_strand I m
 refine ⟨M,m',m.rowPrice_le.trans c,
   (m'.rowPrice_le.trans (rowHt_strand ..)).trans c,?_⟩
 classical
 intro v σ i j
 rw [r,strand_apply,strand_apply]
 split
 · exact e ..
 · rw [sub_self,map_zero,norm_zero];positivity
end Pas
variable {z:Archive} {p:HPrime}
namespace Pas
variable {A:z.main.localMat p}
open NSA.ShelfModel NSA.Pin27 NF FlightRep Filter NSA.Transfer.Prog
private abbrev CS68:=Σ _:(Σ _:(Σ _:(Root StationField),Type),Type),Nat.Primes
private abbrev LC68 (q:CS68):=Box q.1.1.1.2 (q.1.1.2×q.1.2) q.2
private abbrev en68 (z:Archive) (p:HPrime):=
 push _ (fun _=>Nat.Primes) (fixed Nat.Primes)
  (push _ (fun _=>Type) (fixed (Type 0)) (env₂ z.k z.Spect) (Rest z)) p
set_option synthInstance.maxSize 2048 in
def Mantle (A:z.main.localMat p):Prop:=
 readProp _ (fun q:Sigma LC68=>MantleStd q.2) (push _ LC68 _ (en68 z p) A)
section
variable {j:Stage} {K:Sample→StationField} {L D:Sample→Type} {P:Sample→Nat.Primes}
variable {U:∀ i,Box (K i) (L i×D i) (P i)}
set_option maxHeartbeats 600000 in
lemma mantleTr68 (k:Rep j z.k K) (l:Rep j z.Spect L) (d:Rep j (Rest z) D) (m:Rep j p P)
  (u:Rep j A U):Tr j (Mantle A) (fun i=>MantleStd (U i)):=
 tr_readProp _ (fun q:Sigma LC68=>MantleStd q.2) _ _
  (models_push _ LC68 _ _ _ _ _ (models_push _ (fun _=>Nat.Primes) _ _ _ _ _
  (models_push _ (fun _=>Type) _ _ _ _ _ (model₂ k l) d) m) u)
private lemma getMantle (A:z.main.localMat p):
  ∃(j:Stage) (K:Sample→StationField) (L D:Sample→Type) (P:Sample→Nat.Primes) (U:∀ i,Box (K i) (L i×D i) (P i)),Rep j z.k K∧
   Rep j z.Spect L∧Rep j (Rest z) D∧Rep j p P∧Rep j A U:=by
 obtain ⟨j,_,_,k,l⟩:=pair_rep_hy z.k z.Spect
 obtain ⟨r,_,d⟩:=(rep_std j (Type 0)).exists_rep (Rest z)
 obtain ⟨s,_,m⟩:=(rep_std r.stage Nat.Primes).exists_rep p
 have k:=(k.reidx r).reidx s
 have l:=(l.reidx r).reidx s
 have d:=d.reidx s
 have b:=rep_prod l d
 obtain ⟨t,_,u⟩:=(rep_arr (rep_fin k m) (rep_arr (rep_Gal k) (rep_mat k b b))).exists_rep A
 exact ⟨_,_,_,_,_,_,k.reidx t,l.reidx t,d.reidx t,m.reidx t,u⟩
lemma Mantle.ok (h:Mantle A):z.main.OkLocal A:=by
 obtain ⟨j,K,L,D,P,U,k,l,d,m,u⟩:=getMantle A
 apply (ol k (rep_prod l d) m u).mpr
 exact ((mantleTr68 k l d m u).mp h).mono fun _ t=>t.ok
private abbrev Q68:=Σ _:(Σ _:Root StationField,Nat.Primes),Type
private abbrev W68 (s:Q68):=Box s.1.1.2 s.2 s.1.2
private abbrev Y68:=Σ _:(Σ s:Sigma W68,W68 s.1),ℕ
private def dep68 (t:Y68):Prop:=
 ∀v σ i j,‖verticalAt v σ (t.1.1.2 v σ i j-t.1.2 v σ i j)‖≤(t.1.1.1.1.2.val:ℝ)⁻¹^t.2
open NSA.Pin21 in
private lemma strRep68 {k:NF} {S T:NSA.Obj.{0}} (a:Rep j k K) (b:Rep j S L) (c:Rep j T D)
  {M:k.mat S S} {V:∀ i,Matrix (L i) (L i) (K i).K} (f:Rep j M V):
  Rep j (k.strand T M) (fun i=>strand (D i) (V i)):=by
 let C:=ad (ad (ad (ad start k) S) T) M
 have h:C.valid j (fun i=>⟨⟨⟨⟨(),K i⟩,L i⟩,D i⟩,V i⟩):=⟨⟨⟨⟨rfl,a⟩,b⟩,c⟩,f⟩
 unfold NF.strand Image.pick
 exact rep_read _ _ _ _ _ _ _ (C.sound h)
open NSA.Lift in
set_option maxHeartbeats 410000 in
private lemma ade68 {k:NF} (a:Rep j k K):Rep j k.adelic (fun i=>adelicCost (K i).K):=by
 rw [NF.adelic_eq]
 have d:=Lift.rep_map (fun t:StationField=>(Module.finrank ℚ t.K:ℝ)) a
 have r:=Lift.rep_map (fun t:StationField=>rdLog t.K) a
 exact pa (pm (rep_std j (100:ℝ)) (pnp 2 (pa (po j) (Lift.rep_map Real.log d)))) r
set_option maxHeartbeats 520000 in
private lemma costRep68 {e:fixed ℕ} {E:Sample→ℕ} (k:Rep j z.k K) (l:Rep j z.Spect L)
  (m:Rep j p P) (a:Rep j e E):
  Rep j (z.k.adelic+(e:fixed ℝ)*p.log+hlog (hcard z.Spect):fixed ℝ)
   (fun i=>adelicCost (K i).K+(E i:ℝ)*Real.log (P i).val+Real.log (Nat.card (L i))):=by
 have r:=ade68 k
 exact Lift.rep_map₂ (·+·:ℝ→ℝ→ℝ) (Lift.rep_map₂ (·+·:ℝ→ℝ→ℝ) r
  (Lift.rep_map₂ (·*·:ℝ→ℝ→ℝ) (phnat (α:=ℝ) a)
   (Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun q:Nat.Primes=>q.val) m)))))
  (Lift.rep_map Real.log (phnat (α:=ℝ) (rep_hcard l)))
set_option maxHeartbeats 440000 in
private lemma mlift68 {e:fixed ℕ} {E:Sample→ℕ} (k:Rep j z.k K) (l:Rep j z.Spect L)
  (d:Rep j (Rest z) D) (m:Rep j p P) (u:Rep j A U) (a:Rep j e E)
  (M:z.k.mat z.Spect z.Spect) (V:∀ i,Matrix (L i) (L i) (K i).K) (f:Rep j M V):
  Tr j (let c:=z.k.adelic+e*p.log+hlog (hcard z.Spect)
   z.main.OK (z.k.strand (Rest z) M)∧NF.price M≤c∧NF.price (z.k.strand (Rest z) M)≤c∧
   z.main.MatchDepth e (z.main.vertical p (z.k.strand (Rest z) M)) A)
  (fun i=>let c:=adelicCost (K i).K+(E i:ℝ)*Real.log (P i).val+Real.log (Nat.card (L i))
    Integral (strand (D i) (V i))∧rowPrice (V i)≤c∧rowPrice (strand (D i) (V i))≤c∧
    ∀v σ x y,‖verticalAt v σ (strand (D i) (V i) x y-U i v σ x y)‖ ≤((P i).val:ℝ)⁻¹^(E i)):=by
 have w:=strRep68 k l d f
 have c:=costRep68 k l m a
 have b:=rep_prod l d
 have t:=rep_mat k b b
 have y:=rep_iconst (rep_fin k m) (rep_arr (rep_Gal k) t) (rep_iconst (rep_Gal k) t w)
 have g:=models_push _ W68 _ _ _ _ _ (models_push _ (fun _=>Type) (fixed (Type 0)) _ _ _ _ (model₂ k m) b) y
 have o:=models_push _ (fun s:Sigma W68=>W68 s.1) _ _ _ _ _ g u
 have i:=models_push _ (fun _=>ℕ) (fixed ℕ) _ _ _ _ o a
 refine tr_and _ _ _ _ (rep_OK k b b w) ?_
 refine tr_and _ _ _ _ (predRep₂ (· ≤ ·) (rep_price k l l f) c) ?_
 refine tr_and _ _ _ _ (predRep₂ (· ≤ ·) (rep_price k b b w) c) ?_
 exact tr_readProp _ dep68 _ _ i
end
set_option maxHeartbeats 950000 in
lemma Mantle.lift [PlaceAPI] (h:Mantle A) (e:(NSA.fixed ℕ)):
  let c:=z.k.adelic+e*p.log+hlog (hcard z.Spect)
  ∃M:z.k.mat z.Spect z.Spect,z.main.OK ((z.k.strand (Rest z)) M)∧NF.price M≤c∧
   NF.price ((z.k.strand (Rest z)) M)≤c∧
   z.main.MatchDepth e (z.main.vertical p ((z.k.strand (Rest z)) M)) A:=by
 obtain ⟨j,K,L,D,P,U,k,l,d,m,u⟩:=getMantle A
 obtain ⟨r,E,a⟩:=(rep_std j ℕ).exists_rep e
 have k:=k.reidx r
 have l:=l.reidx r
 have d:=d.reidx r
 have m:=m.reidx r
 have u:=u.reidx r
 apply (tr_ex _ _ _ (fun i V=>
   let c:=adelicCost (K (r i)).K+(E i:ℝ)*Real.log (P (r i)).val+Real.log (Nat.card (L (r i)))
   Integral (strand (D (r i)) V)∧rowPrice V≤c∧rowPrice (strand (D (r i)) V)≤c∧
   ∀v σ x y,‖verticalAt v σ (strand (D (r i)) V x y-U (r i) v σ x y)‖ ≤((P (r i)).val:ℝ)⁻¹^(E i))
   (rep_mat k l l) (fun M s V f=>mlift68 (k.reidx s) (l.reidx s) (d.reidx s) (m.reidx s)
    (u.reidx s) (a.reidx s) M V f)).mpr
 have hL:HFinite z.Spect:=inferInstance
 have hD:HFinite (Rest z):=inferInstance
 have hN:Nonempty z.Spect:=inferInstance
 filter_upwards [(mantleTr68 k l d m u).mp h,(rep_finite l).mp hL.out,
  (rep_finite d).mp hD.out,(tr_nonempty _ _ l).mp hN]
  with i h f g n
 exact h.lift _
end Pas
namespace Assembly.Cab.Boiler
variable [PlaceAPI]
variable {X:z.main.H.Obj} {F:Cab z} {K:Deck z p X} (B:Boiler F K)
variable {A:z.main.localMat p}
set_option maxHeartbeats 1000000 in
lemma mantle (h:Mantle A):Bye B.steam (K.spin A):=by
 obtain ⟨M,ok,m,n,dep⟩:=h.lift B.e
 have price (x:fixed ℝ) (hx:0≤x)
   (l:x≤z.k.adelic+B.e*p.log+hlog (hcard z.Spect)):
   VF.pin.Mod (x/z.main.n):=by
  have r:VF.pin.Mod (hlog z.k.dg):=
   Grow.trans (Grow.weaken (field_deg z.E).2) ((N36.mq (by decide:200≤30000000)).pow 8)
  have b:VF.pin.Mod 100:=by simpa using VF.pin.mod_std 100
  have i:VF.pin.Mod (z.main.n:fixed ℝ)⁻¹:=by
   rw [z.main_n,pencilWidthN_cast]
   exact B35.down VF.pin.mod_one (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ (by have v:=(Q_large 1000000000).2.abs_lt;rw [abs_one,abs_of_pos (Q_pos _)] at v;exact v.le))
  have a:VF.pin.Mod z.k.adelic:=by
   rw [NF.adelic_eq]
   exact (b.mul ((VF.pin.mod_one.add r).pow 2)).add
    (z.rd_mod.mono (QS_strictMono.monotone (by decide:200≤30000000)))
  have g:=B.vaulted.room.mf
  unfold Params.fare at g
  rw [hintCast_hnatCast] at g
  have o:=div_le_div_of_nonneg_right l z.main.on_n.1.le
  rw [add_div,add_div,div_eq_mul_inv z.k.adelic,div_eq_mul_inv (hlog _)] at o
  exact B35.down (((a.mul i).add g).add ((z.spect_mod.mono Rate68.gp).mul i))
   (div_nonneg hx z.main.on_n.1.le) o
 have u:=price _ (NF.price_nonneg M) m
 have v:=price _ (NF.price_nonneg _) n
 have cheap:z.main.Cheap (z.k.strand (Rest z) M):=v.mono (Rate68.pd z)
 have ox:=z.main.okLocal_vertical.mpr (ok.integralAt p)
 rw [←Deck.spin_congr B.depth ox h.ok dep]
 exact B.lift_bye
  (z.main.home_spec_ver B.d.slot B.d.prime B.d.mode.valid B.d.mode.valid
   cheap (B.d.flies ox)) (B.link ox)
  ((F.dawn_ret B.ns).spectator (Slot.good37 B.good Rate68.gp) M u)
lemma mantle_mist (h:Mantle A) (u:z.main.UnitLocal A):
  Mist (z.main.G.res (Q 1000000)) (K.unit A•B.steam) B.steam:=
 Bye.mist B.loft (by rw [K.unit_hom u];exact B.mantle h)
end Assembly.Cab.Boiler
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
variable {G:Scale}
namespace HX.Obj
open Tally
variable {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
namespace Flag
variable (X:V.Flag) (f:(OAI.NumberTheory.RankCircuits.HX.Hom V W)) (Y:W.Flag)
private theorem stain_mod {g:Scale} (hx:X.Fits g) (hy:Y.Fits g) {t u} (nz:X.stain f Y t u≠0):
   g.Mod t∧g.Mod u:=by
 obtain ⟨a,ma,xa⟩:=hx
 obtain ⟨b,mb,yb⟩:=hy
 obtain ⟨p,l,r⟩:=X.stain_support f Y xa yb nz
 refine ⟨Scale.Mod.of_between (ma.add mb) p.le ?_,?_⟩
 · linarith only [l,r]
 rcases le_total 0 u with h|h
 · exact Scale.Mod.of_between ma h (by linarith only [l,p])
 · simpa using (Scale.Mod.of_between mb (neg_nonneg.mpr h) (neg_lt.mp r).le).neg
end Flag
end HX.Obj
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
variable {P:Board G}
namespace Board
set_option synthInstance.maxSize 2048 in
def Line (P:Board G) (f:(NSA.fixed ℝ)→G.R) (v:G.R):Prop:=
 ∃F:Piece G,F.integral=v∧(∀t,F t=f t)∧(∀t,¬P.g.Mod t→F t=0)
namespace Line
variable {f g:(NSA.fixed ℝ)→G.R} {x y:G.R}
set_option synthInstance.maxSize 2048 in
lemma le (a:P.Line f x) (b:P.Line g y) (h: ∀t,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (f t) (g t)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (x) (y):=by
 obtain ⟨_,rfl,e,q⟩:=a
 obtain ⟨_,rfl,d,r⟩:=b
 apply Piece.Layer.both
 intro t
 change _≤_∨_∧_
 by_cases m:P.g.Mod t
 · refine Or.inr ⟨by rw [e,d];exact h _,Grow.change m ?_⟩
   have z:=Scale.res_approx (G:=G) (x:=P.g.v) P.gap.le
   have w: |P.g.v-P.prec.val|≤|(1:fixed ℝ)| :=(Much.abs_lt z).le
   have u:=Grow.of_abs_le (g:=P.prec.val) w
   simpa only [sub_add_cancel] using u.add (Grow.base_of_le (le_refl |P.prec.val|))
 · left;rw [q _ m,r _ m]
lemma add (a:P.Line f x) (b:P.Line g y):P.Line (fun t=>f t+g t) (x+y):=by
 obtain ⟨F,rfl,e,q⟩:=a
 obtain ⟨H,rfl,d,r⟩:=b
 refine ⟨F+H,Piece.integral_add ..,fun t=> ?_,fun t m=> ?_⟩
 · change F t+H t=_
   rw [e,d]
 · change F t+H t=0
   rw [q _ m,r _ m,add_zero]
end Line
lemma far_cut {g:Scale} {A B:X.Flag} (a:A.Fits g) (b:B.Fits g)
   (t) (m: ¬g.Mod t):A.cut t=B.cut t:=by
 obtain ⟨u,hu,a⟩:=a
 obtain ⟨v,hv,b⟩:=b
 rcases le_total 0 t with p|p
 · have f {z} (q:g.Mod z):z<t:=lt_of_not_ge fun l=>m (Scale.Mod.of_between q p l)
   rw [a.high (f hu),b.high (f hv)]
 · have f {z} (q:g.Mod z):t≤ -z:=le_of_not_gt fun l=>m
    (by simpa using (Scale.Mod.of_between q (neg_nonneg.mpr p) (neg_lt.mp l).le).neg)
   rw [a.low (f hu),b.low (f hv)]
lemma line_trace {A B:X.Flag} (a:A.Fits P.g) (b:B.Fits P.g):
   P.Line (fun t=>(A.cut t).dim-(B.cut t).dim) (A.tr-B.tr):=by
 have l:=Sub.legal_dim.app (legal_auto X)
 refine ⟨A.density Sub.dim l-B.density Sub.dim l,?_,fun t=>?_,fun t m=>?_⟩
 · rw [Piece.integral_sub,Flag.tr,Flag.tr,Flag.lift_layer A _ l,Flag.lift_layer B _ l]
 · rw [Piece.sub_val,Flag.density_val,Flag.density_val];ring
 · rw [Piece.sub_val,Flag.density_val,Flag.density_val,far_cut a b _ m,sub_self]
set_option synthInstance.maxSize 2048 in
lemma divide {x y} (l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (x) (y)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (x/P.m) (y/P.m):=by
 rw [div_eq_inv_mul,div_eq_inv_mul]
 exact AlmostLE.mul_left_nonneg l (inv_nonneg.mpr P.size.1.le) (Grow.inv_bounded P.size.2.2)
set_option synthInstance.maxSize 2048 in
def Gain (P:Board G) (f:(NSA.fixed ℝ)→G.R) (x:ℝ):Prop:=
 ∃v,P.Line f v∧HasSt (v/P.m) x
namespace Gain
variable {f g:(NSA.fixed ℝ)→G.R} {x y:ℝ}
set_option synthInstance.maxSize 2048 in
lemma le (a:P.Gain f x) (b:P.Gain g y) (h: ∀t,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (f t) (g t)):
  x≤y:=by
 obtain ⟨_,l,u⟩:=a
 obtain ⟨_,k,v⟩:=b
 exact (u.le v).mpr (fun a=>divide (l.le k h) (Grow.weaken a))
lemma add (a:P.Gain f x) (b:P.Gain g y):P.Gain (fun t=>f t+g t) (x+y):=by
 obtain ⟨_,l,u⟩:=a
 obtain ⟨_,k,v⟩:=b
 exact ⟨_,l.add k,by rw [add_div];exact u.add v⟩
end Gain
set_option synthInstance.maxSize 2048 in
def Double (P:Board G) (f:(NSA.fixed ℝ)→(NSA.fixed ℝ)→G.R) (x:G.R):Prop:=
 ∃r,P.Line r x∧ ∀t,P.Line (fun u=>if 0< t then 2*f (u+t) u else 0) (r t)
namespace Double
variable {f g:(NSA.fixed ℝ)→(NSA.fixed ℝ)→G.R} {x y:G.R}
lemma le (a:P.Double f x) (b:P.Double g y)
   (h: ∀t u,u< t→OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (f t u) (g t u)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (x) (y):=by
 obtain ⟨_,l,r⟩:=a
 obtain ⟨_,k,s⟩:=b
 apply l.le k
 intro t
 apply (r t).le (s t)
 intro u
 split
 · rename_i p
   exact AlmostLE.mul_left_nonneg (h _ _ (lt_add_of_pos_right u p)) (by norm_num)
    ⟨1,by rw [pow_one,abs_one,mul_one,abs_of_pos zero_lt_two];exact two_le_scale _⟩
 · exact AlmostLE.refl _
lemma add (a:P.Double f x) (b:P.Double g y):
  P.Double (fun t u=>f t u+g t u) (x+y):=by
 obtain ⟨_,l,r⟩:=a
 obtain ⟨_,k,s⟩:=b
 refine ⟨_,l.add k,fun t=> ?_⟩
 convert (r t).add (s t) using 1
 funext u
 split<;>ring
end Double
lemma double_pond {A B:X.Flag} (a:A.Fits P.g) (b:B.Fits P.g):
   P.Double (fun t u=>(A.cut t).leak (B.cut u)) (A.pondSq B):=by
 refine ⟨_,⟨A.pond (Hom.id X) B,rfl,fun t=>rfl,?_⟩,?_⟩
 · intro t nt
   rw [Flag.pond_val,show A.stainRow (Hom.id X) B t=0 from Piece.ext fun u=>by
     rw [Flag.stainRow_val,Piece.zero_val]
     exact Classical.byContradiction fun z=>nt (A.stain_mod _ B a b z).1,Piece.integral_zero]
 · intro t
   rw [Flag.pond_val]
   refine ⟨A.stainRow (Hom.id X) B t,rfl,fun u=> ?_,fun u nu=> ?_⟩
   · rw [Flag.stainRow_val,Flag.stain_id]
   · rw [Flag.stainRow_val]
     exact Classical.byContradiction fun z=>nu (A.stain_mod _ B a b z).2
set_option synthInstance.maxSize 2048 in
def Fluid (P:Board G) (f:P.K→P.K→(NSA.fixed ℝ)→(NSA.fixed ℝ)→G.R) (e:P.K→G.R):Prop:=
 ∃v:P.K→P.K→G.R,
  (∀i j,P.Double (f i j) (v i j))∧(∀i,e i=(v i P.o+v P.o i)/P.m)
namespace Fluid
variable {f g:P.K→P.K→(NSA.fixed ℝ)→(NSA.fixed ℝ)→G.R} {x y:P.K→G.R}
lemma le (a:P.Fluid f x) (b:P.Fluid g y)
  (h: ∀i j t u,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (f i j t u) (g i j t u))
  (k):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (x k) (y k):=by
 obtain ⟨_,d,e⟩:=a
 obtain ⟨_,q,r⟩:=b
 have l i j:=(d i j).le (q i j) (fun _ _ _=>h _ _ _ _)
 rw [e,r]
 exact divide (AlmostLE.add (l _ _) (l _ _))
lemma add (a:P.Fluid f x) (b:P.Fluid g y):
  P.Fluid (fun i j t u=>f i j t u+g i j t u) (fun k=>x k+y k):=by
 obtain ⟨_,d,e⟩:=a
 obtain ⟨_,q,r⟩:=b
 exact ⟨_,fun i j=>(d i j).add (q i j),fun k=>by dsimp;rw [e,r];ring⟩
end Fluid
end Board
lemma chord_eq (A B:X.Flag):A.d B^2=A.pondSq B+B.pondSq A:=by
 change _=A.chordSq B
 rw [A.chordSq_eq,A.d_sq_pair]
namespace Body
variable (b:Body P X)
lemma gain (h:b.Ready) {f A B}
   (r:(b.car h).Seen f A) (s:(b.car h).Seen 0 B)
   (fa:A.Fits P.g) (fb:B.Fits P.g):
   P.Gain (fun t=>(A.cut t).dim-(B.cut t).dim) (b.price f):=
 ⟨_,Board.line_trace fa fb,b.price_raw h r s⟩
lemma fluid:
  P.Fluid (fun i j t u=>((b.run i).cut t).leak ((b.run j).cut u)) b.energy:=by
 refine ⟨_,fun i j=>Board.double_pond (b.fit i) (b.fit j),fun k=> ?_⟩
 rw [energy,chord_eq]
end Body
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
section
variable {s:Obs G} {R S U V:X.Sub}
lemma eye_image (f:(HX.Hom (X) (Y))) (h:(HX.LeAt (s) (U) (V))):(HX.LeAt (s) (f.image U) (f.image V)):=
 f.image_leAt.mpr (h.trans (f.image_leAt.mp (.refl _)))
lemma ee_image (f:(HX.Hom (X) (Y))) (h:(HX.EqAt (s) (U) (V))):(HX.EqAt (s) (f.image U) (f.image V)):=
 ⟨eye_image f h.1,eye_image f h.2⟩
lemma eye_into (h:(HX.LeAt (s) (R) (U))) (k:(HX.LeAt (s) (R) (V))):(HX.LeAt (s) (R) (U⊓V)):=
 fun _ x=>Sub.mem_inf.mpr ⟨h x,k x⟩
lemma eye_from (h:(HX.LeAt (s) (U) (R))) (k:(HX.LeAt (s) (V) (R))):(HX.LeAt (s) (U⊔V) (R)):=by
 intro x m
 obtain ⟨y,a,z,b,rfl⟩:=Sub.mem_sup.mp m
 exact R.add_mem (h a) (k b)
lemma eye_inf (h:(HX.LeAt (s) (R) (U))) (k:(HX.LeAt (s) (S) (V))):(HX.LeAt (s) (R⊓S) (U⊓V)):=
 eye_into ((LeAt.of_le inf_le_left).trans h) ((LeAt.of_le inf_le_right).trans k)
lemma eye_sup (h:(HX.LeAt (s) (R) (U))) (k:(HX.LeAt (s) (S) (V))):(HX.LeAt (s) (R⊔S) (U⊔V)):=
 eye_from (h.trans (.of_le le_sup_left)) (k.trans (.of_le le_sup_right))
lemma ee_inf (h:(HX.EqAt (s) (R) (U))) (k:(HX.EqAt (s) (S) (V))):(HX.EqAt (s) (R⊓S) (U⊓V)):=
 ⟨eye_inf h.1 k.1,eye_inf h.2 k.2⟩
lemma ee_sup (h:(HX.EqAt (s) (R) (U))) (k:(HX.EqAt (s) (S) (V))):(HX.EqAt (s) (R⊔S) (U⊔V)):=
 ⟨eye_sup h.1 k.1,eye_sup h.2 k.2⟩
namespace Board
variable (P:Board G)
private lemma prec_mod:Grow P.g.v P.prec.val 1∧Grow P.prec.val P.g.v 1:=by
 have v:|P.g.v-P.prec.val|≤|(1:fixed ℝ)| :=
   (Much.abs_lt (Scale.res_approx (G:=G) (x:=P.g.v) P.gap.le)).le
 constructor
 · rw [abs_sub_comm] at v
   simpa only [sub_add_cancel] using (Grow.of_abs_le (g:=P.g.v) v).add (Grow.base_of_le (le_refl |P.g.v|))
 · simpa only [sub_add_cancel] using (Grow.of_abs_le (g:=P.prec.val) v).add (Grow.base_of_le (le_refl |P.prec.val|))
set_option synthInstance.maxSize 2048 in
lemma dim_le (h:(HX.LeAt (NSA.Scale.eye (P.g) _) (U) (V))):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (U.dim) (V.dim):=by
 exact fun q=>h.approx_dim (Grow.change q (prec_mod P).1)
set_option synthInstance.maxSize 2048 in
lemma dim_eq (h:(HX.EqAt (NSA.Scale.eye (P.g) _) (U) (V))):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (P.prec) (U.dim) (V.dim):=
 AlmostLE.antisymm (P.dim_le h.1) (P.dim_le h.2)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 450000 in
lemma equal (h:(HX.LeAt (NSA.Scale.eye (P.g) _) (U) (V))) (d:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (V.dim) (U.dim)):(HX.EqAt (NSA.Scale.eye (P.g) _) (U) (V)):=
 h.eq_of_approx_dim (fun q=>by
  have a:Grow P.prec.val 1 (max (V.dim.val-U.dim.val) 0):=Grow.change q (prec_mod P).2
  exact d a)
lemma leak_le (h:(HX.LeAt (NSA.Scale.eye (P.g) _) (R) (U))) (k:(HX.LeAt (NSA.Scale.eye (P.g) _) (V) (S))):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (R.leak S) (U.leak V):=by
 have a:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (P.prec) (R.leak U) (1):=fun q=>h.tiny (Grow.change q (prec_mod P).1)
 have b:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (P.prec) (V.leak S) (1):=fun q=>k.tiny (Grow.change q (prec_mod P).1)
 have i:AlmostEq P.prec (R.leak U) 0:=by unfold AlmostEq;rw [sub_zero];exact a
 have j:AlmostEq P.prec (V.leak S) 0:=by unfold AlmostEq;rw [sub_zero];exact b
 have t:=AlmostLE.trans (AlmostLE.of_le (U.leak_triangle V S))
  (AlmostLE.add (AlmostLE.refl _) j.le)
 have z:=AlmostLE.trans (AlmostLE.of_le (R.leak_triangle U S)) (AlmostLE.add i.le t)
 rw [zero_add,add_zero] at z
 exact z
lemma leak_eq (h:(HX.EqAt (NSA.Scale.eye (P.g) _) (R) (U))) (k:(HX.EqAt (NSA.Scale.eye (P.g) _) (S) (V))):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (P.prec) (R.leak S) (U.leak V):=
 AlmostLE.antisymm (P.leak_le h.1 k.2) (P.leak_le h.2 k.1)
end Board
end
set_option synthInstance.maxSize 2048 in
def Match (g:Scale) (A B:X.Flag):=
 ∀t,(HX.EqAt (NSA.Scale.eye (g) _) (A.cut t) (B.cut t))
namespace Match
variable {g:Scale} {A B K:X.Flag}
lemma refl (A:X.Flag):Match g A A:=fun _=> .refl _
lemma symm (h:Match g A B):Match g B A:=fun t=>(h t).symm
lemma trans (h:Match g A B) (k:Match g B K):Match g A K:=
 fun t=>(h t).trans (k t)
lemma push (h:Match g A B) {u:(HX.Hom (X) (Y))} (e:u.Surjective):
 Match g (e.push A) (e.push B):=fun t=>ee_image u (h t)
end Match
lemma Board.near (P:Board G) (s:P.Sized X) {A B:X.Flag}
  (h:Match P.g A B) (a:A.Fits P.g) (b:B.Fits P.g):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (P.prec) (A.nd B) (1):=by
 have i:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE P.prec (A.pondSq B) (B.pondSq B):=Board.Double.le (Board.double_pond a b) (Board.double_pond b b)
  (fun t u _=>P.leak_le (h t).1 (.refl _))
 have j:=Board.Double.le (Board.double_pond b a) (Board.double_pond b b)
  (fun t u _=>P.leak_le (.refl _) (h u).2)
 have k:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE P.prec
   (A.pondSq B+B.pondSq A) (B.pondSq B+B.pondSq B):=AlmostLE.add i j
 have e:B.d B^2=0:=by rw [B.d_sq_pair];ring
 rw [←chord_eq A B,←chord_eq B B,e] at k
 have v:Grow P.prec X.dim X.volumeUnit:=Grow.of_abs_le (by
  rw [abs_of_nonneg X.dim_nonneg,abs_of_pos X.volumeUnit_pos]
  exact X.dim_le_volumeUnit)
 have q:Grow P.prec 1 X.volumeUnit:=P.m_size.2.2.trans ((Grow.weaken s.1).trans v)
 intro c
 have t:Grow P.prec (1*1*1) (A.nd B*A.nd B*X.volumeUnit):=(c.mul c).mul q
 rw [one_mul,one_mul,←sq,A.nd_sq,div_mul_cancel₀ _ X.volumeUnit_pos.ne'] at t
 apply k
 rw [sub_zero,max_eq_left (sq_nonneg _)]
 exact t
lemma push_fits {g:Scale} {A:X.Flag} {u:(HX.Hom (X) (Y))}
  (e:u.Surjective) (a:A.Fits g):(e.push A).Fits g:=
 a.map e.cutMap
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
variable {P:Board G}
set_option synthInstance.maxSize 2048 in
structure Bridge (a:Body P X) (b:Body P Y) (u:(HX.Hom (X) (Y))):Prop where
 epi:u.Surjective
 cut (k t):(HX.EqAt (NSA.Scale.eye (P.g) _) (u.image ((a.run k).cut t)) ((b.run k).cut t))
namespace Bridge
variable {a:Body P X} {b:Body P Y} {c:Body P Z}
variable {u:(HX.Hom (X) (Y))} {v:(HX.Hom (Y) (Z))}
lemma comp (g:Bridge b c v) (h:Bridge a b u):Bridge a c (v.comp u):=
 ⟨g.epi.comp h.epi,fun k t=>by
   rw [Hom.image_comp]
   exact (ee_image _ (h.cut k t)).trans (g.cut k t)⟩
variable (h:Bridge a b u)
lemma push_match (k):Match P.g (h.epi.push (a.run k)) (b.run k):=h.cut k
set_option synthInstance.maxSize 2048 in
lemma near (k):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (P.prec) ((h.epi.push (a.run k)).nd (b.run k)) (1):=
 P.near b.size (h.push_match k) (push_fits _ (a.fit k)) (b.fit k)
set_option synthInstance.maxSize 2048 in
lemma tiny (k):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((h.epi.push (a.run k)).nd (b.run k)) (1):=fun q=>h.near k (Grow.weaken q)
lemma gentle:Gentle h.epi.cutMap:=
 push_gentle _ (by rw [a.volume,b.volume];exact Grow.trans a.size.2 b.size.1)
include h
lemma energy (k):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (b.energy k) (a.energy k):=by
 apply b.fluid.le a.fluid
 intro i j t s
 exact AlmostLE.trans (P.leak_le (h.cut i t).2 (h.cut j s).1) (AlmostLE.of_le (u.leak_image_le _ _))
lemma ui (i j) (m:(a.run i).unitPt.UI (a.run j).unitPt):
  (b.run i).unitPt.UI (b.run j).unitPt:=
 ((Pt.UI.of_tiny (h.tiny i)).symm.trans (h.gentle.ui m)).trans (.of_tiny (h.tiny j))
private lemma push_plane (ha:a.Ready):
  ∃B,b.Plays B∧ ∀f A,(a.car ha).Seen f A→
   (B.render f).Seen (h.epi.push A).unitPt:=by
 obtain ⟨F,k⟩:=h.gentle.carry a.tangent_zero (b.tangent_zero.of_tiny (h.tiny _))
 have p (i):(F ((a.plane ha).base (P.dir i))).Seen (b.run i).unitPt:=by
  apply (k.seen (a.plays ha i)).of_tiny
  rw [Pt.d_comm]
  exact h.tiny i
 have z (v):tr (F ((a.plane ha).base v))=0:=by
  obtain ⟨i,rfl⟩:=P.onto v
  have t:=(p i).tr
  change HasSt ((b.run i).ntr-b.base.ntr) _ at t
  rw [Flag.ntr_eq,b.tr_run i,Flag.ntr_eq,sub_self] at t
  exact t.unique HasSt.zero
 obtain ⟨B,base,render⟩:=(k.lax _).shadow _ z
 exact ⟨B,fun i=>by rw [base];exact p i,
  fun _ _ s=>by rw [render s.pl];exact k.seen s.seen⟩
lemma ready (ha:a.Ready):b.Ready:=
 let ⟨B,p,_⟩:=h.push_plane ha
 ⟨B,p⟩
lemma seen {ha:a.Ready} {f A} (r:(a.car ha).Seen f A):
  (b.car (h.ready ha)).Seen f (h.epi.push A):=by
 obtain ⟨B,p,m⟩:=h.push_plane ha
 rw [←b.plane_eq (h.ready ha) p] at m
 exact ⟨r.pl,m _ _ r⟩
lemma gain {ha:a.Ready} {f A} (r:(a.car ha).Seen f A) (fit:A.Fits P.g):
  P.Gain (fun t=>(u.image (A.cut t)).dim-(u.image (a.base.cut t)).dim) (b.price f):=by
 have s:=b.gain (h.ready ha) (h.seen r) (h.seen (a.base_seen ha))
  (push_fits h.epi fit) (push_fits h.epi (a.fit _))
 simpa only [Hom.Surjective.cut_push] using s
lemma price_le (ha:a.Ready) {f} (p:PL f) (n:0≤f):b.price f≤a.price f:=by
 obtain ⟨A,r,t,fit,_⟩:=a.witness_nn ha p n
 apply (h.gain r fit).le (a.gain ha r (a.base_seen ha) fit (a.fit _))
 intro s
 apply AlmostLE.of_le
 have l:=u.leak_image_le (A.cut s) (a.base.cut s)
 rwa [Sub.leak,inf_of_le_right (u.image_mono (t s)),Sub.leak,inf_of_le_right (t s)] at l
end Bridge
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} [C.Rolls] {X Y:C.Obj}
variable {R U:X.Sub} {V:Y.Sub} {f:(HX.Hom (X) (Y))}
variable {B m k d t n:G.R}
private lemma suffix_count
  (x:X.Free B k) (r:R.Free B m) (y:Y.Free d n)
  (t₀:0≤t) (t₁:t≤B) (t₂:t≤d)
  (range:Y.rollIm (d-t)≤f.image R):
  (R⊓f.ker).leak (X.rollIm t)=t*m-t*n:=by
 have total:R.dim-(R.roll t).dim=t*m:=by
  rw [r.dim,r.dim_roll,max_eq_left t₀,max_eq_left (sub_nonneg.mpr t₁)]
  ring
 have s:=f.dim_inf_ker_add_image (R.roll t)
 rw [←y.ker] at range
 rw [f.image_roll,Sub.dim_roll,
  inf_of_le_right range,←depth_ker,y.depth,max_eq_left t₀,
  min_eq_left t₂] at s
 rw [Sub.leak,show R⊓f.ker⊓X.rollIm t=R.roll t⊓f.ker by rw [←r.inf_rollIm x];ac_rfl]
 linarith [f.dim_inf_ker_add_image R]
lemma surcharge (P:Board G)
  (x:X.Free B k) (r:R.Free B m)
  (y:Y.Free d m) (v:V.Free d n)
  (t₀:0≤t) (t₁:t≤B) (t₂:t≤d)
  (range:Y.rollIm (d-t)≤f.image R)
  (u:(HX.LeAt (NSA.Scale.eye (P.g) _) (U) (R)))
  (push:(HX.LeAt (NSA.Scale.eye (P.g) _) (U) (f.preimage V)))
  (mass:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (t*n) (U.leak (X.rollIm t))):
  (HX.LeAt (NSA.Scale.eye (P.g) _) (R⊓f.preimage V) (U⊔X.rollIm t)):=by
 have eq:(R⊓f.preimage V).leak (X.rollIm t)=t*n:=by
  have e:(V.proj.comp f).ker=f.preimage V:=by
    rw [←Hom.preimage_bot,Hom.preimage_comp,Hom.preimage_bot,V.proj_ker]
  rw [←e,suffix_count x r (v.quo y) t₀ t₁ t₂]
  · ring
  · rw [Hom.image_comp]
    have q:=V.proj.image_mono range
    rw [Hom.image_rollIm,V.proj_surjective.range] at q
    exact q
 refine (LeAt.of_le le_sup_left).trans
  (P.equal (eye_sup (eye_into u push) (.refl _)) ?_).2
 rw [←eq,Sub.leak_eq,Sub.leak_eq] at mass
 have H:=AlmostLE.add mass (AlmostLE.refl (X.rollIm t).dim)
 rw [sub_add_cancel,sub_add_cancel] at H
 exact H
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
variable (f:(HX.Hom (X) (Y))) (g:(HX.Hom (Y) (Z))) (U V:X.Sub)
set_option synthInstance.maxSize 2048 in
def refund:=(U⊓f.ker).leak V
lemma refund_both:refund f U V=(U⊓f.ker).leak (V⊓f.ker):=by
 rw [refund,Sub.leak,Sub.leak]
 have e:U⊓f.ker⊓(V⊓f.ker)=U⊓f.ker⊓V:=by
  rw [inf_comm V,←inf_assoc,inf_assoc U f.ker f.ker,inf_idem]
 rw [e]
lemma refund_left:
  U.leak V-refund f U V=(f.image U).dim-(f.image (U⊓V)).dim:=by
 have e:U⊓f.ker⊓V=U⊓V⊓f.ker:=by ac_rfl
 rw [Sub.leak,refund,Sub.leak,e]
 linear_combination f.dim_inf_ker_add_image (U⊓V)-f.dim_inf_ker_add_image U
lemma map_inf_le:f.image (U⊓V)≤f.image U⊓f.image V:=
 le_inf (f.image_mono inf_le_left) (f.image_mono inf_le_right)
lemma refund_le:
  (f.image U).leak (f.image V)+refund f U V≤U.leak V:=by
 rw [←le_sub_iff_add_le,refund_left,Sub.leak]
 exact sub_le_sub_left (Sub.dim_mono (map_inf_le ..)) _
lemma refund_comp_le:
  (f.image U).leak (f.image V)-refund g (f.image U) (f.image V)≤
   U.leak V-refund (g.comp f) U V:=by
 rw [refund_left,refund_left,Hom.image_comp,Hom.image_comp]
 exact sub_le_sub_left (Sub.dim_mono (g.image_mono (map_inf_le ..))) _
lemma refund_le_comp:
  refund f U V+refund g (f.image U) (f.image V)≤refund (g.comp f) U V:=by
 have d:=Sub.dim_mono (inf_le_inf_left g.ker (map_inf_le f U V))
 rw [inf_comm g.ker,inf_comm g.ker] at d
 have a:=refund_left f U V
 have b:=refund_left g (f.image U) (f.image V)
 rw [Sub.leak] at b
 have c:=refund_left (g.comp f) U V
 rw [Hom.image_comp,Hom.image_comp] at c
 linear_combination d-a-b+c+
  g.dim_inf_ker_add_image (f.image U⊓f.image V)-
  g.dim_inf_ker_add_image (f.image (U⊓V))
lemma refund_mono {f:(HX.Hom (X) (Y))} {k:(HX.Hom (X) (Z))} (le:f.ker≤k.ker):
  refund f U V≤refund k U V:=
 Sub.leak_mono_left (inf_le_inf_left U le) _
variable {P:Board G}
namespace Body
variable (a:Body P X)
set_option synthInstance.maxSize 2048 in
def sub (k t):=(a.run k).cut t
set_option synthInstance.maxSize 2048 in
def leak (i j:P.K) (t u:(NSA.fixed ℝ)):=(a.sub i t).leak (a.sub j u)
set_option synthInstance.maxSize 2048 in
def refund (a:Body P X) (f:(HX.Hom (X) (Y))) (i j:P.K) (t u:(NSA.fixed ℝ)):=
 Por.refund f (a.sub i t) (a.sub j u)
lemma refund_mono {f:(HX.Hom (X) (Y))} {k:(HX.Hom (X) (Z))} (le:f.ker≤k.ker) (i j t u):
 a.refund f i j t u≤a.refund k i j t u:=Por.refund_mono _ _ le
lemma fluidity:P.Fluid a.leak a.energy:=a.fluid
end Body
namespace Bridge
variable {a:Body P X} {b:Body P Y} {f} (h:Bridge a b f)
include h
lemma after (i j t u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (P.prec) ((f.image (a.sub i t)).leak (f.image (a.sub j u))) (b.leak i j t u):=
 P.leak_eq (h.cut ..) (h.cut ..)
lemma refunded (g:(HX.Hom (Y) (Z))) (i j t u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (P.prec) (refund g (f.image (a.sub i t)) (f.image (a.sub j u))) (b.refund g i j t u):=
 P.leak_eq (ee_inf (h.cut ..) (.refl _)) (h.cut ..)
lemma refund (i j t u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (b.leak i j t u+a.refund f i j t u) (a.leak i j t u):=by
 have s:_+a.refund f i j t u≤a.leak i j t u:=
  refund_le f (a.sub i t) (a.sub j u)
 exact AlmostLE.trans (AlmostLE.add (AlmostEq.le (AlmostEq.symm (h.after i j t u))) (AlmostLE.refl _)) (AlmostLE.of_le s)
lemma refund_upper (g:(HX.Hom (Y) (Z))) (i j t u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (b.leak i j t u-b.refund g i j t u) (a.leak i j t u-a.refund (g.comp f) i j t u):=by
 have s:_-_≤a.leak i j t u-a.refund (g.comp f) i j t u:=
  refund_comp_le f g (a.sub i t) (a.sub j u)
 refine AlmostLE.trans ?_ (AlmostLE.of_le s)
 have e:=AlmostLE.add (AlmostEq.le (AlmostEq.symm (h.after i j t u))) (AlmostEq.le (h.refunded g i j t u))
 unfold AlmostLE at e ⊢
 rw [show ∀x y a b:G.R,x-y-(a-b)=x+b-(a+y) from fun _ _ _ _=>by ring]
 exact e
lemma refund_lower (g:(HX.Hom (Y) (Z))) (i j t u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (a.refund f i j t u+b.refund g i j t u) (a.refund (g.comp f) i j t u):=by
 have s:a.refund f i j t u+_≤a.refund (g.comp f) i j t u:=
  refund_le_comp f g (a.sub i t) (a.sub j u)
 exact AlmostLE.trans (AlmostLE.add (AlmostLE.refl _) (AlmostEq.le (AlmostEq.symm (h.refunded g i j t u)))) (AlmostLE.of_le s)
end Bridge
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Real
def two (θ:ℝ) (v:Phase):Phase:=(v.1+cos θ*v.2,-sin θ*v.2)
def back (θ:ℝ) (v:Phase):Phase:=
 (v.1+cos θ*(v.2/sin θ),-(v.2/sin θ))
lemma two_back {θ} (s:sin θ≠0) (v):two θ (back θ v)=v:=by
 ext<;> simp [two,back]
 field_simp
lemma back_two {θ} (s:sin θ≠0) (v):back θ (two θ v)=v:=by
 ext<;> simp [two,back]<;> field_simp
 ring
def ray (θ:ℝ) (i:ℤ) (x:ℝ):Phase:=(cos (i*θ)*x,sin (i*θ)*x)
lemma lin_ray (θ i x):lin (ray θ i x)=fun z=>x*Assembly.axis θ i z:=by
 funext z
 simp [lin,ray,Assembly.axis,Window.rot]
 ring
inductive Token
 | zero
 | tap (i:ℤ) (x:(NSA.fixed ℝ)) (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1))
 | pair (v:Phase)
def Token.dir (θ:ℝ):Token→Phase
 | .zero=>0
 | .tap i x _=>ray θ i (sts x)
 | .pair v=>two θ v
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(NSA.fixed ℝ)} {r:Grove}
set_option synthInstance.maxSize 2048 in
def Grove.panelMass (r:Grove):=r.ell/r.p.log
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(NSA.fixed ℝ)}
include S
lemma mat:Size r.panelMass ξ:=by
 unfold Grove.panelMass
 refine ⟨div_pos S.arc.1 r.log.1, ?_,S.arc.2.2.trans ?_⟩
 · rw [div_eq_mul_inv]
   simpa only [mul_one] using S.arc.2.1.mul r.log.2.2.inv_bounded
 · simpa only [div_mul_cancel₀ _ r.log.1.ne',mul_one] using
    (Grow.refl (g:=(2:Hy ℝ)) (r.ell/r.p.log)).mul r.log.2.1
omit S in
private lemma boardSize75 {x:Hy ℝ} (p:0<x) (m:gS.Mod x) (u:gS.Mod x⁻¹):
   0<z.main.G.res x∧Grow (z.main.G.res gS.v) (z.main.G.res x) 1∧
    Grow (z.main.G.res gS.v) 1 (z.main.G.res x):=by
 have w:=VF.gS_G z
 have e:z.main.G.res x⁻¹*z.main.G.res x=1:=by
   rw [←Scale.res_mul (u.mono w) (m.mono w),inv_mul_cancel₀ p.ne',Scale.res_one]
 have a:Grow (z.main.G.res gS.v) (z.main.G.res x⁻¹) 1:=
   (C38.changeG w).mpr (B35.resMod w u)
 refine ⟨lt_of_le_of_ne (B35.nonneg (m.mono w) p.le) ?_,
   (C38.changeG w).mpr (B35.resMod w m), ?_⟩
 · intro h
   rw [←h,mul_zero] at e
   exact zero_ne_one e
 · simpa only [e,one_mul] using a.mul (Grow.refl (z.main.G.res x))
omit S in
private lemma fromStep75 {x:Hy ℝ} (h:Step x):gS.Mod x⁻¹:=
 Grow.inv_bounded (Grow.change h.2.2 (VF.N36.mq (by decide:1000≤1000000)))
set_option synthInstance.maxSize 2048 in
def board:Board z.main.G where
 g:=gS
 gap:=lt_of_lt_of_le VF.gS_brisk (VF.brisk_G z)
 m:=z.main.G.res (ε^2*r.panelMass)
 size:=by
  have a:gS.Mod r.panelMass:=B35.unif (S.mat.2.1.trans S.xi.2.1) _
  have b:gS.Mod r.panelMass⁻¹:=by
   apply Grow.inv_bounded
   exact (Grow.change S.xi.2.2 (VF.N36.mq (by decide:1000≤1000000))).trans S.mat.2.2.weaken
  refine boardSize75 (z:=z) (mul_pos (pow_pos S.e.1 _) S.mat.1)
   (((B35.unif S.e.2.1 gS).pow 2).mul a) ?_
  rw [mul_inv_rev,←inv_pow]
  exact b.mul ((fromStep75 S.e).pow 2)
 K:=Token
 dir:=Token.dir (r.θ z)
 onto v:=⟨Token.pair (back _ v),two_back S.sin _⟩
 o:=Token.zero
 dir_o:=rfl
set_option synthInstance.maxSize 2048 in
def unit (_S:Stage F ξ ε r) (i:ℤ):=ε*hsqrt (r.a*r.p.num^i)
set_option synthInstance.maxSize 2048 in
lemma unit_eq (ha:r.Tag ε i a):S.unit i=ε*hsqrt a.a:=by rw [ha.1];rfl
set_option synthInstance.maxSize 2048 in
lemma unit_size (i):Size (S.unit i) ε:=by
 let x:=r.a*r.p.num^i
 have p:0<x:=mul_pos S.zone.1.1 (r.power i).1
 have m:Grow 2 x 1:=B35.mul1 S.zone.1.2.1 (r.power i).2.1
 have u:Grow 2 1 x:=by
   simpa only [one_mul] using S.zone.1.2.2.mul (r.power i).2.2
 obtain ⟨l,h⟩:=trop_hsqrt x
 rw [max_eq_left p.le] at h
 have a:0<hsqrt x:=l.lt_of_ne (fun e=>by rw [←e,zero_pow (by decide)] at h;exact p.ne h)
 have b:Grow 2 (hsqrt x) 1∧Grow 2 1 (hsqrt x):=by
   rcases le_total (hsqrt x) 1 with k|k
   · exact ⟨K36.rise l k,u.trans (K36.rise p.le (by nlinarith [sq_nonneg (hsqrt x)]))⟩
   · exact ⟨(K36.rise l (show hsqrt x≤x by nlinarith)).trans m,K36.rise zero_le_one k⟩
 change Size (ε*hsqrt x) ε
 refine ⟨mul_pos S.e.1 a, ?_, ?_⟩
 · simpa only [mul_one] using (Grow.refl ε).mul b.1
 · simpa only [mul_one] using (Grow.refl ε).mul b.2
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
omit S in
private theorem mulRoot {x:Hy ℝ} (p:0<x) (y:Hy ℝ):hsqrt (y*x)=hsqrt x*hsqrt y:=by
 obtain ⟨t,a,b,h,l⟩:=pair_rep_hy x y
 have f {u:Hy ℝ} {U:Sample→ℝ} (r:Rep t u U):Rep t (hsqrt u) (fun i=>Real.sqrt (U i)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
 exact ((f (pm l h)).eq_iff (pm (f h) (f l))).mpr (((plt (pz _) h).mp p).mono fun _ s=>by rw [mul_comm,Real.sqrt_mul s.le])
lemma unit_step (i:ℤ):
  S.unit (i+1)=hsqrt (std (r.prime.val:ℝ))*S.unit i:=by
 rw [←r.num_eq,unit,unit,zpow_add₀ r.num.1.ne',zpow_one,←mul_assoc]
 rw [mulRoot r.num.1];ring
variable {X Y:z.main.H.Obj}
abbrev strike (D:Deck z r.p X):=F.strike D S.unit
lemma across {D:Deck z r.p X} {E:Deck z r.p Y} {f}
  (l:D.Link E f) (i j x):
  Across f (S.strike D i j x) (S.strike E i j x):=
 (l.retag _).swing ..
set_option synthInstance.maxSize 2048 in
def act (D:Deck z r.p X):Token→X.Aut
 | .zero=>1
 | .tap i x _=>S.strike D i 2 x
 | .pair v=>S.strike D 0 0 (std v.1)*S.strike D (-1) 1 (std v.2)
lemma across_act {D:Deck z r.p X} {E:Deck z r.p Y} {f}
  (l:D.Link E f) (k):Across f (S.act D k) (S.act E k):=
 match k with
 | .zero=> .one _
 | .tap .. =>S.across l ..
 | .pair _=>Across.mul (S.across l ..) (S.across l ..)
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
namespace Ink
variable {p:HPrime}
def depth (z:Archive) (s:Slot) (p:HPrime):(NSA.fixed ℕ):=
 hnceil ((z.main.n:(NSA.fixed ℝ))*(s.a/p.num/hsqrt (hsqrt packetLog)))
def tick (z:Archive) (s:Slot) (p:HPrime):(NSA.fixed ℝ):=
 z.main.fare p (depth z s p)/s.a
set_option synthInstance.maxSize 2048 in
structure Shot (z:Archive) (s:Slot) (p:HPrime):Prop where
 ready:Ready s
 large:InPacket p
 rounds:s.a/p.num/hsqrt (hsqrt packetLog)
  ≤(depth z s p:(NSA.fixed ℝ))/z.main.n∧
  (depth z s p:(NSA.fixed ℝ))/z.main.n≤2*(s.a/p.num/hsqrt (hsqrt packetLog))
 has:z.main.Has p
section
open Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
private theorem ceilRep68 {j:Stage} {x:Hy ℝ} {a:Sample→ℝ} (h:Rep j x a):
  Rep j (hnceil x) (fun i=> ⌈a i⌉₊):=
 rep_read _ (fun _:(_:PUnit.{1})× ℝ=>ℕ) (fun ρ=> ⌈ρ.2⌉₊) _
  (fixed ℕ) _ _ (models_push _ (fun _=>ℝ) (fixed ℝ) _ x _ _ models_empty h)
private theorem ceil68 (x:Hy ℝ) (hx:0<x):
  x≤(hnceil x:Hy ℝ)∧(hnceil x:Hy ℝ)≤x+1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have t:=phnat (α:=ℝ) (ceilRep68 h)
 exact ⟨(ple h t).mpr (Eventually.of_forall fun _=>Nat.le_ceil _),
  (ple t (pa h (po j))).mpr (((plt (pz j) h).mp hx).mono fun i hi=>
   (Nat.ceil_lt_add_one hi.le).le)⟩
end
set_option maxHeartbeats 1200000 in
theorem shot (z:Archive) (r:Ready s) (m:InPacket p):Shot z s p:=by
 refine ⟨r,m,?_,m.has z⟩
 have u:=p.num_pos
 have v:=s.a_pos
 have l:0<packetLog:=p.log_pos.trans_le m.2.2
 have sqrtpos (x:fixed ℝ) (h:0<x):0<hsqrt x:=
   lt_of_le_of_ne (trop_hsqrt x).1 (by
    intro e
    have k:=(trop_hsqrt x).2.trans (max_eq_left h.le)
    rw [←e,zero_pow (by decide)] at k
    exact h.ne k)
 let w:=hsqrt (hsqrt packetLog)
 have a:0<w:=sqrtpos _ (sqrtpos _ l)
 have pm:(QS 10000003).Mod p.num:=
   Grow.trans (K36.rise u.le m.1.2) (QS_cmp 10000003).2
 have lp:packetLog≤p.num+p.num:=by linarith only [m.2.1,p.log_bounds.2]
 have lm:(QS 10000003).Mod packetLog:=
   Grow.trans (K36.rise l.le lp) (pm.add pm)
 have im:=r.1.1.2.1.mono (QS_strictMono.monotone (by decide:200000≤10000003))
 have b:p.num*w*s.a⁻¹<pencilWidth:=
   K36.cap (Grow.change ((pm.mul lm.root24.root24).mul im) (QS_cmp 10000003).1)
    (Q_gap (by decide:10000003<1000000000)) (Q_pos _)
 have n:0<(z.main.n:fixed ℝ):=by rw [z.main_n,pencilWidthN_cast];exact Q_pos _
 let x:=s.a/p.num/w
 have one:1≤(z.main.n:fixed ℝ)*x:=by
   rw [z.main_n,pencilWidthN_cast]
   dsimp only [x]
   rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ a,le_div_iff₀ u,one_mul,mul_comm w]
   exact (div_le_iff₀ v).mp (by rw [div_eq_mul_inv];exact b.le)
 obtain ⟨f,g⟩:=ceil68 _ (zero_lt_one.trans_le one)
 unfold depth
 refine ⟨(le_div_iff₀ n).mpr ?_,(div_le_iff₀ n).mpr ?_⟩
 · rw [mul_comm];exact f
 · exact g.trans (by change _≤2*x*(z.main.n:fixed ℝ);linarith only [one])
set_option maxHeartbeats 450000 in
lemma Shot.bounds (h:Shot z s p):
  let f:=z.main.fare p (depth z s p)
  0<f∧pinGrow (VF.pin.v) (1) (f)∧gS.Tiny f:=by
 let w:=hsqrt (hsqrt packetLog)
 have hw:0<w:=by
  have a (x:fixed ℝ) (h:1<x):1<hsqrt x:=by
   have e:=trop_hsqrt x
   nlinarith only [e.1,e.2.trans (max_eq_left (zero_le_one.trans h.le)),h]
  exact zero_lt_one.trans (a _ (a _ Rate68.logsPos))
 have g:=Slot.good37 h.ready.1 (QS_strictMono.monotone (by decide:200000≤1000000))
 have a:=s.a_pos
 have u:=p.num_pos
 have b:=div_pos (div_pos a u) hw
 have l:=b.trans_le h.rounds.1
 have p0:=p.log_pos
 have ma:gS.Mod p.log:=B35.down Rate68.logs p0.le h.large.2.2
 have tiny:gS.Tiny (s.a/p.num/w):=by
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm s.a]
  exact ((Rate68.num h.large).mul_mod g.1.1).mul_mod Rate68.iw
 have dn:gS.Tiny ((depth z s p:fixed ℝ)/z.main.n):=by
  have t:=tiny.mul_mod (B35.twoMod gS)
  rw [mul_comm] at t
  exact Grow.trans_much (K36.rise l.le h.rounds.2) t
 have eq:z.main.fare p (depth z s p)=(depth z s p:fixed ℝ)/z.main.n*p.log:=by
  unfold Params.fare
  rw [hintCast_hnatCast,mul_div_right_comm]
 dsimp only
 rw [eq]
 have h1:VF.pin.Mod p.log⁻¹:=B35.down (B35.twoMod VF.pin) (inv_nonneg.mpr p0.le)
  (by rw [inv_le_comm₀ p0 zero_lt_two];simpa only [one_div] using p.log_bounds.1)
 have h2:VF.pin.Mod (s.a/p.num/w)⁻¹:=by
  rw [inv_div,div_eq_mul_inv,inv_div,div_eq_mul_inv]
  have q:=B35.down (N36.mq (by decide:10000003≤30000000)) u.le h.large.1.2
  exact (Rate68.logs.root24.root24.mono Rate68.gp).mul (q.mul (g.1.2.1.mono Rate68.gp))
 have h3:=B35.down h2 (inv_nonneg.mpr l.le) (one_div_le_one_div_of_le b h.rounds.1 |>
  (fun e=>by simpa only [one_div] using e))
 have h4:=h3.mul h1
 rw [←mul_inv] at h4
 refine ⟨mul_pos l p0,?_,dn.mul_mod ma⟩
 simpa only [inv_mul_cancel₀ (mul_pos l p0).ne',one_mul] using!
  Grow.mul h4 (Grow.refl ((depth z s p:fixed ℝ)/z.main.n*p.log))
lemma Shot.vault (h:Shot z s p):
  z.main.Vaulted VF.pin s p (depth z s p):=by
 have hs:=Slot.good37 h.ready.1 (QS_strictMono.monotone (by decide:200000≤30000000))
 exact ⟨⟨Rate68.pu z,hs.1,h.has,Rate68.pp h.large,
  (Scale.Tiny.mod h.bounds.2.2).mono Rate68.gp,Rate68.horizon z⟩,hs,h.bounds.2.1⟩
section
abbrev Film (z:Archive) (s:Slot) (p:HPrime):=
 z.main.vault s p (depth z s p)
def weight (z:Archive) (s:Slot) (p:HPrime):=(Film z s p).volumeUnit
private lemma legalD68 (z:Archive):Legal (depth z):=by
 have c:hnceil=Lift.map (fun x:ℝ=>⌈x⌉₊):=by
  funext x
  obtain ⟨j,X,e⟩:=exists_rep_hy x
  exact (ceilRep68 e).unique (Lift.rep_map _ e)
 have n:HPrime.num=Lift.map (fun x:Nat.Primes=>(x.val:ℝ)):=by
  funext p
  obtain ⟨j,P,e⟩:=exists_rep_hy p
  exact (phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) e)).unique (Lift.rep_map _ e)
 unfold depth
 simp only [n,c]
 refine legal_fun fun I _ a=>plot_fun fun J r _ b=>?_
 exact Lift.plot_map _ (PV.mul (legal_auto _ J)
  (PV.div (PV.div (Lift.plot_map Band.a (Lift.plot_map Stamp.toBand (a.reindex r)))
   (Lift.plot_map (fun x:Nat.Primes=>(x.val:ℝ)) b)) (legal_auto _ J)))
lemma legal_film (z:Archive):Legal (Film z):=by
 exact legal_fun fun _ _ a=>plot_fun fun _ r _ b=>
  (((z.main.legal_vault.map (a.reindex r)).app b)).app (((legalD68 z).map (a.reindex r)).app b)
lemma legal_weight (z:Archive):Legal (weight z):=by
 exact legal_fun fun _ _ a=>plot_fun fun _ r _ b=>
  HX.Obj.legal_volumeUnit.map (((legal_film z).map (a.reindex r)).app b)
lemma weight_pos (z:Archive) (s:Slot) (p:HPrime):
 0<weight z s p:=volumeUnit_pos _
def lens (z:Archive) (s:Slot) (p:HPrime):(z.main.X s).Flag→(Film z s p).Flag:=
 z.main.engrave s p (depth z s p)
lemma legal_lens (z:Archive):Legal (lens z):=by
 exact legal_fun fun _ _ a=>plot_fun fun _ r _ b=>
  ((z.main.legal_engrave.map (a.reindex r)).app b).app (((legalD68 z).map (a.reindex r)).app b)
namespace Shot
variable (h:Shot z s p)
include h
def map:CutMap (z.main.X s) (Film z s p):=z.main.etching s _ h.has
lemma lens_eq:(lens z s p)=h.map.map:=z.main.engrave_eq s _ h.has
lemma volume:pinEq ((z.main.G.res VF.pin.v)) (weight z s p) ((z.main.G.res (z.main.fare p (depth z s p)))*z.main.G.res s.nu):=h.vault.volume
lemma weight_unit:pinGrow ((z.main.G.res VF.pin.v)) (1) (weight z s p)∧pinGrow ((z.main.G.res VF.pin.v)) (weight z s p) (1):=
 ⟨h.vault.volume_large,h.vault.volume_mod⟩
end Shot
end
end Ink
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
namespace Ink
variable {p:HPrime}
lemma Ready.hot (r:Ready s):s.Good VF.pin:=
 Slot.good37 r.1 (QS_strictMono.monotone (by decide:200000≤30000000))
lemma Ready.warm (r:Ready s):s.Good gS:=
 Slot.good37 r.1 (QS_strictMono.monotone (by decide:200000≤1000000))
lemma Ready.go (z:Archive) (r:Ready s):s.Good z.main.u:=Slot.good37 r.hot (Rate68.pu z)
section
variable {G g:Scale} {x:fixed ℝ}
lemma resBig68 (l:g≤G) (m:g.Mod x) (h:Grow g.v 1 x):Grow (G.res g.v) 1 (G.res x):=by
 apply (C38.changeG l).mpr
 rw [Scale.R.val_one]
 by_contra k
 have w:=Scale.Tiny.mono (Scale.res_approx (m.mono l)) l
 have e:g.Tiny x:=by simpa only [sub_add_cancel] using w.add (show g.Tiny (G.res x).val from k)
 exact e h
lemma resSmall68 (l:g≤G) (m:g.Mod x):Grow (G.res g.v) (G.res x) 1:=
 (C38.changeG l).mpr (B35.resMod l m)
lemma big68 (m:g.Mod x⁻¹) (p:0<x):Grow g.v 1 x:=by
 simpa only [inv_mul_cancel₀ p.ne',one_mul] using! Grow.mul m (Grow.refl x)
lemma pass68 {a b q:G.R} (h:AlmostLE q a b):AlmostLE 2 a b:=fun e=>h (Grow.weaken e)
end
open NSA.Pin35 in
set_option maxHeartbeats 600000 in
lemma Ready.band (z:Archive) (r:Ready s):
  pinEq (2) (z.main.band s) (1):=by
 have e:1-(s.b/s.a)⁻¹≤ s.ell:=by
  rw [s.ell_ratio]
  have a:=div_pos s.b_pos s.a_pos
  generalize s.b/s.a=y at*
  revert a
  refine (ask (ad start y) _).use ?_
  rintro ⟨_,y⟩ h
  exact Real.one_sub_inv_le_log_of_pos h
 have p:=div_pos s.b_pos s.a_pos
 have d:1≤ s.b/s.a:=(le_div_iff₀ s.a_pos).mpr (by rw [one_mul];exact s.lt.le)
 have y:Much 2 (s.b/s.a-1) 1:=by
  apply Grow.trans_much (K36.rise (sub_nonneg.mpr d) (show s.b/s.a-1≤ s.ell*(s.b/s.a) from by
   have a:=mul_le_mul_of_nonneg_right e p.le
   rwa [sub_mul,one_mul,inv_mul_cancel₀ p.ne'] at a))
  exact Much.mul_bounded r.2.1 (Grow.trans (K36.rise p.le s.de37) (Grow.base_of_le le_rfl))
 have t:=Scale.res_approx (B35.down (B35.twoMod z.main.G) p.le s.de37)
 have a:AlmostEq 2 (s.b/s.a) (z.main.G.res (s.b/s.a)).val:=fun v=>t (Grow.weaken v)
 change AlmostEq (2:fixed ℝ) (z.main.G.res (s.b/s.a)).val 1
 exact AlmostEq.trans a.symm y
lemma Ready.cold_volume (z:Archive) (r:Ready s):
  (z.main.X s).volumeUnit=z.main.G.res s.mu:=
 Station.volume_X s (r.go z)
lemma Ready.dim_mod (z:Archive) (r:Ready s):VF.pin.Mod (z.main.X s).dim:=by
 rw [z.main.dim_X (z.main.live (r.go z).1)]
 exact B35.resMod (pin_G z) (Slot.mu35 r.hot.1)
lemma Ready.mass (z:Archive) (r:Ready s):
  (z.main.X s).unitView.mass=1:=by
 rw [mass_unitView,z.main.dim_X (z.main.live (r.go z).1),←r.cold_volume z]
 exact div_self (volumeUnit_pos _).ne'
lemma Shot.mass (h:Shot z s p):(Film z s p).unitView.mass=1:=by
 have e:(Film z s p).volumeUnit=(Film z s p).dim:=h.vault.volume_eq
 rw [mass_unitView,←e]
 exact div_self (volumeUnit_pos _).ne'
namespace Shot
variable (h:Shot z s p)
include h
set_option maxHeartbeats 900000 in
private lemma normalize {A B:z.main.G.R} (nn:0≤B) (m:VF.pin.Mod B)
  (raw:pinLe ((z.main.G.res pin.v)) (A) (((z.main.G.res (z.main.fare p (depth z s p)))*z.main.G.res s.a⁻¹)*B)):
  pinLe ((z.main.G.res pin.v)) (A/weight z s p) (z.main.band s*(B/(z.main.X s).volumeUnit)):=by
 let v:=(z.main.X s).volumeUnit
 have mv:pinGrow ((z.main.G.res pin.v)) (v) (1)∧pinGrow ((z.main.G.res pin.v)) (1) (v):=by
  unfold v;rw [h.ready.cold_volume z]
  exact ⟨resSmall68 (pin_G z) (Slot.mu35 h.ready.hot.1),resBig68 (pin_G z) (Slot.mu35 h.ready.hot.1) (big68 (Slot.miMu37 h.ready.hot) s.mu_pos)⟩
 have vp:0<v:=volumeUnit_pos _
 have g:pinLe ((z.main.G.res pin.v)) ((z.main.G.res (z.main.fare p (depth z s p)))*z.main.G.res s.a⁻¹*v) (z.main.band s*weight z s p):=by
  have b:=(z.main.band_both h.vault.room.live).1
  unfold v;rw [h.ready.cold_volume z,mul_assoc]
  refine (Growth.AlmostLE.of_le
   (mul_le_mul_of_nonneg_left b h.vault.fare_pos.le)).trans ?_
  rw [mul_left_comm]
  exact AlmostEq.le (AlmostEq.mul_left (AlmostEq.symm h.volume) (Grow.weaken (Rate68.band z.main s)))
 have m':pinGrow ((z.main.G.res pin.v)) (B) (1):=(C38.changeG (pin_G z)).mpr m
 change pinLe (z.main.G.res VF.pin.v) (A/weight z s p) (z.main.band s*(B/v))
 have w:=weight_pos z s p
 have u:=h.weight_unit
 have l:=AlmostLE.mul_right_nonneg raw (inv_pos.mpr w).le (Grow.inv_bounded u.1)
 have k:=AlmostLE.mul_right_nonneg g (mul_nonneg nn (mul_nonneg (inv_pos.mpr vp).le (inv_pos.mpr w).le))
  (by simpa only [mul_one] using Grow.mul m' (Grow.mul (Grow.inv_bounded mv.2) (Grow.inv_bounded u.1)))
 rw [div_eq_mul_inv,div_eq_mul_inv]
 apply AlmostLE.trans l
 convert k using 1<;> field_simp [w.ne',vp.ne']<;>ring
end Shot
variable {X Y:(z.main.X s).Flag}
set_option maxHeartbeats 560000 in
lemma Still.shift (x:Still z s X) {c} (m:VF.pin.Mod c):
  Still z s (X.shift c (m.mono (pin_G z))) where
 fits:=Flag.Fits.shift x.fits m
 travels f t:=by rw [Flag.leak_shift];exact x.travels f t
set_option maxHeartbeats 560000 in
lemma Still.works (x:Still z s X) (p) (j:(NSA.fixed ℕ)) (m:VF.pin.Mod (z.main.fare p j)):
  pinMuch ((z.main.G.res pin.v)) (X.leak (z.main.ver s (z.main.powMat p j)) X) (1):=by
 let f:=z.main.ver s (z.main.powMat p j)
 have t:Test z s false f:=.inr ⟨p,j,m,by simp,rfl⟩
 exact fun l=>x.travels f t ((C38.changeG (x:=1) (y:=X.leak f X) (pin_G z)).mp l)
namespace Shot
variable (h:Shot z s p) (x:Still z s X) (y:Still z s Y)
include h x y
lemma owe_zero:
  pinLe ((z.main.G.res pin.v)) (((lens z s p) X).nowe ((lens z s p) Y) 0) (z.main.band s*X.nowe Y 0):=by
 rw [Flag.nowe_zero,Flag.nowe_zero]
 have m:=x.fits.over_moderate y.fits (pin_G z) (h.ready.dim_mod z)
 exact h.normalize (X.over_nonneg Y) m
  (h.vault.room.wind_over m (x.works p) (y.works p))
set_option maxHeartbeats 560000 in
lemma owe (c:z.main.G.R) (m:VF.pin.Mod c):
  pinLe ((z.main.G.res pin.v)) (((lens z s p) X).nowe ((lens z s p) Y) c) (z.main.band s*X.nowe Y c):=by
 have o:=h.owe_zero (x.shift (c:=c.val) m) y
 rw [lens_eq h,CutMap.map_shift,←lens_eq h,Flag.nowe_shift,Flag.nowe_shift,
  zero_add,Scale.res_val] at o
 exact o
set_option maxHeartbeats 560000 in
lemma nd₁:
  pinLe ((z.main.G.res pin.v)) (((lens z s p) X).nd₁ ((lens z s p) Y)) (z.main.band s*X.nd₁ Y):=by
 rw [Flag.nd₁_eq_nowe,Flag.nd₁_eq_nowe,mul_add]
 exact AlmostLE.add (h.owe_zero x y) (h.owe_zero y x)
omit y in
lemma fits:((lens z s p) X).Fits pin:=h.lens_eq ▸ x.fits.map h.map
lemma nd_sq:
   pinLe ((z.main.G.res pin.v)) (((lens z s p) X).nd ((lens z s p) Y)^2) (z.main.band s*X.nd Y^2):=by
 rw [←one_mul (((lens z s p) X).nd ((lens z s p) Y)^2)]
 apply Flag.nd_sq_le_approx (pin_G z) (h.fits x) (h.fits y)
   zero_le_one (zero_le_one.trans (z.main.band_one s))
 · intro c m _
   rw [one_mul];exact h.owe x y c m
 · intro c m _
   rw [one_mul];exact h.owe y x c m
lemma d₁ (m:pinGrow (2) (X.nd₁ Y) (1)):
  pinLe (2) (((lens z s p) X).nd₁ ((lens z s p) Y)) (X.nd₁ Y):=by
 apply AlmostLE.trans (pass68 (h.nd₁ x y))
 simpa only [one_mul] using (AlmostEq.mul_right (h.ready.band z) m).le
lemma sq (m:pinGrow (2) (X.nd Y) (1)):
  pinLe (2) (((lens z s p) X).nd ((lens z s p) Y)^2) (X.nd Y^2):=by
 apply AlmostLE.trans (pass68 (h.nd_sq x y))
 have t:Grow 2 (X.nd Y^2) 1:=by simpa only [one_pow] using Grow.pow m 2
 simpa only [one_mul] using (AlmostEq.mul_right (h.ready.band z) t).le
end Shot
end Ink
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
variable [PlaceAPI] {z:Archive} {s:Slot}
namespace Igneous.Freeze.Torch
variable (T:Torch z)
private lemma padJet68 {j:fixed ℤ} (h:Grow pasFuel (j:fixed ℝ) shearBase):Jet j:=by
 obtain ⟨n,e⟩:=h
 have k:=K36.cap (K36.pow (Grow.scale_self pasFuel) n)
  (Q_gap (show 25000000<26000000 by decide)) (Q_pos _)
 rw [abs_of_pos (show 0<shearBase from (expU_large _).1)] at e
 exact e.trans ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_left k.le (expU_large _).1.le))
omit [PlaceAPI] in
set_option maxHeartbeats 500000 in
lemma route_plain {v:Vibe z} (hs:z.main.Live s) (hv:Safe (uniform v)):
  Route (z.helm s) (T.cold s (uniform v))
    (fun i=>T.cold s (plain z (v i))):=by
 have a (d):Safe (uniform (icomp v d)):=by
  intro σ i
  rw [uniform_apply,icomp_apply]
  simpa only [uniform_apply] using hv σ (d i)
 refine route_of_fits v (fun w=>T.cold s (uniform w)) (by
  refine legal_fun fun I _ e=>((T.legal_cold.map (legal_auto s I)).app ?_)
  unfold uniform iconst
  apply NSA.Transfer.Prog.plot_read
  apply NSA.Transfer.Prog.plot_push
  · exact (legal_all _).plot
  · exact e) fun d e P hp h=> ?_
 exact (T.rigged hs).fits (by unfold LoadsMat;rw [hp];exact Grow.zero _) (a d) (a e)
  (fun i j hij σ=>by rw [uniform_apply,uniform_apply,h i j hij])
set_option maxHeartbeats 520000 in
lemma pad_mist (hs:z.main.Live s) {Y:(z.main.X s).Flag} (hy:Linen (z.helm s) Y)
  (h:(T.reef hs).Banked T Y.unitPt) {k} (hk:LoadsRaw k) (t):
  Mist (z.main.G.res (Q 1600)) (T.cold s (uniform (T.flagWith k t))•Y)
   ((T.cold s (uniform (T.flag k))*T.cold s (uniform (flashPad t)))•Y):=by
 have r:=hy.ramp
 apply (r.smul (T.route_plain hs (T.flagWith_safe hk.tunable t))).mist
  (r.smul ((T.route_plain hs (hk.safe_flag T)).mul (T.route_plain hs (flashPad_safe t)))) (Rate68.frost z)
 intro i
 have j:Jet (k i):=padJet68 (hk i)
 have m:Buoy (T.badge (k i)):=T.high.buoy j
 rw [T.flagWith_badge,T.flag_badge,flashPad_apply,←T.cold_plain_mul hs m (pixelChip_buoy _)]
 exact T.spray_mist hs hy.toLoft (h.badge_pad j _)
end Igneous.Freeze.Torch
namespace Assembly.Cab.Boiler
variable {p:HPrime} {X:z.main.H.Obj} {F:Cab z} {K:Deck z p X} (B:Boiler F K)
set_option maxHeartbeats 520000 in
lemma pad_mist {k} (hk:LoadsRaw k) (t):
  Mist (z.main.G.res (Q 1600)) (K.wind (F.torch) (uniform (F.torch.flagWith k t))•B.steam)
   ((K.mast (F.torch) k*K.wind (F.torch) (uniform (flashPad t)))•B.steam):=by
 have m:=B.lift_mist (Caravan.wind (F.torch) (F.torch.flagWith_safe hk.tunable t))
  ((Caravan.mast (F.torch) hk).mul (Caravan.wind (F.torch) (flashPad_safe t)))
 exact m (F.torch.pad_mist B.d.slot (F.lamp_linen (Slot.good37 B.good Rate68.gp) B.ns)
  ((F.beacon B.good).banked _ (B.q.ns_dome _ B.ns)) hk t)
end Assembly.Cab.Boiler
end RankCircuits
end
end
end OAI.NumberTheory
end
