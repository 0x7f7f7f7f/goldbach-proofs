import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Flux_Game
import Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1
import Conjectures.Bsd.ShaAvP443FlatsIndstepV1
import Conjectures.Bsd.ShaStarEuclideanOfFlatsV1
import Conjectures.Bsd.ShaStarFlatsInnerTripodV1
import Conjectures.Bsd.ShaStarGoalOfRichStepV1
import Conjectures.Bsd.ShaStarGrowStepV1
import Conjectures.Bsd.UpperFlatsEucInductionV1
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P113
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P114
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Terminal
set_option maxRecDepth 4096 in
private lemma finance {u:Param} {s g d:ℝ} (hg:0<g) (hd:0<d)
  {ι:Type*} [Fintype ι] {e:Finset ι} (he:0<(e.card:ℝ))
  {c₀ c G H z:ℝ} {D A B f:ι->ℝ} (hz:z <= s)
  (ha:∀ i,0<=A i) (hb:∀ i,0<=B i)
  (ha':G/d+(∑ i,A i)/(2*g)<=c₀+z)
  (hb':H/d+(∑ i,B i)/(2*g)<=c+z)
  (hf:∀ i,f i<=d*(D i+A i+B i)) :
  (2*g*(G+H) + ∑ i∈e,f i)/(e.card*u.P) ≤
   proxy u s g e.card c₀ c (∑ i∈e,D i)*d:=by
 have h:(∑ i∈e,f i)<=d*((∑ i∈e,D i)+(∑ i,A i) + ∑ i,B i):=by
  refine (Finset.sum_le_sum (λi _=>hf i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
  gcongr <;> aesop
 rw [proxy,div_mul_eq_mul_div]
 refine div_le_div_of_nonneg_right ?_ (mul_pos he u.P_pos).le
 field_simp at ha' hb'
 linear_combination h+ha'+hb'+4*g*d*hz
end Assembly
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal
variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {E:Geo} {u:Param} {a:ActData E u} {n k:ℕ}
namespace Leaf
variable (x:Leaf a n k)
variable {d:ℝ} (hd:0<d) (thin:d<=x.s/10) {q:Nat.Primes}
include thin
lemma cost_le (r:x.scene.dose.Report x.scene.slot q d u.P)
  {M N} (hm:x.S.Mask x.scene.slot M) (hn:x.S.Mask x.scene.slot N) (i b) :
  ((x.projection x.S hd q).link i b).cost (r.flag M) (r.flag N)<=x.toll i b M N*d:=by
 refine le_of_eq_of_le
  (((x.event i b).probe x.S.toCabinet d).cost_eq (r.simple hm) (r.simple hn)) ?_
 letI:=NumberField.Embeddings.instFintypeRingHom a.script.K (Cp a.arena.p)
 refine finance a.script.g_pos hd (x.event i b).card_pos ?_
  (r.nonneg hm) (r.nonneg hn) (r.budget hm) (r.budget hn)
   (λw=>r.comparison hm hn (x.event_fixed i b w) w)
 change (actSlot x.time).nu*d<=x.s
 linear_combination d*(actSlot_nu_bounds x.time).2+10*thin+9.9*hd
set_option maxRecDepth 4096 in
lemma won [CrossTheory] (h:x.scene.Active) (hq:q≠a.arena.p) :
   (x.projection x.S hd q).Won x.scene.signal
    (x.site.leaf (x.test x.site) x.time) target:=by
 obtain ⟨M,N,hm,hn,ahead⟩:=x.harvest h
 obtain ⟨r⟩:=CrossTheory.report x.scene.dose x.scene.slot hq hd u.P_pos
 refine ahead.won x.pos _ x.len_signal
   ⟨r.simple hm,r.good hm⟩ (λi=>⟨r.simple (hn i),r.good (hn i)⟩)
   (x.near.close _ ((r.near hm).trans ?_)) ?_
   (λi b=>x.cost_le hd thin r hm (hn i) i b)
 · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg d)
   change (actSlot x.time).width+d<=_
   rw [actSlot_width]
   linarith only [thin,hd]
 · rw [mul_comm]
   refine le_trans ?_ (r.signal hm x.cheap_signal x.len_signal)
   exact mul_le_mul_of_nonneg_left
    (by rw [sub_eq_neg_add];exact add_le_add x.signal_fee le_rfl) hd.le
end Leaf
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
lemma Trial.final (T:Trial S) {t} (ht:0<=t) :
  len (S.pic T.test (T.leader t))<=T.mu*len (T.leader t):=by
 refine le_of_tendsto' (S.tendsto_pic T.test (T.leader t)).len (λw => ?_)
 obtain ⟨v,hv⟩:=exists_gt (max (w+T.B.cost) (t+T.mu))
 obtain ⟨hw,hv⟩:=max_lt_iff.mp hv
 exact (len_ev_sat_le T.B _ _ hw.le).trans (T.zvl ht hv)
lemma dense (pnt:PNT.Basic) (h:S.Show)
   (c:S.Core (S.Frugal S.tape) S.pic) :
   S.Dense (S.Frugal S.tape) S.pic:=by
 have ready (B:S.tape.Hist) (ha:B.Active) (hb:B.On (S.Frugal S.tape)) :
    S.Ready (S.Frugal S.tape) S.pic B :=
   ⟨⟨c,ha,hb⟩,hb.imp (λ _ hx=>hx.1),hb.imp (λ _ _ s w=>S.ev_le_pic s w _)⟩
 let T (B ha hb s):Trial S:=⟨pnt,h,_,_,B,s,ready B ha hb⟩
 refine ⟨c,⟨λ{B} ha hb s w => ?_⟩,(λhx=>hx.1),(λ{B} ha hb t ht => ?_)⟩
 · let z:=T B ha hb s
   have k:=z.translate (w-z.mu)
   rw [sub_add_cancel] at k
   exact k
 · have o:=S.tape.opt_hn B t
   exact ⟨_,⟨o.small,λs=>(T B ha hb s).final ht⟩,o,λs =>
    ((S.ev s t).map_mono (o.sol_le_sat le_rfl)).trans (S.ev_le_pic s t _)⟩
end Area
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
lemma zz4 (s:Slot):s.mu*s.nu<=2*s.self:=by
 have h:s.mu*s.nu <= s.t*s.nu :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le) s.nu_pos.le
 linarith only [h,s.self_bounds.1]
lemma MeshParameters.law {z} (m:MeshParameters z):MeshLaw z where
 exists_net:=Params.qYZ m
 floor {c} h:=by
  have a:=h.1
  have f:0<=c.y - c.s.mu:=sub_nonneg.mpr (a.lt.le.trans h.2.2.2.2.1)
  refine ⟨mul_nonneg f c.s.nu_pos.le,zob (j:=600000000) (by decide) ?_⟩
  have b:=(znW m)
  have my:=m.low_bar.of_between ((zero_lt_one.trans z.gaps_floorWide.1).le.trans h.2.2.2.2.1)
    (h.2.2.2.2.2.trans (zn4 z))
  exact (my.sub (a.mu.2.mono b)).mul ((z.nu29 a).mono b)
 slack {c} _:=by
  unfold Params.cashBound Quote.floor Params.target
  linarith only [c.s.self_pos,zz4 c.s,mul_le_mul_of_nonneg_right m.large c.s.self_pos.le]
 target {c} h:=by
  have a:=h.1
  let D:=SlackS 600000000
  have bd:=znW m
  have mt:=(z.t29 a).mono bd
  have ia:=a.mod.2.1.mono bd
  have mb:D.Mod c.s.b:=((B35.twoMod D).mul (a.mod.1.mono bd)).of_between
    c.s.b_pos.le c.s.b_le
  have mu:=h.2.1
  have low:=inv_pos.mpr (Slack_positive 590000000)
  have e:quoteMesh⁻¹<=c.s.t :=
    mu.trans (mul_le_of_le_one_right c.s.t_pos.le c.s.ell_lt.le)
  have g:quoteMesh⁻¹/c.s.b<=c.s.nu :=
    (div_le_div_of_nonneg_right mu c.s.b_pos.le).trans c.s.nu_bounds.1
  have lower:(quoteMesh*(quoteMesh*c.s.b)*2)⁻¹<=z.target c:=by
    rw [mul_inv,mul_inv,mul_inv,← div_eq_mul_inv,← div_eq_mul_inv]
    refine le_trans ?_ (le_trans c.s.self_bounds.1 ?_)
    · exact div_le_div_of_nonneg_right
       (mul_le_mul e g (div_pos low c.s.b_pos).le c.s.t_pos.le) zero_le_two
    · exact le_mul_of_one_le_left c.s.self_pos.le (by linarith only [m.large]:1<=z.K0/100)
  constructor
  · refine le_trans ?_ lower
    have pu:=Slack_positive 590000000
    apply inv_anti₀ (mul_pos (mul_pos pu (mul_pos pu c.s.b_pos)) zero_lt_two)
    let E:=SlackS 590000000
    have me:E.Mod quoteMesh:=(SlackS_cmp _).2
    have b:E.Mod c.s.b:=me.of_between c.s.b_pos.le
      (zob (i:=590000000) (j:=600000000) (by decide) mb)
    exact zob (j:=590000000) (by decide) ((me.mul (me.mul b)).mul (B35.twoMod E))
  · apply zob (j:=600000000) (by decide)
    have mk:D.Mod z.K0:=z.bound_K0.2.change (B35.twoMod _)
    have mk':D.Mod (z.K0/100):=mk.of_between
      (div_nonneg (zero_le_one.trans z.bound_K0.1) (by norm_num))
      (div_le_self (zero_le_one.trans z.bound_K0.1) (by norm_num))
    refine mk'.mul (Scale.Mod.of_between ?_ c.s.self_pos.le c.s.self_bounds.2)
    rw [div_eq_mul_inv]
    exact mt.mul ((mt.mul (B35.twoMod D)).mul ia)
 width r h:=h.wide r
 cheap r h a:=a.cheap h (h.wide r).2
end OAI.NumberTheory.RankCircuits.Square
end
namespace OAI.NumberTheory.RFS
instance [TapeTheory]:ShowTheory where
 dense h:=Area.dense OAI.NumberTheory.RankCircuits.Zeta.basic h h.core
end OAI.NumberTheory.RFS
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
section
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
lemma scope {s p x} (hs:z.Live s) (hp:z.Has p) (hx:b.paper.Wide x) :
   (b.paper.ey₂ s p x).Surjective ∧
    (b.paper.ey₂ s p x).ker.zone=z.red₂ p (b.paper.ev s x).ker.zone:=by
 have w:=b.wide hx
 have i:=b.slim hx.width
 have k:=b.af₂ i hp
 have a:=b.ax i
 have f:=b.sends_ey₂ hs hp hx.width
 have v:=b.fy₂ hs hp
 refine ⟨f.surj k.frames v (b.syncU.ey₂_eq hs hp w),?_⟩
 have j:b.paper.Live s:=hs
 erw [f.ker k.frames v (by rw [b.syncL.ey₂_eq hs hp w];exact inf_le_right),
   (b.W7 hs hx.width).ker a.frames (b.fx (b.slim j.mu))
    (by rw [b.syncL.qyu hs w.width (W5 (hs.lt.le.trans w.2))];exact inf_le_right)]
 refine (k.down_zone _).trans (Eq.symm ?_)
 refine (HY (z.red₂ p) (a.down_zone _)).trans ?_
 have h {U} (u:Sync z U) :
    z.red₂ p ((z.restrict U x).zone⊓(z.ev s x).ker.zone) =
     (z.bind₂ U p x).zone⊓(z.ey₂ s p x).ker.zone:=by
   rw [← Sub.zone_inf,← Sub.zone_inf,(u.qLJ hs hp w).1,z.zPi]
 exact red_hem z.Q.toQBar hp a.lo k.lo rfl (h b.syncL) (h b.syncU)
instance spout:TrayPage b.paper where
 free_Y₂_mass hs hp:=b.TF hs hp
 ey₂_wide hs hp hx:=b.scope hs hp hx
 roll_le_tray hs hp _ m:=(b.wraps hs hp _ m).swells
 pour_surj hs hp _ m:=(b.wraps hs hp _ m).onto
 pour_ker hs hp _ m:=(b.wraps hs hp _ m).ker
 tray_unwind hs hp hq:=b.loose hs hp hq
 tray_dim_mass hs hp hq hm:=b.qhF hs hp hq hm
 pour_sub hs hp hq hm hn j:=b.zB9 hs hp hq hm hn j
 ey₂_vy₂ hs hp j:=((b.sends_ey₂ hs hp j.right).comp (b.sends_vy₂ hp j)).eq
  ((b.sends_ver₂ hs hp j.ok).comp (b.sends_ey₂ hs hp j.left)) (z.ey₂_vy₂ hs hp (b.pass j))
 res₂_ey₂ hs ht hp hx:=((b.sends_res₂ hs hp ht).comp (b.sends_ey₂ hs hp hx)).eq
  (b.sends_ey₂ (hs.mono ht) hp hx) (z.res₂_ey₂ hs ht hp (b.width hx))
 pour_res hs ht hp hq hm:=(b.port hs hp hq hm).mount (b.port (hs.mono ht) hp hq hm)
  (b.sends_res₂ hs hp ht) (b.P6 hs hp ht hm)
  (z.pour_res hs ht hp (b.seat hq) (b.valid hm))
 pour_ver hs hp hq hm hn a f:=(b.port hs hp hq hm).mount (b.port hs hp hq hn)
  (b.sends_ver₂ hs hp a) (b.U4 hs hp hm hn f)
  (z.pour_ver hs hp (b.seat hq) (b.valid hm) (b.valid hn) a f)
 pour_ey hs hp hq hx:=(b.slice (b.slim hx) hp).2.mount
  (b.port hs hp hq b.paper.valid_canon)
  ((b.sends_ver₂ hs hp (z.ok_powMat ..)).comp (b.sends_ey₂ hs hp hx))
  (b.X7 hs hp hx)
  (z.pour_ey hs hp (b.seat hq) (b.width hx))
 pour_more {s p q r m} hs hp hq hr hm h:=by
  have a:z.OK (z.powMat z.q ((r:(ND ℤ))-q)):=by
   rw [show (r:(ND ℤ))-q=((r-q:(ND ℕ)):(ND ℤ)) by
    obtain ⟨j,Q,hq⟩:=exists_rep_hy q
    obtain ⟨d,R,hr⟩:=(rep_std j ℕ).exists_rep r
    have hq':=hq.reidx d
    refine ((Lift.rep_map₂ (· - ·) (Lift.rep_map (λx:ℕ=>(x:ℤ)) hr)
     (Lift.rep_map (λx:ℕ=>(x:ℤ)) hq')).eq_iff
     (Lift.rep_map (λx:ℕ=>(x:ℤ)) (Lift.rep_map₂ (· - ·) hr hq'))).mpr ?_
    filter_upwards [(rep_truth (Lift.rep_map₂ (· <= ·) hq' hr)).mp h] with i hi
    exact (Int.natCast_sub hi).symm]
   exact z.ok_powMat ..
  exact (b.port hs hp hq hm).mount (b.port hs hp hr hm)
   (b.sends_ver₂ hs hp a) (Sends.id (b.fy hs hp m).toPartial)
   (z.pour_more hs hp (b.seat hq) (b.seat hr) (b.valid hm) h)
variable{s p m}(hs:z.Live s)(hp:z.Has p)(hm:b.paper.Valid m)
include hs hp hm
lemma nH (d) :
  (b.ry s p m).down ((z.Y s p m).rollIm d)=(b.paper.Y s p m).rollIm d :=
 (b.fy hs hp m).roll_down
  ((b.syncU.qDg hs hp m).inf_rollIm (z.free_Y_mass hs hp (b.valid hm)) d)
lemma uo (e) :
  Sends (b.ry s p m) (b.ry s p m) (z.powY s p m e) (b.paper.powY s p m e) :=
 b.U4 hs hp hm hm (z.flies_pow ..)
variable{e:(ND ℕ)}{d:z.G.R}
lemma zEt (k:d<z.B) (i:(z.Y s p m).rollIm d<=(z.powY s p m e).range) :
  (b.paper.powY s p m e).range=(b.ry s p m).down (z.powY s p m e).range:=by
 have f:=b.uo hs hp hm e
 have r:=b.fy hs hp m
 have a:=z.free_Y_mass hs hp (b.valid hm)
 have u:=b.syncU.qDg hs hp m
 exact f.range_down r r <| Hom.saturation a a u u k i (f.high r r)
lemma ziu (he:z.Seat e) :
  (b.paper.powY s p m e).range=(b.ry s p m).down (z.powY s p m e).range :=
 b.zEt hs hp hm (half_lt_self z.B_pos) (z.cW hs hp (b.valid hm) he)
lemma qKd (i:(z.powY s p m e).range<=(z.Y s p m).rollIm d) :
  (b.paper.powY s p m e).range<=(b.paper.Y s p m).rollIm d:=by
 erw [(b.uo hs hp hm e).range (b.fy hs hp m),← b.nH hs hp hm]
 exact down_mono _ ((Hom.image_le_range ..).trans i)
lemma suffix (i:(z.Y s p m).rollIm d<=(z.powY s p m e).range) :
   (b.paper.Y s p m).rollIm d<=(b.paper.powY s p m e).range:=by
 rcases lt_or_ge d z.B with k|k
 · rw [b.zEt hs hp hm k i,← b.nH hs hp hm]
   exact down_mono _ i
 letI:b.paper.H.Rolls:=b.paper.Q.hasRolls
 exact(rollIm_anti (b.paper.Y s p m) k).trans ((b.Bo hs hp hm).kill.le.trans bot_le)
end OAI.NumberTheory.RankCircuits.Square.Span
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RankCircuits.Square
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth HX
open HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
set_option maxHeartbeats 850000 in
lemma qyK
  {I:SB.{0}} [b.paper.G.Small I] {x} {s:I->Slot} (hx:b.paper.Width x)
  (leg:LD s) (live:∀ i,b.paper.Live (s i))
  (apart:∀ i j,i≠j->(s i).Apart (s j))
  (d:b.paper.G.res x=Scale.sum (λi=>b.paper.G.res (s i).mu)) :
  (Hom.pi (λi=>b.paper.ev (s i) x)).Surjective:=by
 have:z.G.Small I:=show b.paper.G.Small I from inferInstance
 have raw:∀ i,z.Live (s i):=live
 change z.G.res x=Scale.sum (λi=>z.G.res (s i).mu) at d
 have factor (k:z.G.R) :
   k*z.G.res x=Scale.sum (λi=>k*z.G.res (s i).mu):=by
  rw [d, <- dcy]
  exact Scale.legal_res_of_mod (λ _=>A4 λJ _ _ hi=>G2 (λa b:ℝ=>a*b) (U2 Stamp.t ((leg J).app hi)) (U2 Band.ell (U2 Stamp.toBand ((leg J).app hi)))) (λi=>(raw i).mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))
 have lv:LD (λi=>z.V (s i).mu) :=
  T4 λJ _ hi=>(z.legal_V J).app ((Plates.zsx leg J).app hi)
 have lr:LD (λi=>z.restrict b.L (s i).mu) :=
  T4 λJ _ hi=>((z.legal_restrict J).app (C4 b.L J)).app ((Plates.zsx leg J).app hi)
 have lx:=b.paper.rrX leg
 have inj:=(b.fx (b.slim hx)).pi_inj (K:=λi=>z.restrict b.L (s i).mu) (f':=λi=>b.paper.ev (s i) x)
  (λi {_ _} m=>(b.fx (b.slim (live i).mu)).lower_iff ((b.W7 (live i) hx).sends m))
  (z.ev_pi_inj (b.width hx) leg raw apart d.le)
  (by
   rw [Sub.dim_pi (λi=>z.restrict b.L (s i).mu) lv lr,b.syncL.dim_restrict (b.width hx),factor]
   exact HY Scale.sum <| funext λi=>b.syncL.dim_restrict (raw i).mu)
  lv lx lr (z.RK leg x) (b.paper.RK leg x)
 refine (inj.bijective ?_).2
 apply le_of_eq
 exact (dim_pi _ lx).trans ((HY Scale.sum <| funext λi =>
  b.dT (b.slim (live i).mu)).trans
   ((factor _).symm.trans (b.dT (b.slim hx)).symm))
lemma band {s t x} (hs:b.paper.Live s) (ht:t <= s) (hx:b.paper.Width x) :
  (b.paper.res s t).comp (b.paper.ev s x)=b.paper.ev t x :=
 ((b.tQ hs ht).comp (b.W7 hs hx)).eq (b.W7 (hs.mono ht) hx)
  (z.res_ev hs ht (b.width hx))
lemma swing {s x y} (hs:b.paper.Live s) (hx:b.paper.Width x)
  (hy:b.paper.Width y) (h:x<=y) :
  (b.paper.ev s y).comp (b.paper.vx x y 1)=b.paper.ev s x:=by
 have j:=hx.pass hy (by (apply W5;linarith only [h,(Settings.on_r b.paper.toSettings).right,b.paper.gaps.right.left]))
 apply ((b.W7 hs hy).comp (b.uQ j)).eq (b.W7 hs hx)
 erw [z.ev_vx hs (b.pass j),z.ver_one hs,Hom.id_comp]
instance cold:ColdPage b.paper where
 ev_self hs:=(b.W7 hs hs.mu).self (z.ev_self hs)
 ev_pi_dim_mass hx:=b.paper.qpf b.paper.dim_V_mass b.band b.swing b.qyK hx
 br_one hs:=(b.O6 hs (show b.paper.CheapB 1 by unfold Params.CheapB;rw [Params.priceB_one];exact b.paper.d.mod_zero)).self (z.br_one hs)
 br_add hs a d:=(b.O6 hs (a.add d)).eq ((b.O6 hs a).add (b.O6 hs d))
  (z.br_add hs (b.qnr a) (b.qnr d))
 br_mul hs a d:=(b.O6 hs (a.mul d)).eq ((b.O6 hs a).comp (b.O6 hs d))
  (z.br_mul hs (b.qnr a) (b.qnr d))
 br_full hs a f:=(b.O6 hs a).auto (z.br_full hs (b.qnr a) f).1
 ev_vx hs j:=((b.W7 hs j.right).comp (b.uQ j)).eq
  ((b.O6 hs ((b.paper.cheapB_vert _).mpr j.cheap)).comp (b.W7 hs j.left))
  (z.ev_vx hs (b.pass j))
 res_ev:=b.band
 res_br hs ht a:=((b.tQ hs ht).comp (b.O6 hs a)).eq
  ((b.O6 (hs.mono ht) a).comp (b.tQ hs ht))
  (z.res_br hs ht (b.qnr a))
 rad_on {s} hs:=fan (z.rad_on hs) (b.bL hs) (b.paper.legal_rad.app (C4 s))
 rad_rank_mass hs c:=((b.fx (b.slim hs.mu)).shade (z.rad_on hs) (b.bL hs)
  c.2.1).trans (by rw [(b.syncU.cold hs).tight c,(b.syncL.cold hs).tight c,← sub_mul];rfl)
 res_rad hs ht a:=((b.tQ hs ht).comp (b.bL hs a)).eq
  ((b.bL (hs.mono ht) a).comp (b.tQ hs ht)) (z.res_rad hs ht a)
 rad_br hs d a:=((b.bL hs a).comp (b.O6 hs d)).eq
  ((b.O6 hs d).comp (b.bL hs a)) (z.rad_br hs (b.qnr d) a)
end Span
end
section
open NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
instance ember:HotPage b.paper where
 free_Y_mass hs hp hm:=b.Bo hs hp hm
 resY_self hs hp hm:=(b.P6 hs hp AY hm).self (z.resY_self hs hp (b.valid hm))
 resY_comp hs ht hp hm hu :=
  ((b.P6 (hs.mono ht) hp hu hm).comp (b.P6 hs hp ht hm)).eq
   (b.P6 hs hp (hu.trans ht) hm) (z.resY_comp hs ht hp (b.valid hm) hu)
 resY_surj_canon hs ht hp:=(b.P6 hs hp ht b.paper.valid_canon).surj
  (b.fy hs hp _) (b.fy (hs.mono ht) hp _) (b.syncU.zpV hs hp ht)
 resY_surj_thick hs ht hp hm thick:=by
  obtain ⟨i,j⟩:=HB.subset.mp ((Slot.le_def ..).mp ht).1
  exact (b.P6 hs hp ht hm).surj (b.fy hs hp _) (b.fy (hs.mono ht) hp _)
   ((b.syncU.hot hs hp (b.valid hm)).image ⟨i,j,thick⟩)
 resY_ey hs ht hp hx:=((b.P6 hs hp ht b.paper.valid_canon).comp
  (b.X7 hs hp hx)).eq (b.X7 (hs.mono ht) hp hx) (z.resY_ey hs ht hp (b.width hx))
 radY_on {s p m} hs hp hm:=fan (z.radY_on hs hp (b.valid hm)) (b.fL hs hp hm) (((b.paper.legal_radY.app (C4 s)).app (C4 p)).app (C4 m))
 resY_radY hs ht hp hm a:=((b.P6 hs hp ht hm).comp (b.fL hs hp hm a)).eq
  ((b.fL (hs.mono ht) hp hm a).comp (b.P6 hs hp ht hm))
  (z.resY_radY hs ht hp (b.valid hm) a)
 radY_rank_mass hs hp hm c:=((b.fy hs hp _).shade (z.radY_on hs hp (b.valid hm))
  (b.fL hs hp hm) c.2.1).trans (by
   rw [(b.syncU.hot hs hp (b.valid hm)).tight c,(b.syncL.hot hs hp (b.valid hm)).tight c,
    <- sub_mul,← mul_sub,AK]
   rfl)
 ey_surj hs hp hx h:=(b.X7 hs hp hx).surj (b.ff (b.slim hx) hp) (b.fy hs hp _)
  (b.syncU.qzD hs hp (b.width hx) (b.qYO h))
 ey_vy hs hp j:=((b.X7 hs hp j.right).comp (b.wH hp j)).eq
  ((b.U4 hs hp b.paper.valid_canon b.paper.valid_canon
   ((b.pass j).ok.flies ..)).comp (b.X7 hs hp j.left))
  (z.ey_vy hs hp (b.pass j))
 fly_one hs hp hm:=(b.U4 hs hp hm hm (z.sub_refl ..)).self
  (z.fly_one hs hp (b.valid hm))
 fly_add hs hp hm hn a d:=(b.U4 hs hp hm hn (z.flies_add a d)).eq
  ((b.U4 hs hp hm hn a).add (b.U4 hs hp hm hn d))
  (z.fly_add hs hp (b.valid hm) (b.valid hn) a d)
 fly_mul hs hp hm hn ho a d:=(b.U4 hs hp hm ho (z.flies_mul a d)).eq
  ((b.U4 hs hp hn ho a).comp (b.U4 hs hp hm hn d))
  (z.fly_mul hs hp (b.valid hm) (b.valid hn) (b.valid ho) a d)
 resY_fly hs ht hp hm hn a:=((b.P6 hs hp ht hn).comp (b.U4 hs hp hm hn a)).eq
  ((b.U4 (hs.mono ht) hp hm hn (z.flies_res hs ht a)).comp (b.P6 hs hp ht hm))
  (z.resY_fly hs ht hp (b.valid hm) (b.valid hn) a)
 radY_fly hs hp hm hn f a:=((b.fL hs hp hn a).comp (b.U4 hs hp hm hn f)).eq
  ((b.U4 hs hp hm hn f).comp (b.fL hs hp hm a))
  (z.radY_fly hs hp (b.valid hm) (b.valid hn) f a)
 fly_mask_le hs hp hm U f:=(b.U4 hs hp hm hm (z.qBP _ _ _ f)).central
  (λD=>z.fly_mask_le hs hp (b.valid hm) D f) U
 Y_off {s} h p m:=by
  change ¬ z.Live s at h
  change (b.gF s p m).1=_
  rw [gF,BJ h]
 powY_range_le hs hp hm k i:=b.qKd hs hp hm
  (z.powY_range_le hs hp (b.valid hm) k (b.qYO i))
 le_powY_range hs hp hm k i:=b.suffix hs hp hm
  (z.le_powY_range hs hp (b.valid hm) k (b.qYO i))
 cost_canon hs hp:=b.cost_zero hs hp
 cost_twist_mass hs hp hm he:=b.zKN hs hp hm he
 dim_changeY_mass hs hp hm hn j:=by
  rw [← b.invoice hs hp hm hn j,(b.Bo hs hp hn).dim]
  exact(sub_sub_cancel ..).symm
end Span
end
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
variable {p x a} (hp:b.paper.Has p) (hx:b.paper.Width x)
 (ha:b.paper.Width a) (ax:(AlmostLE b.paper.sharp.v a x))
include hp hx ha ax
lemma cut_vy:(b.paper.cut p x a).comp (b.paper.vy p a x 1)=Hom.id _ :=
 ((b.SE hp hx ha ax).comp (b.wH hp (ha.pass hx ax))).self
  (z.cut_vy hp (b.width ha) (b.width hx) (b.qYO ax))
lemma cut_comp {w} (hw:b.paper.Width w) (xw:(AlmostLE b.paper.sharp.v x w)) :
  (b.paper.cut p x a).comp (b.paper.cut p w x)=b.paper.cut p w a :=
 ((b.SE hp hx ha ax).comp (b.SE hp hw hx xw)).eq
  (b.SE hp hw ha (by (apply AlmostLE.absorb xw ax;linarith only [])))
  (z.cut_comp hp (b.width ha) (b.width hx) (b.width hw) (b.qYO ax) (b.qYO xw))
set_option maxHeartbeats 750000 in
lemma qvK (s:Slot) (d) :
  ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
    ((b.paper.Vy a p).rollIm d) =
   (b.rf x p).down (((z.arc p a s.a s.b).comp (z.cut p x a)).preimage
    ((z.Vy a p).rollIm d)):=by
 have f:=b.ff (b.slim ha) hp
 erw [L9,L9,
  <- f.roll_down ((b.syncU.qDc hp (b.width ha)).inf_rollIm (z.free_Vy_dim hp _) _),
  (b.N6 hp ha s.a_pos s.b).pre_projector
   ((z.arc_on hp (b.width ha) s.a_pos).proj s.b),
  (b.SE hp hx ha ax).preimage (b.ff (b.slim hx) hp) f
   (b.syncL.cut hp (b.width ha) (b.width hx) (b.qYO ax))]
 erw [Hom.image_rollIm]
 exact Sub.roll_le_rollIm ..
variable{s h}(hs:b.paper.Live s)(hh:b.paper.G.Mod h)
include hs hh
lemma zE3 (g:(AlmostLE b.paper.sharp.v (s.t*p.log+h*s.b) a)) :
  ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
    ((b.paper.Vy a p).rollIm (b.paper.G.res h)) ≤
   (b.paper.ey s p x).preimage ((b.paper.Y s p .canon).rollIm (b.paper.G.res h)):=by
 erw [b.qvK hp hx ha ax, <- b.nH hs hp b.paper.valid_canon]
 exact (down_mono _ (z.prefix_le_ey hs hp (b.width hx) (b.width ha) (b.qYO ax) hh
  (b.qYO g))).trans ((b.X7 hs hp hx).down_pre _)
set_option maxHeartbeats 980000 in
lemma qDW {e:(ND ℕ)} (he:(AlmostEq b.paper.sharp.v a (b.paper.fare p e)))
  (g:(AlmostLE b.paper.sharp.v (a+h*s.b) (s.t*p.log))) :
  (b.paper.ey s p x).preimage
   ((b.paper.powY s p .canon e).range ⊔
    (b.paper.Y s p .canon).rollIm (z.G.res h)) =
   ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
    ((b.paper.Vy a p).rollIm (z.G.res h)):=by
 let w:=max x (s.t*p.log)
 have hw:b.paper.Width w :=
  ⟨hx.1.trans (KJ _ _),hx.2.max ((b.paper.t29 hs).mul (b.paper.log29 hp))⟩
 have xw:AlmostLE b.paper.sharp.v x w:=W5 (KJ _ _)
 have aw:(AlmostLE b.paper.sharp.v a w):=by (apply AlmostLE.absorb xw ax;linarith only [])
 have ex:(b.paper.ey s p w).comp (b.paper.vy p x w 1)=b.paper.ey s p x:=by
  rw [b.paper.ey_vy hs hp (hx.pass hw xw),
   b.paper.verY_one hs hp b.paper.valid_canon,Hom.id_comp]
 have cx:(b.paper.cut p w a).comp (b.paper.vy p x w 1)=b.paper.cut p x a:=by
  rw [← b.cut_comp hp hx ha ax hw xw,dap,b.cut_vy hp hw hx xw,Hom.comp_id]
 rw [← ex, <- cx,← dap,L9,L9]
 refine HY (b.paper.vy p x w 1).preimage ?_
 have seat:b.paper.Seat e:=b.paper.undo29 p
  (AlmostEq.grow (Scale.Tiny.mono he (by letI:PrismAPI:=prismAPI;exact b.paper.dLeG.trans b.paper.sharp_ge)) ha.2)
 have k:=b.fy hs hp .canon
 have split:=k.down_sup (b.syncU.ziG hs hp (b.width ha) (b.qYL he) hh (b.qYO g))
 have u:=congrArg₂ (λA B:(b.hot s p .canon).Sub=>A⊔B)
  (b.ziu hs hp b.paper.valid_canon (b.seat seat))
  (b.nH hs hp b.paper.valid_canon (z.G.res h)).symm
 refine (HY (b.paper.ey s p w).preimage (u.trans split.symm)).trans ?_
 refine ((b.X7 hs hp hw).preimage (b.ff (b.slim hw) hp) k
  (b.syncL.qzD hs hp (b.width hw) (W5 (AU _ _))) _).trans ?_
 exact (HY (b.rf w p).down
  (z.ey_prefix_eq hs hp (b.width hw) (b.width ha) (b.qYO aw) (b.qYL he) hh (b.qYO g))).trans
  (b.qvK hp hw ha aw s (z.G.res h)).symm
end Span
end
section
open NSA Growth HX
section
open ScaleSeq HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
instance digit:DigitPage b.paper where
 cut_vy hp hx hy xy:=b.cut_vy hp hy hx xy
 cut_comp hp hx hy hw xy yw:=b.cut_comp hp hy hx xy hw yw
 arc_on {p x a} hp hx ha:=fan (z.arc_on hp (b.width hx) ha) (b.N6 hp hx ha) (((b.paper.legal_arc.app (C4 p)).app (C4 x)).app (C4 a))
 arc_step hp hx ha ad dc c:=((b.N6 hp hx ha _).sub (b.N6 hp hx ha _)).eq
   (b.N6 hp hx (ha.trans_le ad) _) (z.arc_step hp (b.width hx) ha ad dc c)
 arc_shift {p _ _} hp hx ha d k:=by
   have p0:0<p.num^k:=by
    have i:=p.num_pos
    (revert i;refine (askAt (ad (ad start p) k) _).use ?_;rintro ⟨⟨_,p⟩,k⟩ i);positivity
   exact (b.N6 hp hx (PU ha p0) _).eq (b.N6 hp hx ha _)
    (z.arc_shift hp (b.width hx) ha d k)
 arc_free_mass {p x a d} hp hx ha ad s:=by
   have f:=z.arc_on hp (b.width hx) ha
   have s':=b.N6 hp hx ha
   apply qDl ((fan f s' (((b.paper.legal_arc.app (C4 p)).app (C4 x)).app (C4 a))).proj d) (b.paper.free_Vy_dim hp x) (show (b.paper.arc p x a d).image ⊤ <= ⊤ from by intro s x h;exact Sub.mem_top)
   have r:VF.SliceOK p a d:=⟨ha,ad,s⟩
   erw [Hom.image_top,(s' d).projector_dim (b.ff (b.slim hx) hp) (f.proj d),
    (b.syncU.arc_free hp (b.slim hx) r).dim,(b.syncL.arc_free hp (b.slim hx) r).dim,
    <- mul_sub, <- sub_mul]
   rfl
 cut_arc hp hx hy xy ha d:=((b.SE hp hy hx xy).comp (b.N6 hp hy ha d)).eq
   ((b.N6 hp hx ha d).comp (b.SE hp hy hx xy))
   (z.cut_arc hp (b.width hx) (b.width hy) (b.qYO xy) ha d)
 arc_vy hp j ha d:=((b.N6 hp j.right ha d).comp (b.wH hp j)).eq
   ((b.wH hp j).comp (b.N6 hp j.left ha d))
   (z.arc_vy hp (b.pass j) ha d)
 arc_shift_vy {p _ _ e _} hp hx hy w ha d:=by
   have t:=b.wH hp (b.paper.zdQ (p:=p) (e:=e) hx hy (by (exact AlmostEq.le w)))
   exact ((b.N6 hp hy ha d).comp t).eq (t.comp (b.N6 hp hx ha d))
    (z.arc_shift_vy hp (b.width hx) (b.width hy) (b.qYL w) ha d)
 cut_shift_zero hp hx hy w hd i:=((b.SE hp hy hd (by (apply AlmostLE.absorb i w;linarith only [hx.1]))).comp
   (b.wH hp (b.paper.zdQ hx hy w))).zero_of
    (z.cut_shift_zero hp (b.width hx) (b.width hy) (b.qYO w) (b.width hd) (b.qYO i))
 ey_arc_surj {s _ _} hs hp hx w:=((b.X7 hs hp hx).comp (b.N6 hp hx s.a_pos _)).surj
   (b.ff (b.slim hx) hp) (b.fy hs hp _) (by rw [J5,b.syncU.qzC hs hp w])
 ey_prefix_eq hs hp hx ha g e h:=b.qDW hp hx ha g hs h e
 prefix_le_ey hs hp hx ha g h:=b.zE3 hp hx ha g hs h
variable{s p}(hs:z.Live s)(hp:z.Has p)
include hs hp
lemma raise {m n a} (hm:b.paper.Valid m) (hn:b.paper.Valid n)
  (h:z.Flies s p m n a) :
  ∃ e:(ND ℕ),b.paper.Seat e/\z.Sky s p (z.vertical p (z.powMat p e)*a) :=
 ⟨_,b.paper.zvd hs hp hm hn,z.climb hs hp h⟩
lemma ro {a} (k:z.Sky s p a) :
  ∃ f,Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f :=
 ⟨_,etch_spec (P:=True)
  (h:=λ _=>Preserves.between (b.fy₂ hs hp) (b.fy₂ hs hp) (k.keeps b.syncL) (k.keeps b.syncU))
  trivial⟩
lemma zio {a f} (k:z.Sky s p a)
  (i:Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f)
  {q m n} (hq:b.paper.Seat q) (hm:b.paper.Valid m) (hn:b.paper.Valid n)
  (g:z.Flies s p m n a) :
  Mounts f (b.paper.fly s p m n a) (b.paper.pour s p q m) (b.paper.pour s p q n) :=
 (b.port hs hp hq hm).mount (b.port hs hp hq hn)
  i (b.U4 hs hp hm hn g)
  (z.qkn.pour_fly hs hp (b.seat hq) (b.valid hm) (b.valid hn) k.flies g)
variable{t}(ht:t<=s)
include ht
lemma Lx (m) :
  (b.paper.edge s t p m).dim =
   z.B*(b.amount*z.G.res s.mu - b.amount*z.G.res t.mu):=by
 have surj:=(b.sends_res₂ hs hp ht).surj (b.fy₂ hs hp) (b.fy₂ (hs.mono ht) hp)
  (b.syncU.res₂ hs hp ht)
 have w:=b.TF hs hp
 refine ((b.wraps hs hp 0 m).free_drip w (U:=(b.paper.res₂ s t p).ker) ?_).dim
 rw [← top_inf_eq (b.paper.res₂ s t p).ker]
 refine Sub.Free.kernel w _ ?_
 erw [Hom.image_top,surj.range]
 exact b.TF (hs.mono ht) hp
lemma qwP {m n a} (hm:b.paper.Valid m) (hn:b.paper.Valid n)
  (h:z.Flies s p m n a) (k:z.Sky s p a) :
  (b.paper.fly s p m n a).image (b.paper.edge s t p m)<=b.paper.edge s t p n:=by
 obtain ⟨f,i⟩:=b.ro hs hp k
 obtain ⟨g,j⟩:=b.ro (hs.mono ht) hp (z.zzE hs hp k ht)
 apply (b.zio hs hp k i b.paper.zOQ hm hn h).drip_le
 have r:=b.sends_res₂ hs hp ht
 erw [C9]
 intro _ x u
 erw [G5,Hom.mem_ker,← Hom.comp_apply,
  (r.comp i).eq (j.comp r) (z.qkn.fly₂_res hs hp ht k.flies),
  Hom.comp_apply,Hom.mem_ker.mp u,dc8]
lemma qwQ {m n a} (hm:b.paper.Valid m) (hn:b.paper.Valid n)
  (h:b.paper.Flies s p m n a) :
  (b.paper.fly s p m n a).image (b.paper.edge s t p m)<=b.paper.edge s t p n:=by
 obtain ⟨e,w,k⟩:=b.raise hs hp hm hn h
 have hv:=hn.twist w
 have f:=b.paper.flies_twist s p n e
 have inj:=(b.paper.verY_twist hs hp hn hv).1
 have i:(b.paper.verY s p n (n.twist e) (b.paper.powMat p e)).image (b.paper.edge s t p n) =
   b.paper.edge s t p (n.twist e):=by
  refine Sub.eq_of_le_of_dim_ge (b.qwP hs hp ht hn hv f (z.zzD hs hp e)) ?_
  rw [inj.dim_image,b.Lx hs hp ht,b.Lx hs hp ht]
  exact AY
 rw [← inj.preimage_image (b.paper.edge s t p n),i,← C9,
  <- J5,Plates.verY,← b.paper.fly_mul hs hp hm hn hv f h]
 exact b.qwP hs hp ht hm hv (b.paper.flies_mul f h) k
omit hs hp ht in
instance tide:EdgePage b.paper where
 fly_edge_cleared hs ht hp hm hn h _:=b.qwQ hs hp ht hm hn h
end Span
end
section
open HX.Obj
section
variable{G:TD}{κ:Sig G}{C:HX G κ}{o:Obs G}{X Y Z X' Y' Z':C.Obj}{r:Trace X X'}{s:Trace Y Y'}{t:Trace Z Z'}{L U:X.Sub}{K V:Y.Sub}{f:(WD X Y)}{f':(WD X' Y')}
lemma Sends.neg (h:Sends r s f f'):Sends r s (-f) (-f'):=by
 simpa using(Sends.zero h.source h.target).sub h
end
namespace Span
variable{z:Plates true}[Rooted z](b:Span z){s x y A}(hs:b.paper.Live s)(hx:b.paper.Wide x)(hy:b.paper.Wide y)(ha:b.paper.CheapB A)
include hs hx hy ha
lemma zwT :
  Sends (couple (b.rx x) (b.rx y)) (b.rx s.mu) (z.row s x y A) (b.paper.row s x y A) :=
 ((b.O6 hs ha).comp (b.W7 hs hx.width)).neg.copair (b.W7 hs hy.width)
lemma lay :
  b.paper.MM s x y A=((couple (b.rx x) (b.rx y)).down (z.row s x y A).ker).zone:=by
 have e:=b.zwT hs hx hy ha
 erw [← b.paper.zsh,e.ker
  ((b.fx (b.slim hx.width)).prod (b.fx (b.slim hy.width))) (b.fx (b.slim hs.mu))
  ((le_trans inf_le_right (b.syncL.row hs (b.width hx.width) (b.wide hy) (b.qnr ha)).ge))]
lemma qRH {p} (hp:z.Has p) (g:z.FliesB s p .canon .canon A) :
  z.red₂ p (b.paper.MM s x y A) =
   ((couple (b.rf₂ x p) (b.rf₂ y p)).down (z.row₂ s p x y A).ker).zone:=by
 have i:=b.slim hx.width
 have j:=b.slim hy.width
 have c:=(b.ax i).prod (b.ax j)
 have h:=(b.af₂ i hp).prod (b.af₂ j hp)
 erw [b.lay hs hx hy ha,c.down_zone,h.down_zone]
 exact red_hem z.Q.toQBar hp c.lo h.lo (z.Q.red_prod ..)
  (b.syncL.zsl hs hp (b.wide hx) (b.wide hy) (b.qnr ha) g).1
  (b.syncU.zsl hs hp (b.wide hx) (b.wide hy) (b.qnr ha) g).1
lemma qnK {p} (hp:z.Has p) (g:z.FliesB s p .canon .canon A)
  {f:(WD (b.paper.Y₂ s p) (b.paper.Y₂ s p))}
  (h:Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p (z.atPrime p A)) f) :
  b.paper.shadow s p x y A<=f.graph:=by
 rw [Plates.shadow,C9, <- zIZ]
 have t:=(h.comp (b.sends_ey₂ hs hp hx.width)).neg.copair (b.sends_ey₂ hs hp hy.width)
 intro _ w m
 obtain ⟨a,d,i,rfl⟩:=mem_hull.mp m
 erw [b.qRH hs hx hy ha hp g] at d
 obtain ⟨v,k,r⟩:=mem_down.mp ((Sub.view_mem (h:=i)).mpr d)
 have e:=t.sends r
 change Match _ (z.row₂ s p x y A v) _ at e
 erw [Hom.mem_ker.mp k] at e
 exact Hom.mem_ker.mpr (h.target.eq e Match.zero)
end Span
end
open ScaleSeq HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z){s p q x y m n A}(hs:b.paper.Live s)(hp:b.paper.Has p)(hq:b.paper.Seat q)(hx:b.paper.Width x)(hy:b.paper.Width y)(hm:b.paper.Valid m)(hn:b.paper.Valid n)
variable(ha:b.paper.CheapB A)(g:b.paper.FliesB s p m n A)
include hs hp hx hy ha
lemma qYi {e} (he:b.paper.Seat e)
  (k:z.Sky s p (z.vertical p (z.powMat p e)*z.atPrime p A))
  {f:(WD (b.paper.Y₂ s p) (b.paper.Y₂ s p))}
  (h:Sends (b.ry₂ s p) (b.ry₂ s p)
   (z.air.fly₂ s p (z.vertical p (z.powMat p e)*z.atPrime p A)) f)
  {o} {u v:(b.paper.Y₂ s p).El o} (w:((b.paper.shadow s p x y A).contains (u.pair v))) :
  f u=b.paper.ver₂ s p (b.paper.powMat p e) v:=by
 have floor:=b.paper.zNP.width
 have md:=b.paper.fare29 hp he
 have x':b.paper.Wide (x+b.paper.floorWide) :=
  ⟨⟨NV hx.1 floor.1,hx.2.add floor.2⟩,JU hx.1⟩
 have y':b.paper.Wide (y+b.paper.floorWide+|b.paper.fare p e|) :=
  ⟨⟨NV (NV hy.1 floor.1) (deM _),(hy.2.add floor.2).add md.abs⟩,
   (JU hy.1).trans (YZ (deM _))⟩
 have i:=hx.pass x'.width (by (apply W5;linarith only [(Params.gaps_floorWide b.paper.toParams).left,(Settings.on_r b.paper.toSettings).right,b.paper.gaps.right.left]))
 have j:b.paper.Pass y _ (b.paper.powMat p e) :=
  ⟨hy,y'.width,b.paper.ok_powMat ..,W5 (by
   linarith only [floor.1,b.paper.ht_powMat p e,le_abs_self (b.paper.fare p e)])⟩
 have c:=((b.paper.cheapB_vert _).mpr j.cheap).mul ha
 have a:Sends (b.ry₂ s p) (b.ry₂ s p)
   (z.air.fly₂ s p (z.atPrime p (z.vert (z.powMat p e)*(show z.branch.El from A)))) f:=by
  rw [z.atPrime_mul]
  exact h
 have one:b.paper.ver₂ s p 1=Hom.id _:=(b.sends_ver₂ hs hp z.ok_one).self (z.qvI hs hp)
 have sh:=b.paper.zxs hs i j ha hp w
 rw [one,ddH] at sh
 have g:z.FliesB s p .canon .canon (z.vert (z.powMat p e)*(show z.branch.El from A)):=by
  rw [Plates.FliesB,z.atPrime_mul]
  exact k.flies
 exact Hom.pair_mem_graph.mp (b.qnK hs x' y' c hp g a sh)
include hq hm hn g
lemma qxk :
  b.paper.emit s p q x y m n (b.paper.MM s x y A) ≤
   (b.paper.brY s p m n A).graph:=by
 rw [Plates.emit,C9]
 intro _ w u
 rw [G5,Hom.prod_apply] at u ⊢
 rw [Hom.pair_mem_graph]
 obtain ⟨e,he,k⟩:=b.raise hs hp hm hn g
 obtain ⟨f,h⟩:=b.ro hs hp k
 have hv:=hn.twist he
 have i:=b.paper.flies_twist s p n e
 have l:=b.paper.pour_ver hs hp hq hn hv (b.paper.ok_powMat p e) i
 have r:=b.zio hs hp k h hq hm hv (b.paper.flies_mul i g)
 obtain ⟨a,c,d⟩:=l.lift w.snd
 obtain ⟨a',c',d'⟩:=r.lift w.fst
 have eq:a'=a :=
  Sub.inc_injective _ <| c'.trans ((b.qYi hs hp hx hy ha he k h u).trans c.symm)
 subst a'
 apply (b.paper.verY_twist hs hp hn hv).1
 erw [← d,d',← Hom.comp_apply,Plates.verY,Plates.brY,
  <- b.paper.fly_mul hs hp hm hn hv i g]
 rfl
omit hs hp hq hx hy hm hn ha g in
instance masks:MaskPage b.paper where
 emit_MM:=b.qxk
end Span
section
variable{G:TD}{κ:Sig G}{C:HX G κ}{o:Obs G}{X Y Z X' Y' Z':C.Obj}{r:Trace X X'}{s:Trace Y Y'}{t:Trace Z Z'}{L U:X.Sub}{K V:Y.Sub}{f:(WD X Y)}{f':(WD X' Y')}
lemma Sends.qLK (h:Sends r s f f') (hr:Frames r L U) (hs:Frames s K V)
   {D} (i:K⊓f.image D<=f.image (L⊓D)) :
   r.down D⊓f'.ker<=r.down (D⊓f.ker):=by
 intro _ _ a
 obtain ⟨d,k⟩:=Sub.mem_inf.mp a
 obtain ⟨x,d,m⟩:=mem_down.mp d
 obtain ⟨l,p,e⟩:=Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
   ⟨(hs.lower_iff (h.sends m)).mpr (Hom.mem_ker.mp k),f.mem_image_of_mem d⟩
 obtain ⟨c,d'⟩:=Sub.mem_inf.mp p
 exact mem_down.mpr ⟨x-l,Sub.mem_inf.mpr ⟨D.sub_mem d d',by simp [e]⟩,
   by simpa using m.sub (hr.lower.mpr c)⟩
end
namespace Span
variable{z:Plates true}[Rooted z](b:Span z){s t p k}(h:z.Pairing s t p k)
include h
lemma fh:(b.paper.lo s t p).ker=(b.ry s p .canon).down (z.lo s t p).ker :=
 (b.sends_lo ⟨_,h⟩).ker (b.fy h.low h.has _) (b.fl h) inf_le_right
lemma qHA:(b.paper.hi s t p).ker=(b.ry t p .canon).down (z.hi s t p).ker :=
 (b.TE ⟨_,h⟩).ker (b.fy h.high h.has _) (b.fl h)
  (inf_le_right.trans (b.syncL.hi h).ge)
lemma qMR {w} (ws:w <= s) (j:w.I=s.I) :
  (b.paper.lo s t p).ker⊓(b.paper.resY s w p .canon).ker ≤
   (b.ry s p .canon).down ((z.lo s t p).ker⊓(z.resY s w p .canon).ker):=by
 have i:z.Pairing w t p k :=
  ⟨h.low.mono ws,h.high,h.has,h.pos,
   by rw [Slot.a,Slot.a,j];exact h.left,by rw [Slot.b,Slot.b,j];exact h.right⟩
 rw [b.fh h]
 apply (b.P6 h.low h.has ws b.paper.valid_canon).qLK
  (b.fy h.low h.has _) (b.fy i.low h.has _)
 rw [b.syncL.zpX h ws i]
 exact inf_le_inf AY (z.zpY h ws AY i)
lemma zcu {x} (hx:b.paper.Width x) (e:(s.t+t.t)*p.log=x) :
  ((b.paper.ey s p x).pair (b.paper.ey t p x)).image (b.paper.arc p x s.a s.b).range =
   ((b.paper.lo s t p).copair (-(b.paper.hi s t p))).ker:=by
 have pair:=((b.X7 h.low h.has hx).pair (b.X7 h.high h.has hx)).comp
  (b.N6 h.has hx s.a_pos s.b)
 have cop:=(b.sends_lo ⟨_,h⟩).copair (b.TE ⟨_,h⟩).neg
 have fr:=(b.fy h.low h.has .canon).prod (b.fy h.high h.has .canon)
 erw [Hom.range, <- J5,Hom.image_top,
  pair.range (b.ff (b.slim hx) h.has),J5,b.syncU.joint h e,fr.down_cap,
  cop.ker fr (b.fl h)]
 apply le_trans inf_le_right
 intro _ _ j
 obtain ⟨v,d,rfl⟩:=Hom.mem_image.mp j
 exact Hom.mem_image.mpr ⟨v.pair 0,by simp[d],by simp⟩
omit [Rooted z] in
lemma qHC {e:(ND ℕ)} (j:(AlmostLE z.sharp.v (z.fare p e) ((s.t - t.t/(p.num^k))*p.log))) :
  z.Seat e:=by
 have n:0<p.num^k:=by
  have hp:=p.num_pos
  (revert hp;refine (askAt (ad (ad start p) k) _).use ?_;rintro ⟨⟨_,p⟩,k⟩ hp);positivity
 have u:0<=t.t/(p.num^k):=HK (by (exact le_of_lt (Slot.t_pos t))) n.le
 have md:z.d.Mod (max (z.fare p e - (s.t-t.t/p.num^k)*p.log) 0) :=
  (Scale.Tiny.mono j (by letI:PrismAPI:=prismAPI;exact z.dLeG.trans z.sharp_ge)).mod
 apply z.undo29 p
 refine (md.add ((z.t29 h.low).mul (z.log29 h.has))).of_between (z.fare_nonneg p e) ?_
 linarith only [KJ (z.fare p e - (s.t-t.t/p.num^k)*p.log) 0,
  TZ u p.log_pos.le]
omit h in
instance glass:LensPage b.paper where
 lo_surj i:=(b.sends_lo ⟨_,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
 hi_surj i:=(b.TE ⟨_,i⟩).surj (b.fy i.high i.has _) (b.fl i) (b.syncU.hi i)
 dim_Lens_mass i:=(b.fl i).dim.trans (by
  rw [b.syncU.quu i,b.syncL.quu i,← sub_mul];rfl)
 lo_ey i hx:=((b.sends_lo ⟨_,i⟩).comp (b.X7 i.low i.has hx)).eq
  ((b.TE ⟨_,i⟩).comp (b.X7 i.high i.has hx)) (z.lo_ey i (b.width hx))
 ey_joint i:=b.zcu i
 le_lo_ker i:=by
  erw [b.fh i, <- b.nH i.low i.has b.paper.valid_canon]
  exact down_mono _ (z.le_lo_ker i)
 lo_ker_le i:=by
  erw [b.fh i, <- b.nH i.low i.has b.paper.valid_canon]
  exact down_mono _ (z.lo_ker_le i)
 le_hi_ker i j:=by
  erw [b.qHA i,(b.uo i.high i.has b.paper.valid_canon _).range (b.fy i.high i.has _)]
  exact down_mono _ ((Hom.image_le_range ..).trans (z.le_hi_ker i (b.qYO j)))
 hi_ker_le i j:=by
  rw [b.qHA i,
   b.ziu i.high i.has b.paper.valid_canon (qHC (z:=z) i (b.qYO j))]
  exact down_mono _ (z.hi_ker_le i (b.qYO j))
 lo_ker_layer i ws same:=by
  erw [← b.nH i.low i.has b.paper.valid_canon]
  exact (b.qMR i ws same).trans (down_mono _ (z.lo_ker_layer i ws same))
 focus_comm i a d j:=by
  have f:=b.zwH ⟨_,i,a,d,j⟩
  have g:=z.focus_comm i a d j
  exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
   ((b.sends_lo ⟨_,j⟩).comp (b.P6 i.low i.has a b.paper.valid_canon)) g.1,
   (f.comp (b.TE ⟨_,i⟩)).eq
   ((b.TE ⟨_,j⟩).comp (b.P6 i.high i.has d b.paper.valid_canon)) g.2⟩
 beam_comm i a c u v j:=by
  have f:=b.zwA ⟨_,i,a,c,u,v,j⟩
  have g:=z.beam_comm i a c u v j
  have m:=b.paper.valid_canon
  exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
   ((b.sends_lo ⟨_,i⟩).comp (b.U4 i.low i.has m m
    (z.flies_coherent a u AY AY _))) g.1,
   (f.comp (b.TE ⟨_,i⟩)).eq
   ((b.TE ⟨_,i⟩).comp (b.U4 i.high i.has m m
    (z.flies_coherent c v AY AY _))) g.2⟩
end Span
end
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth HX ScaleSeq HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
lemma fee_bound (s p m) : |b.paper.cost s p m| <= b.amount*z.B^2:=by
 by_cases h:z.Live s/\z.Has p
 · obtain ⟨hs,hp⟩:=h
   have d:(b.paper.Y₂ s p).dim<=b.amount*z.B^2:=by
     erw [(b.TF hs hp).dim,mul_left_comm _ b.amount]
     have hμ:=hs.mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
     have hbar:=z.gaps.2.2.2.1.mono z.rG.le
     have htwo:z.G.Mod (2:(ND ℝ)):=by (exact J2 _ _)
     have small:2*z.G.res s.mu<=z.B:=by
       rw [← Scale.res_ofNat (G:=z.G) 2, <- L3 htwo hμ]
       exact (dbD (htwo.mul hμ) hbar).mpr (by
         exact W5 (B35.far ((B35.twoMod z.d).mul hs.mu.2) z.gaps_d.2 z.gaps.2.2.1).le)
     apply MX _ b.qfa
     calc
       (2*z.B)*z.G.res s.mu=z.B*(2*z.G.res s.mu):=by ring
       _<=z.B^2:=by simpa only [pow_two] using MX small z.B_pos.le
   have i:=(b.paper.tray s p 0 m).dim_le
   rw [b.IU hs hp,ddj]
   rw [(b.TF hs hp).dim] at d i
   dsimp only at d i ⊢
   have eq:∀ (w x y z:z.G.R),0<=w->w<=2*x*y->2*x*y<=z →
       -z<=w-3*x/2*y/\w-3*x/2*y<=z:=by
     intro w x y z p q r
     constructor <;> linarith
   exact eq _ z.B (b.amount*z.G.res s.mu) _ (b.paper.tray s p 0 m).dim_nonneg i d
 · change |b.flood s p m| <= _
   rw [flood,BJ h,abs_zero]
   exact TZ b.qfa (KU _)
private lemma Ti {G:TD} {κ:Sig G} {C:HX G κ}
  {X Y:C.Obj} (f:(WD X Y)) (e:Y.dim=0):f.Surjective :=
 Hom.surjective_iff_dim_le_rank.mpr (e.trans_le f.range.dim_nonneg)
lemma total:Total b.paper where
 ey₂_all s p:=by
  by_cases h:z.Live s/\z.Has p
  · exact (b.scope h.1 h.2 b.paper.zNP).1
  · apply Ti
    change (b.hot₂ s p).dim=0
    rw [hot₂,y₂Tab,BJ h]
    exact Cc
 pour_all {s} hs p m:=by
  by_cases h:z.Has p
  · exact (b.wraps hs h 0 m).onto
  · apply Ti
    change z.Live s at hs
    change (b.hot s p m).dim=0
    rw [hot,gF,da5 hs,BJ h]
    exact Cc
 lo_all s t p:=by
  by_cases h:z.TA s t p
  · obtain ⟨k,i⟩:=h
    exact (b.sends_lo ⟨k,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
  · apply Ti
    change (b.lens s t p).dim=0
    rw [lens,TJ,BJ h]
    exact Cc
 cost_all:=b.fee_bound
end RankCircuits.Square.Span
end
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Arch
open RankCircuits EC Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Param
set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
lemma charge [FlagTheory.{1}] {u:Param} {E:Geo} {D:ActData E u} {S:Square D.script}
   (t:Tape S) [t.Valid] (J:ArchKit D.arena) {s:ℝ} (W:Workshop D s)
   {M:Type} (l:Layout u M):
   fZ t J W l:=by
 intro i β z hz cz fz z' R
 have hc:InCap (-(C0+r0)) C0 ((blocks t W).add z (full u)):=by
   refine Blocks.mix_cap _ λk=>(cz.shift (tilt _ k)).mono ?_ ?_
   · linarith only [tilt_large k]
   · linarith only [tilt_nonpos k]
 have h:=W.zGZ J i l β
 rw [MV, <- ddv]
 refine (t.spread_ht_step (δ:=fund u s*blur u) W.K7 h.good ((W.Tp ..).act t)
   (λk=>mul_nonpos_of_nonneg_of_nonpos (jE u W.pos).le (tilt_nonpos k))
   (show 0<=fund u s*blur u by (have:=W.pos;have:=u.L_pos;have:=u.P_pos;unfold fund blur;positivity)) ?_ hz fz (by norm_num [C0,r0]) hc).trans
     (CZ AY ?_)
 · intro p q y hy
   rw [mul_sub]
   exact h.cost (not_lt.mp (λhk=>hy (h.zero hk)))
 · rw [sub_neg_eq_add]
   (have hp:=u.P_pos;have hl:=u.L_pos;have hs:=W.pos;rw[fund,blur,tol];field_simp;have h:=u.coefP (a:=20*A) (b:=44*A) (c:=C0+(C0+r0)) (by norm_num[A]) (by norm_num[C0,r0]);generalize u.P=P at h hp ⊢; generalize 44*A=n at h ⊢; generalize 20*A=m at h ⊢; linarith only[h,pow_pos hp n])
end Arch
section
open RankCircuits EC NSA Pas Jets Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Param
variable{u:Param}{E:Geo}{D:ActData E u}{S:Square D.script}
lemma Arch.Frame.Valid.auto {d:ℕ} [NeZero d] {F:Arch.Frame D d} {c:ℝ}
   (h:F.Valid c) (t:Tape S) [t.Register]
   {I:Set ℕ} {g:Grid d->Gate} (hg:∀ q,(g q).On I):
   t.Auto I (F.test g):=by
 let H:Subgroup Gate :=
   { carrier:={g | g.On I}
     mul_mem':=λha hb=>Gate.On.mul ha hb
     one_mem':=Gate.on_one _
     inv_mem':=λha=>Gate.On.inv ha }
 have he:=h.eligible (H:=H) hg
 exact⟨h.Vp g,he.supp,he.act t⟩
variable (t:Tape S) [t.Register]
 (J:ArchKit D.arena) {s:ℝ} (W:Workshop D s)
 {M:Type} (l:Layout u M)
 (i:Fin u.cap) (β:M->ℤ)
lemma Jets.Workshop.zGV:t.Auto l.bits (W.B4 J l i β):=by
 rw [Workshop.DL]
 exact(W.mJ J i).auto t (λ _=>l.shift_on _)
namespace Arch
variable[FlagTheory.{1}]
omit [t.Register] in
lemma qKx:Isometry (T t J W l i β):=isometry_warp _
lemma qc4:
  T t J W l i β ((blocks t W).flag (full u))=(blocks t W).flag (full u) :=
 (W.zG2 J l i β).offset (W.PQ ..).rat t (rows u)
lemma cap_step {a b:ℝ} {z:F t.Cut} (h:InCap a b z):
  InCap a b (step t J W l i β z):=by
 refine Blocks.cap_step _ _ _ (warp_mono _) ?_ h
 intro c
 exact(warp_shift ..).trans (HY (shift · c) (qc4 ..))
lemma simpleOn_step (U:Set t.Cut) (base:IsBasisLattice U)
  (hb:∀ k,(blocks t W).block k∈U)
  (hT:Set.MapsTo (t.act (W.B4 J l i β)).map U U)
  {z:F t.Cut} (hz:SimpleOn U z):
  SimpleOn U (step t J W l i β z):=by
 refine Blocks.simpleOn_step _ base hb _ (λx h => ?_) hz
 exact h.warp hT
variable{t W}{m:Meter (F t.Cut)}{z:F t.Cut}
lemma Clean.fits {T₀} (h:Clean t m W.port T₀ z):
  (blocks t W).Fits z :=
 λr=>((h.fresh r).sub hpSnd).split (bucket _ _)
lemma Symmetric.fits {I} (h:Symmetric t I z):
  (blocks t W).Fits z :=
 λr=>(t.blocks_split ..).mpr λ _ =>
  h.pure (Op.good_block ..) (Op.cost_block ..).le (Op.pure_block ..) r
lemma Candidate.qek (h:Candidate t m W.port z):
   Candidate t m W.port (step t J W l i β z):=by
 obtain ⟨I,hI⟩:=h.recipe
 let I':=I ∪ l.bits
 have recp:SimpleOn {U | t.Recipe m I' U} (step t J W l i β z):=by
   refine simpleOn_step t J W l i β _ (Tape.qhG ..)
     (λ _=>Tape.Recipe.proj (Op.good_block ..) (Op.pure_block ..) (Op.block_idem ..))
     (λ _ hx=>Tape.Recipe.map ((W.zGV t J l i β).mono ?_) hx)
     ⟨h.simple,λr=>(hI r).mono ?_⟩
   · exact Finset.coe_subset.mpr Finset.subset_union_right
   · exact Finset.coe_subset.mpr Finset.subset_union_left
 refine ⟨recp.simple,cap_step t J W l i β h.cap,⟨I',recp.mem⟩, ?_⟩
 obtain ⟨B,u,hB,hu⟩:=h.spare
 refine ⟨B,u,hB,λq hq => ?_⟩
 obtain ⟨ho,hf⟩:=hu q hq
 refine ⟨ho,(simpleOn_step t J W l i β _ (t.basis_fresh q) ?_
   (λ _ hx=>Tape.Fresh.map hx (W.PQ ..).rat (W.zG1 ..) ho)
   ⟨h.simple,hf⟩).mem⟩
 intro k
 unfold blocks
 rw [t.blocks_block, <- Hom.map_top]
 exact Tape.Fresh.top.map (Op.rat_block ..) (.block ..) (ho.sub_right hpSnd)
end Arch
end
namespace Arch
open RankCircuits EC NSA Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Param
variable [FlagTheory.{1}]
 {u:Param} {E:Geo} {D:ActData E u} {S:Square D.script}
 {t:Tape S} [t.Valid] {m:Meter (F t.Cut)}
 {J:ArchKit D.arena} {s:ℝ} {W:Workshop D s} {M:Type} {l:Layout u M}
variable{Y Y₀ X z:F t.Cut}
private lemma qu5 (hz:(blocks t W).Fits z) (hX:(blocks t W).Fits X):
  dist ((blocks t W).add z (full u)) ((blocks t W).add X (half u))
   <= dist z X+r0:=by
 rw [hz.add_eq_cadd,hX.add_eq_cadd]
 refine (dist_cadd_le ..).trans (CZ AY (t.Ic (by norm_num [r0,C0]) ?_))
 generalize W.K7=b
 (refine (askSt (adB1 (adB1 start D.S) b) _).use ?_;rintro ⟨⟨_,A⟩,b⟩)
 intro x
 simp only [half,full,Pi.smul_apply,smul_eq_mul,ddj]
 constructor <;> linarith[tilt_large (b x),tilt_nonpos (b x)]
private lemma zDC (a:Start t m W Y Y₀) (b:Comparator t J W l Y X):
  yB t (fund u s) X Y₀<=5*mist u^2:=by
 have hd:dist Y₀ X <= mist u+mist u :=
  (dist_triangle_right ..).trans (CZ a.close b.close)
 unfold yB
 have hs:spread t.ht Y₀/fund u s <= mist u^2:=by
  rw [UK (jE u W.pos),WU]
  exact a.spread_le
 exact(CZ (pow_le_pow_left₀ dist_nonneg hd 2) hs).trans_eq (by ring)
set_option maxRecDepth 4096 in
private lemma qX2 (ch:fZ t J W l) (hm:t.Calibrated m)
  (b:Comparator t J W l Y X)
  (c:Clean t m W.port l.mark.bits z)
  (hmin:∀ y,Candidate t m W.port y →
   yB t (fund u s) X z<= yB t (fund u s) X y+tol u)
  (i:Fin u.cap) (β:M->ℤ) (hβ:∀ x, |β x| <= u.r):
  movement t J W l i β z (full u)^2 ≤
   4*(tol u*(dist z X+r0+tol u/2)+2*tol u):=by
 have hz:=c.fits
 have hX:=b.symm.fits (W:=W)
 have e:=Blocks.step_energy (blocks t W) (full u) (T t J W l i β) (qKx t J W l i β)
  hz hX (1/2) (b.motion i β hβ)
 let y:=step t J W l i β z
 let R:=(blocks t W).flag (full u)
 have he:dist y X^2+2*(1 - 1/2)*(Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair y R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R) +
   movement t J W l i β z (full u)^2/4 ≤
   dist z X^2+tol u*(dist z X+r0+tol u/2) :=
  e.trans (CZ AY (MX
   (CZ (qu5 hz hX) AY) (by (have:=u.P_pos;unfold tol;positivity))))
 have hc:spread t.ht y/fund u s ≤
   spread t.ht z/fund u s+(Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair y R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R+tol u):=by
  refine (LY
   (ch i β z ⟨c.simple,c.toCandidate.small hm⟩ c.cap hz)
   (jE u W.pos).le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ (jE u W.pos).ne']
 specialize hmin y (c.toCandidate.qek J l i β)
 unfold yB at hmin
 linarith only[he,hc,hmin]
private lemma qX3 {N:ℕ} [NeZero N]
  (c:Clean t m W.port l.mark.bits z)
  (i:Fin u.cap) (β:M->ℤ):
  let H:=cadd z (W.offset t N)
  dist (T t J W l i β H) H <= movement t J W l i β z (full u) +
   2*(r0/N+r0/rows u):=by
 intro H
 let H':=(blocks t W).add z (full u)
 refine (dist_triangle4 _ (T t J W l i β H') H' H).trans ?_
 rw [(qKx t J W l i β).dist_eq,dist_comm H' H]
 have hd:dist H H'≤r0/N+r0/rows u:=by
  unfold H H'
  rw [c.fits.add_eq_cadd]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self,zero_add]
  exact W.qvc ..
 rw [GV (dist H H'),ddv, <- two_mul]
 exact CZ AY (by gcongr)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 810000 in
lemma descent (ch:fZ t J W l) (hm:t.Calibrated m)
   (seed:Seed t m J W l Y)
   (a:Start t m W Y Y₀) (b:Comparator t J W l Y X)
   {N:ℕ} [NeZero N] (hN:u.P^(100*A)<=N):
   ∃ z,Prepared t m J W l N Y z:=by
 have hc:=jE u W.pos
 obtain ⟨ε,he,hε⟩:∃ ε:ℝ,ε=tol u/\0<ε:=by
   unfold tol
   have ht:=u.P0
   generalize u.P=p at ht ⊢
   have hpos:0<p:=lt_of_lt_of_le daS ht
   exact ⟨_,rfl,by positivity⟩
 obtain ⟨z,c,hmin⟩:=a.candidate.qYP (ε:=ε) hm
   ((WV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small)
   D.room b.symm l.disj hc hε
 rw [he] at hmin
 have hz:=(hmin _ a.candidate).trans (CZ (zDC a b) AY)
 have hd:dist z X<=fog u/2:=by
   have hh:=HK (Tape.zCY (c.toCandidate.small hm)) hc.le
   have:=(YZ hh).trans hz
   (have hl:=u.L_pos;have hp:=u.P_pos
    have htol:tol u<=1/u.L^(0.5:ℝ):=by
      refine one_div_le_one_div_of_le (by positivity) ?_
      refine (Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.5:ℝ)<=1 by norm_num)).trans ?_
      rw [Real.rpow_one]
      exact u.LP.trans (le_self_pow₀ u.P0 (by norm_num [A]))
    have em:mist u^2=1/u.L^(0.5:ℝ):=by
      rw [mist,div_pow,one_pow,pow_two (u.L^(1/4:ℝ)),←Real.rpow_add hl]
      norm_num
    apply le_of_sq_le_sq _ (by unfold fog;positivity)
    refine this.trans ?_
    have e:=u.slackDivL XZ 0.5 0.2 24 (by norm_num) (by norm_num)
    rw [em,div_pow,fog,div_pow,one_pow,pow_two (u.L^(1/10:ℝ)),←Real.rpow_add hl,show (1/10:ℝ)+1/10=0.2 by norm_num]
    linarith only [htol,e])
 refine ⟨z,seed,c.avoids,c.fresh,c.simple,c.cap,?_,?_,?_⟩
 · exact (dist_triangle _ X _).trans ((CZ hd b.close).trans (by (rw [fog,mist];linarith only [u.slackDivL XZ (1/4) (1/10) 2 (by norm_num) (by norm_num)])))
 · change _<=fund u s
   have he:spread t.ht z/fund u s<=1 :=
     ((le_add_of_nonneg_left (sq_nonneg _)).trans hz).trans (by (have hl:=u.L_pos;have hp:=u.P_pos
                                                                 have htol:tol u<=1/u.L^(0.5:ℝ):=by
                                                                  refine one_div_le_one_div_of_le (by positivity) ?_
                                                                  refine (Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.5:ℝ)<=1 by norm_num)).trans ?_
                                                                  rw [Real.rpow_one]
                                                                  exact u.LP.trans (le_self_pow₀ u.P0 (by norm_num [A]))
                                                                 have em:mist u^2=1/u.L^(0.5:ℝ):=by
                                                                  rw [mist,div_pow,one_pow,pow_two (u.L^(1/4:ℝ)),←Real.rpow_add hl]
                                                                  norm_num
                                                                 have k:1/u.L^(0.5:ℝ)<=1/6:=one_div_le_one_div_of_le (by norm_num) (u.coefL (by norm_num) (by norm_num))
                                                                 rw [em]
                                                                 linarith only [htol,k]))
   exact (div_le_one hc).mp he
 · intro i β hβ H
   refine (qX3 (N:=N) c i β).trans ?_
   have hd':0<=dist z X:=dist_nonneg
   have hmv:movement t J W l i β z (full u)<=1/u.P^(9*A):=by
     (have hp:=u.P_pos;have hl:=u.L_pos
      have h1:tol u<=1:=(div_le_one (pow_pos hp _)).mpr (one_le_pow₀ u.P0)
      have h2:fog u<=1:=(div_le_one (Real.rpow_pos_of_pos hl _)).mpr (Real.one_le_rpow u.L0 (by norm_num))
      have e:dist z X+r0+tol u/2<=1e25:=by unfold r0 C0;linarith only [h1,h2,hd]
      apply le_of_sq_le_sq _ (by positivity)
      refine (qX2 ch hm b c hmin i β hβ).trans ?_
      have k:=MX e (show 0<=tol u by unfold tol;positivity)
      have w:1e26*tol u<=(1/u.P^(9*A))^2:=by
        rw [tol,div_pow,one_pow,←pow_mul,mul_one_div]
        exact u.divP (by norm_num [A]) (by norm_num)
      linarith only [k,w,show 0<=tol u by unfold tol;positivity])
   (have hp:=u.P_pos;have hr:=(QK u).1
    have ar:0<=r0:=by norm_num [r0,C0]
    have e:=ddU ar (pow_pos hp _) hr
    have f:=ddU ar (pow_pos hp _) hN
    have a:=u.divP (a:=9*A) (b:=8*A) (c:=3) (by norm_num [A]) (by norm_num)
    have a1:=u.divP (a:=45*A) (b:=8*A) (c:=6*r0) (by norm_num [A]) (by norm_num [C0,r0])
    have a2:=u.divP (a:=100*A) (b:=8*A) (c:=6*r0) (by norm_num [A]) (by norm_num [C0,r0])
    simp only [JJ] at e f a a1 a2 hmv ⊢
    linarith only[e,f,a,a1,a2,hmv])
end RFS.Arch
end
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
namespace Activation.Scene
open RankCircuits EC
section
open Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
open Jets
def PD (N:ℕ) [NeZero N] (Z:c.Flag) :=
 c.P.route (perm d c.l) (c.work N Z)
lemma idle {w:Workshop d (scale c.q)} {J:ArchKit d.arena}
  {s} {T} (h:Specs w J c.l s T) (zero:s.z=0) (N) [NeZero N] (Z:c.Flag):
  c.g5 N T Z=c.PD N Z:=by
 apply (isometry_warp (c.P.act T)).injective
 rw [g5,warp_unwarp,PD,show T=d.script.gates (perm d c.l)⁻¹ from
  funext (h.idle zero), <- BAction.route, <- c.P.route_mul,inv_mul_cancel,BAction.route_one]
set_option maxRecDepth 4096 in
lemma zOv (N:ℕ) [NeZero N] (Z:c.Flag):
  dist Z (c.work N Z) <= √(scale c.q)/u.L:=by
 rw [work,dist_comm,dist_cadd_left]
 have k:=c.Ha N
 have h:=dist_mono_left k.1 k.2
 rw [anchor_zero,dist_comm, <- size,dist_comm, <- size,size_anchor,
  dd4 (by (have:=u.L_pos;positivity)),show rate c.Flag=_ from
    (rate_F _).trans c.vol,actSlot_width] at h
 exact h.trans (by (rw[mul_one_div];exact LY (Real.sqrt_le_sqrt (by linarith only[scale_pos c.q])) u.L_pos.le))
variable[PriceTheory]{c}{w:Workshop d (scale c.q)}{N:ℕ}[NeZero N]{J:ArchKit d.arena}{Y Z:c.Flag}
set_option maxRecDepth 4096 in
lemma Primer.Ab (h:c.Primer w J N Y Z):
   dist (clip Y (-C0) C0) (c.work N Z) <= √(scale c.q)/u.L^(0.04:ℝ):=by
 refine (dist_triangle _ Z _).trans ?_
 rw [dist_comm _ Z]
 (have sq:=scale_pos c.q;have hl:=u.L_pos
  have h1:=u.slackDivL (Real.sqrt_nonneg (scale c.q)) 0.05 0.04 2 (by norm_num) (by norm_num)
  have h2:=u.slackDivL (Real.sqrt_nonneg (scale c.q)) 1 0.04 2 (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h2
  have e:dist Z (clip Y (-C0) C0) <= √(scale c.q)/u.L^(0.05:ℝ):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt sq.le,pow_two (u.L^(0.05:ℝ)),←Real.rpow_add hl,show (0.05:ℝ)+0.05=0.1 by norm_num]
    exact h.close
  linarith only[e,h1,h2,c.zOv N Z])
set_option maxRecDepth 4096 in
lemma Primer.zyS (h:c.Primer w J N Y Z):
  scale c.q/1e8<=Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.PD N Z) (c.showFlag c.signal):=by
 let x:=c.S.meter.f u c.l.y
 have r:=c.l.y.balanced
 have sc:c.signal=dil (√u.h / √u.g) x:=by
  unfold signal x Meter.f
  rw [dil_dil (by positivity) u.ratio_pos.le]
  congr 1
  unfold ratio
  have:=u.h_pos
  have:=u.g_pos
  field_simp
 have eq:c.P.route (perm d c.l) (c.showFlag x)=c.showFlag x:=by
  apply c.route_show
  intro σ
  exact c.S.meter.act_f _ _ r r (by simp [perm])
 rw [sc,c.show_dil,pair_dil_right (by positivity),PD, <- eq,BAction.pair_route]
 have sz:size (c.showFlag x)<=1e6 * √(scale c.q):=by
  have:size x^2=u.g/u.h:=by
   unfold x
   rw [c.S.meter.size_f_sq _ r,c.S.rate_state,FU]
   rfl
  rw [c.size_show,actSlot_width]
  (have sq:=scale_pos c.q;have e:size x<=1e6:=(by apply le_of_sq_le_sq _ (by norm_num);rw [this,u.g_real,mul_div_cancel_right₀ _ u.h_pos.ne'];norm_num);rw [WU (1e6:ℝ)];exact mul_le_mul (Real.sqrt_le_sqrt (by linarith only [sq])) e (size_nonneg _) (Real.sqrt_nonneg _))
 have err:Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0) C0) (c.showFlag x) -
   Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.work N Z) (c.showFlag x) <= scale c.q/100:=by
  refine (le_abs_self _).trans ((abs_pair_sub_left ..).trans ?_)
  refine (mul_le_mul h.Ab sz (size_nonneg _) (by (have:=u.L_pos;have:=(scale_pos c.q);positivity))).trans ?_
  (have sq:=scale_pos c.q;have hl:=u.L_pos;have h1:=u.coefL (a:=0.04) (c:=1e8) (by norm_num) (by norm_num);field_simp;rw [Real.sq_sqrt sq.le];linarith only [MX h1 sq.le])
 have k:scale c.q*0.1<=Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0) C0) (c.showFlag x) :=
  (actSlot_width _).ge.trans h.correlation
 refine le_trans (b:=(√u.h / √u.g)*(scale c.q*0.09)) (by (have sq:=scale_pos c.q;have hh:=u.h_pos;rw [u.g_real,Real.sqrt_mul (by norm_num:(0:ℝ)<=4e10),show √(4e10:ℝ)=2e5 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num];field_simp;norm_num)) ?_
 exact MX (by linarith only[err,k]) (by positivity)
end
section
open Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
section
open MeasureTheory
variable(v:Voucher d c.q)
private abbrev ask(t):=(v.plan.ramp t).probe v.plan.ok
private def shrunk:c.P.toBoard.Bases:=c.S.shrink c.slot (ask c v 0)
open Classical in
private lemma harness:Harness c.P v.w.gauge (shrunk c v) where
 ok:=v.w.gauge.ok
 fin:=c.S.shrink_fin ..
 le m:=c.S.shrink_le _ _ m
 ram m:=c.S.ram_le_shrink _ _ m
 extra _ i hi _ hx :=
  ((c.S.mem_shrink _ (ask c v 0)).mp hx).2 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
private lemma zlF (t):
  cut (c.ramp v.w v.N) t =
   c.S.web c.slot (ask c v t).block (ask c v t).thinner:=by
 rw [ramp,offset, <- (c.Nd v.w v.N).add_eq_cadd,Blocks.cut_add,Blocks.glue]
 refine iSup_congr λi => ?_
 rw [c.Bl v.w v.N (c.Yd v.N v.w _),c.PF]
 rfl
private lemma zLt:
  tally (c.critical.receipt (shrunk c v) (Harness.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.ramp v.w v.N)) (-(4*C0)) (2*C0) =
   v.plan.ticket c.S.fee:=by
 refine integral_congr_ae (Filter.Eventually.of_forall λt => ?_)
 beta_reduce
 rw [cut_warp (v.w.gauge.ok.bijective _),zlF]
 exact (c.S.fee_extra (s:=c.slot) (p:=ask c v t)
  ((v.plan.valid t).mono c.menu)).symm
variable{c}[PriceTheory]{J:ArchKit d.arena}{Y Z:c.Flag}
set_option maxRecDepth 4096 in
private lemma input (h:c.Primer v.w J v.N Y Z):
   tally (c.critical.receipt (shrunk c v) (Harness.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)) (-3*C0) (2*C0) ≤
     scale c.q*u.X+v.plan.ticket c.S.fee:=by
 have rg:=(v.w.gauge.ok.Ggood 0).rat
 have s:=(h.qUS.Qk rg).stock
 have le:=(harness c v).le
 calc
   _<=tally (c.critical.receipt (shrunk c v) (Harness.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)) (C0 + -(4*C0)) (C0+2*C0) :=
     tally_sub_le s.simple (λt=>c.funded.receipt_nonneg le (s.mem t))
       (by norm_num [C0]) (by norm_num [C0])
   _<=tally c.critical.balance Z (-C0) C0+_:=by
     rw [h.qSY,warp_cadd,c.qE5 v.w v.w.gauge.ok h.fresh]
     exact c.funded.tally_receipt le h.masked.stock
       ((c.qUV ..).Qk rg).stock h.cap
       (((c.qlt ..).warp _).2.trans (anchor_mono (by (simp only [C0];have:=u.L_pos;field_simp;nlinarith [u.ubL,u.L_pos]))))
       (by norm_num [C0]) (by norm_num [C0])
   _<=_:=CZ h.cost (zLt c v).le
variable{s:Switch d.arena c.M}{T:d.script.Bop}
private lemma qMH (h:c.Primer v.w J v.N Y Z) (spec:Specs v.w J c.l s T):
  Bridge c.P s v.w.gauge T (c.load v.w v.N Z):=by
 intro m hot
 obtain ⟨X,p,j,o,r⟩:=spec.ram m.1 hot m.2
 have e:=λσ=>(p σ).finalEligible
 exact ⟨X,λσ=>(e σ).rat,λσ=>(j σ).1.integral,c.full.uT e,o,
  h.zea (c.jP spec).rat p,r⟩
private lemma output (h:c.Primer v.w J v.N Y Z) (spec:Specs v.w J c.l s T):
  tally c.critical.balance
    (warp (c.P.act (v.w.gauge.G 0)) (cadd (c.g5 v.N T Z) (c.offset v.w v.N)))
    (-3*C0) (2*C0) ≤
   scale c.q*u.X+v.plan.ticket c.S.fee+scale c.q*u.X^40:=by
 have op:=c.jP spec
 rw [← op.Oq v.N]
 have vol:c.P.obj.vol <= scale c.q:=c.vol.le.trans (by
  rw [actSlot_width];exact mul_le_of_le_one_right (scale_pos _).le (by norm_num))
 refine (launch c.P c.full vol (harness c v) (qMH v h spec)
  op.bijective op.rat (op.commute (v.w.gauge.ok.Gpure 0) (λσ=>⟨_,rfl⟩))
  ?_ ((h.qUS.Qk (v.w.gauge.ok.Ggood 0).rat).stock)).trans
  (CZ (input v h) AY)
 refine (c.full.clears op.rat (by (have:=u.X_pos;have:=(scale_pos c.q);positivity)) spec.clears _).mono ?_
 have hc:c.P.capacity=(actSlot c.q).nu:=by
  rw [Plate.capacity,c.vol]
  exact (actSlot c.q).rate_mul
 rw [hc,mul_right_comm]
 exact mul_le_of_le_one_left (by (have:=u.X_pos;have:=(scale_pos c.q);positivity)) (by linarith[(actSlot_nu_bounds c.q).2])
lemma Primer.qlg (h:c.Primer v.w J v.N Y Z)
  (ticket:v.plan.ticket c.S.fee <= scale c.q*u.L^4)
  (spec:Specs v.w J c.l s T):
  tally c.critical.balance (c.g5 v.N T Z) (-(2*C0)) (2*C0) ≤
   scale c.q*u.X^41:=by
 have op:=c.jP spec
 refine (c.exhibit v.w v.N v.w.gauge.ok v.dvd v.many
  (h.qUU op.rat).stock (op.fresh h.TT)).trans ?_
 refine (MX (output v h spec) (by norm_num)).trans ?_
 refine (MX (CZ (CZ AY ticket) AY)
  (by norm_num)).trans ?_
 (have sq:=scale_pos c.q;have a:=u.LpowX (n:=4) (by decide);have b:=le_self_pow₀ u.X0 (by decide:40≠0);linarith only[MX a sq.le,MX b sq.le,MX (u.coefX (a:=40) (b:=41) (c:=192) (by decide) (by norm_num)) sq.le])
end
variable(w:Workshop d (scale c.q))(N:ℕ)[NeZero N](m:FinEmb d.K d.arena.p)
def mist:ℝ := √(scale c.q*u.P)/u.L^(0.03:ℝ)
lemma qrL:
  rate (F (c.day m).bar.Cut)=u.P*(actSlot c.q).width:=by
 rw [rate_F,(c.day m).grade.total_eq]
 exact HY (u.P * ·) c.vol
lemma qKu {a b} {x:c.Flag} (hx:InCap a b x):InCap a b ((Board.Eye.iris (c.day m)) x) :=
 Cross.Run.push_cap (c.day m).grade.toPush hx
structure Translation (V:d.script.Bop):Prop where
 ok (σ):Translate w (d.script.emb m σ) (V σ)
namespace Translation
variable{c w m}{V:d.script.Bop}(h:c.Translation w m V)
include h
lemma pure:V.Pure:=λσ=>(h.ok σ).pure
lemma turn:(c.day m).Turn V :=
 (c.day m).turn (λσ=>(h.ok σ).rat) (h.pure.safe _)
  (λσ=>Op.Supported.mono (h.ok σ).inv_pure
   (Set.singleton_subset_iff.mpr c.l.safe.one_mem))
  (λσ=>(h.ok σ).unit) (λσ=>(h.ok σ).here)
lemma qBk {x:c.Flag} (hx:∀ t,c.P.Fresh w.probe (cut x t)):
  warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) x)=(Board.Eye.iris (c.day m)) x:=by
 refine warp_eq λt => ?_
 rw [(c.day m).cut_iris]
 exact (c.day m).map_trace_le h.turn.valid
  (hx t h.turn.valid.rat h.pure (λσ=>(h.ok σ).onPort))
variable{N}
set_option maxRecDepth 4096 in
lemma qXF (fine:u.P^(100*A)<=N):
   dist (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.offset w N))) ((Board.Eye.iris (c.day m)) (c.offset w N))<=c.mist:=by
 have cap:=c.qKu m (c.Ja w N)
 have leak (t):gap (cut (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.offset w N))) t) (cut ((Board.Eye.iris (c.day m)) (c.offset w N)) (t - 1/u.L))<=0:=by
   rw [cut_warp h.turn.bijective]
   apply le_of_eq
   apply gap_of_le
   refine (c.day m).qUe h.turn.valid (λσ => ?_) t
   obtain ⟨Q,_,_,d,k⟩:=(h.ok σ).narrow
   exact ⟨Q,d,λx y g e=>w.qgZ fine (k x y g e)⟩
 refine le_of_sq_le_sq ?_ (by (unfold mist;have:=u.L_pos;positivity))
 refine (Arch.dist_sq_of_leakage (by norm_num [r0,C0]) (cap.warp _) cap
   (by simp) (by (have:=u.L_pos;positivity)) leak).trans ?_
 rw [c.qrL,actSlot_width,mul_zero,zero_add]
 (have sq:=scale_pos c.q;have hp:=u.P_pos;have hl:=u.L_pos;rw[mist,div_pow,Real.sq_sqrt (PU sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl];have e:=u.slackDivL (PU sq hp).le 1 (0.03+0.03) (2*r0*0.1) (by norm_num) (by norm_num[r0,C0]);rw[Real.rpow_one] at e;simp only[JJ] at e ⊢; linarith only[e])
lemma motion (fine:u.P^(100*A)<=N)
  {x:c.Flag} (hx:∀ t,c.P.Fresh w.probe (cut x t)):
  dist (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N)))) ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N)))<=c.mist:=by
 have he:(Board.Eye.iris (c.day m)) (cadd x (c.offset w N))=cadd ((Board.Eye.iris (c.day m)) x) ((Board.Eye.iris (c.day m)) (c.offset w N)) :=
  (c.day m).Gf (c.bG w N hx) _
 rw [he,warp_cadd,h.qBk hx]
 refine (dist_cadd_le ..).trans ?_
 rw [dist_self,zero_add]
 exact h.qXF fine
end Translation
lemma qKt {x y:c.Flag}
  (hx:∀ t,c.P.Fresh w.probe (cut x t))
  (hy:∀ t,c.P.Fresh w.probe (cut y t)):
  dist ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N))) ((Board.Eye.iris (c.day m)) (cadd y (c.offset w N)))=dist ((Board.Eye.iris (c.day m)) x) ((Board.Eye.iris (c.day m)) y) :=
 (c.day m).qva (c.bG w N hx) (c.bG w N hy) _
end
open Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
open Jets MeasureTheory
variable{c}[PriceTheory]
private lemma Q5.paid {X:c.Cut} (h:c.Q5 X) (hx:c.S.Mask c.slot X):
  c.S.paid c.S.view c.dose.hist c.slot X ≤
   (actSlot c.q).rate*(c.cash*len X+(actSlot c.q).width*(scale c.q/u.P)):=by
 refine (c.dose.paid_bound hx).trans (MX ?_
  (actSlot c.q).rate_pos.le)
 have one (v): -Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.showFlag (c.dose.Q v)) (indic X) ≤
   c.cash*len X+(actSlot c.q).width*(scale c.q/u.P):=by
  linarith only [(abs_le.mp (h.qx8 v)).1]
 refine (dci (λv _ =>
  MX (one v) (VPlace.weight_pos v).le)).trans_eq ?_
 rw[← deu,VPlace.sum_weight,FU]
set_option maxRecDepth 4096 in
lemma Q5.cost {X:c.Cut} (h:c.Q5 X) (hx:c.S.Mask c.slot X):
   c.dose.cost c.slot X<=c.critical.balance X+scale c.q/u.P:=by
 let r:=(actSlot c.q).rate
 let m:=(actSlot c.q).width
 let e:=scale c.q/u.P
 let p:=Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.dose.quoteOn c.slot) (indic X)
 let b:=c.S.paid c.S.view c.dose.hist c.slot X
 have price:c.critical.price X=(c.dose.can c.slot m).price X+b :=
   c.S.price_paid c.S.view c.dose.hist c.slot _ hx.good
 have qp:p <= m*e - c.cash*len X :=
   le_sub_iff_add_le.mpr (abs_le.mp h.qx9).2
 have err:b+r*p<=e:=calc
   _<=_:=CZ (h.paid hx)
     (MX qp (actSlot c.q).rate_pos.le)
   _=(2*(r*m))*e:=by dsimp [r,m,e];ring
   _<=e:=mul_le_of_le_one_left (by unfold e;(have:=u.P_pos;have:=(scale_pos c.q);positivity)) (by
     unfold r m
     rw [(actSlot c.q).rate_mul]
     linarith [(actSlot_nu_bounds c.q).2])
 change c.critical.mass - (c.dose.can c.slot m).price X+r*p ≤
   c.critical.mass - c.critical.price X+e
 rw [price]
 linarith only[err]
variable(v:Voucher d c.q){J:ArchKit d.arena}{Y Z:c.Flag}{s:Switch d.arena c.M}{T:d.script.Bop}
set_option maxRecDepth 4096 in
lemma Primer.test (h:c.Primer v.w J v.N Y Z) (tensor:c.Tensor)
  (ticket:v.plan.ticket c.S.fee <= scale c.q*u.L^4)
  (spec:Specs v.w J c.l s T):
  c.Test (c.g5 v.N T Z):=by
 have op:=c.jP spec
 have m:=h.qUU op.rat
 refine ⟨m.simple,h.qls T,m.mem, ?_⟩
 have white (t):c.Q5 (cut (c.g5 v.N T Z) t):=by
  obtain ⟨_,_,w⟩:=h.qnH tensor
  exact zNM (λ _=>(w _).white) op.rat (λσ=>(op.eligible σ).supp) op.bijective _
 refine (tally_mono m.simple m.simple (g:=λX=>c.critical.balance X+scale c.q/u.P)
  (λt _=>Q5.cost (white t) (m.mem _))).trans ?_
 refine (tally_add m.simple c.critical.balance (λ _=>scale c.q/u.P) _ _).le.trans ?_
 rw [tally_const _ _ (by norm_num [C0])]
 refine (CZ (h.qlg v ticket spec) AY).trans ?_
 (have sq:=scale_pos c.q;have hp:=u.P_pos;rw[← mul_div_assoc (2*C0 - -(2*C0)),WU _ (scale c.q),mul_div_assoc,← MV];apply MX _ sq.le;have v:(2*C0 - -(2*C0))/u.P<=1:=(div_le_one hp).mpr (by norm_num[C0];linarith only[u.ubP]);linarith only[v,u.coefX (a:=41) (b:=51) (c:=2) (by decide) (by norm_num),one_le_pow₀ u.X0 (n:=41)])
end RFS.Activation.Scene
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
abbrev qMN(α:Sort*) {S:Space} [Law α S]:=S
open ScaleSeq
variable[Regime z]{m:Mill z}
structure Job (m:Mill z) extends Request m where
 pool:Pool z
 ok:toRequest.Valid pool
 double:(Hom.id V+Hom.id V).Injective
namespace Job
variable(p:Job m)
lemma legal_guard:LD p.guardMap:=p.ok.legal_guard
lemma legal_src:LD p.src:=p.ok.legal_src
lemma legal_tube:LD p.tube:=p.ok.legal_tube
lemma legal_rate:LD p.rate:=p.ok.legal_rate
lemma legal_target:LD p.target:=p.ok.legal_target
instance:z.G.Small p.guards:=p.ok.guards_small.mono
 ((show EjS 18<=EjS 50 from
  (HQ 18).1.change
   ((X5 (Ej_gap (i:=18) (j:=50) (by decide))).change (HQ 50).2)).trans
  (Regime.high (z:=z)))
instance:z.G.Small p.tests:=p.ok.tests_small.mono (by
 refine le_trans ?_ (Regime.high (z:=z))
 have u:=Slack_growth 550000000
 have h:Slack 550000000<=Ej 50:=u.2.2.1.trans
  (by rw [u.2.2.2,← (dd9 50).2.1];exact (dd9 50).1)
 exact (KW 550000000).1.change
  ((M4 u.1.le h).trans (HQ 50).2))
structure Seat where
 X:m.C.Obj
 guardMap:p.guards->((WD X X))
 src:p.tests->m.C.Obj
 tube:∀ j,(WD (src j) (X.pow p.K))
 bare:qas X
 bare_src:∀ j,qas (src j)
 epi:∀ j,(tube j).Surjective
 guards_ok:LD guardMap
 src_ok:LD src
 tube_ok:LD tube
namespace Seat
instance:Law p.Seat (qMN (Σ X:m.C.Obj,(p.guards->((WD X X))) ×
  (Σ S:p.tests->m.C.Obj, ∀ j,(WD (S j) (X.pow p.K))))) :=
 Law.pull (β:=Σ X:m.C.Obj,(p.guards->((WD X X))) ×
  (Σ S:p.tests->m.C.Obj, ∀ j,(WD (S j) (X.pow p.K))))
  (λs=>⟨s.X,s.guardMap,s.src,s.tube⟩)
instance:AllLegal p.Seat :=
 ⟨λs i=>⟨legal_all s.X i,s.guards_ok i,s.src_ok i,s.tube_ok i⟩⟩
lemma legal_X:LD (@X z _ m p):=T4 λ _ _ h=>h.1
lemma legal_src:LD (@src z _ m p):=T4 λ _ _ h=>h.2.2.1
lemma legal_tube:LD (@tube z _ m p):=T4 λ _ _ h=>h.2.2.2
end Seat
abbrev base:p.Seat where
 X:=p.V
 guardMap:=p.guardMap
 src:=p.src
 tube:=p.tube
 bare:=p.ok.bareV
 bare_src:=p.ok.bare_src
 epi:=p.ok.epi
 guards_ok:=p.ok.legal_guard
 src_ok:=p.ok.legal_src
 tube_ok:=p.ok.legal_tube
variable{p}
abbrev Seat.pow (a:p.Seat) (I:SB.{0}) [z.G.Small I]:p.Seat where
 X:=a.X.pow I
 guardMap i:=(a.guardMap i).pow I
 src j:=(a.src j).pow I
 tube j:=zKe (a.tube j)
 bare:=a.bare.pow I
 bare_src j:=(a.bare_src j).pow I
 epi j:=(a.X.powSwap ..).surjective.comp (by
  rw [← del,Hom.pow_range,(a.epi j).range]
  exact HX.Obj.Sub.pi_top (PW _))
 guards_ok:=by
  refine T4 λT j hj => ?_
  exact (((((Hom.legal_pow T).app (C4 a.X T)).app (C4 a.X T)).app
   (a.guards_ok.map hj)).app (C4 I T)).app (E5 λ _=>‹z.G.Small I›)
 src_ok:=by
  refine T4 λT j hj => ?_
  exact (((HX.Obj.legal_pow T).app (a.src_ok.map hj)).app (C4 I T)).app
   (E5 λ _=>‹z.G.Small I›)
 tube_ok:=by
  refine T4 λT j hj => ?_
  exact (((((((qQH T).app (C4 a.X T)).app (a.src_ok.map hj)).app
   (C4 p.K T)).app (C4 I T)).app (E5 λ _=>(inferInstance:z.G.Small p.K))).app
   (E5 λ _=>‹z.G.Small I›)).app (a.tube_ok.map hj)
abbrev deck(p:Job m) (I:SB.{0}) [z.G.Small I]:=p.base.pow I
structure Moves (a b:p.Seat) (f:(WD a.X b.X)):Prop where
 clean:Clean f
 guards (i):f.comp (a.guardMap i)=(b.guardMap i).comp f
 lift (j):∃ g:(WD (a.src j) (b.src j)),Clean g ∧
  (f.pow p.K).comp (a.tube j)=(b.tube j).comp g
namespace Moves
lemma good {f:(WD p.V p.V)} (h:p.Good f):Moves p.base p.base f :=
 ⟨h.1,h.2.1,λj =>
  let ⟨g,_,hg⟩:=h.2.2
  ⟨g j,hg j⟩⟩
lemma id (a:p.Seat):Moves a a (Hom.id a.X) :=
 ⟨.id a.bare,by simp,λj=>⟨_,.id (a.bare_src j),by simp⟩⟩
lemma zero (a b:p.Seat):Moves a b 0 :=
 ⟨.zero a.bare b.bare,λi=>by apply Hom.ext;intro u;simp,
   λj=>⟨_,.zero (a.bare_src j) (b.bare_src j),by apply Hom.ext;intro u;simp⟩⟩
variable{a b c:p.Seat}{f:(WD a.X b.X)}
lemma comp {g:(WD b.X c.X)} (k:Moves b c g) (h:Moves a b f):
  Moves a c (g.comp f) where
 clean:=k.clean.comp h.clean a.bare c.bare
 guards i:=by rw [dap,h.guards,← dap,k.guards,dap]
 lift j:=by
  obtain ⟨_,cf,ef⟩:=h.lift j
  obtain ⟨_,cg,eg⟩:=k.lift j
  exact ⟨_,cg.comp cf (a.bare_src j) (c.bare_src j),by
   rw[←Hom.pow_comp,dap,ef,← dap,eg,dap]⟩
end EllipticRank.Flux.Job.Moves
end
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:SB.{0}}[z.G.Small I][z.G.Small J]
scoped instance small_top {G:TD} (K:SB.{0}) [h:G.Small K]:
 (⊤ : Obs G).q.Small K:=h
namespace Seat
variable(a:p.Seat)
def atKey (j:p.tests) (k:p.K):(WD (a.src j) a.X) :=
 (Hom.eval _ k).comp (a.tube j)
lemma GZ (j:p.tests) (k:p.K):
   (a.pow I).atKey j k=(a.atKey j k).pow I:=by
 apply Hom.ext;intro x;apply HX.Obj.El.pi_ext;intro i
 simp(disch:=(first | assumption | exact PW _)) [atKey,pow,zKe]
end Seat
lemma Wx {a b:p.Seat} {j:p.tests} {f:(WD a.X b.X)}
   {g:(WD (a.src j) (b.src j))}
   (e:∀ k,f.comp (a.atKey j k)=(b.atKey j k).comp g):
   (f.pow p.K).comp (a.tube j)=(b.tube j).comp g:=by
 apply Hom.ext;intro x;apply HX.Obj.El.pi_ext;intro k
 simp
 simpa (disch:=(first | assumption | exact PW _)) [Seat.atKey] using
   HY (λh:(WD _ _)=>h x) (e k)
namespace Moves
variable(a:p.Seat)
private lemma qpk {G:TD} {κ:Sig G} {C:HX G κ} {X Y:C.Obj}
  {I:SB.{0}} [G.Small I] (f:WD X Y) (i:I):
  (Hom.eval (λ _=>Y) i).comp (f.pow I)=f.comp (Hom.eval (λ _=>X) i) :=
 Hom.ext λ _=>by simp
private lemma qhl {X:m.C.Obj} (x:qas X) (i:I):
  Clean (Hom.eval (λ _:I=>X) i) :=
 Clean.spell (Spell.eval (λ _:I=>X) i) (x.pow I) x
private lemma qlS {X Y:m.C.Obj} {K:SB.{0}} [z.G.Small K] (t:WD Y (X.pow K)) (i:I):
  ((Hom.eval (λ _:I=>X) i).pow K).comp (zKe t) =
   t.comp (Hom.eval (λ _:I=>Y) i) :=
 Hom.ext λu=>HX.Obj.El.pi_ext λk=>by simp[zKe]
lemma eval (i:I):Moves (a.pow I) a (Hom.eval (λ _:I=>a.X) i):=by
 refine ⟨qhl a.bare i,λj=>qpk (a.guardMap j) i, ?_⟩
 intro j
 exact⟨Hom.eval (λ _:I=>a.src j) i,qhl (a.bare_src j) i,qlS (a.tube j) i⟩
lemma single (i:I):Moves a (a.pow I) (Hom.single (λ _=>a.X) i) where
 clean := .spell (Spell.single (λ _=>a.X) i (PW a.X)) a.bare (a.pow I).bare
 guards j:=by
  apply Hom.ext;intro x
  simp [Seat.pow,Hom.pow_single]
 lift j :=
  ⟨Hom.single (λ _=>a.src j) i, .spell (Spell.single (λ _=>a.src j) i (PW (a.src j))) (a.bare_src j) ((a.pow I).bare_src j),
   Wx λk=>by
    rw [Seat.GZ]
    apply Hom.ext;intro x
    simp[Hom.pow_single]⟩
lemma actZ {D:TD} [D.Small I] [D.Small J] (h:D<=z.G) (F:D.MatZ I J):
  Moves (a.pow J) (a.pow I) (Hom.actZ h a.X F) where
 clean := .spell (.actZ ..) (a.pow J).bare (a.pow I).bare
 guards i:=(ddS h (a.guardMap i) F).symm
 lift j :=
  ⟨Hom.actZ h (a.src j) F,
   .spell (.actZ ..) ((a.pow J).bare_src j) ((a.pow I).bare_src j),
   Wx λk=>by rw[Seat.GZ,Seat.GZ,ddS]⟩
lemma add {b c:p.Seat} {f g:(WD b.X c.X)} (h:Moves b c f) (k:Moves b c g):
   Moves b c (f+g) where
 clean:=h.clean.add k.clean b.bare c.bare
 guards i:=calc
   _=f.comp (b.guardMap i)+g.comp (b.guardMap i):=by apply Hom.ext;intro u;simp
   _=_:=by rw [h.guards,k.guards];apply Hom.ext;intro u;simp
 lift j:=by
   obtain ⟨_,hf,ef⟩:=h.lift j
   obtain ⟨_,hg,eg⟩:=k.lift j
   refine ⟨_,hf.add hg (b.bare_src j) (c.bare_src j),?_⟩
   rw [Hom.pow_add]
   calc
     _=(f.pow p.K).comp (b.tube j)+(g.pow p.K).comp (b.tube j):=by apply Hom.ext;intro u;simp
     _=_:=by rw[ef,eg];apply Hom.ext;intro u;simp
end EllipticRank.Flux.Job.Moves
end
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
structure Ask (z:Plates false) (r:Scope z.toParams) where
 grid:GridAction z.toSheets
 pages:Pages z
 total:Total z
 W:(ND ℕ)
 mod:r.L.Mod W
 top:z.C.Zone z.w
 bounded:Bounded z grid W top
 pos:0<z.unit
 discount:(Much z.h.v z.rate.val 1)
 strict:r.L<z.G
 thin:Oracle.Thin z.G.v
 low:Oracle.Low r.L
 compiler:Pairing z.C z.H z.Q.red z.Q.ht
 room:(Much r.L.v 1 compiler.cold.A)
 S:Obj.{0}
 menu:S->z.C.Zone z.w
 legal_menu:LD menu
 range (i):z.den<=menu i/\menu i<=top
variable{z:Plates false}{r:Scope z.toParams}
structure Outcome (a:Ask z r) where
 b:KitParts r.drop
 pages:Pages b.out
 render:Render z r b
 discount:(Much b.out.h.v b.out.rate.val 1)
 grid:GridAction b.out.toSheets
 menu:a.S->b.out.C.Zone b.out.w
 legal_menu:LD menu
 menu_matches (i x):(render.V x).Matches
  (z.restrict (a.menu i) x) (b.out.restrict (menu i) x)
 good (i):GoodCut z a.grid (a.menu i)->GoodCut b.out grid (menu i)
 top:b.out.C.Zone b.out.w
 top_all (u):u<=top
 bounded:Bounded b.out grid a.W top
 total:Total b.out
 strut (x y M) (h:Descends (z.V x) (z.V y) (a.grid.strut M)):
  ∃ h':Descends (b.out.V x) (b.out.V y) (grid.strut M),
   (render.V x).Maps (render.V y) h.hom h'.hom
 ht_MM (s x y A):
  (AlmostLE r.L.v ((b.out.height (b.out.MM s x y A)).val) ((z.height (z.MM s x y A)/z.unit).val))
namespace Outcome
variable{a:Ask z r}(o:Outcome a)
abbrev trial:Trial true:=⟨o.b.out,o.pages⟩
abbrev qzK (p:PricePage o.b.out):Factory :=
 ⟨o.trial,o.render.one,o.discount,p⟩
open ScaleSeq
lemma meshSale (q:QuoteSheet) (h:MeshSale z q) (e:r.L=SlackS 600000000):
  MeshSale o.b.out q:=by
 intro j c hx hy A hA
 rw [o.render.one,div_one]
 change (AlmostLE (Slack 600000000) _ (z.limit c))
 have H:=h j hx hy A hA
 have K:=o.ht_MM c.s c.x c.y A
 rw [e] at K
 subst c
 exact(K.shrink (KW 600000000).2).trans H
end EllipticRank.Low.Outcome
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Tropic Steps
namespace RankCircuits.Square
open RankCircuits.Growth RankCircuits.Tropic Steps NSA Growth HX HX.Obj Yard Curve Curve.Bundle SaleRow
open scoped CastFees
namespace Station.Ticket
open Params Chassis Sheets Plates Trial Factory
variable{z:Station}{s:Slot}{x y:(nF ℝ)}{n:ℕ}{i:(nF ℕ)}
 (a:z.Ticket s x i) (b:z.Ticket s y i)
 (A:Fin (n+1)->z.branch)
lemma bench:z.Bench (a.deck (z.untwist i .canon)) (z.perron s x i):=
 .mk _ a.straight
include a in
lemma zkb(ha:∀j,z.CheapB (A j)):
  (((block n (z.perron s x i)).prod (z.perron s y i)).preimage
   (stripe (λj=>z.br s (A j))).graph).zone=z.MMN s x y A:=by
 let k:=stripe (λj=>z.column s x (A j));let g:=z.ver s (z.powMat z.q (-i))
 have e:(stripe (λj=>z.br s (A j))).comp (block n (z.perron s x i)) =
   g.comp (-k):=by
  unfold k column;rw[zEJ,neg_neg,comp_stripe,stripe_block];congr 1;funext j
  have h:(z.br s (A j)).comp g=g.comp (z.br s (A j)):=
   z.br_scalar_comm a.live a.seat.cheapNeg (ha j)
  rw[perron,<-dap,h,dap]
 unfold MMN;congr 1;apply HX.Obj.Sub.ext;intro v;simp[rowN];rw[<-Hom.comp_apply,e,Hom.comp_apply,perron,Hom.comp_apply,Hom.neg_apply]
 exact⟨λh=>neg_eq_iff_add_eq_zero.mp (a.turnBack.1 h),λh=>
  HY g.apply (neg_eq_iff_add_eq_zero.mpr h)⟩
lemma qqz{P H B:z.G.R}{v:(nF ℝ)}(h:(lE z.h.v ((P+B:z.G.R)) ((H:(nF ℝ)))))(k:H<=z.G.res v)(m:z.G.Mod v):
  (lE z.r.v ((P:(nF ℝ))) (v-B)):=by
 have p:=B35.weaken z.gaps.2.2.2.2.1.le h;have j:=B35.resLe z.rG.le m k;refine B35.move (B35.seq p j) ?_;rw[dbX];linarith only[]
variable(price:PriceN z.toPlates n)
 (app:(Grow z.G.v 1 s.mu)) (hd:z.Dyad s)
 (ha:∀j,z.OkB (A j)) (hc:∀j,z.CheapB (A j)) (ht:∀j,z.htB (A j)<=0)
include price app hd ha hc ht
lemma qjo(hw:(lE z.sharp.v (x+z.credit) y)):
  ((a.deck (z.untwist i .canon)).rack n).Budget z.r (b.deck (z.untwist i .canon))
   ((z.ver s z.bank).comp (stripe (λj=>z.br s (A j))))
   (y*s.nu+z.K0*s.self-b.base):=by
 have l:z.CheapB (z.vert z.bank):=by simpa using z.bank_cheap
 have t(j):z.CheapB (z.booked (A j)):=by
  change z.CheapB (z.vert z.bank*A j);exact Params.CheapB.mul l (hc j)
 rw[comp_stripe,show(λj=>(z.ver s z.bank).comp (z.br s (A j))) =
   (λj=>z.br s (z.booked (A j))) from funext λj=>
    (z.br_mul a.live l (hc j)).symm]
 have h:=(a.bench.rack n).pole_le b.bench (stripe (λj=>z.br s (z.booked (A j))));rw[<-base,zkb a _ t] at h;refine⟨AY,?_⟩
 have k:z.height (z.MMN s x y (λj=>z.booked (A j)))<=z.G.res (y*s.nu+z.K0*s.self):=
  price A a.live app a.wide b.wide hd ha ht hw
 exact qqz h k
  (((b.wide.1.2.mono z.dg35).mul ((Slot.nu35 a.live.mod).mono z.dg35)).add
   ((B35.unif z.bound_K0.2 z.G).mul ((Slot.self35 a.live.mod).mono z.dg35)))
lemma qwm:
   ((a.deck (z.untwist i .canon)).rack n).Budget z.r
    (a.deck (z.advance (z.untwist i .canon))) (stripe (λj=>z.br s (A j))) (z.tax s):=by
 have c:z.Ticket s (x+z.credit) i:=⟨a.live,⟨⟨NV a.wide.1.1 z.credit_ok.1,a.wide.1.2.add z.credit_ok.2⟩,
   a.wide.2.trans (YZ z.credit_ok.1)⟩,a.seat⟩
 have k:=z.worn_canon.untwist a.seat
 have g:=a.arrow_ver c (z.worn_advance k) k
   (show z.OK z.bank from z.ok_natMat _) (by(apply W5;linarith only[bank_ht z.toParams]))
   (λp hp=>z.bank_flies _ _ _ hp)
 have l:=z.ver_full a.live z.bank_cheap z.bank_full
 have left:((z.ver s z.bank).inv l).comp (z.ver s z.bank)=Hom.id _:=by
   apply HX.Hom.ext;intro v;simp
 have h:=((g.budget AY).inverse _ (by apply HX.Hom.ext;intro v;simp) left).comp
   (a.qjo c A price app hd ha hc ht (by(apply W5;linarith only[])))
 rw[<-dap,left,Hom.id_comp,<-base,AV,WU z.credit] at h;have e:=a.shift (z.worn_advance k) k;rw[<-base,<-a.rent_add] at e;have m:=(a.wide.1.2.mono z.dg35).mul ((Slot.nu35 a.live.mod).mono z.dg35);have d:=B35.plus (B35.right AY e) a.rent_lower
 have q:=B35.plus (B35.left z.rG.le (A1 m))
   (B35.right z.rG.le (z.index_advance a.live k))
 apply h.relax;refine B35.move (B35.plus d q) ?_;simp only[dbX,da7];linarith only[z.tax_covers s]
end Ticket
open Terrace Params Chassis Sheets Plates Trial Factory
variable(z:Station){s:Slot}{x:(nF ℝ)}{n:ℕ}{M N:Swatch}
lemma zz2(price:PriceN z.toPlates n)(hs:s.Mod z.u)(hd:z.Dyad s)(app:(Grow z.G.v 1 s.mu))(hm:z.Worn M)(hn:z.Worn N)(A:Fin (n+1)->z.branch)(ha:∀j,z.OkB (A j))(ht:∀j,z.htB (A j)<=0)(route:∀j,z.Route s M N (A j)):
  ((z.slot s x M).rack n).Budget z.u (z.slot s x N)
   (stripe (λj=>z.br s (A j))) (z.tax s):=by
 have r(j):z.CheapB (A j):=z.d.mod_zero.of_between (z.priceB_nonneg _) ((z.priceB_le (ha j)).trans (ht j));have k:z.Live s:=z.live hs;have l:=z.worn_canon.untwist (seat z s);obtain⟨P,t,p,y⟩:=common_lower s l hm;obtain⟨Q,w,q,c⟩:=common_upper s (z.worn_advance l) hn;have a:=((z.slot_shrink k x t l p).rack n).bill;have b:=(z.slot_shrink k x (z.worn_advance l) w q).bill
 have h:((z.slot s x P).rack n).Budget z.u (z.slot s x Q)
   (stripe (λj=>z.br s (A j))) (z.tax s):=by
  rw[show z.tax s=0+z.tax s+0 by ring]
  rw[<-Hom.comp_id (stripe _),<-Hom.id_comp ((stripe _).comp _)];apply b.comp;apply Budget.comp _ a;rw[z.slot_eq k,z.slot_eq k];exact(Ticket.qwm _ A price app hd ha r ht).coarsen (by(exact dah (λ _u1=>_u1 b.left)))
 exact h.refine (Grow.trans (Grow.weaken (z.tax_std s)) ((Slot.self35 hs).mono z.ur35)) ((z.slot_shrink k x t hm y).rack n)
  (z.slot_shrink k x hn w c) (λv hv=>
   ⟨_,zB2 (λj=>z.slot_spec_br k hv _ _ (hm _ hv) (hn _ hv) (r j) (route j v hv))⟩)
end RankCircuits.Square.Station
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> oI,NSA.Pin21.adB1-> aB,NSA.Pin21.ask-> aA,NSA.Pin21.askWire-> aW,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits.NSA.Pin21
section
open RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
lemma qaj{Γ:Type*}{C:Context Γ}{I J:oI.{0}}{a b:Γ->Type}{f:Arr I J}{F:∀t,a t->b t}(hI:Val C I a)(hJ:Val C J b)(hf:Val C f F){d:Γ->Type 1}{g:∀t,d t}(r:(λt=>a t->GermKit.D.{0})=d)(e:HEq (λt i=>GermKit.D.mk (b t) (F t i)) g):
  Val C (opack (λi=>ibox (f i))) g:=by
 subst d;obtain rfl:=eq_of_heq e;constructor;intro j s h
 refine opack_rep I Dyn.{0} (λi=>ibox (f i)) _ _
  (λt i=>GermKit.D.mk (b (s t)) (F (s t) i)) (hI.get h) (rep_std _ GermKit.D.{0}) ?_
 intro k l y hy;have n:=(hJ.get h).reidx l;exact rep_ibox n (P8 ((hI.get h).reidx l) n ((hf.get h).reidx l) hy)
lemma zGa{t:FQ.Input}{I:oI.{0}} [t.G.Small I] {R S:t.sig.Wire}
  (f:(Arr I (t.Map R S)))
  (split:by refine pred (aB (aB (aB (aB (aB pS t.f) I) S.val) R.val) f) ?_;exact(λρ=>
    ∃d:(ρ.1.1.1.2->ρ.1.1.2.Sig) →ₗ[ρ.1.1.1.1.2.g.𝕜] ρ.1.2.Sig,
     d.comp (LinearMap.pi ρ.2)=LinearMap.id))
  {H:HX t.G t.sig} {x:H.Pin ⊤ R} (h:∀i,H.act (f i) x=0):x=0:=by
 obtain⟨g,e⟩:∃g:t.sig.Arr (Knobs.pi λ _:I=>S) R,
    g.comp (Knobs.tuple (W:=λ _=>S) (λi=>f i))=Knobs.id R:=by
  obtain⟨R,_⟩:=R;obtain⟨S,b⟩:=S
  have pw:=t.packs (λ _:I=>⟨S,b⟩);(revert split;revert pw;refine(aW (aB (aB (aB (aB (aB (aB pS I) t.f) (Input.many t λ(x:NSA.Obj.El I)=>⟨S,b⟩).val) S) R) f) _ (d:=?_)).use ?_;(constructor;(apply impV;(apply W4;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh4)));(exact(pR qh3)));(exact(pR C3)));(apply packInterD;(case hi=>(exact(pR qh4)));(case hj=>(apply Q2;(apply Y1;apply W1;(exact(pR qh3)))));(case hf=>intro;(apply F4;(exact C3);rfl;rfl));rfl;rfl)));(apply impV;(apply W4;(apply Y1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh3)));(exact(pR qh4)));(exact C3));(exact L2));(exact here)));(apply someV;(case h=>(apply Q2;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh3)));(exact(pR C3)));(exact L2))));(case k=>intro;apply laterV;(apply eqV;(apply K1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh4)));(exact C3));(exact(pR qh3)));(exact C3));(exact here));(apply K1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh4)));(exact C3));(exact(pR qh3)));(exact(pR qh5)));(apply packInterD;(case hi=>(exact(pR qh5)));(case hj=>(apply Q2;(apply Y1;apply W1;(exact(pR qh4)))));(case hf=>intro;(apply F4;(exact(pR C3));rfl;rfl));rfl;rfl));(apply qaj;(exact(pR qh5));(apply Q2;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh4)));(exact C3));(exact(pR C3))));(exact L2);rfl;rfl));rfl;rfl));rfl;rfl);(apply K1;(apply Y1;(apply Y1;apply W1;(exact(pR qh4)));(exact C3));rfl;rfl));(dsimp +instances only[imB1,im,Sigma.casesOn] <;> rfl))))));rintro⟨⟨⟨⟨⟨⟨_,I⟩,cap1⟩,cap2⟩,S⟩,R⟩,f⟩ pw split)
  change Type at I;change Frame at cap1;change Shape cap1.g at cap2 S R;change I->R.Hom S at f;change ∃a:Finite I,cap2=Shape.pi (λ _:I=>S) at pw;obtain⟨a,e⟩:=pw;subst cap2;simp;exact split
 have:H.act (Knobs.tuple (W:=λ _=>S) (λi=>f i)) x=0:=
  Pin.pi_ext (hW:=PW S) (λa=>by
    erw [Pin.eval_act_tuple (PW S) (G4 f),h]
    simp)
 rw[<-H.act_id x,<-e,HX.act_comp,this];simp
lemma qdU{Γ:Type*}{C:Context Γ}{I:oI}{J:Γ->Type _}(hi:Val C I J){X:oI}{Y:Γ->Type _}(hx:Val C X Y){f:Arr I X}{F:∀t,J t->Y t}(hf:Val C f F){i:I}{j:∀t,J t}(h:Val C i j):
  Val C (ieval f i) (a:=Y) (λt=>F t (j t)):=
 ⟨λg=>P8 (hi.get g) (hx.get g) (hf.get g) (h.get g)⟩
lemma qeD(P:Production)(S:P.Shape)(F:P.Panel S):
  letI:Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
  ∃d:(P.Path->S.Sig) →ₗ[(P.stage.g P.shard).𝕜] F.Sock.Sig,
   d.comp (LinearMap.pi F.spool)=LinearMap.id:=
 by
  letI:Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
  exact⟨F.tape.symm.toLinearMap,LinearMap.ext (λx=>F.tape.symm_apply_apply x)⟩
lemma zCR{B:HX z.G z.feed.sig}{x:B.Pin ⊤ z.Sock}(h:∀a,B.act (z.spool a) x=0):x=0:=by
 refine zGa (t:=z.feed) (I:=z.Path) (R:=z.Sock) (S:=z.B0)
   (by refine(imB1 (aB (aB (aB pS z.p) z.B0.val) z.panel) _).pick ?_;exact(λR=>Production.Panel.spool R.2)) ?_ ?_
 · (refine(aA (aB (aB (aB pS z.p) z.B0.val) z.panel) _).use ?_;rintro⟨⟨⟨_,P⟩,S⟩,F⟩);exact qeD P S F
 · intro a
   convert h a using 2
   (refine(aA (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) a) _ (d:=?_)).use ?_;(constructor;(apply eqV;(apply qdU;(apply Q2;(apply Y1;apply W1;(exact(pR C3))));(apply Q2;(apply Y1;(apply Y1;(apply Y1;apply W1;(apply K1;(apply Y1;apply W1;(exact(pR C3)));rfl;rfl));(apply K1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR C3)));(exact C3));(exact L2));rfl;rfl));(exact C3)));(apply K1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR C3)));(exact C3));(exact L2));rfl;rfl);(exact here));(apply K1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR C3)));(exact C3));(exact L2));(exact here));rfl;rfl)));intro _);rfl
variable{A:z.feed.sig.Wire}
def P9{B:HX z.G z.feed.sig}(U:B.Zone z.Sock)(f:z.Via z.Sock A):=
 ∀a,U.image (z.spool a)=⊥ \/ ∃g:z.Via A z.B0,z.spool a=g.comp f
variable{z}{f:z.Via z.Sock A}
lemma P9.dim{B:HX z.G z.feed.sig}{U:B.Zone z.Sock}(h:z.P9 U f):(U.image f).dim=U.dim:=by
 refine Zone.dim_image_of_inj λx hx e=>z.zCR λa=> ?_
 rcases h a with l | ⟨g,r⟩
 ·simpa only[l,Zone.mem_bot] using dce (z.spool a) hx
 ·rw[r,HX.act_comp,e];simp
variable{U:z.C.Zone z.Sock}
lemma P9.red(h:z.P9 U f)(p):z.P9 (z.base.red₂ p U) f:=by
 intro a
 rcases h a with l | r
 · left;refine eq_bot_iff.mpr ((z.base.Q.image_red_le p U _).trans ?_)
   rw[l,QBar.red_bot]
 ·right;exact r
lemma P9.zoE(h:z.P9 U f)(p):
  z.base.red₂ p (U.image f)=(z.base.red₂ p U).image f:=by
 refine(dbw (z.base.Q.image_red_le ..) ?_).symm;rw[(h.red p).dim,QBar.dim_red,QBar.dim_red,h.dim]
variable(z)
lemma zGl(h:∀a,a≠z.here->U.image (z.spool a)=⊥):
  z.P9 U z.pull:=by
 intro a;by_cases eq:a=z.here
 ·subst a;right;exact⟨Knobs.id (K:=z.feed.sig.toKnobs) _,by(refine(aA (ad (ad (ad pS z.p) z.B0.val) z.panel) _).use ?_;intro _);rfl⟩
 ·left;exact h a eq
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits.NSA.Pin21 RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run)[PrismAPI][z.toPlayhouse.OffBook][z.Starry]
lemma Zo{k}{f:Advert z.toPlayhouse}(h:f.Fit)(s:f.Print k){a}(e:f.width a=0):
  (z.cable k).image (z.spool a)=⊥ := by
 have v:z.axis 0=⊥ := by
  rw[<-ddp,z.dims z.size_zero,db7,mul_zero]
 have t:=z.sheath h s a;rw[e,v] at t;exact eq_bot_iff.mpr t
lemma zGi{x}(hx:z.Size x):
   z.P9 (z.cable (z.N3 x)) z.pull:=by
 refine z.zGl λa ne=>
   z.Zo (z.KS hx) (z.ZM z.v hx).stamp ?_
 rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
 · have h:j≠0:=λe=>ne (HY _ e)
   rw[Advert.BR,Playhouse.cube,Playhouse.card_x' _ _ _ _ _ h]
 by_cases g:j=0
 · simpa only[Playhouse.there,g,Playhouse.cube,Playhouse.wI] using
     (z.cube x).zY
 ·exact(z.cube x).yY g
variable{s x y A}
lemma zGk(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(hA:z.K2 A):
   z.P9 (z.cable (z.Z6 s x y A)) z.both:=by
 have u:=λa=>z.Zo (z.uI hs hx hy hA) (z.BM z.v hs hx hy hA).stamp (a:=a)
 letI:z.feed.knobs.Coherent:=FQ.Input.instCoherentKnobs z.feed
 intro a
 rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
 · by_cases h:j=0
   ·subst j;right;exact⟨Knobs.fst z.B0 z.B0,(Knobs.Coherent.fst_pair z.pull z.push).symm⟩
   · left;exact u _ ((Advert.BR ..).trans (z.card_x' _ _ _ _ h))
 · by_cases h:j=0
   ·subst j;right;exact⟨Knobs.snd z.B0 z.B0,(Knobs.Coherent.snd_pair z.pull z.push).symm⟩
   ·left;exact u _ (Advert.yY _ h)
lemma zcy(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(hA:z.K2 A):
  z.l7 s x y A<=(z.axis x).prod (z.axis y):=by
 have u:=z.sheath (z.uI hs hx hy hA) (z.BM z.v hs hx hy hA).stamp;have l:=u z.here;have r:=u z.there;rw[Advert.zNZ,Playhouse.Ma] at l;rw[Advert.zY,Playhouse.wI] at r;refine dcP.mpr λ _ h=> ?_;rw[both,des,Zone.mem_prod,dc9,ddr];exact⟨l (dce _ h),r (dce _ h)⟩
lemma zcx(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(hA:z.K2 A):
  z.base.unit*(z.G.res x+z.G.res y-z.G.res s.mu)<=(z.l7 s x y A).dim:=by
 have m:z.G.Mod s.mu:=z.H8
  ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans hs.1⟩
 have a:=z.H8 hx;have b:=z.H8 hy;rw[l7,(z.zGk hs hx hy hA).dim,<-ddt a b,<-Scale.res_sub (a.add b) m];exact z.Bg (z.BM z.v hs hx hy hA) ((a.add b).sub m)
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> hH,HX.Obj.prod-> hO,NSA.Legal-> lL,NSA.Obj-> oI,NSA.fixed-> nF,HX.Hom.id-> vZ,NSA.Scale.sum-> va,HX.Knobs.prod-> vq,HX.Obj.pi-> q0
namespace OAI.NumberTheory.EllipticRank
section
open RankCircuits.NSA Pin21
namespace Low
open RankCircuits NSA Growth HX
section
local instance nI1:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}
class Sized (h:Hall r) (t:Tune r.G r.L):Prop where
 fits (a:r.sig.Wire):t.Fits (h.box a).dim
namespace Film
def len(U:Film h a)(t:Tune r.G r.L):r.L.R:=t.score U.montage.dim
def Same(t:Tune r.G r.L)(U V:Film h a):Prop:=EqAt (t.zoom ⊤) U.montage V.montage
variable{U V W:Film h a}
@[simp] theorem Same.refl:U.Same t U:=EqAt.refl _
lemma Same.symm(e:U.Same t V):V.Same t U:=EqAt.symm e
lemma Same.trans(e:U.Same t V)(f:V.Same t W):U.Same t W:=EqAt.trans e f
variable[Sized h t]
lemma cu(U:Film h a):t.Fits U.montage.dim:=(Sized.fits (h:=h) (t:=t) a).of_le U.montage.dim_nonneg<|Sub.dim_mono le_top
lemma ZB(U:Film h a):t.Span U.montage.dim (U.len t):=U.cu.span
lemma qjz:lL (λa (U:Film h a)=>U.len t):=by
 refine vD λ _ bX0 bH0=>vB λP bR1 U hU=> ?_;let a:=λj=>bX0<|bR1 j;have k:Plot a:=bH0.reindex bR1;apply dbS.mpr
 exact Tune.legal_score ((Sub.legal_dim.map<|h.legal_box.map k).app<|(Film.legal_montage.map k).app hU).asLegal λi=>(U i).cu
lemma To(U V:Film h a):t.Span (U.montage.leak V.montage) (U.len t-(U⊓V).len t):=by unfold Sub.leak;rw[<-montage_inf];exact U.ZB.sub (U⊓V).ZB
lemma Bf(U V:Film h a)(s:Obs r.L):LeAt (t.zoom s) U.montage V.montage↔s.Vanish (U.len t-(U⊓V).len t):=Sub.leAt_iff_vanish.trans<|(U.To V).vanish s
lemma HJ:LeAt (t.zoom ⊤) U.montage V.montage↔U.len t=(U⊓V).len t:=by rw[Bf,vanish_top,sub_eq_zero]
lemma len_mono(e:LeAt (t.zoom ⊤) U.montage V.montage):U.len t<=V.len t:=by rw[HJ.mp e];apply(U⊓V).ZB.le V.ZB;rw[montage_inf];exact Sub.dim_mono inf_le_right
lemma Same.len(e:U.Same t V):U.len t=V.len t:=vt (len_mono e.1)<|len_mono e.2
lemma detect(e:LeAt (t.zoom ⊤) U.montage V.montage)(s:Obs r.L):LeAt (t.zoom s) V.montage U.montage↔s.Vanish (V.len t-U.len t):=by
 have q:V⊓U=U⊓V:=by apply byFrame;simp[inf_comm]
 rw[Bf,q,<-HJ.mp e]
lemma specialize(e:LeAt (t.zoom ⊤) U.montage V.montage)(s:Obs r.L):LeAt (t.zoom s) U.montage V.montage:=by rw[Bf,HJ.mp e,sub_self];rw[Obs.vanish_iff,zero_div,qR];exact ddX _
lemma Same.mem(e:U.Same t V){s:Obs r.L}(x:(h.box a).El (t.zoom s)):((U.montage).contains x)↔((V.montage).contains x):=⟨λhx=>specialize e.1 s hx,λhx=>specialize e.2 s hx⟩
lemma rank(U:Film h a)(f:r.sig.Arr a b):(U.ker f).len t+(U.image f).len t=U.len t:=by apply((U.ker f).ZB.add (U.image f).ZB).eq U.ZB;rw[montage_ker,montage_image,Hom.dim_inf_ker_add_image]
omit [Sized h t] in
lemma jQ(e:∀x:(h.box a).El (t.zoom ⊤),((U.montage).contains x)↔((V.montage).contains x)):U.Same t V:=⟨λx=>(e x).mp,λx=>(e x).mpr⟩
lemma Same.image(e:U.Same t V)(f:r.sig.Arr a b):(U.image f).Same t (V.image f):=jQ (by simp[ql,e.mem])
lemma Same.ker(e:U.Same t V)(f:r.sig.Arr a b):(U.ker f).Same t (V.ker f):=jQ (by simp[e.mem])
lemma Same.prod(e:U.Same t V){X Y:Film h b}(k:X.Same t Y):(U.prod X).Same t (V.prod Y):=jQ (by simp[e.mem,k.mem])
lemma Same.pi{I:qx}[r.L.Small I]{A:I->r.sig.Wire}{U V:∀i,Film h<|A i}(hA:lL A)(hU:lL U)(hV:lL V)(e:∀i,(U i).Same t<|V i):(pi U).Same t (pi V):=by have:(t.zoom ⊤).q.Small I:=inferInstanceAs<|r.L.Small I;refine jQ λx=> ?_;rw[h.mem_pi hA hU,h.mem_pi hA hV];exact forall_congr' λi=>(e i).mem _
end Film
end
section
local instance nI2:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}
structure wz (h:Hall r) (t:Tune r.G r.L) where
 OK:∀{a:r.sig.Wire},Film h a->Prop
 sat {a':r.sig.Wire} {U V:Film h a'}:U.Same t V->OK U->OK V
 bot {a':r.sig.Wire}:OK (⊥ : Film h a')
 top {a':r.sig.Wire}:OK (⊤ : Film h a')
 image {x y} {U:Film h x} (f:r.sig.Arr x y):OK U->OK (U.image f)
 ker {x y} {U:Film h x} (f:r.sig.Arr x y):OK U->OK (U.ker f)
 prod {x y} {U:Film h x} {V:Film h y}:OK U->OK V->OK (U.prod V)
 pi {I:qx} [r.L.Small I] {A:I->r.sig.Wire} {U:∀i,Film h<|A i}:
  lL A->lL U->(∀i,OK<|U i)->OK (Film.pi U)
 Stock:∀{I:oI.{3}} {A:I->r.sig.Wire},(∀i,Film h<|A i)->Prop
abbrev Hall.seat(h:Hall r)(t:Tune r.G r.L)(s:Obs r.L)(a:r.sig.Wire):=(h.box a).El<|t.zoom s
def Film.seen(U:Film h a)(t:Tune r.G r.L)(s:Obs r.L):AddSubgroup (h.seat t s a):={carrier:={x | ((U.montage).contains x)} ,add_mem':=U.montage.add_mem,zero_mem':=U.montage.zero_mem,neg_mem':=U.montage.neg_mem
}
structure wm (p:wz h t) (a:r.sig.Wire):Type 1 where
 repr:∀s,AddSubgroup<|h.seat t s a
 length:r.L.R
 source:∃U:Film h a,p.OK U/\repr=U.seen t/\length=U.len t
variable{p:wz h t}
structure Plays (U:Film h a) (u:wm p a):Prop where
 repr:u.repr=U.seen t
 size:u.length=U.len t
def wm.out(u:wm p a):Film h a:=u.source.choose
lemma wm.play(u:wm p a):Plays u.out u:=⟨u.source.choose_spec.2.1,u.source.choose_spec.2.2⟩
lemma wm.mP(u:wm p a):p.OK u.out:=u.source.choose_spec.1
instance:Law (wm p a) h.filmSpace.witness:=Law.present Plays
instance:AllLegal (wm p a):=⟨λu=>legal_present (legal_all u.out) u.play⟩
lemma Plays.plot{I:Probe}{A:I->r.sig.Wire}{u:∀i,wm p<|A i}:Plot u↔∃U:∀i,Film h<|A i,Plot U /\ ∀i,Plays (U i) (u i):=plot_present _ u
lemma Plays.legal{I:oI}[Testable I]{A:I->r.sig.Wire}{u:∀i,wm p<|A i}:lL u↔∃U:∀i,Film h<|A i,lL U /\ ∀i,Plays (U i) (u i):=legal_family_present_iff _ u
def wz.cast(p:wz h t)(U:Film h a)(j:p.OK U):wm p a:=⟨_,_,U,j,rfl,rfl⟩
lemma wz.plays(p:wz h t)(U:Film h a)(j:p.OK U):Plays U (p.cast U j):=⟨rfl,rfl⟩
namespace Plays
variable{U V:Film h a}{u v:wm p a}
lemma watch(e:Plays U u){s}(x:h.seat t s a):x∈u.repr s↔((U.montage).contains x):=by rw[e.repr];rfl
lemma eq(e:Plays U u)(k:Plays U v):u=v:=by have h:=e.repr.trans k.repr.symm;have g:=e.size.trans k.size.symm;cases u;cases v;cases h;cases g;rfl
lemma incl(e:Plays U u)(k:Plays V v)(s):u.repr s<=v.repr s↔LeAt (t.zoom s) U.montage V.montage:=by rw[e.repr,k.repr];rfl
lemma En(e:Plays U u)(k:Plays V v)(h:u.repr ⊤ = v.repr ⊤):U.Same t V:=⟨(e.incl k _).mp h.le,(k.incl e _).mp h.ge⟩
lemma same(e:Plays U u)(k:Plays V u):U.Same t V:=e.En k rfl
lemma ok(e:Plays U u):p.OK U:=p.sat (u.play.same e) u.mP
variable[Sized h t]
lemma yq(e:Plays U u)(k:U.Same t V):Plays V u:=⟨funext λ _=>SetLike.ext λx=>(e.watch x).trans<|k.mem x,e.size.trans k.len⟩
lemma h5(e:Plays U u)(k:Plays V v):u=v↔U.Same t V:=⟨λh=>e.En k (by rw[h]),λg=>(e.yq g).eq k⟩
end Plays
variable[Sized h t]
lemma wm.qkV(u v:wm p a)(e:u.repr ⊤ = v.repr ⊤):u=v:=(u.play.h5 v.play).mpr<|u.play.En v.play e
lemma wm.legal_length:lL (@length r h t p):=by refine vD λ _ bX0 bH0=>vB λP bR1 u hu=> ?_;let a:=λj=>bX0<|bR1 j;have k:Plot a:=bH0.reindex bR1;obtain⟨U,l,e⟩:=Plays.plot.mp hu;simp only[(e _).size];exact((Film.qjz (t:=t)).map k).app l
end
section
local instance nI3:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}{p:wz h t}{U:Film h a}{u:wm p a}
namespace wm
def bot(p:wz h t)(a:r.sig.Wire):wm p a:=p.cast ⊥ p.bot
lemma legal_bot:lL (wm.bot p):=vD λ _ _ a=>Plays.plot.mpr ⟨_,Film.legal_bot.map a,λ _=>p.plays ..⟩
lemma u7:Plays ⊥ (bot p a):=p.plays ..
def image(u:wm p a)(f:r.sig.Arr a b):wm p b:=p.cast (u.out.image f)<|p.image f u.mP
def ker(u:wm p a)(f:r.sig.Arr a b):wm p a:=p.cast (u.out.ker f)<|p.ker f u.mP
def prod(u:wm p a)(v:wm p b):wm p (vq a b):=p.cast (u.out.prod v.out)<|p.prod u.mP v.mP
variable[Sized h t]
lemma yP(e:Plays U u)(f:r.sig.Arr a b):Plays (U.image f) (image u f):=(p.plays ..).yq<|(u.play.same e).image f
lemma RV(e:Plays U u)(f:r.sig.Arr a b):Plays (U.ker f) (ker u f):=(p.plays ..).yq<|(u.play.same e).ker f
lemma Xj(e:Plays U u){V:Film h b}{v:wm p b}(k:Plays V v):Plays (U.prod V) (prod u v):=(p.plays ..).yq<|(u.play.same e).prod<|v.play.same k
lemma legal_image:lL (λa b (u:wm p a) (f:r.sig.Arr a b)=>u.image f):=by refine vD λ _ bX0 bH0=>vB λ _ bR1 bX1 bH1=>vB λ _ bR2 bX2 bH2=>vB λP bR3 f hf=> ?_;let a:=λj=>bX0<|bR1<|bR2<|bR3 j;have h:Plot a:=((bH0.reindex bR1).reindex bR2).reindex bR3;let b:=λj=>bX1<|bR2<|bR3 j;have k:Plot b:=(bH1.reindex bR2).reindex bR3;let u:=λj=>bX2<|bR3 j;have l:Plot u:=bH2.reindex bR3;obtain⟨U,s,e⟩:=Plays.plot.mp l;exact Plays.plot.mpr ⟨_,(((Film.legal_image.map h).app k).app s).app hf,λi=>yP (e i) _⟩
lemma legal_ker:lL (λa b (u:wm p a) (f:r.sig.Arr a b)=>u.ker f):=by refine vD λ _ bX0 bH0=>vB λ _ bR1 bX1 bH1=>vB λ _ bR2 bX2 bH2=>vB λP bR3 f hf=> ?_;let a:=λj=>bX0<|bR1<|bR2<|bR3 j;have h:Plot a:=((bH0.reindex bR1).reindex bR2).reindex bR3;let b:=λj=>bX1<|bR2<|bR3 j;have k:Plot b:=(bH1.reindex bR2).reindex bR3;let u:=λj=>bX2<|bR3 j;have l:Plot u:=bH2.reindex bR3;obtain⟨U,s,e⟩:=Plays.plot.mp l;exact Plays.plot.mpr ⟨_,(((Film.legal_ker.map h).app k).app s).app hf,λi=>RV (e i) _⟩
lemma legal_prod:lL (λa b (u:wm p a) (v:wm p b)=>u.prod v):=by refine vD λ _ bX0 bH0=>vB λ _ bR1 bX1 bH1=>vB λ _ bR2 bX2 bH2=>vB λP bR3 v hv=> ?_;let a:=λj=>bX0<|bR1<|bR2<|bR3 j;have h:Plot a:=((bH0.reindex bR1).reindex bR2).reindex bR3;let b:=λj=>bX1<|bR2<|bR3 j;have l:Plot b:=(bH1.reindex bR2).reindex bR3;let u:=λj=>bX2<|bR3 j;have s:Plot u:=bH2.reindex bR3;obtain⟨U,r,e⟩:=Plays.plot.mp s;obtain⟨V,t,k⟩:=Plays.plot.mp hv;exact Plays.plot.mpr ⟨_,(((Film.legal_prod.map h).app l).app r).app t,λi=>Xj (e i)<|k i⟩
variable{I:qx}[r.L.Small I]{A:I->r.sig.Wire}
lemma bu(u:∀i,wm p<|A i):∃v:wm p (Knobs.pi A),lL A->∀U:∀i,Film h<|A i,lL U->(∀i,Plays (U i)<|u i)->Plays (Film.pi U) v:=by
 have:=E2 r.L I
 by_cases k:lL A/\lL u
 · obtain⟨j,s⟩:=k
   obtain⟨V,l,f⟩:=Plays.legal.mp s
   exact⟨p.cast _<|p.pi j l λi=>(f i).ok,λ _ U hU e=>(p.plays ..).yq<|Film.Same.pi j l hU λi=>(f i).same<|e i⟩
 ·exact⟨bot ..,λj U hU e=>(k ⟨j,Plays.legal.mpr ⟨U,hU,e⟩⟩).elim⟩
def pi(u:∀i,wm p<|A i):wm p (Knobs.pi A):=(bu u).choose
lemma Wj{u:∀i,wm p<|A i}{U:∀i,Film h<|A i}(hA:lL A)(hU:lL U)(e:∀i,Plays (U i)<|u i):Plays (Film.pi U) (pi u):=(bu u).choose_spec hA U hU e
lemma legal_pi:lL (@pi r h t p _):=by
 refine vD λ _ bX0 bH0=>vB λ _ bR1 bX1 bH1=>vB λ _ bR2 bX2 bH2=>vB λP bR3 u hu=> ?_;let I:=λj=>bX0<|bR1<|bR2<|bR3 j;have v:Plot I:=((bH0.reindex bR1).reindex bR2).reindex bR3;let sm:=λj=>bX1<|bR2<|bR3 j;have _sm:Plot sm:=(bH1.reindex bR2).reindex bR3;let A:=λj=>bX2<|bR3 j;have q:Plot A:=bH2.reindex bR3
 have:∀i,Testable (I i):=λi=> @E2 r.L _<|sm i
 obtain⟨U,w,e⟩:=select2 v.asLegal (λi j U=>Plays U<|u i j)
  (λ _ _ _ l _ k=>Plays.legal.mp (vD λ _ _ x=>(hu.asLegal.map<|l.map x).app<|k.map x))
 have s:=dbS.mpr w
 exact Plays.plot.mpr ⟨_,(((Film.legal_pi.map v).app _sm).app q).app s,λi=>Wj (q.legal i) (s.legal i)<|e i⟩
end wm
end
local instance nI4:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}
lemma cL{s:Obs r.L}(t:Tune r.G r.L){I:oI}[s.q.Small I]:(t.zoom s).q.Small I:=inferInstanceAs<|s.q.Small I
local instance nI5:vk (@cL):= @cL
open wm
variable[Sized h t]
def wz.theater(p:wz h t):HX r.L r.sig where
 Pin:=h.seat t
 Zone:=wm p
 repr s u:=u.repr s
 length u:=u.length
 act f:=(h.shift f).apply
 act_add:=by intros;simp
 act_id:=by intros;simp
 act_comp:=by intros;simp
 act_add_map:=by intros;dsimp only;rw[Hall.shift_add];simp
 ext:=wm.qkV
 length_mono u v:=by
  rw[u.play.incl v.play,u.play.size,v.play.size];exact Film.len_mono
 detect s u v:=by
  rw[u.play.incl v.play,v.play.incl u.play,u.play.size,v.play.size];exact λk=>Film.detect k s
 botZone:=wm.bot p
 imageZone:=wm.image
 cutZone:=wm.ker
 prodZone:=wm.prod
 repr_bot a s:=by ext;simp[u7.watch]
 repr_image u f _ y:=by
  simp[(yP u.play f).watch,ql,u.play.watch]
 repr_cut u f _ x:=by
  simp[(RV u.play f).watch,u.play.watch]
 repr_prod u v _ z:=by
  simp[(Xj u.play v.play).watch,u.play.watch,v.play.watch]
 rank_length u f:=by
  rw[(RV u.play f).size,(yP u.play f).size,u.play.size];exact Film.rank _ _
 pinSpace s:=(h.B.pinSpace<|t.zoom s).witness
 zoneSpace:=h.filmSpace.witness
 legal_zero s:=vD λ _ _ a=>Obj.legal_zero.map<|h.legal_box.map a
 legal_add s:=vD λ _ _ a=>vB λ _ u _ x=>vB λ _ v _ y=>
  ((Obj.legal_add.map<|h.legal_box.map<|(a.reindex u).reindex v).app<|x.reindex v).app y
 legal_act s:=by
  refine vD λ _ _ a=>vB λ _ u _ b=>vB λ _ v _ f=>
   vB λ _ w _ x=> ?_
  have A:=((a.reindex u).reindex v).reindex w;have B:=(b.reindex v).reindex w;have F:=((h.legal_shift.map A).app B).app<|f.reindex w;exact(((Hom.legal_apply.map<|h.legal_box.map A).app<|h.legal_box.map B).app F).app x
 legal_length:=wm.legal_length
 legal_botZone:=wm.legal_bot
 legal_imageZone:=wm.legal_image
 legal_cutZone:=wm.legal_ker
 legal_prodZone:=wm.legal_prod
 lift_image {s I A B u f y} hA hB hu hf hy k:=by
  obtain⟨U,hU,e⟩:=Plays.legal.mp hu
  obtain⟨x,hx,d⟩:=Hom.lift_image (λi=>h.shift<|f i) (λi=>(U i).montage)
   y λi=>by simpa[(yP (e i) _).watch] using k i
   (vD λ _ _ x=>h.legal_box.map<|hA.map x)
   (vD λ _ _ x=>h.legal_box.map<|hB.map x)
   (vD λ _ _ x=>((h.legal_shift.map<|hA.map x).app<|hB.map x).app<|hf.map x)
   (vD λ _ _ x=>(Film.legal_montage.map<|hA.map x).app<|hU.map x) hy
  exact⟨x,hx,λi=>⟨((e i).watch _).mpr (d i).1,(d i).2⟩⟩
 tuple:=h.tuple
 piZone:=wm.pi
 legal_tuple s:=by
  refine vD λ _ bX0 bH0=>vB λP bR1 sm _sm=> ?_;let I:=λj=>bX0<|bR1 j;have hI:Plot I:=bH0.reindex bR1;have k(j:P):(t.zoom s).q.Small (I j):= @cL r s t _<|sm j;exact(((Hall.legal_tuple (h:=h) (s:=t.zoom s)).map hI).app (vd λj=> @Obs.small _ s (I j)<|sm j)).app (vd k)
 legal_piZone:=wm.legal_pi
 tuple_eval {s I} _ _ hA _ hx i:=by
  have:=s.small I
  exact h.tuple_get hA hx i
 tuple_ext {s I} _ _ hA:=by
  have:=s.small I
  exact h.joint hA
 repr_pi {s I} _ _ _ hA u hu x:=by
  have:=E2 r.L I
  obtain⟨U,hU,e⟩:=Plays.legal.mp hu;rw[(Wj hA hU e).watch,h.mem_pi hA hU];exact forall_congr' λi=>((e i).watch _).symm
 rplot u:=∃U,p.Stock U /\ ∀i,Plays (U i)<|u i
end Low
end
section
open RankCircuits.NSA.Pin21
namespace Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:wh}
open HX.Obj
variable{m:Mill z}{α:Type*}{X Y:m.C.Obj}
structure Mold (m:Mill z) (α:Type*) where
 carrier:m.C.Obj
 cut:α->carrier.Sub
namespace Mold
variable(a b c:Mold m α)
abbrev prod:Mold m α where
 carrier:=hO a.carrier b.carrier
 cut x:=(a.cut x).prod<|b.cut x
abbrev pow(I:qx)[wc z.G I]:Mold m α where
 carrier:=a.carrier.pow I
 cut x:=(a.cut x).pow I
def y1:Prop:=∃f:(hH a.carrier b.carrier),f.Surjective/\Nonempty (Spell f) /\ ∀x,f.preimage (b.cut x)=a.cut x
namespace y1
lemma refl:a.y1 a:=⟨_,λ _ y=>⟨y,by simp⟩,⟨.id _⟩,λx=>by apply Sub.ext;intro _;simp⟩
variable{a b c}
lemma trans(h:a.y1 b)(k:b.y1 c):a.y1 c:=let ⟨f,s,⟨p⟩,e⟩:=h;let ⟨g,t,⟨q⟩,w⟩:=k
 ⟨_,t.comp s,⟨q.comp p⟩,λx=>by rw[L9,w,e]⟩
lemma prod{d:Mold m α}(h:a.y1 c)(k:b.y1 d):(a.prod b).y1 (c.prod d):=by
 obtain⟨f,s,⟨p⟩,e⟩:=h;obtain⟨g,t,⟨q⟩,w⟩:=k;refine⟨_,?_,⟨(p.comp (Spell.fst ..)).pair<|q.comp (.snd ..)⟩,λx=> ?_⟩
 · intro _ z
   obtain⟨u,j⟩:=s z.fst;obtain⟨v,l⟩:=t z.snd;exact⟨u.pair v,by simp[j,l]⟩
 · change Hom.preimage _ ((c.cut _).prod _)=(a.cut _).prod _
   rw[<-e,<-w];apply Sub.ext;intro _;simp
variable(a b c)
lemma assoc:((a.prod b).prod c).y1 (a.prod<|b.prod c):=by
 refine⟨_,?_,⟨((Spell.fst ..).comp (Spell.fst ..)).pair<|((Spell.snd ..).comp (Spell.fst ..)).pair (.snd ..)⟩,?_⟩
 ·intro _ z;exact⟨(z.fst.pair z.snd.fst).pair z.snd.snd,by simp⟩
 intro x;apply Sub.ext;intro _;simp[Mold.prod,deH]
lemma zKS:(a.prod<|b.prod c).y1 ((a.prod b).prod c):=by
 refine⟨_,?_,⟨((Spell.fst ..).pair<|(Spell.fst ..).comp (.snd ..)).pair<|(Spell.snd ..).comp (.snd ..)⟩,?_⟩
 ·intro _ z;exact⟨z.fst.fst.pair<|z.fst.snd.pair z.snd,by simp⟩
 intro x;apply Sub.ext;intro _;simp[Mold.prod,deH]
open Harp
lemma cl(Y:m.C.Obj)(K:qx)[wc z.G K]:lL (λk:K=>Spell.eval (λ _:K=>Y) k):=vD λT _ h=>(((wb (Spell.legal_eval T) K).app (vd λ _=> ‹wc z.G K›)).app<|vh (X:=K.El) Y T).app h
variable(I J:qx)[wc z.G I][wc z.G J]
lemma split:(a.pow<|UnionObj I J).y1 ((a.pow I).prod<|a.pow J):=by
 have:(⊤ : Obs z.G).q.Small (UnionObj I J):=inferInstanceAs<|wc z.G _;refine⟨_,(a.carrier.powSum I J).surjective,⟨?spell⟩,λx=> ?_⟩
 case spell=>
   have la:=cl (m:=m) a.carrier<|UnionObj I J
   have l:lL (λi:I=>Spell.eval (λ _:UnionObj I J=>a.carrier)<|UnionObj.left i):=vD λT _ h=>la.map<|vm _ _ _<|vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 I T)<|v2 J T) h
   have r:lL (λi:J=>Spell.eval (λ _:UnionObj I J=>a.carrier)<|UnionObj.right i):=vD λT _ h=>la.map<|vm _ _ _<|vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 I T)<|v2 J T) h;exact(Spell.pi _ (vh _) l).pair (Spell.pi _ (vh _) r)
 apply Sub.ext;intro _
 simp(disch:=(first | assumption | exact vh _)) [Mold.prod,pow,Sub.pow]
 constructor
 · rintro⟨h,k⟩ i
   rcases UnionObj.cases i with (⟨i,rfl⟩|⟨i,rfl⟩)
   ·exact h _
   ·exact k _
 ·exact λh=>⟨λ _=>h _,λ _=>h _⟩
lemma block:(a.pow (ProdObj I J)).y1 ((a.pow J).pow I):=by
 have:(⊤ : Obs z.G).q.Small ((ProdObj I J)):=inferInstanceAs<|wc z.G _;refine⟨_,(a.carrier.powProd I J).surjective,⟨?spell⟩,λx=> ?_⟩
 case spell=>
   have la:=cl (m:=m) a.carrier<|ProdObj I J
   refine Spell.pi (λi=>Spell.pi (λ _=> .eval ..) (vh _) (vD λT _ h=>la.map<|(legal_ipair.map<|wR i).app h)) (vh _) ?_;refine vD λT _ h=> ?_;have l:=Knobs.Coherent.legal_tuple (K:=z.knobs) T;let X:=a.carrier.pow<|ProdObj I J
   refine(((wb (l.app<|wR X.wire) J).app (vd λ _=>(inferInstance:z.knobs.Ar J))).app<|vh (X:=J.El) a.carrier.wire T).app ?_;exact vB λP r _ b=>plot_val<|la.map<|(legal_ipair.map<|h.reindex r).app b
 apply Sub.ext;intro _
 simp(disch:=(first | assumption | exact vh _)) [pow,Sub.pow]
 constructor
 · intro h z
   rw[<-ipair_eta z];exact h _ _
 ·exact λh _ _=>h _
variable{I J}
lemma rename(eq:hcard I=hcard J):(a.pow I).y1 (a.pow J):=by
 have i:=z.G.small_hFinite I;have j:=z.G.small_hFinite J
 obtain⟨e⟩:Nonempty (HEquiv I J):=by
   (revert eq i j;refine(w5 (w0 I J) _) ?_;rintro⟨⟨_,I⟩,J⟩ eq i j)
   exact⟨(Finite.equivFin I).trans<|(finCongr eq).trans (Finite.equivFin J).symm⟩
 refine⟨_,(a.carrier.repow e).surjective,⟨?spell⟩,λx=> ?_⟩
 case spell=>
   refine Spell.pi (λ _=> .eval ..) (vh _) ?_
   exact vD λT _ h=>(cl (m:=m) a.carrier I).map<|vm _ _ _<|vU _ _ (vU _ _ (vU _ _ (vU _ _ (v2 qQ T)<|v2 J T)<|v2 I T)<|v2 (hsymm e) T) h
 apply Sub.ext;intro _
 simp(disch:=(first | assumption | exact vh _)) [pow,Sub.pow]
 constructor
 · intro h t
   simpa using h (e t)
 ·exact λh _=>h _
end Flux.Mold.y1
end
section
open RankCircuits.NSA Pin21
namespace Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:wh}
section
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
abbrev Form(p:Job m):=∀a:p.Seat,a.X.Sub->z.G.R
structure Score (v:Form p):Prop where
 zlJ:lL v
 bot (a):v a ⊥ = 0
 splice {a b:p.Seat} {f:(hH a.X b.X)}:
  Moves a b f->∀U V,v a U+v b V ≤
   v a (U⊓f.preimage V)+v b (f.image U⊔V)
namespace Score
variable{u v:Form p}{a b:p.Seat}{f:(hH a.X b.X)}
lemma split(h:Score v)(k:Moves a b f)(U):v a U<=v a (U⊓f.ker)+v b (f.image U):=by simpa[h.bot] using h.splice k U ⊥
lemma supermod(h:Score v)(U V:a.X.Sub):v a U+v a V<=v a (U⊓V)+v a (U⊔V):=by simpa only[Hom.id_preimage,Hom.id_image] using h.splice (.id a) U V
lemma add(h:Score u)(k:Score v):
  Score λa U=>u a U+v a U where
 zlJ:=vD λ _ _ a=>vB λ _ r _ x=>
  (Scale.legal_add.map<|(h.zlJ.map<|a.reindex r).app x).app<|(k.zlJ.map<|a.reindex r).app x
 bot a:=by simp[h.bot,k.bot]
 splice g U V:=by
  rw[add_add_add_comm]
  conv=>rhs;rw[add_add_add_comm]
  exact qa (h.splice g U V)<|k.splice g U V
lemma mul(h:Score v){c:z.G.R}(hc:0<=c):
  Score λa U=>c*v a U where
 zlJ:=vD λ _ _ a=>vB λJ r _ x=>
  (Scale.legal_mul.map<|wR c).app<|(h.zlJ.map<|a.reindex r).app x
 bot a:=by simp[h.bot]
 splice g U V:=by rw[<-MV,<-MV];exact MX (h.splice g _ _) hc
lemma div(h:Score v){c:z.G.R}(hc:0<=c):Score λa U=>v a U/c:=by simpa only[<-div_eq_inv_mul] using h.mul (inv_nonneg.mpr hc)
lemma sum {w:I->Form p} (h:∀i,Score<|w i) (hw:lL w:=by exact vA _):
   Score λa U=>va λi=>w i a U where
 zlJ:=by
   refine vD λ _ _ x=>vB λT r _ u=> ?_
   refine(((Scale.legal_sum (G:=z.G)).map<|wR I).app
    (vd λ _=>(inferInstance:wc z.G I))).app ?_
   exact vB λ _ t _ j=>((hw.map j).app<|(x.reindex r).reindex t).app<|u.reindex t
 bot a:=by simp[show ∀i,w i a ⊥ = 0 from λi=>(h i).bot _,q5]
 splice g U V:=by
   have l(a:p.Seat) (x:a.X.Sub):lL (λi=>w i a x):=
    vD λT _ i=>(wb (hw.map i) a).app<|wR x
   rw[<-ddQ (l _ U) (l _ V),<-ddQ (l _ _) (l _ _)]
   exact dbZ
    (vD λ _ _ i=>(Scale.legal_add.map<|(l _ _).map i).app<|(l _ _).map i)
    (vD λ _ _ i=>(Scale.legal_add.map<|(l _ _).map i).app<|(l _ _).map i)
    (λi=>(h i).splice g U V)
lemma Gc(r:z.G.R):Score (p:=p) λ _ U=>r*U.dim where
 zlJ:=vD λ _ _ a=>vB λI v _ q=>
  (Scale.legal_mul.map<|wR r).app<|(HX.Obj.Sub.legal_dim.map<|(Seat.legal_X p).map<|a.reindex v).app q
 bot a:=by simp
 splice _ U V:=by rw[<-MV,<-MV,Hom.splice_dim]
lemma qWv:Score (p:=p) λ _ U=> -charge m U where
 zlJ:=vD λ _ _ a=>vB λI v _ q=>
  Scale.legal_neg.map<|((legal_charge (m:=m)).map<|(Seat.legal_X p).map<|a.reindex v).app q
 bot a:=by rw[a.bare.zS,neg_zero]
 splice g U V:=by rw[<-neg_add,<-neg_add];exact neg_le_neg (g.clean.splice ..)
end Job.Score
end
section
variable{m:Mill z}{α:Type*}{X:m.C.Obj}
def L7(N U:X.Sub):=charge m U+m.lip*U.travel N
lemma lG:lL (@L7 z m):=by
 refine vD λ _ _ x=>vB λ _ r _ n=>vB λT s _ q=> ?_;have a:=(x.reindex r).reindex s
 exact(Scale.legal_add.map<|((legal_charge (m:=m)).map a).app q).app
  ((Scale.legal_mul.map<|wR m.lip).app<|((HX.Obj.Sub.legal_travel.map a).app q).app<|n.reindex s)
structure Solo (a:Mold m α) (N:a.carrier.Sub) (v:z.G.R):Prop where
 upper (x):v<= L7 N (a.cut x)+m.δ*charge m (a.cut x)
 lower:∃x,L7 N (a.cut x)<=v
def Board(r:Pool z)(a:Mold m α):=∀{T:qx} {N:T->a.carrier.Sub} (d:∀t,Shade r<|N t),lL N->lL d->∃v:T->z.G.R,lL v /\ ∀t,Solo a (N t)<|v t
end
section
open HX.Obj
variable{m:Mill z}{α:Type*}{X Y:m.C.Obj}{r:Pool z}{T:qx}
def Offer(r:Pool z)(a:Mold m α)(s:T->α->z.G.R):=∃(N:T->a.carrier.Sub) (d:∀t,Shade r<|N t) (c:T->z.G.R),lL N/\lL d/\lL c /\ ∀t x,(a.cut x).travel (N t)=s t x+c t
namespace Offer
variable{a b:Mold m α}{s u:T->α->z.G.R}
lemma prod(h:Offer r a s)(k:Offer r b u):Offer r (a.prod b) (λt x=>s t x+u t x):=by
 obtain⟨M,e,p,j,l,v,h⟩:=h;obtain⟨N,d,c,q,w,y,k⟩:=k
 refine⟨λt=>(M t).prod<|N t,λt=>Shade.prod (e t)<|d t,λt=>p t+c t, ?_, ?_,vD λ _ _ h=>(Scale.legal_add.map<|v.map h).app<|y.map h,λt x=> ?_⟩
 · exact vD λT _ i=>(((Sub.legal_prod.map<|wR a.carrier).app
    (v2 b.carrier T)).app (j.map i)).app (q.map i)
 · exact vD λT _ i=>((((Pool.Paint.legal_prod (r:=r)).map<|wR a.carrier.wire).app
    (v2 b.carrier.wire T)).app (l.map i)).app (w.map i)
 simp only[Mold.prod,Sub.travel_prod,h,k];ring
lemma via(h:Offer r b s)(f:a.y1 b)(v:Canvas r a.carrier):Offer r a s:=by
 obtain⟨N,d,c,j,l,u,k⟩:=h;obtain⟨f,w,⟨p⟩,e⟩:=f
 refine⟨λt=>f.preimage<|N t,λt=>(d t).preimage p v.1,c,?_, ?_,u,λt x=> ?_⟩
 · exact vD λT _ i=>(((Hom.legal_preimage.map<|wR a.carrier).app
    (v2 b.carrier T)).app (wR f)).app (j.map i)
 · exact vD λT _ i=>(((((Pool.Paint.qio (r:=r)).map<|wR a.carrier.wire).app
    (v2 b.carrier.wire T)).app (wR v.1.val)).app (wR p.val)).app (l.map i)
 rw[<-e,w.travel_preimage,k]
lemma const{N:b.carrier.Sub}{s:α->z.G.R}(d:Shade r N)(c:z.G.R)(e:∀x,(b.cut x).travel N=s x+c):Offer r b (λ _:T=>s):=⟨λ _=>N,λ _=>d,λ _=>c,vh _,vh _,vh _,λ _=>e⟩
end Offer
lemma ti(f:(hH X Y))(U:X.Sub)(V:Y.Sub):(U.prod V).travel f.graph = U.dim+V.dim-2*(U⊓f.preimage V).dim+X.dim:=by
 let g:=(vZ X).pair f
 have h:g.Injective:=by
  rw[ddE];intro x e;simpa[g] using vW El.fst e
 have e:g.image (U⊓f.preimage V)=U.prod V⊓f.graph:=by
  apply Sub.ext;intro _;simp[g,ql,El.ext_iff,deH];exact λ _ e=>by rw[e]
 rw[Sub.travel_inf,<-e,Sub.dim_prod,Hom.dim_graph,h.dim_image];ring
lemma tg{f:(hH X Y)}(h:f.Surjective)(U:X.Sub)(V:Y.Sub):(U.prod V).travel f.graph=U.travel (f.preimage V)+Y.dim:=by have s:=f.splice_dim ⊤ V;rw[top_inf_eq,<-Hom.range,h.range,top_sup_eq,Sub.dim_top,Sub.dim_top] at s;rw[ti,Sub.travel_inf];linarith
lemma zJP(f:(hH X X))(U:X.Sub):(U.prod U).travel f.graph=2*spill f U+X.dim:=by rw[ti,spill,Hom.leak_image,Sub.leak];ring
variable{I:qx}[wc z.G I]{A B:I->m.C.Obj}
lemma tf (u v:∀i,(A i).Sub) (hA:lL A:=by exact vA _)
   (hu:lL u:=by exact vA _) (h:lL v:=by exact vA _):(Sub.pi u).travel (Sub.pi v)=va λi=>(u i).travel (v i):=by
 unfold Sub.travel
 rw[ddQ (vD λ _ _ i=>((Sub.legal_leak.map<|hA.map i).app<|hu.map i).app<|h.map i) (vD λ _ _ i=>((Sub.legal_leak.map<|hA.map i).app<|h.map i).app<|hu.map i),Sub.leak_pi u v hA hu h,Sub.leak_pi v u hA h hu]
lemma zJS(U V:X.Sub):(U.pow I).travel (V.pow I)=z.G.res (hcard I)*U.travel V:=by rw[tf (λ _=>U) λ _=>V,q5]
lemma zB8(f:∀i,(hH (A i)<|A i))(u:∀i,(A i).Sub) (hA:lL A:=by exact vA _) (hf:lL f:=by exact vA _) (hu:lL u:=by exact vA _):spill (Hom.block f) (Sub.pi u)=va λi=>spill (f i) (u i):=by
 unfold spill;rw[Hom.image_block_pi hA hA hf hu]
 exact Sub.leak_pi _ _ hA (vD λ _ _ i=>(((Hom.legal_image.map<|hA.map i).app<|hA.map i).app<|hf.map i).app<|hu.map i) hu
def Shade.block{f:∀i,(hH (A i)<|B i)} (d:∀i,Shade r (f i).graph) (b:Canvas r ((hO (((q0 λi=>A i))) ((q0 λi=>B i))))) (hA:lL A:=by exact vA _) (hB:lL B:=by exact vA _)
  (hf:lL f:=by exact vA _) (hd:lL d:=by exact vA _):Shade r (Hom.block f).graph:=by
 have j:lL (λi=>hO (A i)<|B i):=vD λ _ _ x=>(HX.Obj.legal_prod.map<|hA.map x).app<|hB.map x
 have s:lL (λi=>(f i).graph):=vD λ _ _ x=>((Hom.legal_graph.map<|hA.map x).app<|hB.map x).app<|hf.map x
 let Q:=λi=>((Spell.eval A i).comp<|Spell.fst (q0 A)<|q0 B).pair
  ((Spell.eval B i).comp<|Spell.snd (q0 A)<|q0 B)
 have l:lL Q:=by
  refine vD λJ _ i=> ?_;have e:=v2 I J;have a:=vd λ _:J=>(inferInstance:z.knobs.Ar I);have x:=HX.Obj.legal_wire.map<|hA.map i;have y:=HX.Obj.legal_wire.map<|hB.map i;have X:=v2 (q0 A).wire J;have Y:=v2 (q0 B).wire J;have v:=((Knobs.Coherent.legal_eval (K:=z.knobs) J).app e).app a;have t:lL (λi=>(A i).wire):=vD λ _ _ h=>HX.Obj.legal_wire.map<|hA.map h;have p:lL (λi=>(B i).wire):=vD λ _ _ h=>HX.Obj.legal_wire.map<|hB.map h;have u:=(v.app<|t J).app i;have w:=(v.app<|p J).app i;have c:=v2 (hO (q0 A)<|q0 B).wire J;have e:=(Knobs.Coherent.legal_comp (K:=z.knobs) J).app c;have g:=(((e.app X).app x).app u).app<|v2 (Knobs.fst (K:=z.knobs) (q0 A).wire (q0 B).wire) J;have k:=(((e.app Y).app y).app w).app<|v2 (Knobs.snd (K:=z.knobs) (q0 A).wire (q0 B).wire) J;exact(((((Knobs.Coherent.legal_pair (K:=z.knobs) J).app x).app y).app c).app g).app k
 have q:lL (λi=>((Hom.eval A i).comp<|Hom.fst (q0 A)<|q0 B).pair<|(Hom.eval B i).comp<|Hom.snd (q0 A)<|q0 B):=by
  have h:lL (λi=>(Q i).desc.hom):=vD λJ x h=>(((Descends.legal_hom.map<|v2 (hO (q0 A)<|q0 B) J).app<|j.map h).app<|plot_val<|l.map h).app (vd λi=>(Q<|x i).desc);simpa only[Q,Spell.hom] using h
 refine((Shade.pi d j s hd).preimage (Spell.pi Q j l) b.1).move ?_;apply Sub.ext;intro x;simp(disch:=assumption);constructor
 ·intro e;apply El.pi_ext;intro i;rw[Hom.eval_block hA hB hf];exact e i
 ·intro e i;rw[<-Hom.eval_block hA hB hf,e]
lemma Mold.y1.flip(a b:Mold m α):(a.prod b).y1 (b.prod a):=by
 refine⟨_, ?_,⟨(Spell.snd ..).pair (.fst ..)⟩,?_⟩
 ·intro _ z;exact⟨z.snd.pair z.fst,by simp⟩
 intro x;apply Sub.ext;intro _;simp[Mold.prod];exact and_comm
end
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
namespace Seat
variable(a:p.Seat)
def leak(i:p.guards)(U:a.X.Sub):z.G.R:=spill (a.guardMap i) U
def test(j:p.tests)(U:a.X.Sub):(a.src j).Sub:=(a.tube j).preimage<|U.pow p.K
def price(j:p.tests)(U:a.X.Sub):z.G.R:=charge m (a.test j ⊥)-charge m (a.test j U)-p.rate j*U.dim
lemma legal_leak:lL (@leak z _ m p):=by
 refine vD λ _ _ h=>vB λ _ r _ j=>vB λ _ t _ u=> ?_;have a:=(h.reindex r).reindex t
 exact((((legal_spill (m:=m)).map<|(legal_X p).map a).app<|((show lL (@guardMap z _ m p) from vD λ _ _ h=>h.2.1).map a).app<|j.reindex t)).app u
lemma legal_test:lL (@test z _ m p):=by
 refine vD λ _ _ h=>vB λ _ r _ j=>vB λI t _ u=> ?_;have a:=(h.reindex r).reindex t;have x:=(legal_X p).map a;have i:=j.reindex t;have k:=v2 p.K I;have l:=vd λ _:I=>(inferInstance:wc z.G p.K);have y:=((HX.Obj.legal_pow.map x).app k).app l
 exact(((Hom.legal_preimage.map<|((legal_src p).map a).app i).app y).app<|((legal_tube p).map a).app i).app ((((HX.Obj.Sub.legal_pow.map x).app u).app k).app l)
set_option synthInstance.maxSize 2048 in
lemma legal_price:lL (@price z _ m p):=by
 refine vD λ _ _ h=>vB λ _ r _ j=>vB λ _ t _ u=> ?_;have a:=(h.reindex r).reindex t;have x:=(legal_X p).map a;have i:=j.reindex t;have e:=(legal_test.map a).app i;have c:=(legal_charge (m:=m)).map<|((legal_src p).map a).app i;have l:=c.app<|e.app<|HX.Obj.Sub.legal_bot.map x
 exact(Scale.legal_sub.map<|(Scale.legal_sub.map l).app<|c.app<|e.app u).app
  ((Scale.legal_mul.map<|p.legal_rate.map i).app<|(HX.Obj.Sub.legal_dim.map x).app u)
@[simp] theorem leak_bot(i):a.leak i ⊥ = 0:=by simp[leak,spill]
@[simp] theorem leak_top(i):a.leak i ⊤ = 0:=by simp[leak,spill]
lemma leak_nonneg(i)(U):0<=a.leak i U:=HX.Obj.Sub.leak_nonneg ..
@[simp] theorem zG7(j):a.test j ⊥ = (a.tube j).ker:=by simp[test]
@[simp] theorem tn (j):a.test j ⊤ = ⊤ := by
 simp[test,HX.Obj.Sub.pow_top]
@[simp] theorem price_bot(j):a.price j ⊥ = 0:=by simp[price]
lemma price_top(j):a.price j ⊤ = charge m (a.test j ⊥)-p.rate j*a.X.dim:=by rw[price,tn,(a.bare_src j).GM,sub_zero,HX.Obj.Sub.dim_top]
end Seat
set_option synthInstance.maxSize 2048 in
lemma qH(j:p.tests):Score (p:=p) λa=>a.price j where
 zlJ:=vD λI _ a=>(Seat.legal_price.map a).app<|wR j
 bot a:=a.price_bot j
 splice {a b f} h U V:=by
  obtain⟨g,hg,e⟩:=h.lift j
  have l:a.test j (U⊓f.preimage V) =
    a.test j U⊓g.preimage (b.test j V):=by
   unfold Seat.test
   rw[HX.Obj.Sub.pow_inf,<-Hom.pow_preimage,Hom.preimage_inf,
    <-L9,e,L9]
  have k:(f.pow p.K).image (U.pow p.K) =
    (b.tube j).image (g.image<|a.test j U):=by
   rw[<-vc,<-e,vc,Seat.test,(a.epi j).image_preimage]
  have r:b.test j (f.image U⊔V) =
    g.image (a.test j U)⊔b.test j V:=by
   rw[sup_comm,Seat.test,HX.Obj.Sub.pow_sup,<-Hom.pow_image,k,
    Hom.preimage_sup_image,sup_comm]
   rfl
  unfold Seat.price;rw[l,r];have d:=vW (λs=>p.rate j*s)<|f.splice_dim U V;linarith[hg.splice (a.test j U)<|b.test j V]
namespace Seat
variable(a:p.Seat)
private def widen(i:p.guards)(U:a.X.Sub):=(a.guardMap i).image U⊔U
lemma t3(i){U V}(h:U<=V):a.widen i U<=a.widen i V:=sup_le_sup ((a.guardMap i).image_mono h) h
lemma zNT(i)(U V):a.widen i (U⊔V)=a.widen i U⊔a.widen i V:=by unfold widen;rw[Hom.image_sup];ac_rfl
private lemma leak_eq(i)(U):a.leak i U=(a.widen i U).dim-U.dim:=HX.Obj.Sub.leak_eq ..
end Seat
lemma kf(i:p.guards):Score (p:=p) λa U=> -a.leak i U where
 zlJ:=vD λ _ _ a=>vB λT r _ u=>
  Scale.legal_neg.map<|(wb (Seat.legal_leak.map<|a.reindex r) i).app u
 bot _:=by simp
 splice {a b f} h U V:=by
  have e(T):f.image (a.widen i T)=b.widen i (f.image T):=by
   unfold Seat.widen;rw[Hom.image_sup,<-vc,h.guards,vc]
  have l:a.widen i (U⊓f.preimage V)<=a.widen i U⊓f.preimage (b.widen i V):=by
   refine le_inf (a.t3 i inf_le_left) ?_;rw[<-C9,e];exact b.t3 i<|db8.mpr inf_le_right
  simp only[Seat.leak_eq,Seat.zNT,<-e]
  linarith[HX.Obj.Sub.dim_mono l,
   f.splice_dim U V,f.splice_dim (a.widen i U)<|b.widen i V]
end Flux.Job
end
namespace Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:wh}
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]{u:Form p}{a b:p.Seat}{r:(hH a.X b.X)}{s:(hH b.X a.X)}
lemma Score.p7(h:Score u)(t:Moves a b r)(v:Moves b a s)(e:r.comp s=vZ _)(U:a.X.Sub)(k:s.image (r.image U)<=U):u a U=u a (U⊓r.ker)+u b (r.image U):=by
 refine vt (h.split t U) ?_;let W:=U⊓r.ker
 have j:s.preimage W=⊥ := by
  apply le_bot_iff.mp;have g:=s.preimage_mono (show W<=r.preimage ⊥ from inf_le_right);rwa[<-L9,e,Hom.id_preimage] at g
 have l:s.image (r.image U)⊔W=U:=by
  refine ddJ (sup_le k inf_le_left) ?_;have d:=s.splice_dim (r.image U) W;rw[j,inf_bot_eq,HX.Obj.Sub.dim_bot] at d;linarith[r.dim_inf_ker_add_image U]
 have d:=h.splice v (r.image U) W;rw[j,l,inf_bot_eq,h.bot,zero_add,GV] at d;exact d
lemma Score.inject(h:Score u)(l:Moves b a s)(t:Moves a b r)(e:r.comp s=vZ _)(U:b.X.Sub):u a (s.image U)=u b U:=by
 have j:r.image (s.image U)=U:=by rw[<-vc,e,Hom.id_image]
 have k:s.image U⊓r.ker=⊥ := by
  rw[<-Hom.image_inf_preimage,Hom.ker,<-L9,e,Hom.id_preimage,inf_bot_eq,Hom.image_bot]
 rw[h.p7 t l e (s.image U) (by rw[j]),j,k,h.bot,zero_add]
end EllipticRank.Flux.Job
section
open RankCircuits.NSA.Pin21
namespace RankCircuits.Square.ws
open NSA Growth HX Pas
abbrev Line(L:qx):=Arr L qw
abbrev iC:=fixed (ℕ->Bool)
def select{L:qx}(h:Line L)(b:iC):Pas.Swatch L:=(im (ad (w0 L b) h) _).pick λR=>R.1.2 ∘ R.2
end ws
section
open NSA Growth HX Pas
def Params.JQ(z:Params) (A:zMat z.L):z.intSquare:=(im (w0 z.toSettings.12 A) _).pick λR=>R.2
abbrev Params.front(z:Params)(A:zMat z.L):=z.fromInt<|z.JQ A
end
namespace ws
open NSA Growth HX Pas
structure Deck {plain:Bool} (z:Plates plain) [HIdx z.L] where
 s:Slot
 live:z.Live s
 p:HPrime
 has:z.Has p
 index:Line z.L
 E:zMat z.L
 F:zMat z.L
 w:qw
 positive:0<w
 charge:(Much z.sharp.v (z.fare p<|Plates.hdigit p w) 1)
 undo:F*E=(w:(nF ℤ))•(1:zMat z.L)
 U:zMat z.L
 N:zMat z.L
 B:zMat z.L
 factor:E*U=N
 inverse:N*B=(w:(nF ℤ))•(1:zMat z.L)
 upper:(by refine pred (ad (w0 z.toSettings.12 U) index) ?_;exact λρ=>∀(i j:ρ.1.1.2),ρ.1.2 i j≠0->ρ.2 i<=ρ.2 j)
 lower:(by refine pred (ad (w0 z.toSettings.12 N) index) ?_;exact λρ=>∀(i j:ρ.1.1.2),ρ.1.2 i j≠0->ρ.2 j<=ρ.2 i)
 J:qx
 f:(Arr J (Arr z.k.Gal z.k.K))
 label:(Arr z.L J)
 k:(Arr z.L<|nF ℤ)
 tensor:∀j,z.k.TensorUnit p<|f j
 order (l r:iC) (d:qw):
  (∀i j,select index l i=std true->select index r j=std true →
   d<=index i-index j) →
  z.HasOrder (z.JQ (zMask (select index l)*F))
   (z.JQ (E*zMask (select index r))) label k d
section
variable{plain:Bool}{z:Plates plain}[HIdx z.L](t:Deck z)
namespace Deck
abbrev spin:=z.spin t.f t.label t.k
abbrev xh:=z.Y t.s t.p .sep
abbrev Can:=z.Y t.s t.p .canon
abbrev br(g:z.branch):(hH t.xh t.xh):=z.brY t.s t.p .sep .sep g
abbrev vert(M:z.mat):(hH t.xh t.xh):=z.verY t.s t.p .sep .sep M
abbrev encode:=t.vert<|z.front t.E
abbrev decode:=t.vert<|z.front t.F
abbrev mask(b:iC):=t.vert<|z.front<|zMask<|select t.index b
abbrev C:(hH t.Can t.xh):=z.changeY t.s t.p .canon .sep
structure Pivot (g:z.branch) (M:z.mat):Prop where
 flies:z.FliesB t.s t.p .sep .sep g
 integral:z.k.IntegralAt t.p M
 cross:g*z.vert M=z.vert M*t.spin
 bij:(t.vert M).Bijective
 encode:z.front t.E*M=M*z.front t.E
 mask (b:iC):
  let m:=z.front<|zMask<|select t.index b
  m*M=M*m
structure xR (lo hi:Line z.L) (V W:t.xh.Sub):Prop where
 slope (i j):lo i<=hi j+(t.index i-t.index j)
 bound (i):lo i<=t.s.m z.n
 high (b:iC) (a:qw) (h:∀i,select t.index b i=std true->a<=hi i):
  (t.mask b).image W<=z.tailY t.s t.p .sep a
 low (b:iC) (a:qw) (h:∀i,select t.index b i=std true->lo i<=a):
  ∃T:t.xh.Sub,T<=z.tailY t.s t.p .sep a ∧
   T.Free z.B (z.unit*z.G.res t.s.mu-z.unit*z.G.res (z.notch t.s a).mu) ∧
   (t.mask b).image T<=V
end Deck
end
def Wear{h:Bool}(z:Plates h):Prop:=∀ [HIdx z.L] (t:Deck z) (g:z.branch) (M:z.mat),t.Pivot g M -> ∀(lo hi:Line z.L) (V W:t.xh.Sub),t.xR lo hi V W->((t.br g).image<|t.encode.image W).leak t.C.range<=(t.encode.image V).leak t.C.range
end RankCircuits.Square.ws
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
open RankCircuits
namespace Run
open Filter
variable[PrismAPI](z:Run)
open NSA.Pin21
section
open Params NSA.Transfer NSA.ShelfModel DeskTheory
section
variable{Γ:Type*}{C:Context Γ}{P:Γ->Production}
lemma X14(h:Val C z.p P):Val C z.cfg.atlases (λt=>(p:Nat.Primes)->(P t).Port p):=by have e:Val C (pH z.p) (λt=>(P t).toScenery):=wi<|w3 h;have k:Val C z.cfg.k (λt=>(P t).toStationField):=wi<|w3 e;have a:Val C z.cfg.n (λt=>(P t).n):=wi<|w3 e;have b:Val C z.cfg.bar (λt=>(P t).bar):=wi<|w3 e;exact vC<|v0 (w4 k a) b
lemma X0S{p:HPrime}{r:Γ->Nat.Primes}{A:∀t,(x:Nat.Primes)->(P t).Port x}(h:Val C z.p P)(hp:Val C p r)(hm:Val C z.cfg.maps (a:=λt=>(x:Nat.Primes)->(P t).Port x) A):Model C (z.cfg.landSpace p).e (λt=>⟨⟨⟨⟨⟨(),(P t).toStationField⟩,r t⟩,(P t).n⟩,(P t).bar⟩,A t⟩):=by have e:Val C (pH z.p) (λt=>(P t).toScenery):=wi<|w3 h;have k:Val C z.cfg.k (λt=>(P t).toStationField):=wi<|w3 e;have a:Val C z.cfg.n (λt=>(P t).n):=wi<|w3 e;have b:Val C z.cfg.bar (λt=>(P t).bar):=wi<|w3 e;exact v0 (v0 (v0 (w4 k hp) a) b) hm
end
end
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
