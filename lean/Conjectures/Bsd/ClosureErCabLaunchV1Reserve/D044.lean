import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D042
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D043
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zj:= @Models.reidx j G e s
private abbrev tr67 {P:G→Prop}:= @tr_readProp j G P e s
private abbrev Y {B:Unit→Type v} {w:Sample→B ()}:= @models_push j Unit B I Prog.empty x (fun _=>()) w models_empty
private abbrev Z:= @models_push j G A I e x s y
private abbrev O:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev T {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
noncomputable section
open OAI.NumberTheory.EllipticRank in
private abbrev zF (z:FQ.Input):=zu OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.empty (fun _=>FQ.Frame) z.2
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open Gems NSA HX Growth
namespace Input
variable (z:Input)
abbrev Gauge:=QGauge z.G z.P z.marks (z.G.res z.D) z.sig
def meanRoll [z.G.Small z.Ω] (f:z.Ω→z.G.R):=
 Scale.sum f/z.G.res (hcard z.Ω)
set_option maxHeartbeats 575000 in
def Accept {src fog dst:z.Reg} (x:z.Ore fog)
  (test:(NSA.Arr (z.Ω) (z.Map (z.pair src fog) dst))) (S:(NSA.fixed ℝ)):Prop:=
 (zw (zu (zu (zu (zu (zu (zu (zF z) (λ q=>Shape q.2.g) src.1) (λ q=>Shape q.1.2.g) fog.1) (λ q=>Bundle (q.1.1.2.C) q.2) x) (λ q=>Shape q.1.1.1.2.g) dst.1) (λ q=>(q.1.1.1.1.2.roll.Ω)→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.2) test) (λ q=>ℝ) S) (λ q=>Inv.Palette.accept (Frame.toPalette q.1.1.1.1.1.1.2) (Inv.Coupon.mk q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 (λ x₀=>q.1.1.2) q.1.2 q.2)))
def gaugeAsk (q:z.Gauge) [z.G.Small z.Ω] {src fog dst:z.Reg}
  (U:q.C.Zone src) (N:q.C.Zone fog)
  (test:z.Ω→z.Map (z.pair src fog) dst):z.G.R:=
 z.meanRoll fun w=>((U.prod N).image (test w)).dim
end Input
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 575000 in
structure Mill (z:Input) extends QGauge z.G z.P z.marks (z.G.res z.D) z.sig where
 δ_eq:δ=z.G.res z.d
 lip_eq:lip=z.G.res z.L
 idc (V:C.Obj) (N:(NSA.fixed ℕ)) (lt:(pinGrow (2) ((N:(NSA.fixed ℝ))) (z.A))):V.IDC N
 browse (n:ℕ) (a:z.Reg):(NSA.fixed ℕ)→C.Zone a
 legal_browse (n:ℕ):Legal (browse n)
 enum_all {P:Probe} {a:P→z.Reg} (ha:Legal a)
   {U:∀ p,C.Zone (a p)} (hu:Legal U):
  ∃ N:ℕ,∀ n≥N,∃ i:(NSA.Arr (P) ((NSA.fixed ℕ))),∀ p,browse n (a p) (i p)=U p
 vol_bound {a:z.Reg} (U:C.Zone a):U.dim≤z.G.res (z.sz a)
 ingot {a:z.Reg}:z.Ore a→C.Zone a
 legal_ingot:Legal (fun (a:z.Reg) (x:z.Ore a) (_:z.Fine x)=>ingot x)
 proj_ingot {a b} {x:z.Ore a} {y:z.Ore b} (hx:z.Fine x)
  (f:z.Map a b) (h:(Prog.readProp _ (fun ρ=>Projects (((ρ.1).1).2)
   ((ρ.1).2) (ρ.2)) (Prog.push _ (λ ρ=>Shape.Hom ((((ρ.1).1).1).2) (((ρ.1).1).2)) (Input.Map z a b)
   (Prog.push _ (λ ρ=>Bundle
   ((((ρ.1).1).1).2).C ((ρ.1).2)) (Input.Ore z b) (Prog.push _ (λ ρ=>Bundle
   (((ρ.1).1).2).C ((ρ.1).2)) (Input.Ore z a) (Prog.push _ (λ ρ=>Shape ((ρ.1).2).g) (Input.shapes z) (Prog.push
   _ (λ ρ=>Shape (ρ.2).g) (Input.shapes z) (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2)) (a.1)) (b.1)) x) y) f))):
  (ingot x).image f=ingot y
 prod_ingot {a b} {x:z.Ore a} {y:z.Ore b} (hx:z.Fine x) (hy:z.Fine y):
  ingot (z.prodOre x y)=(ingot x).prod (ingot y)
 dim_ingot {a} {x:z.Ore a} (hx:z.Fine x):
  (pinEq (z.G.v) (z.normOre x) ((ingot x).dim.val))
 ht_ingot {a} {x:z.Ore a} (hx:z.Fine x):
  (pinLe (z.G.v) ((ht (ingot x)).val) (z.feeOre x))
 fee_ingot {a} {x:z.Ore a} (hx:z.Fine x) {b} (f:z.Map a b):
  (pinEq (z.G.v) (Oracle.master.eval (z.feeMap x f)) (((ingot x).image f).dim.val))
 cash [z.G.Small z.Ω] {src fog dst} {x:z.Ore fog} (hx:z.Fine x)
   {test:(NSA.Arr (z.Ω) (z.Map (z.pair src fog) dst))} {S} (accept:z.Accept x test S)
   (U:C.Zone src):
  let y:z.G.R:=z.gaugeAsk toQGauge U (ingot x) test
  (pinLe (z.G.v) ((lip*U.dim-2*lip*y-(1+δ)*ht U).val) (S))
namespace Mill
variable {z:Input} (m:Mill z)
abbrev useOre {a} (x:z.Ore a) (_:z.Fine x):=m.ingot x
theorem legal_useOre:Legal (@useOre z m):=m.legal_ingot
end Mill
set_option maxHeartbeats 575000 in
theorem Input.legal_meanRoll (z:Input) [z.G.Small z.Ω]:Legal z.meanRoll:=by
 unfold meanRoll
 simp only [div_eq_mul_inv]
 have sumLegal:Legal (Scale.sum (G:=z.G) (I:=z.Ω)):=by
  exact lF fun J _ hf=>((Scale.legal_sum.map (lA z.Ω J)).app
   (plot_proof (fun _=>inferInstanceAs (z.G.Small z.Ω)))).app hf
 exact λ I =>
    pF fun J r x a =>
     pA (pA (Scale.legal_mul J) (pA (sumLegal J) ‹Plot x›))
      (lA (Scale.res z.G ↑(hcard (Ω z)))⁻¹ J)
end FQ
end
noncomputable section
namespace FQ
open Gems NSA HX Growth
structure Zoom (z:Input) where
 scale:Scale
 le:z.G ≤ scale
 big:(pinMuch scale.v 1 z.Gbig)
namespace Zoom
variable {z:Input} (r:Zoom z)
def high:Input:=
 { z with
   G:=r.scale
   L_mod:=by exact Grow.change z.L_mod r.le
   g_large:=r.big
   marks_light:=⟨by exact Scale.Mod.mono z.marks_light.1 r.le⟩ }
abbrev up (a:z.Reg):r.high.Reg:=
 ⟨a.val,by
  change r.scale.Mod (z.vol a)
  exact Scale.Mod.mono a.property r.le⟩
theorem legal_up:Legal r.up:=by
 apply lF;intro J a ha
 exact ha
theorem fine_up {a} {x:z.Ore a} (h:z.Fine x):r.high.Fine (a:=r.up a) x:=by
 change r.scale.Mod (z.countOre x)
 exact Scale.Mod.mono h r.le
variable {I:NSA.Obj.{0}}
abbrev upFamily (a:I→z.Reg):=fun i=>r.up (a i)
set_option maxHeartbeats 475000 in
set_option synthInstance.maxSize 2048 in
def fold (a:I→z.Reg):
  r.high.Map (r.high.many (r.upFamily a)) (r.up (z.many a)):=
 r.high.forward67 (r.high.many (r.upFamily a)) (r.up (z.many a))
set_option maxHeartbeats 475000 in
set_option synthInstance.maxSize 2048 in
def spread (a:I→z.Reg):
  r.high.Map (r.up (z.many a)) (r.high.many (r.upFamily a)):=
 r.high.back67 (r.up (z.many a)) (r.high.many (r.upFamily a))
end Zoom
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
section
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
open OAI.NumberTheory.EllipticRank.Inv Palette OAI.NumberTheory.RankCircuits.Flow
open scoped BigOperators
namespace Quote
variable (F:Frame) {a b c:Shape F.g}
private abbrev keyOre (k:F.C.Key) (i:(F.C.shape k).Iso a):=
 (Bundle.single F.C k).turn i
private abbrev seedOre (k:F.C.Key) (i:(F.C.shape k).Iso a):=
 (Bundle.single F.C.tokens (.seed k)).turn i
private theorem ask_eq (k:F.C.Key) (i:(F.C.shape k).Iso a)
  (y:Bundle F.C b) (test:F.roll.Ω→(a.prod b).Hom c) (w:Oracle.World) :
  Coupon.ask ⟨a,b,y,fun _=>c,test,0⟩ F.C.offer (F.reader.table w) (seedOre F k i)
  = 𝔼 t,F.feeMap ((keyOre F k i).prod y) (test t) w:=by
 let r:Ctx.Reindex
    ((seedOre F k i).ctx.prod (F.C.offer.ctx y.ctx))
    (F.C.offer.ctx ((keyOre F k i).prod y).ctx):=
  ⟨Equiv.refl _,⟨fun x j=>(x.1 j,x.2 j),fun x=>(fun j=>(x j).1,fun j=>(x j).2),
    fun _=>rfl,fun _=>rfl⟩,
    by rintro (_ | _) <;> rfl,by rintro (_ | _) x <;> rfl⟩
 unfold Coupon.ask
 refine Finset.expect_congr rfl (fun t _=> ?_)
 have hd:=(F.reader.blanket w).reindex r none 0
  (Test.exact 1 (fun x j=>test t (x j)))
 rw [Test.exact_pull] at hd
 exact hd
private theorem conc (d:Coupon F.C F.roll) (x:Bundle F.C.tokens d.src)
  (k:F.C.Tok) (B S:ℝ) :
  Convex ℝ {p:F.Table | S≤F.s.L*p.rkey k-2*F.s.L*d.ask F.C.offer p x-B+F.s.dust}:=by
 intro p hp q hq u v hu hv e
 simp only [Set.mem_ofPred_eq] at *
 rw [show Db.rkey (u•p+v•q) k=u*p.rkey k+v*q.rkey k by rfl,
  show d.ask F.C.offer (u•p+v•q) x=u*d.ask F.C.offer p x+v*d.ask F.C.offer q x by
   simp [Coupon.ask,Db.ent,Finset.expect_add_distrib,← Finset.mul_expect]]
 linear_combination u*hp+v*hq+(F.s.dust-B-S)*e
private theorem feeMap_bound (x:Bundle F.C a) (f:a.Hom b) (w:Oracle.World) :
  |F.feeMap x f w| ≤ 1*(F.s.M:ℝ)^20:=by
 apply (F.reader.blanket w).bound none
  ⟨F.C.offer.ctx x.ctx,0,Test.exact 1 (fun y j=>f (y j))⟩ (by norm_num)
 exact ⟨by simp,fun r hr=>(show r=_ from Finset.mem_singleton.mp hr) ▸ le_rfl⟩
open scoped NNRat in
private theorem affine {I:Type} [Fintype I] [Nonempty I] (f:I→Oracle.Reader)
  {σ:Oracle.Form} {P} (hs:Oracle.Supports σ P) {B r s:ℝ}
  (h: ∀ i w,|f i w| ≤ B)
  (pos: ∀ w,P w → r * (𝔼 i,f i w) ≤ s) :
  r * (𝔼 i,σ (f i)) ≤ s:=by
 have t:=hs.positive ((fun _=>s)-r•(𝔼 i,f i)) (|s| + |r| * B)
 have ex:σ (𝔼 i,f i)=𝔼 i,σ (f i):=
  map_expect (σ.restrictScalars ℚ≥0) _ _
 simpa only [map_sub,hs.const,map_smul,ex,smul_eq_mul,sub_nonneg] using t
  (fun w=>by
    rw [Pi.sub_apply,Pi.smul_apply,Finset.expect_apply,smul_eq_mul]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    have:=Finset.abs_expect_le Finset.univ (fun i=>f i w)
    gcongr
    exact this.trans (Finset.expect_le Finset.univ_nonempty fun i _=>h i w))
  (fun w hw=>by
    rw [Pi.sub_apply,Pi.smul_apply,Finset.expect_apply,smul_eq_mul]
    exact sub_nonneg.mpr (pos w hw))
variable (y:Bundle F.C b) (test:F.roll.Ω→(a.prod b).Hom c)
def Cert (S:ℝ) (x:Bundle F.C a) (k:Oracle.Ticket):Prop:=
 ∀ σ,Oracle.Supports σ (fun w=>w.card≤F.s.M∧k∈w) →
  2*F.s.L*(𝔼 t,σ (F.feeMap (x.prod y) (test t))) ≤
   F.s.L*(F.normOre x+(F.s.M:ℝ)⁻¹)-F.feeOre x+F.s.dust-S
def Posted (S:ℝ):=
 F.accept ⟨a,b,y,fun _=>c,test,S⟩ ∧
 ∃ x:Bundle F.C a,x.l.size=1 ∧ ∃ k,Cert F y test S x k
theorem posted_of_richAt
   (h:RichAt F.extra ⟨a,b,y,fun _=>c,test,0⟩): ∃ S,Posted F y test S:=by
 obtain ⟨S,k,i,acc,win⟩:=h
 let x:=keyOre F k i
 let d:Coupon F.C F.roll:=⟨a,b,y,fun _=>c,test,0⟩
 let m:F.Menu:=⟨∅,by simp,by simp⟩
 obtain ⟨q,hq⟩:=F.reader.honors (.menu m) trivial
 refine ⟨S,acc,x,?_,q,fun σ hs=> ?_⟩
 · change Fintype.card Unit=1
   simp
 apply affine _ hs (fun i w=>feeMap_bound ..)
 intro w hw
 have extra:F.reader.table w∈convexHull ℝ (F.extra m):=
   (show Palette.Prices F.extra m _ from hq w hw.1 hw.2).extra
 have cv:=conc F d (seedOre F k i) (.seed k) (F.cost (.key k)) S
 have ax {S:Set F.Table} (hs:Convex ℝ S) (he:F.extra m⊆S):F.reader.table w∈S:=
   convexHull_min he hs extra
 have t:=ax cv (fun p hp=>win m p hp)
 simp only [d,Set.mem_ofPred_eq] at t
 rw [ask_eq] at t
 have en:F.normOre x=F.rate (.key k):=by
   change ∑ _:Unit,F.rate (.key k)=_
   simp
 have ec:F.feeOre x=F.cost (.key k):=by
   change ∑ _:Unit,F.cost (.key k)=_
   simp
 have le:(F.reader.table w).rkey (.seed k)-F.rate (.key k)≤(F.s.M:ℝ)⁻¹:=
   (abs_le.mp ((F.reader.blanket w).fresh (.key k))).2
 have:0≤F.s.L:=le_trans (by positivity) F.s.l_le
 rw [en,ec]
 unfold x
 linear_combination t+F.s.L*le
end Quote
end Flux
end
end
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
open scoped BigOperators
def dust (z:Input):(NSA.fixed ℝ):=(Lift.map (fun F:Frame=>F.s.dust) z.f)
open NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem tinyM67:z.G.Tiny z.M⁻¹:=by
 have p:1≤z.M:=(p67large z.G.mod_one z.g_size.1 z.g_large).trans z.g_size.2.2
 intro b
 apply z.g_large
 apply Grow.trans (Grow.of_abs_le (x:=z.Gbig) (y:=z.M) (by
  rw [abs_of_nonneg z.g_size.1,abs_of_nonneg (zero_le_one.trans p)]
  exact z.g_size.2.2))
 simpa only [one_mul,inv_mul_cancel₀ (zero_lt_one.trans_le p).ne'] using Grow.mul b (Grow.refl z.M)
theorem tiny_dust:z.G.Tiny (dust z):=by
 have h:1≤z.M:=(p67large z.G.mod_one z.g_size.1 z.g_large).trans z.g_size.2.2
 obtain ⟨j,F,r⟩:=exists_rep_hy z.f
 have d:=Lift.rep_map (fun x:Frame=>x.s.dust) r
 have m:=Lift.rep_map (fun x:Frame=>(x.s.M:ℝ)) r
 have p:= (ple (po j) m).mp h
 have lo:0≤dust z:=by
  apply (ple (pz j) d).mpr
  exact Eventually.of_forall fun i=>by unfold Inv.Scale.dust Inv.Scale.H;positivity
 have hi:dust z ≤ z.M⁻¹:=by
  apply (ple d (pii m)).mpr
  apply p.mono
  intro i h
  have pos:0<(F i).s.J:=lt_of_lt_of_le (by decide) (F i).s.large
  unfold Inv.Scale.dust Inv.Scale.H
  exact inv_anti₀ (zero_lt_one.trans_le h) (le_self_pow₀ h (by positivity))
 exact Grow.trans_much (K36.rise lo hi) tinyM67
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private theorem omegaRep67 {j:Stage} {F:Sample→Frame} (hf:Rep j z.f F):
  Rep j z.Ω (fun i=>(F i).roll.Ω):=
 rep_readType (Σ _:Unit,Frame) (fun q=>q.2.roll.Ω) (zF z) (fun i=>⟨(),F i⟩)
  (models_push Unit (fun _=>Frame) (fixed Frame) Prog.empty z.f (fun _=>()) F models_empty hf)
namespace Quote
variable (m:Mill z) {a b c:z.Reg} [z.G.Small z.Ω]
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
theorem roll_pos:0<z.G.res (hcard z.Ω):=by
 obtain ⟨j,F,r⟩:=exists_rep_hy z.f
 have h:Nonempty z.Ω:=(tr_nonempty _ _ (omegaRep67 r)).mpr (Eventually.of_forall fun _=>inferInstance)
 exact z.G.small_card_pos z.Ω
def hexpec (f:(NSA.Arr (z.Ω) ((NSA.fixed ℝ)))):(NSA.fixed ℝ):=(zv (zu (zF z) (λ q=>(q.2.roll.Ω)→ℝ) f) (λ q=>ℝ) (λ q=>𝔼 i,q.2 i) (fixed ℝ) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ a=>zd f _ (O (Z (Y (O (Y a))) (zs ℝ))) (λ b _ c=>zb (zf (Z (Y (T a b)) c) (zs ℝ)))))))
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 2048 in
private theorem repHexpec67 {j:Stage} {F:Sample→Frame} {f:NSA.Arr z.Ω (fixed ℝ)}
  {V:∀i,(F i).roll.Ω→ℝ} (hf:Rep j z.f F) (hV:Rep j f V):
  Rep j (hexpec f) (fun i=>𝔼 x,V i x):=by
 have a:=models_push Unit (fun _=>Frame) (fixed Frame) Prog.empty z.f (fun _=>()) F (models_empty (j:=j)) hf
 have b:=models_push (Σ _:Unit,Frame) (fun q=>q.2.roll.Ω→ℝ) (NSA.Arr z.Ω (fixed ℝ)) (zF z) f
  (fun i=>⟨(),F i⟩) V a hV
 unfold hexpec zv
 refine rep_read (Σ q:(Σ _:Unit,Frame),q.2.roll.Ω→ℝ) (fun _=>ℝ) (fun q=>𝔼 x,q.2 x)
  _ (fixed ℝ) _ (fun i=>⟨⟨(),F i⟩,V i⟩) ?_
 exact b
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
theorem meanRoll_approx (f:(NSA.Arr (z.Ω) ((NSA.fixed ℝ)))) (g:z.Ω→z.G.R) (h:∀ i,(pinEq (z.G.v) (f i) ((g i).val))):
  (pinEq (z.G.v) ((hexpec f)) ((z.meanRoll g).val)):=by
 have:=z.G.small_hFinite z.Ω
 have e:(hexpec f)=hsum f/hcard z.Ω:=by
  obtain ⟨j,F,hf⟩:=exists_rep_hy z.f
  obtain ⟨r,V,hV⟩:=(rep_arr (omegaRep67 hf) (rep_std j ℝ)).exists_rep f
  have t:=omegaRep67 (hf.reidx r)
  have e:=repHexpec67 (z:=z) (hf.reidx r) hV
  have w:=rep_heval t (HMeasure.rep_count t (HFinset.rep_allS t this.out (fun _=>inferInstance)))
   (fun x=>f x) V (fun _ s _ k=>rep_ieval (t.reidx s) (rep_std _ ℝ) (hV.reidx s) k)
  apply (e.eq_iff (pd w (phnat (α:=ℝ) (rep_hcard t)))).mpr
  apply Eventually.of_forall
  intro i
  simp only [FMeasure.eval_count,Finset.expect_eq_sum_div_card,Finset.card_univ,Nat.card_eq_fintype_card]
  congr 2
  all_goals first | rfl | exact Subsingleton.elim _ _ | exact Finset.ext fun x=>by simp
 rw [e]
 unfold Input.meanRoll
 exact Shine.div (a:=Scale.sum g) (Scale.sum_approx (by exact (isInternal_arr f).legal) h)
  (Shine.of_mod (z.G.small_mod z.Ω)) roll_pos.ne'
omit [z.G.Small z.Ω] in
private theorem numeric
  (S N A H:(NSA.fixed ℝ)) (d a h:z.G.R)
  (hS:2*z.L*A≤z.L*(N+z.M⁻¹)-H+dust z-S)
  (hn:(pinEq (z.G.v) (N) (d.val))) (ha:(pinEq (z.G.v) (A) (a.val))) (hh:(pinLe (z.G.v) (h.val) (H))):
  (pinLe (z.G.v) (S) ((m.lip*d-2*m.lip*a-h).val)):=by
 have l:Shine z.L m.lip:=m.lip_eq.symm ▸ Shine.of_mod (by exact z.L_mod)
 have i:Shine z.M⁻¹ (0:z.G.R):=by
   change pinMuch z.G.v (z.M⁻¹-(0:z.G.R).val) 1
   rw [Scale.R.val_zero,sub_zero]
   exact tinyM67
 have e:=l.mul ((show Shine N d from hn).add i)
 have e':=(Shine.two.mul l).mul (show Shine A a from ha)
 rw [add_zero] at e
 have k:=AlmostEq.le (e.sub e')
 have t:pinLe z.G.v (dust z) 0:=B35.bound (g:=z.G) tiny_dust (by rw [sub_zero])
 rw [Scale.R.val_sub (m.lip*d-2*m.lip*a) h]
 exact B35.combine (B35.combine k hh (x:=z.L*(N+z.M⁻¹)-2*z.L*A-H) (y:=(m.lip*d-2*m.lip*a).val-h.val)
   (by linarith)) t (by linarith only [hS])
variable {y:z.Ore b} {test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) c))}
def score (y:z.Ore b) (test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) c)))
  (U:m.C.Zone a) (r:z.G.R):z.G.R:=
 m.lip*U.dim -
  2*m.lip*z.gaugeAsk m.toQGauge U (m.ingot y) test-r*m.ht U
section
variable {j:Stage} {F:Sample→Frame}
private theorem shapes67 (h:Rep j z.f F):
 Rep j z.shapes (fun i=>Shape (F i).g):=O (Y h)
variable {A B C:∀ i,Shape (F i).g}
private theorem ores67 (h:Rep j z.f F) (ha:Rep j a.1 A):
 Rep j (z.Ore a) (fun i=>Bundle (F i).C (A i)):=O (Z (Y h) ha)
private theorem pair67 (h:Rep j z.f F) (ha:Rep j a.1 A) (hb:Rep j b.1 B):
 Rep j (z.pair a b).1 (fun i=>(A i).prod (B i)):=zr (Z (Z (Y h) ha) hb)
private theorem map67 (h:Rep j z.f F) (ha:Rep j a.1 A) (hb:Rep j b.1 B):
 Rep j (z.Map a b) (fun i=>Shape.Hom (A i) (B i)):=O (Z (Z (Y h) ha) hb)
end
set_option maxHeartbeats 950000 in
private theorem samples67 (y:z.Ore b) (t:NSA.Arr z.Ω (z.Map (z.pair a b) c)) (S:fixed ℝ)
  {p:Prop} (act:∀ (j:Stage) (F:Sample→Frame) (A B C:∀ i,Shape (F i).g)
   (D:∀ i,Bundle (F i).C (B i)) (U:∀ i,(F i).roll.Ω→((A i).prod (B i)).Hom (C i)) (V:Sample→ℝ),
   Rep j z.f F → Rep j a.1 A → Rep j b.1 B → Rep j c.1 C →
   Rep j y D → Rep j t U → Rep j S V → p):p:=by
 obtain ⟨j,F,V,hf,hv⟩:=pair_rep_hy z.f S
 obtain ⟨r,A,ha⟩:=(shapes67 hf).exists_rep a.1
 obtain ⟨s,B,hb⟩:=(shapes67 (T hf r)).exists_rep b.1
 obtain ⟨l,C,hc⟩:=(shapes67 (T (T hf r) s)).exists_rep c.1
 have e:=T (T (T hf r) s) l
 obtain ⟨g,D,hd⟩:=(ores67 (a:=b) e (T hb l)).exists_rep y
 have h:=T e g
 have x:=T (T (T ha s) l) g
 have w:=T (T hb l) g
 have q:=T hc g
 have hmap:=map67 (a:=z.pair a b) (b:=c) h (pair67 (a:=a) (b:=b) h x w) q
 obtain ⟨m,U,hu⟩:=(rep_arr (omegaRep67 h) hmap).exists_rep t
 exact act m.stage _ _ _ _ _ _ _ (T h m) (T x m) (T w m) (T q m) (T hd m) hu (T (T (T (T (T hv r) s) l) g) m)
def hposted (y:z.Ore b) (test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) c))) (S:(NSA.fixed ℝ)):=
 (zw (zu (zu (zu (zu (zu (zu (zF z) (fun q=>Shape (q.2.g)) a.1) (fun q=>Shape (q.1.2.g)) b.1) (fun q=>Shape (q.1.1.2.g)) c.1) (fun q=>Bundle (q.1.1.1.2.C) q.1.2) y) (fun q=>(q.1.1.1.1.2.roll.Ω)→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.1.2) test) (fun q=>ℝ) S) (fun q=>Flux.Quote.Posted q.1.1.1.1.1.1.2 q.1.1.2 q.1.2 q.2))
private abbrev pairBook67:=Σ q:(Σ q:(Σ _:Unit,Frame),Shape q.2.g),Shape q.1.2.g
private abbrev postBook67:=Σ _:(Σ q:(Σ q:(Σ q:pairBook67,Shape q.1.1.2.g),Bundle q.1.1.1.2.C q.1.2),q.1.1.1.1.2.roll.Ω→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.1.2),ℝ
private abbrev acceptBook67:=Σ _:(Σ q:(Σ q:(Σ q:pairBook67,Bundle q.1.1.2.C q.2),Shape q.1.1.1.2.g),q.1.1.1.1.2.roll.Ω→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.2),ℝ
private abbrev certBook67:=Σ _:(Σ q:postBook67,Bundle q.1.1.1.1.1.1.2.C q.1.1.1.1.1.2),Oracle.Ticket
set_option maxHeartbeats 1150000 in
set_option synthInstance.maxSize 2048 in
private theorem openPost67 {S:fixed ℝ} (p:hposted y test S):
 z.Accept y test S ∧ ∃ x:z.Ore a,z.countOre x=1 ∧
    ∃ k:Hy Oracle.Ticket,(zw (zu (zu (zu (zu (zu (zu (zu (zu (zF z) (fun q=>Shape (q.2.g)) a.1) (fun q=>Shape (q.1.2.g)) b.1) (fun q=>Shape (q.1.1.2.g)) c.1) (fun q=>Bundle (q.1.1.1.2.C) q.1.2) y) (fun q=>(q.1.1.1.1.2.roll.Ω)→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.1.2) test) (fun q=>ℝ) S) (fun q=>Bundle (q.1.1.1.1.1.1.2.C) q.1.1.1.1.1.2) x) (fun q=>Oracle.Ticket) k) (fun q=>Flux.Quote.Cert q.1.1.1.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)):=by
 apply samples67 y test S
 intro j F A B C D U V hf ha hb hc hy hu hv
 have w:Tr j (hposted y test S) (fun i=>Posted (F i) (D i) (U i) (V i)):=by
   unfold hposted zw
   refine tr_readProp postBook67 _ _ (fun i=>⟨⟨⟨⟨⟨⟨⟨(),F i⟩,A i⟩,B i⟩,C i⟩,D i⟩,U i⟩,V i⟩) ?_
   exact Z (Z (Z (Z (Z (Z (Y hf) ha) hb) hc) hy) hu) hv
 have e:=w.mp p
 constructor
 · unfold Input.Accept
   refine (tr_readProp (j:=j) acceptBook67 _ _ (fun i=>⟨⟨⟨⟨⟨⟨⟨(),F i⟩,A i⟩,B i⟩,D i⟩,C i⟩,U i⟩,V i⟩) ?_).mpr ?_
   · exact Z (Z (Z (Z (Z (Z (Y hf) ha) hb) hy) hc) hu) hv
   · exact e.mono fun _ h=>h.1
 obtain ⟨r,_,w⟩:=reindex_of_eventually e
 choose X cnt K cert using fun i=>(w i).2
 obtain ⟨x,hx⟩:=(ores67 (a:=a) (T hf r) (T ha r)).exists_represented X
 obtain ⟨k,hk⟩:=(rep_std r.stage Oracle.Ticket).exists_represented K
 refine ⟨x,?_,k,?_⟩
 · have t:Rep r.stage (z.countOre x) (fun i=>((X i).l.size:ℝ)):=zr (Z (Z (Y (T hf r)) (T ha r)) hx)
   exact (t.eq_iff (po _)).mpr (Eventually.of_forall fun i=>by rw [cnt i];simp)
 · unfold zw
   refine (tr_readProp (j:=r.stage) certBook67 _ _ (fun i=>⟨⟨⟨⟨⟨⟨⟨⟨⟨(),F (r i)⟩,A (r i)⟩,B (r i)⟩,C (r i)⟩,D (r i)⟩,U (r i)⟩,V (r i)⟩,X i⟩,K i⟩) ?_).mpr ?_
   · exact Z (Z (Z (Z (Z (Z (Z (Z (Y (T hf r)) (T ha r)) (T hb r)) (T hc r)) (T hy r)) (T hu r)) (T hv r)) hx) hk
   · exact Eventually.of_forall cert
set_option maxHeartbeats 600000 in
private theorem observed67 {j:Stage} {I:Sample→Type}
   (h:Rep j z.Ω I) (v:z.Ω→Oracle.Read) (w:∀ i,I i→Oracle.Reader)
   (hv:∀ (x:z.Ω) (r:Reidx j) (y:∀ i,I (r i)),Rep r.stage x y→
     Rep r.stage (v x) (fun i=>w (r i) (y i))) (k:Hy Oracle.Ticket):
   ∃ (g:NSA.Arr z.Ω (fixed ℝ)) (r:Reidx j) (σ:Hy Oracle.Form) (R:Sample→Oracle.Form),
    Rep r.stage σ R ∧ Oracle.coreHonors σ (Oracle.oneSet k) ∧
    Rep r.stage g (fun i x=>R i (w (r i) x)) ∧
    ∀ i,g i=Oracle.master.eval (v i):=by
 have:=Scale.Small.testable z.G z.Ω
 obtain ⟨f,hf⟩:=(rep_arr h (Oracle.rep_read j)).exists_represented w
 obtain ⟨s,hs,mem⟩:=Oracle.fits_range (Oracle.asReaders f)
 obtain ⟨σ,_,hsupp,ev⟩:=Oracle.master.realize s _ hs (Oracle.fits_singleton k)
 obtain ⟨r,R,hr⟩:=(rep_std j Oracle.Form).exists_rep σ
 obtain ⟨g,hg⟩:=(rep_arr (T h r) (rep_std r.stage ℝ)).exists_represented (fun i t=>R i (w (r i) t))
 refine ⟨g,r,σ,R,hr,hsupp z.ready,hg,?_⟩
 intro x
 obtain ⟨d,X,hx⟩:=(T h r).exists_rep x
 have eq:f x=v x:=by
  obtain ⟨a,u,e⟩:=h.exists_rep x
  exact (rep_ieval (T h a) (Oracle.rep_read a.stage) (T hf a) e).unique (hv x a u e)
 rw [←eq,ev (f x) ((mem _).mpr ⟨x,Oracle.asReaders_apply f x⟩)]
 exact (rep_ieval (T (T h r) d) (rep_std d.stage ℝ) (T hg d) hx).unique
  (Lift.rep_map₂ (fun (s:Oracle.Form) (a:Oracle.Reader)=>s a) (T hr d)
    (Oracle.repr_reader (rep_ieval (T (T h r) d) (Oracle.rep_read d.stage) (T (T hf r) d) hx)))
set_option maxHeartbeats 500000 in
private theorem pays67 {j:Stage} {F:Sample→Frame} {σ:Hy Oracle.Form} {R:Sample→Oracle.Form}
   {k:Hy Oracle.Ticket} {K:Sample→Oracle.Ticket}
   (h:Rep j z.f F) (l:Rep j σ R) (t:Rep j k K) (o:Oracle.coreHonors σ (Oracle.oneSet k)):
   ∀ᶠ i in base j,Oracle.Supports (R i) (fun w=>w.card≤(F i).s.M∧K i∈w):=by
 obtain ⟨r,W,u⟩:=(rep_std j ℝ).exists_rep Oracle.width
 have d:=(ple u (Lift.rep_map (fun x:Frame=>(x.s.M:ℝ)) (T h r))).mp z.width
 have a:=Lift.rep_map (fun k:Oracle.Ticket=>({k}:Oracle.World)) (T t r)
 have b:=Lift.rep_map₂ Prod.mk u a
 have e:=(rep_truth (Lift.rep_map₂ (fun m (s:ℝ×Oracle.World)=>
  Oracle.Supports m (fun w=>(w.card:ℝ) ≤ s.1 ∧ s.2 ⊆ w)) (T l r) b)).mp o
 have after67 {P:Sample→Prop} (a:∀ᶠ i in base r.stage,P (r i)):∀ᶠ i in base j,P i:=
  (eventually_congr (r.eqv.mono fun _ k=>iff_of_eq (congrArg P k))).mp a
 apply after67
 filter_upwards [d,e] with i p q
 exact q.mono fun w g=>⟨Nat.cast_le.mp (g.1.trans p),Finset.singleton_subset_iff.mp g.2⟩
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem upper (hy:z.Fine y) {S:(NSA.fixed ℝ)} {x:z.Ore a} (hx:z.Fine x)
  {k:Hy Oracle.Ticket}
  (cert:(zw (zu (zu (zu (zu (zu (zu (zu (zu (zF z) (fun q=>Shape (q.2.g)) a.1) (fun q=>Shape (q.1.2.g)) b.1) (fun q=>Shape (q.1.1.2.g)) c.1) (fun q=>Bundle (q.1.1.1.2.C) q.1.2) y) (fun q=>(q.1.1.1.1.2.roll.Ω)→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.1.2) test) (fun q=>ℝ) S) (fun q=>Bundle (q.1.1.1.1.1.1.2.C) q.1.1.1.1.1.2) x) (fun q=>Oracle.Ticket) k) (fun q=>Flux.Quote.Cert q.1.1.1.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2))):
  (pinLe (z.G.v) (S) ((score m y test (m.ingot x) 1).val)):=by
 apply samples67 y test S
 intro j F A B C D U V hf ha hb hc hy0 hu hv
 obtain ⟨r,X,hx0⟩:=(ores67 (a:=a) hf ha).exists_rep x
 obtain ⟨s,K,hk⟩:=(rep_std r.stage Oracle.Ticket).exists_rep k
 have aF:=T (T hf r) s
 have aA:=T (T ha r) s
 have aB:=T (T hb r) s
 have aC:=T (T hc r) s
 have aX:=T hx0 s
 have aD:=T (T hy0 r) s
 have aU:=T (T hu r) s
 have aV:=T (T hv r) s
 have ck:∀ᶠ i in base s.stage,Cert (F (r (s i))) (D (r (s i))) (U (r (s i))) (V (r (s i))) (X (s i)) (K i):=by
   unfold zw at cert
   exact (tr_readProp (j:=s.stage) certBook67 _ _
    (fun i=>⟨⟨⟨⟨⟨⟨⟨⟨⟨(),F (r (s i))⟩,A (r (s i))⟩,B (r (s i))⟩,C (r (s i))⟩,D (r (s i))⟩,U (r (s i))⟩,V (r (s i))⟩,X (s i)⟩,K i⟩)
    (Z (Z (Z (Z (Z (Z (Z (Z (Y aF) aA) aB) aC) aD) aU) aV) aX) hk)).mp cert
 have omega:=omegaRep67 aF
 have ab:=pair67 (a:=a) (b:=b) aF aA aB
 have prod:Rep s.stage (z.prodOre x y) (fun i=>(X (s i)).prod (D (r (s i)))):=
   zr (Z (Z (Z (Z (Y aF) aA) aB) aX) aD)
 have mm:=map67 (a:=z.pair a b) (b:=c) aF ab aC
 let f:=fun i:z.Ω=>z.feeMap (z.prodOre x y) (test i)
 let w:=fun i (t:(F (r (s i))).roll.Ω)=>(F (r (s i))).feeMap ((X (s i)).prod (D (r (s i)))) (U (r (s i)) t)
 have fr:∀ (x:z.Ω) (l:Reidx s.stage) (t:∀ i,(F (r (s (l i)))).roll.Ω),Rep l.stage x t→
    Rep l.stage (f x) (fun i=>w (l i) (t i)):=by
   intro v l t b
   have a:=rep_ieval (T omega l) (T mm l) (T aU l) b
   exact zr (Z (Z (Z (Z (Y (T aF l)) (T ab l)) (T aC l)) (T prod l)) a)
 obtain ⟨g,l,σ,R,hr,ho,hg,ge⟩:=observed67 omega f w fr k
 rw [score,one_mul]
 refine numeric m S _ (hexpec g) _ _ _ _ ?_ (m.dim_ingot hx) ?_ (m.ht_ingot hx)
 · have n:Rep s.stage (z.normOre x) (fun i=>(F (r (s i))).normOre (X (s i))):=zr (Z (Z (Y aF) aA) aX)
   have b:Rep s.stage (z.feeOre x) (fun i=>(F (r (s i))).feeOre (X (s i))):=zr (Z (Z (Y aF) aA) aX)
   have mL:=Lift.rep_map (fun t:Frame=>t.s.L) (T aF l)
   have mM:=Lift.rep_map (fun t:Frame=>(t.s.M:ℝ)) (T aF l)
   have md:=Lift.rep_map (fun t:Frame=>t.s.dust) (T aF l)
   have ev:=repHexpec67 (T aF l) hg
   have P:=pays67 (T aF l) hr (T hk l) ho
   have Q:∀ᶠ i in base l.stage,Cert (F (r (s (l i)))) (D (r (s (l i)))) (U (r (s (l i)))) (V (r (s (l i)))) (X (s (l i))) (K (l i)):=by
    let v:=fun i=>Cert (F (r (s i))) (D (r (s i))) (U (r (s i))) (V (r (s i))) (X (s i)) (K i)
    exact (eventually_congr (l.eqv.mono fun _ h=>iff_of_eq (congrArg v h))).mpr ck
   apply (ple (pm (pm (rep_std l.stage (2:ℝ)) mL) ev)
    (ps (pa (ps (pm mL (pa (T n l) (pii mM))) (T b l)) md) (T aV l))).mpr
   filter_upwards [P,Q] with i p q
   exact q (R i) p
 · unfold Input.gaugeAsk
   apply meanRoll_approx g
   intro i
   rw [ge]
   erw [←m.prod_ingot hx hy]
   exact m.fee_ingot (z.fine_prodOre hx hy) (test i)
structure Sandwich (y:z.Ore b) (test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) c))) (S:(NSA.fixed ℝ)):Prop where
 mod:z.G.Mod S
 lower (U:m.C.Zone a):score m y test U (1+m.δ)≤z.G.res S
 upper:∃ W:m.C.Zone a,z.G.res S ≤ score m y test W 1
theorem sandwich (hy:z.Fine y) {S:(NSA.fixed ℝ)} (p:hposted y test S):
  Sandwich m y test S:=by
 obtain ⟨acc,x,count,k,cert⟩:=openPost67 p
 have up:=upper m hy (x:=x) (by (unfold Input.Fine;rw [count];exact z.G.mod_one)) (k:=k) cert
 have lo (U:m.C.Zone a):(pinLe (z.G.v) ((score m y test U (1+m.δ)).val) (S)):=
  m.cash hy acc U
 have sm:z.G.Mod S:=B35.bounded (Scale.R.mod _) (Scale.R.mod _) (lo (m.ingot x)) up
 exact ⟨sm,λ U=>by exact p67le _ _ sm (lo U),m.ingot x,by exact p67le' _ _ sm up⟩
end Quote
end Flux
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
def Book (z:FQ.Input):NSA.Obj.{0}:=Prog.readType _ (λ ρ=>(ρ.2).C.Key→Prop) (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2))
structure Pool (z:FQ.Input) where
 book:Book z
 rich:Prog.readProp _ (λ ρ=>Inv.Palette.Rich ((ρ.1).2).extra (ρ.2)) (Prog.push _ (λ ρ =>
  (ρ.2).C.Key→Prop) (Book z) (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty z.f) book)
 [small:z.G.Small z.Ω]
structure Dye (F:Frame) (B:Shape F.g) where
 src:Shape F.g
 batch:Bundle F.C src
 trap:Shape F.g
 out:src.Hom B
 lock:src.Hom trap
def Dye.Allowed {F:Frame} {B:Shape F.g} (d:Dye F B) (book:F.C.Key→Prop):=
 ∀ i,book (d.batch.l.slot i)
def Raw (z:FQ.Input) (B:z.shapes):NSA.Obj.{1}:=
 Prog.readType _ (λ ρ=>Dye ((ρ.1).2) (ρ.2)) (Prog.push _ (λ ρ=>Shape (ρ.2).g) (Input.shapes z)
  (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2)) B)
namespace Pool
structure Paint (r:Pool z) (B:z.Reg) where
 src:z.Reg
 batch:z.Ore src
 trap:z.Reg
 out:z.Map src B
 lock:z.Map src trap
 fine:z.Fine batch
 allowed:(Prog.readProp _ (fun ρ =>
  ∀ (i:((ρ.1).2).l.I),(ρ.2) (((ρ.1).2).l.slot i)) (Prog.push _ (λ ρ =>
  (((ρ.1).1).2).C.Key→Prop) (Book z) (Prog.push _ (λ ρ=>Bundle ((ρ.1).2).C (ρ.2)) (Input.Ore z src) (Prog.push
  _ (λ ρ=>Shape (ρ.2).g) (Input.shapes z) (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2)) (src.1)) batch) (r.1)))
variable {r:Pool z} {B:z.Reg}
namespace Paint
set_option synthInstance.maxSize 2048 in
def raw (d:r.Paint B):Raw z B.val:=
 (zv (zu (zu (zu (zu (zu (zu (zF z) (λ q=>Shape q.2.g) B.1) (λ q=>Shape q.1.2.g) d.src.val) (λ q=>Bundle (q.1.1.2.C) q.2) d.2) (λ q=>Shape q.1.1.1.2.g) d.trap.val) (λ q=>Shape.Hom q.1.1.2 q.1.1.1.2) d.4) (λ q=>Shape.Hom q.1.1.1.2 q.1.2) d.5) (λ q=>Flux.Dye q.1.1.1.1.1.1.2 q.1.1.1.1.1.2) (λ q=>Flux.Dye.mk q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2) (Flux.Raw z B.val) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ a=>zd B.1 _ (O (Y a)) (λ b _ c=>zd d.src.val _ (O (Y (T a b))) (λ e _ f=>zd d.2 _ (O (Z (Y (T (T a b) e)) f)) (λ g _ h=>zd d.trap.val _ (O (Y (T (T (T a b) e) g))) (λ i _ j=>zd d.4 _ (O (zj (zj (Z (Z (Y (T (T a b) e)) f) (T c e)) g) i)) (λ k _ l=>zd d.5 _ (O (zj (Z (zj (zj (Z (Y (T (T a b) e)) f) g) i) j) k)) (λ m _ n=>let D:=zj (Z (Y (T a b)) c) e;zb (zf (Z (zj (Z (zj (Z (zj (Z (zj (Z D f) g) h) i) j) k) l) m) n) (O (zj (zj (zj (zj D g) i) k) m)))))))))))))
instance:Law (r.Paint B)
  ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod
   ((internalSpace Dyn.{0}).prod (internalSpace Dyn.{0}))))):=
 Law.pull (β:=(Σ src:z.Reg,Σ _:z.Ore src,Σ trap:z.Reg,z.Map src B×z.Map src trap))
  (fun d=>⟨d.src,d.batch,d.trap,d.out,d.lock⟩)
instance:AllLegal (r.Paint B):=
 ⟨fun d i=>⟨lA d.src i,lA d.batch i,lA d.trap i,
   lA d.out i,lA d.lock i⟩⟩
theorem legal_mk:Legal (@Paint.mk z r):=by
 exact lF λ _ _ _=>pF λ _ r1 _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ _ r6 _ h6=>pF λ _ r7 _ h7=>⟨((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7),(((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7),((((h3.reindex r4).reindex r5).reindex r6).reindex r7),(((h4.reindex r5).reindex r6).reindex r7),((h5.reindex r6).reindex r7)⟩
theorem legal_src:Legal (@src z r):=by
 exact lF λ _ _ _=>pF λ _ _ _ h=>h.1
theorem legal_batch:Legal (@batch z r):=by
 exact lF λ _ _ _=>pF λ _ _ _ h=>h.2.1
theorem legal_trap:Legal (@trap z r):=by
 exact lF λ _ _ _=>pF λ _ _ _ h=>h.2.2.1
theorem legal_out:Legal (@out z r):=by
 exact lF λ _ _ _=>pF λ _ _ _ h=>h.2.2.2.1
theorem legal_lock:Legal (@lock z r):=by
 exact lF λ _ _ _=>pF λ _ _ _ h=>h.2.2.2.2
set_option maxHeartbeats 1050000 in
set_option synthInstance.maxSize 2048 in
theorem legal_raw:Legal (@raw z r):=by
 refine lF fun J B b=>pF fun I s d hd=>?_
 have hb:Plot (fun i:I=>(B (s i)).1):=plot_val (b.reindex s)
 have hs:Plot (fun i:I=>(d i).src.1):=plot_val (show Plot (fun i:I=>(d i).src) from hd.1)
 have ht:Plot (fun i:I=>(d i).trap.1):=plot_val (show Plot (fun i:I=>(d i).trap) from hd.2.2.1)
 unfold raw
 exact Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _
  (Prog.plot_push _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (Prog.plot_push _ _
   (lA (zF z) I) hb) hs) hd.2.1) ht) hd.2.2.2.1) hd.2.2.2.2)
def read (d:r.Paint B) (m:Mill z):m.C.Zone B:=
 ((m.useOre d.batch d.fine).ker d.lock).image d.out
theorem legal_read (m:Mill z):Legal (fun B (d:r.Paint B)=>d.read m):=by
 unfold read;exact fun I=>pF fun J r_1 x a=>pF fun J_1 r_2 x_1 a_1=>pA (pA (pA (pA (Zone.legal_image J_1) (pA (pA (legal_src J_1) (pA (Plot.asLegal a J_1) (pA
  (lI r_2 J_1) (plot_id J_1)))) a_1)) (Plot.reindex a r_2)) (pA (pA (pA (pA (Zone.legal_ker J_1) (pA (pA (legal_src J_1)
  (Plot.reindex a r_2)) a_1)) (pA (pA (legal_trap J_1) (Plot.reindex a r_2)) a_1)) (pA
  (pA (pA (Mill.legal_useOre m J_1) (pA (pA (legal_src J_1) (Plot.reindex a r_2)) a_1)) (pA (pA (legal_batch J_1) (pA
  (Plot.asLegal a J_1) (pA (lI r_2 J_1) (plot_id J_1)))) a_1)) (plot_proof fun i=>(x_1 i).fine))) (pA (pA (legal_lock J_1) (pA (Plot.asLegal a J_1) (pA (lI r_2 J_1)
  (plot_id J_1)))) a_1))) (pA (pA (legal_out J_1) (Plot.reindex a r_2)) a_1)
end Paint
set_option synthInstance.maxSize 2048 in
def Prediction (m:Mill z) (r:Pool z):Prop:=
 ∃ p:(zn (zF z) (fun q=>∀ B:Shape q.2.g,(Flux.Dye q.2 B)→ℝ)),
  ∀ (B:z.Reg) (d:r.Paint B),
   let a:(NSA.fixed ℝ):=(zv (zu (zu (zu (zu (zu (zu (zu (zF z) (λ R=>∀ B₀:Shape (R.2.g),(Flux.Dye R.2 B₀)→ℝ) p) (λ R=>Shape (R.1.2.g)) B.1) (λ R=>Shape (R.1.1.2.g)) d.src.val) (λ R=>Bundle (R.1.1.1.2.C) R.2) d.2) (λ R=>Shape (R.1.1.1.1.2.g)) d.trap.val) (λ R=>Shape.Hom R.1.1.2 R.1.1.1.2) d.4) (λ R=>Shape.Hom R.1.1.1.2 R.1.2) d.5) (λ R=>ℝ) (λ R=>R.1.1.1.1.1.1.2 R.1.1.1.1.1.2 (Flux.Dye.mk R.1.1.1.1.2 R.1.1.1.2 R.1.1.2 R.1.2 R.2)) (fixed ℝ) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ a=>zd B.1 _ (O (Y a)) (λ b _ c=>zd d.src.val _ (O (Y (T a b))) (λ e _ f=>zd d.2 _ (O (Z (Y (T (T a b) e)) f)) (λ g _ h=>zd d.trap.val _ (O (Y (T (T (T a b) e) g))) (λ i _ j=>zd d.4 _ (O (zj (zj (Z (Z (Y (T (T a b) e)) f) (T c e)) g) i)) (λ k _ l=>zd d.5 _ (O (zj (Z (zj (zj (Z (Y (T (T a b) e)) f) g) i) j) k)) (λ m _ n=>zd p _ (O (Y (T (T (T (T (T (T a b) e) g) i) k) m))) (λ o _ q=>zb (zf (Z (Z (Z (Z (Z (Z (Z (Y (T (T (T (T (T (T (T a b) e) g) i) k) m) o)) q) (T (T (T (T (T (T c e) g) i) k) m) o)) (T (T (T (T (T f g) i) k) m) o)) (T (T (T (T h i) k) m) o)) (T (T (T j k) m) o)) (T (T l m) o)) (T n o)) (zs ℝ)))))))))))))
   z.G.Mod a ∧
   m.ht (d.read m)≤z.G.res a∧z.G.res a≤(1+m.δ)*m.ht (d.read m)
end Pool
end Flux
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
variable {z:FQ.Input}
namespace Blend
open NSA.Transfer.Prog NSA.ShelfModel Filter Classical
def packer (F:Frame) (I:Type) (W:I→Shape F.g)
  (x:I→NSA.GermKit.D.{1})
  (B:Shape F.g) (h:∀ i,(x i).type=Bundle F.C (W i))
  (e:∃ _:Finite I,B=Shape.pi W):
  Bundle F.C B:=
 haveI:Finite I:=e.choose
 letI:=Fintype.ofFinite I
 (show B=_ from e.choose_spec) ▸ Bundle.pi (fun i=>cast (h i) (x i).val)
variable {I:NSA.Obj.{0}} {W:I→z.Reg}
def box (x:∀ i,z.Ore (W i)):(NSA.Arr (I) (Dyn.{1})):=
 opack fun i=>ibox (x i)
variable [z.G.Small I]
section
variable {j:Stage} {F:Sample→Frame} {A:Sample→Type} {B:∀i,A i→Shape (F i).g}
private theorem os67 (f:Rep j z.f F):Rep j z.shapes (fun i=>Shape (F i).g):=O (Y f)
private theorem ow67 (hw:Legal W) (f:Rep j z.f F) (p:Rep j I A) (w:Rep j (z.skeleton W) B)
 {k:I} {v:∀i,A i} (l:Rep j k v):Rep j (W k).1 (fun i=>B i (v i)):=by
 letI:=Scale.Small.testable z.G I
 rw [←z.skeleton_apply W hw k]
 exact rep_ieval p (os67 f) w l
private theorem ob67 {a:z.Reg} {S:∀i,Shape (F i).g} (f:Rep j z.f F) (l:Rep j a.1 S):
 Rep j (z.Ore a) (fun i=>Bundle (F i).C (S i)):=O (Z (Y f) l)
set_option maxHeartbeats 950000 in
private theorem owt67 (x:∀ i,z.Ore (W i)) (hw:Legal W) (hx:Legal x)
 (f:Rep j z.f F) (p:Rep j I A) (w:Rep j (z.skeleton W) B)
 {D:∀i,A i→GermKit.D.{1}} (l:Rep j (box x) D):
 ∀ᶠ i in base j, ∀ k,(D i k).type=Bundle (F i).C (B i k):=by
 letI:=Scale.Small.testable z.G I
 refine (tr_all _ _ (fun k=>Dyn.type (box x k)=z.Ore (W k))
   (fun i k=>(D i k).type=Bundle (F i).C (B i k)) p ?_).mp ?_
 · intro k s v e
   exact (rep_dyn (rep_ieval (T p s) (rep_std _ GermKit.D) (T l s) e)).eq_iff
    (ob67 (a:=W k) (T f s) (ow67 hw (T f s) (T p s) (T w s) e))
 · intro k
   unfold box
   rw [opack_apply hx.boxed,Dyn.type_ibox]
end
set_option maxHeartbeats 960000 in
theorem box_wt (x:∀ i,z.Ore (W i)) (hw:Legal W) (hx:Legal x):
  (zw (zu (zu (zu (zu Prog.empty (fun q=>Type) I) (fun q=>q.2→GermKit.D) (opack (fun i=>ibox (x i)))) (fun q=>Frame) z.2) (fun q=>q.1.1.2→Shape (q.2.g)) (opack (fun i=>(W i).1))) (fun q=>∀ i:q.1.1.1.2,(GermKit.D.type (q.1.1.2 i))=(Bundle (q.1.2.C) (q.2 i)))):=by
 obtain ⟨j,F,A,f,p⟩:=pair_rep_hy z.f I
 obtain ⟨s,B,w⟩:=(rep_arr p (os67 f)).exists_rep (z.skeleton W)
 obtain ⟨u,D,l⟩:=(rep_arr (T p s) (rep_std _ GermKit.D.{1})).exists_rep (box x)
 have H:=T (T f s) u
 have I':=T (T p s) u
 have v:=T w u
 exact (tr_readProp _ _ _ _ (Z (Z (Z (Y I') l) H) v)).mpr (owt67 x hw hx H I' v l)
section
variable {j:Stage} {F:Sample→Frame} {A:Sample→Type} {B:∀i,A i→Shape (F i).g}
set_option maxHeartbeats 1400000 in
private theorem osample67 (x:∀ i,z.Ore (W i)) (hw:Legal W) (hx:Legal x):
 ∃ (j:Stage) (F:Sample→Frame) (A:Sample→Type) (B:∀i,A i→Shape (F i).g)
  (D:∀i,∀k:A i,Bundle (F i).C (B i k)),
  Rep j z.f F ∧ Rep j I A ∧ Rep j (z.skeleton W) B ∧
  Rep j (box x) (fun i k=>GermKit.D.mk _ (D i k)) ∧ (∀i,Finite (A i)):=by
 obtain ⟨j,F,A,f,p⟩:=pair_rep_hy z.f I
 obtain ⟨s,B,w⟩:=(rep_arr p (os67 f)).exists_rep (z.skeleton W)
 obtain ⟨u,D,l⟩:=(rep_arr (T p s) (rep_std _ GermKit.D.{1})).exists_rep (box x)
 have H:=T (T f s) u
 have I':=T (T p s) u
 have v:=T w u
 obtain ⟨r,_,e⟩:=reindex_of_eventually ((owt67 x hw hx H I' v l).and
  ((rep_finite I').mp (z.G.small_hFinite I).out))
 have pick (i:Sample) (k:A (s (u (r i)))) :
   ∃ y:Bundle (F (s (u (r i)))).C (B (u (r i)) k),GermKit.D.mk _ y=D (r i) k:=by
  rw [← (e i).1 k]
  exact ⟨_,rfl⟩
 choose d eq using pick
 refine ⟨r.stage,_,_,_,d,T H r,T I' r,T v r,?_,fun i=>(e i).2⟩
 have eq':(fun i k=>GermKit.D.mk _ (d i k))=(fun i=>D (r i)):=funext fun i=>funext (eq i)
 rw [eq']
 exact T l r
set_option maxHeartbeats 850000 in
private theorem omany67 (hw:Legal W) (f:Rep j z.f F) (p:Rep j I A)
 (w:Rep j (z.skeleton W) B) (k:∀i,Finite (A i)):
 Rep j (z.many W).1 (fun i=>letI:=k i;Shape.pi (B i)):=by
 rw [z.many_base W hw]
 have d:Rep j (z.pi₀ (z.skeleton W)) (fun i=>if _ : Finite (A i) then
  Shape.pi (B i) else Shape.empty (F i).g):=zr (Z (Z (Y f) p) w)
 convert d using 1
 funext i
 simp only [dif_pos (k i)]
set_option maxHeartbeats 1000000 in
private theorem oat67 (x:∀ i,z.Ore (W i)) (hw:Legal W) (hx:Legal x)
 (f:Rep j z.f F) (p:Rep j I A) (w:Rep j (z.skeleton W) B)
 {D:∀i,∀k:A i,Bundle (F i).C (B i k)}
 (l:Rep j (box x) (fun i k=>GermKit.D.mk _ (D i k)))
 {k:I} {v:∀i,A i} (e:Rep j k v):Rep j (x k) (fun i=>D i (v i)):=by
 letI:=Scale.Small.testable z.G I
 have q:=rep_ieval p (rep_std _ GermKit.D.{1}) l e
 have m:=ob67 (a:=W k) f (ow67 hw f p w e)
 obtain ⟨y,u⟩:=m.exists_represented (fun i=>D i (v i))
 have e':ibox (x k)=ibox y:=(opack_apply hx.boxed k).symm.trans (Rep.unique q (rep_ibox m u))
 rw [ibox_inj e']
 exact u
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
private theorem opm67 (x:∀ i,z.Ore (W i)) (hw:Legal W) (hx:Legal x)
 (f:Rep j z.f F) (p:Rep j I A) (w:Rep j (z.skeleton W) B)
 {D:∀i,∀k:A i,Bundle (F i).C (B i k)}
 (l:Rep j (box x) (fun i k=>GermKit.D.mk _ (D i k))) (k:∀i,Finite (A i)):
 Models j (za (za (zu (zu (zu (zu (zF z) (λ q=>Type) I) (λ q=>q.2→Shape (q.1.2.g)) (opack (λ i=>(W i).1))) (λ q=>q.1.2→GermKit.D) (opack (λ i=>ibox (x i)))) (λ q=>Shape (q.1.1.1.2.g)) ((Input.many z W).1)) (λ q=>∀ i:q.1.1.1.2,(GermKit.D.type (q.1.2 i))=(Bundle (q.1.1.1.1.2.C) (q.1.1.2 i))) (Flux.Blend.box_wt x hw hx)) (λ q=>∃ x:Finite q.1.1.1.1.2,q.1.2=(Shape.pi q.1.1.1.2)) (Input.packs z W hw))
  (fun i=>letI:=k i;⟨⟨⟨⟨⟨⟨⟨(),F i⟩,A i⟩,B i⟩,fun t=>GermKit.D.mk _ (D i t)⟩,Shape.pi (B i)⟩,fun _=>rfl⟩,⟨k i,rfl⟩⟩):=by
 have m:=omany67 hw f p w k
 exact models_assumeProof _ _ _ _ _ _ (fun i=>⟨k i,rfl⟩)
   (models_assumeProof _ _ _ _ _ _ (fun _ _=>rfl) (Z (Z (Z (Z (Y f) p) w) l) m))
end
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxSize 2048 in
def orePi (x:∀ i,z.Ore (W i))
  (hw:Legal W:=by solve_by_elim [legal_auto]) (hx:Legal x:=by solve_by_elim [legal_auto]):
  z.Ore (z.many W):=
 (zv (za (za (zu (zu (zu (zu (zF z) (λ q=>Type) I) (λ q=>q.2→Shape (q.1.2.g)) (opack (λ i=>(W i).1))) (λ q=>q.1.2→GermKit.D) (opack (λ i=>ibox (x i)))) (λ q=>Shape (q.1.1.1.2.g)) ((Input.many z W).1)) (λ q=>∀ i:q.1.1.1.2,(GermKit.D.type (q.1.2 i))=(Bundle (q.1.1.1.1.2.C) (q.1.1.2 i))) (Flux.Blend.box_wt x hw hx)) (λ q=>∃ x:Finite q.1.1.1.1.2,q.1.2=(Shape.pi q.1.1.1.2)) (Input.packs z W hw)) (λ q=>Bundle (q.1.1.1.1.1.1.2.C) q.1.1.2) (λ q=>Flux.Blend.packer q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2) (Input.Ore z (Input.many z W)) (by
   obtain ⟨j,F,A,B,D,f,p,w,l,k⟩:=osample67 x hw hx
   have e:=opm67 x hw hx f p w l k
   have m:=omany67 hw f p w k
   exact zf e (ob67 (a:=z.many W) f m)))
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxSize 2048 in
theorem legal_orePi:
  Legal (fun (W:I→z.Reg) (x:∀ i,z.Ore (W i)) (hw:Legal W) (hx:Legal x) =>
    orePi x hw hx):=by
 apply lF;intro p₁ W₁ hW₁;apply pF;intro p₂ r₂ x₂ hx₂;let W₂:=fun t:p₂=>W₁ (r₂ t);have hW₂:=hW₁.reindex r₂;apply pF;intro p₃ r₃ hw₃ h₃;let W₃:=fun t:p₃=>W₂ (r₃ t);have hW₃:=hW₂.reindex r₃;let x₃:=fun t:p₃=>x₂ (r₃ t);have hx₃:=hx₂.reindex r₃;apply pF;intro P r₄ hw' hx';let W:=fun t:P=>W₃ (r₄ t);have hW:=hW₃.reindex r₄;let x:=fun t:P=>x₃ (r₄ t);have hx:=hx₃.reindex r₄;let hw:=fun t:P=>hw₃ (r₄ t);have h:=h₃.reindex r₄
 have hI:=(plot_internal (A:=fixed (Type 0)) (fun _:P=>I)).mpr (isInternal_const P I)
 letI:=Scale.Small.testable z.G I
 have sv:Plot (fun i:P=>z.skeleton (W i)):=plot_opack hI (lA z.shapes P)
   (pF fun _ p _ k=>plot_val ((hW.reindex p).app k))
 have xv:Plot (fun i:P=>box (x i)):=plot_opack hI (lA (fixed GermKit.D.{1}) P)
   (pF fun _ p _ k=>plot_ibox ((hx.reindex p).app k))
 have mv:=((z.legal_many.map hI).app (lA (inferInstance:z.G.Small I) P)).app hW
 unfold orePi
 exact plot_read _ _ _ (plot_assumeProof _ _ (plot_assumeProof _ _
   (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (lA (zF z) P) hI) sv) xv) (plot_val mv))))
section
variable {j:Stage} {F:Sample→Frame} {A:Sample→Type} {B:∀i,A i→Shape (F i).g}
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
private theorem opi67 (x:∀ i,z.Ore (W i)) (hw:Legal W) (hx:Legal x)
 (f:Rep j z.f F) (p:Rep j I A) (w:Rep j (z.skeleton W) B)
 {D:∀i,∀k:A i,Bundle (F i).C (B i k)}
 (l:Rep j (box x) (fun i k=>GermKit.D.mk _ (D i k))) (k:∀i,Finite (A i)):
 Rep j (orePi x hw hx) (fun i=>letI:=k i;letI:=Fintype.ofFinite (A i);Bundle.pi (D i)):=by
 exact zr (opm67 x hw hx f p w l k)
end
open HMeasure HFinset
section
variable {j:Stage} {F:Sample→Frame} {A:Sample→Type} {B:∀i,A i→Shape (F i).g}
private theorem sumO67 [HFinite I] (p:Rep j I A) (k:∀i,Finite (A i)) (l:I→fixed ℝ) (M:∀i,A i→ℝ)
 (h:∀ (x:I) (r:Reidx j) (y:∀i,A (r i)), Rep r.stage x y → Rep r.stage (l x) (fun i=>M (r i) (y i))):
 Rep j (hsum l) (fun i=>letI:=k i;letI:=Fintype.ofFinite (A i);∑ t,M i t):=by
 have m:=rep_heval p (rep_count p (rep_allS p (inferInstance:HFinite I).out k)) l M h
 simpa only [FMeasure.eval_count] using! m
private theorem countO67 {a:z.Reg} {S:∀i,Shape (F i).g} {y:z.Ore a} {D:∀i,Bundle (F i).C (S i)}
 (f:Rep j z.f F) (w:Rep j a.1 S) (d:Rep j y D):
 Rep j (z.countOre y) (fun i=>((D i).l.size:ℝ)):=zr (Z (Z (Y f) w) d)
private theorem normO67 {a:z.Reg} {S:∀i,Shape (F i).g} {y:z.Ore a} {D:∀i,Bundle (F i).C (S i)}
 (f:Rep j z.f F) (w:Rep j a.1 S) (d:Rep j y D):
 Rep j (z.normOre y) (fun i=>(F i).normOre (D i)):=zr (Z (Z (Y f) w) d)
private theorem repBook67 (f:Rep j z.f F):Rep j (Book z) (fun i=>(F i).C.Key→Prop):=O (Y f)
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
private theorem oe67 {i:I} {v:∀i,A i} (hw:Legal W) (f:Rep j z.f F) (p:Rep j I A)
 (w:Rep j (z.skeleton W) B) (k:∀i,Finite (A i)) (e:Rep j i v):
 Rep j (z.eval W i) (fun i=>LinearMap.proj (R:=(F i).g.𝕜) (φ:=fun t=>(B i t).Sig) (v i)):=by
 have m:=omany67 hw f p w k
 have b:=ow67 hw f p w e
 have d:Rep j (z.eval W i) (fun i=>letI:=k i;Input.want (Shape.Hom (Shape.pi (B i)) (B i (v i)))
   (LinearMap.proj (R:=(F i).g.𝕜) (φ:=fun t=>(B i t).Sig) (v i))):=
  zr (Z (Z (Z (Z (Z (Y f) m) b) p) w) e)
 convert d using 1
 funext i
 exact (Input.want_self _ _).symm
private theorem ps67 (F:Frame) {A:Type} [Finite A] (B:A→Shape F.g) (D:∀i,Bundle F.C (B i)) (t:A):
 letI:=Fintype.ofFinite A
 Projects (Bundle.pi D) (D t) (LinearMap.proj (R:=F.g.𝕜) (φ:=fun i=>(B i).Sig) t):=by
 letI:=Fintype.ofFinite A
 exact ⟨⟨Sigma.mk (β:=fun i=>(D i).l.I) t,sigma_mk_injective⟩,fun _=>rfl,fun _ _=>rfl⟩
end
variable (x:∀ i,z.Ore (W i))
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
theorem proj (i:I) (hw:Legal W:=by solve_by_elim [legal_auto]) (hx:Legal x:=by solve_by_elim [legal_auto]):
  (Prog.readProp _ (fun ρ=>Projects ρ.1.1.2 ρ.1.2 ρ.2)
   (Prog.push _ (fun ρ=>Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (z.Map (z.many W) (W i))
    (Prog.push _ (fun ρ=>Bundle ρ.1.1.1.2.C ρ.1.2) (z.Ore (W i))
    (Prog.push _ (fun ρ=>Bundle ρ.1.1.2.C ρ.1.2) (z.Ore (z.many W))
    (Prog.push _ (fun ρ=>Shape ρ.1.2.g) z.shapes
    (Prog.push _ (fun ρ=>Shape ρ.2.g) z.shapes (zF z) (z.many W).1) (W i).1)
    (orePi x hw hx)) (x i)) (z.eval W i))):=by
 obtain ⟨j,F,A,B,D,f,p,w,l,k⟩:=osample67 x hw hx
 obtain ⟨r,v,e⟩:=p.exists_rep i
 have H:=T f r
 have I':=T p r
 have W':=T w r
 have L:=T l r
 have a:=ow67 hw H I' W' e
 have b:=omany67 hw H I' W' (fun n=>k (r n))
 have d:=oat67 x hw hx H I' W' L e
 have q:=opi67 x hw hx H I' W' L (fun n=>k (r n))
 have g:=oe67 hw H I' W' (fun n=>k (r n)) e
 refine (tr_readProp _ _ _ _ (Z (Z (Z (Z (Z (Y H) b) a) q) d) g)).mpr ?_
 apply Eventually.of_forall
 intro n
 letI:=k (r n)
 exact ps67 _ (B (r n)) _ _
def Admits (r:Pool z) {a:z.Reg} (y:z.Ore a):Prop:=
 Prog.readProp _ (fun ρ =>
  ∀ (i:((ρ.1).2).l.I),(ρ.2) (((ρ.1).2).l.slot i)) (Prog.push _ (λ ρ =>
  (((ρ.1).1).2).C.Key→Prop) (Book z) (Prog.push _ (λ ρ=>Bundle ((ρ.1).2).C (ρ.2)) (Input.Ore z a) (Prog.push
  _ (λ ρ=>Shape (ρ.2).g) (Input.shapes z) (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2)) (a.1)) y) (r.1))
private theorem ta67 {j:Stage} {F:Sample→Frame} {a:z.Reg} {S:∀i,Shape (F i).g}
 {y:z.Ore a} {D:∀i,Bundle (F i).C (S i)} {r:Pool z} {V:∀i,(F i).C.Key→Prop}
 (f:Rep j z.f F) (w:Rep j a.1 S) (d:Rep j y D) (v:Rep j r.book V):
 Tr j (Admits r y) (fun i=>∀t,V i ((D i).l.slot t)):=tr_readProp _ _ _ _ (Z (Z (Z (Y f) w) d) v)
set_option maxHeartbeats 1650000 in
theorem admits (r:Pool z) (he:∀ i,Admits r (x i))
  (hw:Legal W:=by solve_by_elim [legal_auto]) (hx:Legal x:=by solve_by_elim [legal_auto]):
  Admits r (orePi x hw hx):=by
 obtain ⟨j,F,A,B,D,f,p,w,l,k⟩:=osample67 x hw hx
 obtain ⟨s,V,v⟩:=(repBook67 f).exists_rep r.book
 have H:=T f s
 have I':=T p s
 have W':=T w s
 have L:=T l s
 have b:=omany67 hw H I' W' (fun n=>k (s n))
 have q:=opi67 x hw hx H I' W' L (fun n=>k (s n))
 apply (ta67 (r:=r) (a:=z.many W) H b q v).mpr
 have h:∀ᶠ i in base s.stage,∀t,∀u,V i ((D (s i) t).l.slot u):=by
   refine (tr_all _ _ (fun i=>Admits r (x i)) _ I' ?_).mp he
   intro i g y e
   exact ta67 (r:=r) (a:=W i) (T H g) (ow67 hw (T H g) (T I' g) (T W' g) e)
    (oat67 x hw hx (T H g) (T I' g) (T W' g) (T L g) e) (T v g)
 filter_upwards [h] with i hi
 rintro ⟨t,u⟩
 exact hi t u
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
private theorem sizes (hw:Legal W) (hx:Legal x):
  letI:=z.G.small_hFinite I
  z.countOre (orePi x hw hx)=hsum (fun i=>z.countOre (x i)) ∧
  z.normOre (orePi x hw hx)=hsum (fun i=>z.normOre (x i)):=by
 obtain ⟨j,F,A,B,D,f,p,w,l,k⟩:=osample67 x hw hx
 letI:=z.G.small_hFinite I
 have m:=omany67 hw f p w k
 have a:=opi67 x hw hx f p w l k
 have c:=countO67 (a:=z.many W) f m a
 have n:=normO67 (a:=z.many W) f m a
 have c':=sumO67 p k (fun i=>z.countOre (x i)) (fun i t=>((D i t).l.size:ℝ))
    (fun i r _ e=>countO67 (a:=W i) (T f r) (ow67 hw (T f r) (T p r) (T w r) e)
     (oat67 x hw hx (T f r) (T p r) (T w r) (T l r) e))
 have n':=sumO67 p k (fun i=>z.normOre (x i)) (fun i t=>(F i).normOre (D i t))
    (fun i r _ e=>normO67 (a:=W i) (T f r) (ow67 hw (T f r) (T p r) (T w r) e)
     (oat67 x hw hx (T f r) (T p r) (T w r) (T l r) e))
 constructor
 · apply (c.eq_iff c').mpr
   apply Eventually.of_forall
   intro i
   letI:=k i
   letI:=Fintype.ofFinite (A i)
   change (Fintype.card ((t:A i)×(D i t).l.I):ℝ)=∑t,((D i t).l.size:ℝ)
   rw [Fintype.card_sigma,Nat.cast_sum]
   rfl
 · apply (n.eq_iff n').mpr
   apply Eventually.of_forall
   intro i
   letI:=k i
   letI:=Fintype.ofFinite (A i)
   exact Fintype.sum_sigma _
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
theorem fine (hf:∀ i,z.Fine (x i))
  (hw:Legal W:=by solve_by_elim [legal_auto]) (hx:Legal x:=by solve_by_elim [legal_auto]):z.Fine (orePi x hw hx):=by
 letI:=z.G.small_hFinite I
 have g:Legal (fun i=>z.countOre (x i)):=by
   refine lF fun P _ e=>?_
   exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (lA (zF z) P) (plot_val (hw.map e))) (hx.map e))
 have h:=Scale.sum_approx (f:=fun i=>z.G.res (z.countOre (x i))) g (fun i=>Scale.res_approx (hf i))
 rw [←(sizes x hw hx).1] at h
 exact AlmostEq.bounded h (Scale.R.mod _)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
theorem ingot (m:Mill z) (hf:∀ i,z.Fine (x i))
  (hw:Legal W:=by solve_by_elim [legal_auto]) (hx:Legal x:=by solve_by_elim [legal_auto]):
  m.ingot (orePi x hw hx)=Zone.pi (fun i=>m.useOre (x i) (hf i)):=by
 letI:=z.G.small_hFinite I
 have f:=fine x hf hw hx
 have hu:Legal (fun i=>m.useOre (x i) (hf i)):=by
   refine lF fun P _ e=>?_
   exact ((m.legal_useOre.map (hw.map e)).app (hx.map e)).app (plot_proof _)
 have g:Legal (fun i=>z.normOre (x i)):=by
   refine lF fun P _ e=>?_
   exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (lA (zF z) P) (plot_val (hw.map e))) (hx.map e))
 apply Zone.eq_of_le_of_dim_ge
 · apply Zone.le_iff.mpr
   intro t ht
   apply (Zone.mem_pi hw hu).mpr
   intro i
   rw [Mill.useOre,←m.proj_ingot (y:=x i) f (z.eval W i) (proj x i hw hx)]
   exact Zone.act_mem_image _ ht
 · erw [Zone.dim_pi _ hw hu]
   have e:=Scale.sum_approx (f:=fun i=>(m.useOre (x i) (hf i)).dim) g (fun i=>m.dim_ingot (hf i))
   rw [←(sizes x hw hx).2] at e
   exact le_of_eq (Scale.R.eq_iff.mpr (e.symm.trans (m.dim_ingot f)))
end Blend
end Flux
end
noncomputable section
namespace Flux
open scoped OAI.NumberTheory.EllipticRank.FQ
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
namespace Pool.Paint
open Knobs Blend NSA.Transfer.Prog NSA.ShelfModel Filter
variable {r:Pool z} {a b c:z.Reg}
theorem admits (d:r.Paint a):Admits r d.batch:=d.allowed
def map (d:r.Paint a) (f:z.knobs.Arr a b):r.Paint b:=
 ⟨d.src,d.batch,d.trap,f.comp d.out,d.lock,d.fine,d.allowed⟩
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem legal_map:Legal (@map z r):=by
 refine lF fun _ _ a=>pF fun _ t _ b=>pF fun _ u d l=>pF fun J v _ e=>?_
 have x:=((a.reindex t).reindex u).reindex v
 have y:=(b.reindex u).reindex v
 have w:=l.reindex v
 have s:=((legal_src (r:=r)).map x).app w
 have o:=((legal_out (r:=r)).map x).app w
 have p:=(((((Coherent.legal_comp (K:=z.knobs)).map s).app x).app y).app e).app o
 exact ⟨w.1,w.2.1,w.2.2.1,p,w.2.2.2.2⟩
@[simp] theorem read_map (d:r.Paint a) (f:z.knobs.Arr a b) (m:Mill z):
  (d.map f).read m=(d.read m).image f:=
 Zone.image_comp ..
def constrain (d:r.Paint a) (f:z.knobs.Arr a b):r.Paint a:=
 ⟨d.src,d.batch,Knobs.prod (K:=z.knobs) d.trap b,d.out,
  Arr.pair (K:=z.knobs) d.lock (f.comp d.out),d.fine,d.allowed⟩
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem legal_constrain:Legal (@constrain z r):=by
 refine lF fun _ _ a=>pF fun _ t _ b=>pF fun _ u d l=>pF fun J v _ e=>?_
 have x:=((a.reindex t).reindex u).reindex v
 have y:=(b.reindex u).reindex v
 have w:=l.reindex v
 have s:=((legal_src (r:=r)).map x).app w
 have o:=((legal_out (r:=r)).map x).app w
 have p:=(((((Coherent.legal_comp (K:=z.knobs)).map s).app x).app y).app e).app o
 have g:=((legal_trap (r:=r)).map x).app w
 have k:=((legal_lock (r:=r)).map x).app w
 have l:=(((((Coherent.legal_pair (K:=z.knobs)).map g).app y).app s).app k).app p
 exact ⟨w.1,w.2.1,(z.legal_pair.map g).app y,o,l⟩
@[simp] theorem read_constrain (d:r.Paint a) (f:z.knobs.Arr a b) (m:Mill z):
  (d.constrain f).read m=(d.read m).ker f:=by
 apply Zone.ext
 intro x
 simp [read,constrain,Zone.mem_image]
 constructor
 · rintro ⟨p,⟨hp,h,g⟩,rfl⟩
   exact ⟨⟨p,⟨hp,h⟩,rfl⟩,g⟩
 · rintro ⟨⟨p,⟨hp,h⟩,rfl⟩,g⟩
   exact ⟨p,⟨hp,h,g⟩,rfl⟩
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem admits_prod {x:z.Ore a} {y:z.Ore b} (hx:Admits r x) (hy:Admits r y):
  Admits r (z.prodOre x y):=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨s,A,a₀⟩:=(os67 h).exists_rep a.1
 obtain ⟨t,B,b₀⟩:=(os67 (T h s)).exists_rep b.1
 have f:=T (T h s) t
 obtain ⟨d,X,x₀⟩:=(ob67 (a:=a) f (T a₀ t)).exists_rep x
 obtain ⟨e,Yv,y₀⟩:=(ob67 (a:=b) (T f d) (T b₀ d)).exists_rep y
 obtain ⟨g,V,v⟩:=(repBook67 (T (T f d) e)).exists_rep r.book
 have l:=T (T (T f d) e) g
 have m:=T (T (T (T a₀ t) d) e) g
 have n:=T (T (T b₀ d) e) g
 have u:=T (T x₀ e) g
 have w:=T y₀ g
 have p:Rep g.stage (z.pair a b).val (fun i=>(A (t (d (e (g i))))).prod (B (d (e (g i))))):=
   zr (Z (Z (Y l) m) n)
 have q:Rep g.stage (z.prodOre x y) (fun i=>(X (e (g i))).prod (Yv (g i))):=
   zr (Z (Z (Z (Z (Y l) m) n) u) w)
 apply (ta67 (r:=r) (a:=z.pair a b) l p q v).mpr
 filter_upwards [(ta67 (r:=r) (a:=a) l m u v).mp hx,(ta67 (r:=r) (a:=b) l n w v).mp hy] with i ha hb
 rintro (t | t)
 · exact ha t
 · exact hb t
def prod (d:r.Paint a) (e:r.Paint b):r.Paint ((Knobs.prod (K:=z.knobs) a b)):=
 ⟨(Knobs.prod (K:=z.knobs) d.src e.src),z.prodOre d.batch e.batch,(Knobs.prod (K:=z.knobs) d.trap e.trap),
  Arr.prod (K:=z.knobs) d.out e.out,Arr.prod (K:=z.knobs) d.lock e.lock,
  z.fine_prodOre d.fine e.fine,admits_prod d.admits e.admits⟩
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem legal_prod:Legal (@prod z r):=by
 refine lF fun _ _ a=>pF fun _ t _ b=>pF fun _ u d l=>pF fun J v _ e=>?_
 have x:=((a.reindex t).reindex u).reindex v
 have y:=(b.reindex u).reindex v
 have w:=l.reindex v
 have s:=((legal_src (r:=r)).map x).app w
 have o:=((legal_src (r:=r)).map y).app e
 have g:=((legal_trap (r:=r)).map x).app w
 have k:=((legal_trap (r:=r)).map y).app e
 have m:=((legal_batch (r:=r)).map x).app w
 have n:=((legal_batch (r:=r)).map y).app e
 refine ⟨(z.legal_pair.map s).app o,?_,(z.legal_pair.map g).app k,?_,?_⟩
 · exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (lA (zF z) J) (plot_val s)) (plot_val o)) m) n)
 · exact ((((((legal_Arr_prod (K:=z.knobs)).map s).app x).app o).app y).app
    (((legal_out (r:=r)).map x).app w)).app (((legal_out (r:=r)).map y).app e)
 · exact ((((((legal_Arr_prod (K:=z.knobs)).map s).app g).app o).app k).app
    (((legal_lock (r:=r)).map x).app w)).app (((legal_lock (r:=r)).map y).app e)
@[simp] theorem read_prod (d:r.Paint a) (e:r.Paint b) (m:Mill z):
  (d.prod e).read m=(d.read m).prod (e.read m):=by
 simp only [prod,read,Mill.useOre]
 erw [m.prod_ingot d.fine e.fine]
 rw [←Zone.image_prod]
 congr 1
 apply Zone.ext
 intro x
 simp
 tauto
def join (d e:r.Paint a):r.Paint a:=
 (d.prod e).map (Knobs.add _)
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem legal_join:Legal (@join z r):=by
 refine lF fun _ _ a=>pF fun _ t _ b=>pF fun J u _ e=>?_
 have x:=(a.reindex t).reindex u
 have y:=(z.legal_pair.map x).app x
 have m:=((((legal_prod (r:=r)).map x).app x).app (b.reindex u)).app e
 exact ((((legal_map (r:=r)).map y).app x).app m).app ((Knobs.legal_add (K:=z.knobs)).map x)
@[simp] theorem read_join (d e:r.Paint a) (m:Mill z):
  (d.join e).read m=d.read m ⊔ e.read m:=by
 rw [join,read_map,read_prod]
 rfl
def requireIn (d:r.Paint a) (f:z.knobs.Arr a b) (e:r.Paint b):r.Paint a:=
 ((d.prod e).constrain (f.comp (fst ..)-snd ..)).map (fst ..)
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem legal_requireIn:Legal (@requireIn z r):=by
 refine lF fun _ _ a=>pF fun _ t _ b=>pF fun _ u _ l=>pF fun _ v _ h=>pF fun J s _ e=>?_
 have x:=(((a.reindex t).reindex u).reindex v).reindex s
 have y:=((b.reindex u).reindex v).reindex s
 have p:=(z.legal_pair.map x).app y
 have i:=((Coherent.legal_fst (K:=z.knobs)).map x).app y
 have j:=((Coherent.legal_snd (K:=z.knobs)).map x).app y
 have c:=(((((Coherent.legal_comp (K:=z.knobs)).map p).app x).app y).app (h.reindex s)).app i
 have d:=(((z.legal_sub.map p).app y).app c).app j
 have m:=((((legal_prod (r:=r)).map x).app y).app ((l.reindex v).reindex s)).app e
 have k:=((((legal_constrain (r:=r)).map p).app y).app m).app d
 exact ((((legal_map (r:=r)).map p).app x).app k).app i
@[simp] theorem read_requireIn (d:r.Paint a) (f:z.knobs.Arr a b) (e:r.Paint b)
  (m:Mill z):
  (d.requireIn f e).read m=(d.read m).whereIn f (e.read m):=by
 rw [requireIn,read_map,read_constrain,read_prod]
 rfl
def meet (d e:r.Paint a):r.Paint a:=
 d.requireIn (Knobs.id _) e
theorem legal_meet:Legal (@meet z r):=by
 refine lF fun _ _ a=>pF fun _ t _ h=>pF fun J u _ e=>?_
 have x:=(a.reindex t).reindex u
 exact (((((legal_requireIn (r:=r)).map x).app x).app (h.reindex u)).app
  ((Coherent.legal_id (K:=z.knobs)).map x)).app e
@[simp] theorem read_meet (d e:r.Paint a) (m:Mill z):
  (d.meet e).read m=d.read m ⊓ e.read m:=by
 apply Zone.ext
 intro x
 simp [meet]
def fresh (r:Pool z) (x:z.Ore a) (hx:z.Fine x) (ha:Admits r x):r.Paint a:=
 ⟨a,x,a,Knobs.id (K:=z.knobs) a,0,hx,ha⟩
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem legal_fresh (r:Pool z):
  Legal (fun a=>fresh (a:=a) r):=by
 refine lF fun _ _ a=>pF fun _ t _ b=>pF fun _ u _ _=>pF fun J v _ _=>?_
 have x:=((a.reindex t).reindex u).reindex v
 exact ⟨x,(b.reindex u).reindex v,x,(Coherent.legal_id (K:=z.knobs)).map x,(z.legal_zero.map x).app x⟩
@[simp] theorem read_fresh (x:z.Ore a) (hx:z.Fine x) (ha:Admits r x) (m:Mill z):
  (fresh r x hx ha).read m=m.ingot x:=by
 apply Zone.ext
 intro x
 simp [fresh,read,Mill.useOre]
def nilOre (z:Input):z.Ore z.empty:=(zv (zF z) (λ q=>Bundle (q.2.C) (Shape.empty (q.2.g))) (λ q=>Bundle.nil (q.2.C)) (Input.Ore z (Input.empty z)) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ a=>zb (zf (Y a) (O (Z (Y a) (zr (Y a)))))))))
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem fine_nilOre:z.Fine (nilOre z):=by
 have:z.countOre (nilOre z)=0:=by
  obtain ⟨j,F,h⟩:=exists_rep_hy z.f
  have a:Rep j z.empty.1 (fun i=>Shape.empty (F i).g):=zr (Y h)
  have b:Rep j (nilOre z) (fun i=>Bundle.nil (F i).C):=zr (Y h)
  apply ((countO67 (a:=z.empty) h a b).eq_iff (pz j)).mpr
  apply Eventually.of_forall
  intro i
  change (Fintype.card Empty:ℝ)=0
  simp
 unfold Input.Fine;rw [this];exact z.G.mod_zero
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
theorem admits_nilOre:Admits r (nilOre z):=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨s,B,v⟩:=(repBook67 h).exists_rep r.book
 have f:=T h s
 have a:Rep s.stage z.empty.1 (fun i=>Shape.empty (F (s i)).g):=zr (Y f)
 have b:Rep s.stage (nilOre z) (fun i=>Bundle.nil (F (s i)).C):=zr (Y f)
 apply (ta67 (r:=r) (a:=z.empty) f a b v).mpr
 exact Eventually.of_forall fun _ i=>Empty.elim i
def blank (r:Pool z) (a:z.Reg):r.Paint a:=
 (fresh r (nilOre z) fine_nilOre admits_nilOre).map 0
theorem legal_blank (r:Pool z):Legal (blank r):=by
 refine lF fun J _ a=>?_
 have h:=lA z.empty J
 exact ((((legal_map (r:=r)).map h).app a).app
  (lA (fresh r (nilOre z) fine_nilOre admits_nilOre) J)).app ((z.legal_zero.map h).app a)
@[simp] theorem read_blank (r:Pool z) (a:z.Reg) (m:Mill z):
  (blank r a).read m = ⊥:=by
 rw [blank,read_map]
 apply le_antisymm _ bot_le
 rw [Zone.image_le_iff];simp
variable {I:NSA.Obj.{0}} [z.G.Small I] {W:I→z.Reg}
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
def pi (d:∀ i,r.Paint (W i))
  (_hW:Legal W:=by solve_by_elim [legal_auto]) (hd:Legal d:=by solve_by_elim [legal_auto]):
  r.Paint (Knobs.pi (K:=z.knobs) W):=
 let hs:Legal (fun i=>(d i).src):=lF fun _ _ e=>((legal_src (r:=r)).map (_hW.map e)).app (hd.map e)
 let hb:Legal (fun i=>(d i).batch):=lF fun _ _ e=>((legal_batch (r:=r)).map (_hW.map e)).app (hd.map e)
 ⟨z.many (fun i=>(d i).src),
  orePi (fun i=>(d i).batch) hs hb,z.many (fun i=>(d i).trap),
  block (K:=z.knobs) (fun i=>(d i).out),
  block (K:=z.knobs) (fun i=>(d i).lock),
  Blend.fine _ (fun i=>(d i).fine) hs hb,
  Blend.admits _ r (fun i=>(d i).admits) hs hb⟩
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
private theorem pPiPlot67 {P:Probe} {X:P→NSA.Obj.{0}} [S:∀i,z.G.Small (X i)]
 {V:∀i,X i→z.Reg} {D:∀i,∀k:X i,r.Paint (V i k)}
 (hX:Plot X) (hw:Plot V) (hd:Plot D) (hv:∀i,Legal (V i)) (hl:∀i,Legal (D i)):
 Plot (fun i=>pi (D i) (hv i) (hl i)):=by
 letI:∀i,Testable (X i):=fun i=>Scale.Small.testable z.G (X i)
 have sv:Plot (fun i k=>(D i k).src):=pF fun _ p _ a=>((hd.reindex p).app a).1
 have tv:Plot (fun i k=>(D i k).trap):=pF fun _ p _ a=>((hd.reindex p).app a).2.2.1
 have ov:Plot (fun i k=>(D i k).out):=pF fun _ p _ a=>((hd.reindex p).app a).2.2.2.1
 have lv:Plot (fun i k=>(D i k).lock):=pF fun _ p _ a=>((hd.reindex p).app a).2.2.2.2
 have mv:=((z.legal_many.map hX).app (plot_proof S)).app sv
 have sp:Plot (fun i=>z.skeleton (fun k=>(D i k).src)):=plot_opack hX (lA z.shapes P)
   (pF fun _ p _ a=>plot_val ((sv.reindex p).app a))
 have xp:Plot (fun i=>box (fun k=>(D i k).batch)):=plot_opack hX (lA (fixed GermKit.D.{1}) P)
   (pF fun _ p _ a=>plot_ibox (((hd.reindex p).app a).2.1))
 refine ⟨mv,?_,((z.legal_many.map hX).app (plot_proof S)).app tv,?_,?_⟩
 · exact plot_read _ _ _ (plot_assumeProof _ _ (plot_assumeProof _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (lA (zF z) P) hX) sp) xp) (plot_val mv))))
 · exact (((((Knobs.legal_block (K:=z.knobs)).map hX).app (x:=fun i=>show z.knobs.Ar (X i) from ⟨S i⟩) (plot_proof _)).app sv).app hw).app ov
 · exact (((((Knobs.legal_block (K:=z.knobs)).map hX).app (x:=fun i=>show z.knobs.Ar (X i) from ⟨S i⟩) (plot_proof _)).app sv).app tv).app lv
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem legal_pi:Legal (@pi z r):=by
 refine lF fun _ _ a=>pF fun _ t s _=>pF fun _ u _ w=>pF fun _ v _ d=>pF fun _ e h _=>pF fun P p l _=>?_
 exact pPiPlot67 (r:=r) (S:=fun i=>s (u (v (e (p i)))))
  (((((a.reindex t).reindex u).reindex v).reindex e).reindex p)
  (((w.reindex v).reindex e).reindex p) ((d.reindex e).reindex p) (fun i=>h (p i)) l
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxSize 2048 in
@[simp] theorem read_pi (d:∀ i,r.Paint (W i)) (hW:Legal W) (hd:Legal d) (m:Mill z):
  (pi d hW hd).read m=Zone.pi (fun i=>(d i).read m):=by
 have hs:Legal (fun i=>(d i).src):=lF fun _ _ e=>((legal_src (r:=r)).map (hW.map e)).app (hd.map e)
 have hb:Legal (fun i=>(d i).batch):=lF fun _ _ e=>((legal_batch (r:=r)).map (hW.map e)).app (hd.map e)
 have ht:Legal (fun i=>(d i).trap):=lF fun _ _ e=>((legal_trap (r:=r)).map (hW.map e)).app (hd.map e)
 have ho:Legal (fun i=>(d i).out):=lF fun _ _ e=>((legal_out (r:=r)).map (hW.map e)).app (hd.map e)
 have hl:Legal (fun i=>(d i).lock):=lF fun _ _ e=>((legal_lock (r:=r)).map (hW.map e)).app (hd.map e)
 have hu:Legal (fun i=>m.useOre (d i).batch (d i).fine):=lF fun _ _ e=>
   ((m.legal_useOre.map (hs.map e)).app (hb.map e)).app (plot_proof _)
 have hk:Legal (fun i=>(m.useOre (d i).batch (d i).fine).ker (d i).lock):=lF fun _ _ e=>
   (((Zone.legal_ker.map (hs.map e)).app (ht.map e)).app (hu.map e)).app (hl.map e)
 simp only [pi,read]
 erw [Mill.useOre,Blend.ingot (fun i=>(d i).batch) m (fun i=>(d i).fine) hs hb]
 erw [Zone.ker_block _ _ hs ht hu hl]
 exact Zone.image_block _ _ hs hW hk ho
end Pool.Paint
end Flux
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
namespace Quote
variable (F:Frame) {a b c:Shape F.g}
abbrev keys (y:Bundle F.C b):=y.l.slot ∘ (Fintype.equivFin y.l.I).symm
abbrev list (y:Bundle F.C b):=SlotList.ofFamily (keys F y)
abbrev pack (y:Bundle F.C b):=(list F y).wrap F.C
abbrev fog (y:Bundle F.C b):=(list F y).bundle F.C
def packIso (y:Bundle F.C b):b.Iso (fog F y):=
 y.coords.trans <| LinearEquiv.piCongrLeft' F.g.𝕜
  (fun i=>(F.C.shape (y.l.slot i)).Sig) (Fintype.equivFin y.l.I)
theorem projects (y:Bundle F.C b):Projects y (pack F y) (packIso F y).toLinearMap:=
 ⟨(Fintype.equivFin y.l.I).symm.toEmbedding,fun _=>rfl,fun _ _=>rfl⟩
variable (y:Bundle F.C b) (test:F.roll.Ω→(a.prod b).Hom c)
def packed (i:F.roll.Ω):(a.code.shape.prod (fog F y)).Hom c.code.shape:=
 c.codeIso.toLinearMap.comp ((test i).comp
  ((a.codeIso.prodCongr (packIso F y)).symm.toLinearMap))
def bid:ℝ:=Classical.epsilon (Posted F (pack F y) (packed F y test))
theorem posted_bid {book} (rich:Inv.Palette.Rich F.extra book)
  (ha:a.vol≤F.s.G) (hb:b.vol≤F.s.G) (hc:c.vol≤F.s.G)
  (hs:(y.l.size:ℝ)≤F.s.G) (he:∀ i,book (y.l.slot i)):
  Posted F (pack F y) (packed F y test) (bid F y test):=by
 apply Classical.epsilon_spec
 apply posted_of_richAt
 exact rich a.code (λ _=>c.code) _ (keys F y) (by simpa)
  ((Shape.vol_eq_of_iso (packIso F y)).symm.le.trans hb)
  (fun _=>by simpa) (by exact_mod_cast hs) (fun i=>he _) _
end Quote
namespace Quote
variable {a b c:z.Reg}
open NSA.Transfer.Prog NSA.ShelfModel Filter
section
variable {j:Stage} {F:Sample→Frame} {A B C:∀ i,Shape (F i).g}
private theorem shapesN67 (h:Rep j z.f F):
 Rep j z.shapes (fun i=>Shape (F i).g):=O (Y h)
private theorem volN67 {x:z.shapes} (h:Rep j z.f F) (u:Rep j x A):
 Rep j (z.vol x) (fun i=>(A i).vol):=zr (Z (Y h) u)
private theorem idN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 Rep j (@Knobs.id z.knobs a) (fun i=>(LinearMap.id:Shape.Hom (A i) (A i))):=zr (Z (Y h) u)
set_option maxHeartbeats 700000 in
set_option synthInstance.maxSize 2048 in
private theorem compN67 (h:Rep j z.f F) (x:Rep j a.1 A) (v:Rep j b.1 B) (w:Rep j c.1 C)
 {f:z.Map a b} {g:z.Map b c} {p:∀i,Shape.Hom (A i) (B i)} {q:∀i,Shape.Hom (B i) (C i)}
 (l:Rep j g q) (e:Rep j f p):
 Rep j (@Knobs.Arr.comp z.knobs a b c g f) (fun i=>(q i).comp (p i)):=
 zr (Z (Z (Z (Z (Z (Y h) x) v) w) l) e)
private theorem oreN67 (h:Rep j z.f F) (u:Rep j b.1 B):
 Rep j (z.Ore b) (fun i=>Bundle (F i).C (B i)):=O (Z (Y h) u)
private theorem countN67 (h:Rep j z.f F) (u:Rep j b.1 B)
 {y:z.Ore b} {D:∀i,Bundle (F i).C (B i)} (e:Rep j y D):
 Rep j (z.countOre y) (fun i=>((D i).l.size:ℝ)):=zr (Z (Z (Y h) u) e)
end
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
abbrev codeReg (a:z.Reg):z.Reg:=
 let u:z.shapes:=(zv (zu (zF z) (λ q=>Shape q.2.g) a.1) (λ q=>Shape q.1.2.g) (λ q=>Shape.Code.shape (Shape.code q.2)) (Input.shapes z) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>let D:=Y (T b c);zb (zf (Z D d) (O D)))))))
 ⟨u,by
  have:z.vol (u)=z.sz a:=by
   obtain ⟨j,F,r⟩:=exists_rep_hy z.f
   obtain ⟨s,A,e⟩:=(shapesN67 r).exists_rep a.1
   have h:=T r s
   have g:Rep s.stage u (fun i=>(A i).code.shape):=zr (Z (Y h) e)
   exact ((volN67 h g).eq_iff (volN67 h e)).mpr (Eventually.of_forall fun i=>
    (Shape.vol_eq_of_iso (A i).codeIso).symm)
  unfold Input.Active;rw [this];exact a.property⟩
section
variable {j:Stage} {F:Sample→Frame} {A B:∀ i,Shape (F i).g}
private theorem codeN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 Rep j (codeReg a).1 (fun i=>(A i).code.shape):=zr (Z (Y h) u)
private theorem homN67 (h:Rep j z.f F) (u:Rep j a.1 A) (v:Rep j b.1 B):
 Rep j (z.Map a b) (fun i=>Shape.Hom (A i) (B i)):=O (Z (Z (Y h) u) v)
end
private abbrev shapeSpace67:=Σ q:(Σ _:Unit,Frame),Shape q.2.g
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
def encode (a:z.Reg):z.knobs.Arr a (codeReg a):=
 Prog.read shapeSpace67 (fun q=>Shape.Hom q.2 q.2.code.shape) (fun q=>q.2.codeIso.toLinearMap)
  (zu (zF z) (fun q=>Shape q.2.g) a.1) (z.Map a (codeReg a)) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨s,A,e⟩:=(shapesN67 h).exists_rep a.1
   have v:=T h s
   have g:=codeN67 (a:=a) v e
   exact Prog.fits _ _ _ _ _ _ (Z (Y v) e)
    (homN67 (a:=a) (b:=(codeReg a)) v e g))
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
def decode (a:z.Reg):z.knobs.Arr (codeReg a) a:=
 Prog.read shapeSpace67 (fun q=>Shape.Hom q.2.code.shape q.2) (fun q=>q.2.codeIso.symm.toLinearMap)
  (zu (zF z) (fun q=>Shape q.2.g) a.1) (z.Map (codeReg a) a) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨s,A,e⟩:=(shapesN67 h).exists_rep a.1
   have v:=T h s
   have g:=codeN67 (a:=a) v e
   exact Prog.fits _ _ _ _ _ _ (Z (Y v) e)
    (homN67 (a:=(codeReg a)) (b:=a) v g e))
section
variable {j:Stage} {F:Sample→Frame} {A:∀ i,Shape (F i).g}
set_option maxHeartbeats 600000 in
private theorem enN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 NSA.Rep j (encode a) (fun i=>(A i).codeIso.toLinearMap):=by
 unfold encode
 refine rep_read shapeSpace67 (fun q=>Shape.Hom q.2 q.2.code.shape) (fun q=>q.2.codeIso.toLinearMap) _ (z.Map a (codeReg a)) _ (fun i=>⟨⟨(),F i⟩,A i⟩) ?_
 exact Z (Y h) u
set_option maxHeartbeats 600000 in
private theorem deN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 NSA.Rep j (decode a) (fun i=>(A i).codeIso.symm.toLinearMap):=by
 unfold decode
 refine rep_read shapeSpace67 (fun q=>Shape.Hom q.2.code.shape q.2) (fun q=>q.2.codeIso.symm.toLinearMap) _ (z.Map (codeReg a) a) _ (fun i=>⟨⟨(),F i⟩,A i⟩) ?_
 exact Z (Y h) u
end
set_option maxHeartbeats 760000 in
theorem decode_encode (a:z.Reg):(decode a).comp (encode a)=Knobs.id _:=by
 obtain ⟨j,F,r⟩:=exists_rep_hy z.f
 obtain ⟨s,A,e⟩:=(shapesN67 r).exists_rep a.1
 have h:=T r s
 have g:=codeN67 (a:=a) h e
 have p:=compN67 (a:=a) (b:=codeReg a) (c:=a) h e g e (deN67 (a:=a) h e) (enN67 (a:=a) h e)
 apply (p.eq_iff (idN67 (a:=a) h e)).mpr
 apply Eventually.of_forall
 intro i
 apply LinearMap.ext
 intro x
 simp
set_option maxHeartbeats 980000 in
theorem encode_decode (a:z.Reg):(encode a).comp (decode a)=Knobs.id _:=by
 obtain ⟨j,F,r⟩:=exists_rep_hy z.f
 obtain ⟨s,A,e⟩:=(shapesN67 r).exists_rep a.1
 have h:=T r s
 have g:=codeN67 (a:=a) h e
 have p:=compN67 (a:=codeReg a) (b:=a) (c:=codeReg a) h g e g (enN67 (a:=a) h e) (deN67 (a:=a) h e)
 apply (p.eq_iff (idN67 (a:=codeReg a) h g)).mpr
 apply Eventually.of_forall
 intro i
 apply LinearMap.ext
 intro x
 simp
end Quote
end Flux
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open Gems NSA HX Growth
namespace Zoom
variable {z:Input} (r:Zoom z) {I:NSA.Obj.{0}}
instance [h:z.G.Small I]:r.high.G.Small I:=h.mono r.le
variable [z.G.Small I]
theorem many_val {a:I→z.Reg} (ha:Legal a):
  (r.high.many (r.upFamily a)).val=(z.many a).val:=by
 have w:Legal (r.upFamily a):=lF fun T _ u=>r.legal_up.map (ha.map u)
 exact (r.high.many_base _ w).trans (z.many_base _ ha).symm
abbrev upMap {a b:z.Reg} (f:z.Map a b):r.high.Map (r.up a) (r.up b):=f
theorem legal_upMap:Legal (@upMap z r):=by exact fun I=>pF fun J r x a=>pF fun J_1 r x_1 a=>pF fun J_2 r_1 x_2 a=> ‹Plot x_2›
end Zoom
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
section
noncomputable section
open scoped Classical
namespace Apex
open Wind Gate Housing
namespace Huge
variable (e:Dial)
variable {e}
theorem rad_le {p:Mom (I e)} {r:ℝ} (hr:0≤r) (h: ∀ i,|p i| ≤ r) :
  radius p≤e.s⁻¹*r:=by
 refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr e.s_pos.le) hr)
 rw [radius_sq,mul_pow]
 calc
  _ ≤ ∑ _i:Option (I e),r^2:=Finset.sum_le_sum fun i _ =>
   sq_le_sq.mpr ((h i).trans (le_abs_self _))
  _=dim (I e)*r^2:=by simp [dim]
  _≤_:=mul_le_mul_of_nonneg_right (by exact (le_add_of_nonneg_right zero_le_one).trans ((dim_le e).trans (le_self_pow₀ e.u67invs1 (by decide)))) (sq_nonneg _)
end Huge
def Huge.over {e:Dial} (c:Slope (Huge.I e)):=(1+e.s^50)*radius (dir c)
namespace Huge
variable {e:Dial}
theorem one_over (c:Slope (I e)):1≤Huge.over c:=by
 exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (pow_nonneg e.s_pos.le _)) (one_le_radius_dir c)
theorem over_pos (c:Slope (I e)):0<Huge.over c:=zero_lt_one.trans_le (one_over _)
def Close (c:Slope (I e)) (p:Mom (I e)):=
 ∀ i,|p i-dir c i| ≤ e.s^60*radius (dir c)
theorem near {c:Slope (I e)} {p} (h:Close c p) :
  radius p∈Set.Icc ((1-e.s^40)*Huge.over c) (Huge.over c):=by
 have diff: |radius p-radius (dir c)| ≤ e.s^50*radius (dir c):=by
  have a: |radius p-radius (dir c)| ≤ radius (p-dir c):=abs_norm_sub_norm_le _ _
  refine (a.trans (rad_le (mul_nonneg (pow_nonneg e.s_pos.le _) (radius_nonneg _)) h)).trans ?_
  rw [← mul_assoc,mul_comm e.s⁻¹]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using e.u67s_shift (by decide:1+50≤60)) (radius_nonneg _)
 have t:2*e.s^50≤e.s^40:=by exact e.u67scut (by decide) (by norm_num)
 constructor <;> (unfold Huge.over; linarith only [(abs_le.mp diff).1,(abs_le.mp diff).2,mul_le_mul_of_nonneg_right t (radius_nonneg (dir c)),mul_nonneg (mul_nonneg (pow_nonneg e.s_pos.le 40) (pow_nonneg e.s_pos.le 50)) (radius_nonneg (dir c))])
theorem sandwich (K:Sector (I e)) (c w:Slope (I e)) (h:(K:Set (Slope (I e)))=rect c w)
  (hw: ∀ i,0<w i) (hn: ∀ x∈K,Close c (dir x)) :
  dens (I e) (Huge.over c)*(∏ i,w i)≤K.mass ∧
  (1-e.s^30)*K.mass≤dens (I e) (Huge.over c)*(∏ i,w i):=by
 rw [← volume_rect c w (fun i=>(hw i).le),← h]
 refine ⟨angular_lower K.compact.measurableSet _ (over_pos _) (fun _ hx=>(near (hn _ hx)).2),
  ?_⟩
 have h40:0<1-e.s^40:=by exact sub_pos.mpr (e.u67s_lt (by decide))
 calc
  _≤(1-e.s^40)^(dim (I e)+1)*K.mass:=
   mul_le_mul_of_nonneg_right (trim e le_rfl) K.mass_pos.le
  _≤_:=by
   refine (mul_le_mul_of_nonneg_left
    (angular_upper K.compact.measurableSet K.compact.measure_lt_top.ne _
     (mul_pos h40 (over_pos c)) (fun _ hx=>(near (hn _ hx)).1))
    (pow_nonneg h40.le _)).trans ?_
   exact le_of_eq (by unfold dens; rw [mul_pow]; field_simp; rfl)
namespace Target
variable {Z:Sector (I e)} (T:Target e Z)
def Rx (k:T.Key):=Huge.over (T.center k)
def Ry:=Huge.over T.c
theorem rx_small (k:T.Key):T.Rx k≤e.s⁻¹^25:=by
 have a:radius (dir (T.center k))≤e.s⁻¹*U e:=by
  apply rad_le (U_pos e).le
  rintro (_|i)
  · rw [dir_none]; rw [abs_one]; exact one_le_pow₀ e.u67invs1
  · exact T.center_le _ _
 have b:1+e.s^50≤2:=by linarith only [e.u67s_half (by decide:1≤50)]
 unfold Rx Huge.over
 refine (mul_le_mul b a (radius_nonneg _) (by norm_num)).trans ?_
 unfold U; rw [← pow_succ']; exact e.u67up_s (by decide) (by norm_num)
theorem far_c:e.s⁻¹^500≤radius (dir T.c):=by
 obtain ⟨i,h⟩:=T.far
 exact (h.trans (le_abs_self _)).trans (abs_le_radius (dir T.c) (some i))
theorem y_threshold:e.s⁻¹^30≤e.s^60*radius (dir T.c):=by
 apply le_trans _ (mul_le_mul_of_nonneg_left T.far_c (pow_pos e.s_pos 60).le)
 rw [inv_pow e.s 500,← div_eq_mul_inv,le_div_iff₀ (pow_pos e.s_pos _),mul_comm]
 exact e.u67s_shift (by decide)
theorem ratio_min (k:T.Key):e.s⁻¹^300≤T.Ry/T.Rx k:=by
 rw [le_div_iff₀ (show 0<T.Rx k from over_pos _)]
 unfold Ry Huge.over
 refine le_trans ?_ (le_mul_of_one_le_left (radius_nonneg _) (by exact le_add_of_nonneg_right (pow_nonneg e.s_pos.le _)))
 exact (mul_le_mul_of_nonneg_left (T.rx_small k) (by positivity)).trans
  ((by rw [← pow_add]; exact pow_le_pow_right₀ e.u67invs1 (by decide):_≤e.s⁻¹^500).trans T.far_c)
theorem target_upper :
  (1-e.s^30)*Z.mass≤dens (I e) T.Ry * ∏ i,T.w i:=by
 refine (sandwich Z _ _ T.eq T.w_pos ?_).2
 intro x hx
 change x∈(Z:Set (Slope (I e))) at hx
 rw [T.eq] at hx
 intro i
 refine le_trans ?_ T.y_threshold
 have:1≤e.s⁻¹^30:=by exact one_le_pow₀ e.u67invs1
 match i with
 | none=>simpa using (zero_le_one.trans this)
 | some i =>
  rw [dir_some,dir_some]
  linarith only [hx i,(T.range i).2,this]
theorem tile_mass (k:T.Key) :
  dens (I e) (T.Rx k)*(∏ i,T.side i)≤(T.tile k).mass ∧
  (1-e.s^30)*(T.tile k).mass≤dens (I e) (T.Rx k)*(∏ i,T.side i):=by
 apply sandwich _ _ _ rfl T.side_pos
 intro x hx
 have:=one_le_radius_dir (T.center k)
 intro i
 refine le_trans ?_ (le_mul_of_one_le_right (by positivity) this)
 match i with
 | none=>simp; positivity
 | some i=>exact (hx i).trans (by linarith only [T.side_small i,e.u67spow (by decide:60≤100),T.side_pos i])
end Target
end Huge
end Apex
end
end
noncomputable section
namespace FQ
open Gems NSA HX Growth
open Flow
structure Voice {g:Grid} (a:Shape g) where
 Band:Type
 [group:AddCommGroup Band]
 code:a.Label→Band
 cast:Band →+ a.Label
 cast_code (v):cast (code v)=v
instance cabLaunchInst0382x1:(fun {t:Sort _} (_:t)=>t) (@Voice.group):= @Voice.group
variable {g:Grid} {a b:Shape g}
namespace Voice
abbrev std (a:Shape g):Voice a where
 Band:=a.Label
 code v:=v
 cast:= .id _
 cast_code _:=rfl
abbrev prod (r:Voice a) (s:Voice b):Voice (a.prod b) where
 Band:=r.Band×s.Band
 code v:=(r.code (fun j=>(v j).1),s.code (fun j=>(v j).2))
 cast:={
  toFun x j:=(r.cast x.1 j,s.cast x.2 j)
  map_zero':=by funext j; simp
  map_add' x y:=by funext j; simp }
 cast_code v:=by funext j; simp [cast_code]
end Voice
namespace Frame
variable (F:Frame) {a b:Shape F.g}
def joint (x:Bundle F.C a) (r:Voice a):Oracle.Reader:=
 F.reader.fresh ⟨x.ctx.prod x.ctx,none,0,Test.exact 1 (fun u=>r.code u.1-r.code u.2)⟩
abbrev Cmd (r:Voice a):=(v:F.K.V)→Test (F.K.hot v) r.Band
def Valid {r:Voice a} (t:F.Cmd r):=
 ∀ v,(t v).Additive∧(t v).Bounded 0∧Qualified (F.book v) (t v)
def tap (r:Voice a) (f:a.Hom b):F.Cmd r:=
 fun _=>Test.exact 0 (fun x j=>f (r.cast x j))
open Classical in
def blind (r:Voice a) (mask:F.K.V→Prop):F.Cmd r:=
 fun v=>if mask v then Test.exact 0 r.cast else 0
def stereo {r:Voice a} {s:Voice b} (t:F.Cmd r) (u:F.Cmd s):F.Cmd (r.prod s):=
 fun v=>(t v).pull (X:=(r.prod s).Band) Prod.fst+(u v).pull (X:=(r.prod s).Band) Prod.snd
def beam (x:Bundle F.C a) {r:Voice a} (t:F.Cmd r) (v:F.K.V) :
  Query F.C.Sym F.K:=
 ⟨x.ctx,some v,0,((t v).shift F.depth).pull r.code⟩
def meter (p:F.Label) (x:Bundle F.C a) {r:Voice a} (t:F.Cmd r):Oracle.Reader:=
 fun w=> ∑ v∈F.group p,F.K.wt v*F.reader.fresh (F.beam x t v) w
end Frame
namespace Input
variable (z:Input) {a b:z.Reg}
def Voices (a:z.Reg):NSA.Obj.{1}:=Prog.readType _ (λ ρ=>Voice (ρ.2)) (Prog.push _ (λ ρ=>Shape (ρ.2).g) (shapes z)
 (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2)) (a.1))
private abbrev za67 (a:z.Reg):=zu (zF z) (fun q=>Shape q.2.g) a.1
set_option maxHeartbeats 600000 in
def prodVoice (r:z.Voices a) (s:z.Voices b):z.Voices (z.pair a b):=
 ((zv (zu (zu (zu (za67 z a) (λ q=>Shape q.1.2.g) b.1) (λ q=>Voice q.1.2) r) (λ q=>Voice q.1.2) s) (λ q=>Voice (Shape.prod q.1.1.1.2 q.1.1.2)) (λ q=>Voice.prod q.1.2 q.2) (z.Voices (z.pair a b)) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ c=>zd a.1 _ (O (Y c)) (λ d A e=>zd r _ (O (Z (Y (T c d)) e)) (λ f _ g=>zd b.1 _ (O (Y (T (T c d) f))) (λ h B i=>zd s _ (O (Z (Y (T (T (T c d) f) h)) i)) (λ j _ k=>let D:=Z (Z (Y (T (T (T (T c d) f) h) j)) (T (T (T e f) h) j)) (T i j);zb (zf (Z (Z D (T (T g h) j)) k) (O (Z (Y (T (T (T (T c d) f) h) j)) (show Rep j.stage (z.pairShape a.1 b.1) (λ n=>(A (f (h (j n)))).prod (B (j n))) from zr D)))))))))))):z.Voices ⟨z.pairShape a.val b.val,(z.pair a b).property⟩)
def Cmd (r:z.Voices a):NSA.Obj.{1}:=Prog.readType _ (λ ρ=>Frame.Cmd (((ρ.1).1).2) (ρ.2)) (Prog.push
 _ (λ ρ=>Voice (ρ.2)) (Voices z a) (Prog.push _ (λ ρ=>Shape (ρ.2).g) (shapes z) (Prog.push _ (λ ρ=>Frame)
 (fixed Frame) Prog.empty (z.2)) (a.1)) r)
private abbrev zv67 (a:z.Reg) (r:z.Voices a):=zu (za67 z a) (fun q=>Voice q.2) r
variable {r:z.Voices a}
set_option maxHeartbeats 370000 in
instance:Zero (z.Cmd r):=⟨(zv (zv67 z a r) (λ q=>Frame.Cmd q.1.1.2 q.2) (λ q=>0) (Input.Cmd z r) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd r _ (O (Z (Y (T b c)) d)) (λ e _ f=>zb (zf (Z (zj (Z (Y (T b c)) d) e) f) (O (Z (Z (Y (T (T b c) e)) (T d e)) f)))))))))⟩
instance:Add (z.Cmd r):=⟨λ t u=>(zv (zu (zu (zv67 z a r) (λ q=>Frame.Cmd q.1.1.2 q.2) t) (λ q=>Frame.Cmd q.1.1.1.2 q.1.2) u) (λ q=>Frame.Cmd q.1.1.1.1.2 q.1.1.2) (λ q=>q.1.2+q.2) (Input.Cmd z r) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd r _ (O (Z (Y (T b c)) d)) (λ e _ f=>zd t _ (O (Z (zj (Z (Y (T b c)) d) e) f)) (λ g _ h=>zd u _ (O (zj (Z (zj (Z (Y (T b c)) d) e) f) g)) (λ i _ j=>let D:=zj (Z (zj (Z (Y (T b c)) d) e) f) g;zb (zf (Z (zj (Z D h) i) j) (O (zj D i)))))))))))⟩
def Valid (t:z.Cmd r):=Prog.readProp _ (fun ρ=>Frame.Valid
 ((((ρ.1).1).1).2) (ρ.2)) (Prog.push _ (λ ρ=>Frame.Cmd (((ρ.1).1).2) (ρ.2))
 (Cmd z r) (Prog.push _ (λ ρ=>Voice (ρ.2)) (Voices z a) (Prog.push _ (λ ρ=>Shape (ρ.2).g) (shapes z)
 (Prog.push _ (λ ρ=>Frame) (fixed Frame) Prog.empty (z.2)) (a.1)) r) t)
def waitCmd (t:z.Cmd r) (d:(NSA.fixed ℝ)):z.Cmd r:=
 (zv (zu (zu (zv67 z a r) (λ q=>Frame.Cmd q.1.1.2 q.2) t) (λ q=>ℝ) d) (λ q=>Frame.Cmd q.1.1.1.1.2 q.1.1.2) (λ q=>λ d₀=>Flow.Test.shift (q.1.2 d₀) (-q.2)) (Input.Cmd z r) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ e=>zd r _ (O (Z (Y (T b c)) e)) (λ f _ g=>zd t _ (O (Z (zj (Z (Y (T b c)) e) f) g)) (λ h _ i=>zx d _ (zs ℝ) (λ _ j=>let D:=zj (Z (zj (Z (Y (T b c)) e) f) g) h;zb (zf (Z (Z D i) j) (O D))))))))))
set_option maxHeartbeats 370000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 750000 in
def stereo {s:z.Voices b} (t:z.Cmd r) (u:z.Cmd s) :
  z.Cmd (z.prodVoice r s):=
 (zv (zu (zu (zu (zu (zu (za67 z a) (λ q=>Shape q.1.2.g) b.1) (λ q=>Voice q.1.2) r) (λ q=>Voice q.1.2) s) (λ q=>Frame.Cmd q.1.1.1.1.2 q.1.2) t) (λ q=>Frame.Cmd q.1.1.1.1.1.2 q.1.2) u) (λ q=>Frame.Cmd q.1.1.1.1.1.1.2 (Voice.prod q.1.1.1.2 q.1.1.2)) (λ q=>Frame.stereo q.1.1.1.1.1.1.2 q.1.2 q.2) (Input.Cmd z (Input.prodVoice z r s)) (zc (λ _=>zx z.2 _ (zs Frame) (λ F c=>zd a.1 _ (O (Y c)) (λ d A e=>zd r _ (O (Z (Y (T c d)) e)) (λ f R g=>zd t _ (O (Z (zj (Z (Y (T c d)) e) f) g)) (λ h _ i=>zd b.1 _ (O (Y (T (T (T c d) f) h))) (λ j B k=>zd s _ (O (Z (Y (T (T (T (T c d) f) h) j)) k)) (λ l S m=>zd u _ (O (Z (zj (Z (Y (T (T (T (T c d) f) h) j)) k) l) m)) (λ n _ o=>let p:=T (T (T (T (T (T c d) f) h) j) l) n;let q:=T (T (T (T (T e f) h) j) l) n;let v:=T (T k l) n;let w:=T (T (T (T g h) j) l) n;let y:=T m n;have P:Rep n.stage (z.pairShape a.1 b.1) (λ x=>(A (f (h (j (l (n x)))))).prod (B (l (n x)))):=zr (Z (Z (Y p) q) v); have Q:Rep n.stage (z.prodVoice r s) (λ x=>(R (h (j (l (n x))))).prod (S (n x))):=zr (Z (Z (Z (Z (Y p) q) v) w) y); zb (zf (Z (Z (Z (Z (Z (Z (Y p) q) v) w) y) (T (T (T i j) l) n)) o) (@O n.stage ((q:(q:(_:Unit)×Frame)×Shape q.2.g)×Voice q.2) (λ q=>Frame.Cmd q.1.1.2 q.2) (zu (za67 z (z.pair a b)) (λ q=>Voice q.2) (z.prodVoice r s)) _ (Z (Z (Y p) P) Q)))))))))))))
def tap (r:z.Voices a) (f:z.Map a b):z.Cmd r:=(zv (zu (zu (zu (za67 z a) (λ q=>Shape q.1.2.g) b.1) (λ q=>Voice q.1.2) r) (λ q=>Shape.Hom q.1.1.2 q.1.2) f) (λ q=>Frame.Cmd q.1.1.1.1.2 q.1.2) (λ q=>Frame.tap q.1.1.1.1.2 q.1.2 q.2) (Input.Cmd z r) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ c=>zd a.1 _ (O (Y c)) (λ d _ e=>zd r _ (O (Z (Y (T c d)) e)) (λ g _ h=>zd b.1 _ (O (Y (T (T c d) g))) (λ i _ j=>zd f _ (O (Z (zj (zj (Z (Y (T c d)) e) g) i) j)) (λ k _ l=>zb (zf (Z (zj (Z (Z (zj (zj (Z (Y (T c d)) e) g) i) j) (T h i)) k) l) (O (Z (Z (Y (T (T (T (T c d) g) i) k)) (T (T (T e g) i) k)) (T (T h i) k))))))))))))
def blind (r:z.Voices a) (mask:IPred z.loc):z.Cmd r:=
 (zv (zu (zv67 z a r) (λ q=>(Gems.Clock.V (q.1.1.2.K))→Prop) mask) (λ q=>Frame.Cmd q.1.1.1.2 q.1.2) (λ q=>Frame.blind q.1.1.1.2 q.1.2 q.2) (Input.Cmd z r) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd r _ (O (Z (Y (T b c)) d)) (λ e _ f=>zd mask _ (O (Z (Y (O (Y (T (T b c) e)))) (zs Prop))) (λ g _ h=>let D:=zj (Z (zj (Z (Y (T b c)) d) e) f) g;zb (zf (Z D h) (O D)))))))))
def flip (mask:IPred z.loc):IPred z.loc:=(zv (zu (zF z) (λ q=>(Gems.Clock.V (q.2.K))→Prop) mask) (λ q=>(Gems.Clock.V (q.1.2.K))→Prop) (λ q=>λ d=>Not (q.2 d)) (IPred (Input.loc z)) (zc (λ _=>zx z.2 _ (zs Frame) (λ _ a=>zd mask _ (O (Z (Y (O (Y a))) (zs Prop))) (λ b _ c=>let D:=Y (T a b);zb (zf (Z D c) (O (Z (Y (O D)) (zs Prop)))))))))
def meter (p:z.P) (x:z.Ore a) (t:z.Cmd r):Oracle.Read:=
 (zv (zu (zu (zu (zu (za67 z a) (λ q=>Frame.Label q.1.2) p) (λ q=>Bundle (q.1.1.2.C) q.1.2) x) (λ q=>Voice q.1.1.2) r) (λ q=>Frame.Cmd q.1.1.1.1.2 q.2) t) (λ q=>Oracle.Reader) (λ q=>Frame.meter q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.2) Oracle.Read (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd p _ (O (Y b)) (λ c _ d=>zd a.1 _ (O (Y (T b c))) (λ e _ f=>zd x _ (O (Z (Y (T (T b c) e)) f)) (λ g _ h=>zd r _ (O (zj (Z (Y (T (T b c) e)) f) g)) (λ i _ j=>zd t _ (O (Z (zj (zj (Z (Y (T (T b c) e)) f) g) i) j)) (λ k _ l=>zb (zf (Z (zj (Z (zj (Z (zj (Z (Z (Y (T (T b c) e)) f) (T d e)) g) h) i) j) k) l) (O (Z (Y (zs Oracle.World)) (zs ℝ)))))))))))))
def joint (x:z.Ore a) (r:z.Voices a):Oracle.Read:=
 (zv (zu (zu (za67 z a) (λ q=>Bundle (q.1.2.C) q.2) x) (λ q=>Voice q.1.2) r) (λ q=>Oracle.Reader) (λ q=>Frame.joint q.1.1.1.2 q.1.2 q.2) Oracle.Read (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd x _ (O (Z (Y (T b c)) d)) (λ e _ f=>zd r _ (O (zj (Z (Y (T b c)) d) e)) (λ g _ h=>zb (zf (Z (zj (Z (zj (Z (Y (T b c)) d) e) f) g) h) (O (Z (Y (zs Oracle.World)) (zs ℝ)))))))))))
def Clear (x:z.Ore a) (r:z.Voices a):=
 z.Fine x ∧ ∀ ω:Oracle.Eye,(pinLe z.G.v (ω.eval (z.joint x r)) (z.normOre x))
end Input
end FQ
end
section
noncomputable section
open scoped Classical
namespace Apex
open Wind Gate Housing
namespace Huge
variable (e:Dial)
theorem card_lt:Fintype.card (I e)≤dim (I e)+1:=by simp [dim]
theorem tmin:1≤t e:=by exact one_le_pow₀ e.u67invs1
theorem trim30:0<1-e.s^30:=by exact sub_pos.mpr (e.u67s_lt (by decide))
theorem trim40:0<1-e.s^40:=by exact sub_pos.mpr (e.u67s_lt (by decide))
namespace Target
variable {e} {Z:Sector (I e)} (T:Target e Z)
def A (k:T.Key):=(T.Ry/T.Rx k)^(dim (I e)+1)/t e^dim (I e)
set_option maxRecDepth 4096 in
theorem Amin (k:T.Key):t e≤T.A k:=by
 rw [A,le_div_iff₀ (pow_pos (t_pos e) _),← pow_succ']
 apply pow_le_pow_left₀ (t_pos e).le
 refine le_trans ?_ (T.ratio_min k)
 exact pow_le_pow_right₀ e.u67invs1 (by decide)
theorem prod_width :
  (1-e.s^30)*(∏ i,T.w i)≤t e^(Fintype.card (I e)) * ∏ i,T.side i:=by
 refine (mul_le_mul_of_nonneg_right (trim e (card_lt e))
  (Finset.prod_nonneg fun _ _=>(T.w_pos _).le)).trans ?_
 rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_const,
  ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
 exact Finset.prod_le_prod₀ (fun _ _=>mul_nonneg (trim40 e).le (T.w_pos _).le)
  (fun _ _=>T.side_lower _)
set_option maxRecDepth 4096 in
theorem relative (k:T.Key) :
  (1-e.s^30)^2*(T.A k*t e)*Z.mass≤(T.tile k).mass:=by
 have ta:=(t_pos e).trans_le (T.Amin k)
 have dy:=dens_pos (I e) (show 0<T.Ry from over_pos _)
 calc
  _=(T.A k*t e)*((1-e.s^30)*((1-e.s^30)*Z.mass)):=by ring
  _≤(T.A k*t e)*((1-e.s^30)*(dens (I e) T.Ry * ∏ i,T.w i)):=
   mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T.target_upper (trim30 e).le)
    (mul_pos ta (t_pos e)).le
  _=(T.A k*t e*dens (I e) T.Ry)*((1-e.s^30) * ∏ i,T.w i):=by ring
  _≤(T.A k*t e*dens (I e) T.Ry)*(t e^Fintype.card (I e) * ∏ i,T.side i):=
   mul_le_mul_of_nonneg_left T.prod_width (mul_pos (mul_pos ta (t_pos e)) dy).le
  _=dens (I e) (T.Rx k)*(∏ i,T.side i):=by
   rw [← mul_assoc]
   congr 1
   rw [A,dens,dens,div_pow]
   have:t e^dim (I e)=t e^Fintype.card (I e)*t e:=by simp [dim,pow_succ]
   rw [this]
   have hy:0<T.Ry:=over_pos _
   have:=t_pos e
   field_simp
  _≤_:=(T.tile_mass k).1
def rows (k:T.Key):= ⌊l e*(T.tile k).mass/Z.mass⌋₊
set_option maxRecDepth 4096 in
private theorem weaken (k:T.Key) :
  (1-q e)*(1+t e)*(1+T.A k)+1≤(1-e.s^30)^2*(T.A k*t e):=by
 have a:4*e.s^30≤q e:=by exact e.u67scut (by decide) (by norm_num)
 have b:10≤q e*t e:=by exact e.u67s_gap (by decide) (by norm_num)
 have a0:=T.Amin k
 have t0:=tmin e
 have g:1-q e/2≤(1-e.s^30)^2:=by nlinarith only [a,sq_nonneg (e.s^30)]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right g (mul_nonneg ((t_pos _).le.trans a0) (t_pos _).le))
 have qp:0≤q e:=by unfold q; positivity
 linarith only [a0,t0,mul_nonneg qp (show 0≤1+t e+T.A k by linarith),
  mul_le_mul_of_nonneg_right b ((t_pos _).le.trans a0)]
theorem rows_ge (k:T.Key) :
  (1-q e)*l e*(1+t e)*(1+T.A k)≤T.rows k:=by
 have h:_≤l e*(T.tile k).mass/Z.mass:=(le_div_iff₀ Z.mass_pos).mpr
  (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.relative k) (by positivity) :
   l e*((1-e.s^30)^2*(T.A k*t e))*Z.mass≤_)
 have g:=(mul_le_mul_of_nonneg_left (T.weaken k) (Nat.cast_nonneg (l e))).trans h
 have fl:=Nat.lt_floor_add_one (l e*(T.tile k).mass/Z.mass)
 have:(1:ℝ)≤l e:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e))
 unfold rows
 linarith only [g,fl,this]
def rowMap:(Σ k,Fin (T.rows k)) ↪ Fin (m e Z):=
 Nonempty.some (by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_sum]
  calc
   _ ≤ ∑ k,l e*(T.tile k).mass/Z.mass:=
    Finset.sum_le_sum fun k _=>Nat.floor_le
     (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.tile k).mass_pos.le) Z.mass_pos.le)
   _ ≤ m e Z:=by
    rw [← Finset.sum_div,← Finset.mul_sum,div_le_iff₀ Z.mass_pos]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) T.tiles_upper).trans (m_lower e Z))
end Target
end Huge
end Apex
end
end
noncomputable section
namespace FQ
open Gems NSA HX Growth
open Flow
def Capped (f:Oracle.Reader):= ∃ b,∀ w,|f w| ≤ b
theorem Capped.zero:Capped fun _=>0:=⟨0,by simp⟩
theorem Capped.const_mul {f} (h:Capped f) (a:ℝ):Capped fun w=>a*f w:=
 let ⟨_,h⟩:=h
 ⟨_,fun w=>(abs_mul _ _).le.trans
  (mul_le_mul_of_nonneg_left (h w) (abs_nonneg a))⟩
theorem Capped.sum {ι:Type*} {f:ι→Oracle.Reader} (h: ∀ i,Capped (f i))
  (s:Finset ι):Capped fun w=> ∑ i∈s,f i w:=by
 choose b h using h
 exact ⟨_,λ w=>(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λ i _=>h i w)⟩
namespace Reader
variable {P:Inv.Palette} {E:P.Extra} {b:Book P.K} (r:Reader P E b)
private theorem clamp_bound {ports:Ports}
  (B:Block P.C.tokens.Sym ports): ∃ d,0≤d∧B.Clamp d:=by
 classical
 obtain ⟨s,u⟩:=(Set.finite_range (fun i=> |B.s i|)).bddAbove
 obtain ⟨t,v⟩:=((Finset.finite_toSet B.t.reads.toFinset).image Read.depth).bddAbove
 exact ⟨max (max s t) 0,le_max_right _ _,
  fun i=>(u ⟨i,rfl⟩).trans (le_max_of_le_left (le_max_left _ _)),
  fun x h=>(v ⟨x,Multiset.mem_toFinset.mpr h,rfl⟩).trans (by simp)⟩
theorem quote_capped (q):Capped (r.quote q):=by
 let B:=Block.mk q.c q.s q.t
 obtain ⟨d,hd,c⟩:=clamp_bound (P:=P) B
 exact ⟨_,λ w=>(r.blanket w).bound q.v B hd c⟩
theorem fresh_capped (q):Capped (r.fresh q):=r.quote_capped _
theorem spend_capped (t):Capped (r.spend t):=
 ⟨_,fun w=>by rw [spend,abs_of_nonneg ((r.cap w).nn t)]; exact (r.cap w).le t⟩
end Reader
namespace Frame
variable (F:Frame) {a b:Shape F.g}
theorem feeMap_capped (x) (f:a.Hom b):Capped (F.feeMap x f):=
 F.reader.fresh_capped _
theorem meter_capped (p x) {r:Voice a} (t:F.Cmd r):Capped (F.meter p x t):=
 Capped.sum (fun _=>(F.reader.fresh_capped _).const_mul _) _
theorem joint_capped (x) (r:Voice a):Capped (F.joint x r):=
 F.reader.fresh_capped _
end Frame
open ShelfModel
private theorem cappedRead67 {j:Stage} {f:Oracle.Read} {F:Sample→Oracle.Reader}
  (u:Rep j f F) (hc:∀ i,Capped (F i)):Oracle.Bounded f:=by
 choose B hb using hc
 refine ⟨germ j B,fun w=>?_⟩
 obtain ⟨r,W,e⟩:=(rep_std j Oracle.World).exists_rep w
 have t:=rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ) (u.reidx r) e
 have q:=ple (pmax t (pn t)) ((rep_germ j B).reidx r)
 rw [abs_eq_max_neg]
 exact q.mpr (Filter.Eventually.of_forall fun i=>by simpa only [abs_eq_max_neg] using hb (r i) (W i))
namespace Input
variable (z:Input) {a b:z.Reg}
set_option maxHeartbeats 1250000 in
theorem feeMap_bounded (x:z.Ore a) (f:z.Map a b):Oracle.Bounded (z.feeMap x f):=
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ c=>zd a.1 _ (O (Y c)) (λ d _ e=>zd x _ (O (Z (Y (T c d)) e)) (λ i _ j=>zd b.1 _ (O (Y (T (T c d) i))) (λ k _ l=>zd f _ (O (Z (Z (Y (T (T (T c d) i) k)) (T (T e i) k)) l)) (λ m _ n=>zb (cappedRead67 (zr (Z (Z (Z (Z (Y (T (T (T (T c d) i) k) m)) (T (T (T e i) k) m)) (T l m)) (T (T j k) m)) n)) (λ i=>Frame.feeMap_capped _ _ _)))))))))
set_option maxHeartbeats 1250000 in
theorem meter_bounded (p:z.P) (x:z.Ore a) {r} (t:z.Cmd r):
  Oracle.Bounded (z.meter p x t):=
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd p _ (O (Y b)) (λ c _ d=>zd a.1 _ (O (Y (T b c))) (λ e _ f=>zd x _ (O (Z (Y (T (T b c) e)) f)) (λ g _ h=>zd r _ (O (zj (Z (Y (T (T b c) e)) f) g)) (λ i _ j=>zd t _ (O (Z (zj (zj (Z (Y (T (T b c) e)) f) g) i) j)) (λ k _ l=>zb (cappedRead67 (zr (Z (zj (Z (zj (Z (zj (Z (Z (Y (T (T b c) e)) f) (T d e)) g) h) i) j) k) l)) (λ i=>Frame.meter_capped _ _ _ _))))))))))
set_option maxHeartbeats 1250000 in
theorem joint_bounded (x:z.Ore a) (r:z.Voices a):
  Oracle.Bounded (z.joint x r):=
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd x _ (O (Z (Y (T b c)) d)) (λ e _ f=>zd r _ (O (zj (Z (Y (T b c)) d) e)) (λ g _ h=>zb (cappedRead67 (zr (Z (zj (Z (zj (Z (Y (T b c)) d) e) f) g) h)) (λ i=>Frame.joint_capped _ _ _))))))))
theorem clear_of {x:z.Ore a} (hx:z.Fine x) {r}
  (h: ∀ w,z.Good w→(pinLe z.G.v (z.joint x r w) (z.normOre x))):
  z.Clear x r:=
 ⟨hx,fun ω=>z.eval_le ω (z.joint_bounded x r) h⟩
end Input
end FQ
end
noncomputable section
open Gems OAI.NumberTheory.RankCircuits Flow NSA
namespace FQ.Frame.Valid
variable {F:Frame} {a b:Shape F.g} {r:Voice a}
theorem zero:F.Valid (0:F.Cmd r):=by intro v; simp
theorem add {t u:F.Cmd r} (h:F.Valid t) (k:F.Valid u):F.Valid (t+u):=
 fun v=>⟨(h v).1.add (k v).1,
  Test.bounded_add.mpr ⟨(h v).2.1,(k v).2.1⟩,
  (h v).2.2.add (k v).2.2⟩
theorem shift {t:F.Cmd r} (h:F.Valid t) {d} (hd:0≤d):
  F.Valid (r:=r) (fun v=>(t v).shift (-d)):=
 fun v=>⟨(h v).1.shift _,((h v).2.1.shift _).mono (by simpa using hd),(h v).2.2.shift⟩
theorem tap (f:a.Hom b):F.Valid (F.tap r f):=
 fun _=>⟨Test.additive_exact _ ((f.compLeft F.g.Rep).toAddMonoidHom.comp r.cast),
  Test.bounded_exact.mpr le_rfl,Qualified.exact⟩
theorem blind (mask):F.Valid (F.blind r mask):=by
 intro v
 unfold Frame.blind
 split
 · exact ⟨Test.additive_exact _ r.cast,Test.bounded_exact.mpr le_rfl,Qualified.exact⟩
 · simp
theorem stereo {s:Voice b} {t:F.Cmd r} {u:F.Cmd s} (h:F.Valid t) (k:F.Valid u):
  F.Valid (F.stereo t u):=
 fun v=>⟨((h v).1.pull (AddMonoidHom.fst r.Band s.Band)).add
   ((k v).1.pull (AddMonoidHom.snd r.Band s.Band)),
  Test.bounded_add.mpr
   ⟨Test.bounded_pull.mpr (h v).2.1,Test.bounded_pull.mpr (k v).2.1⟩,
  (h v).2.2.pull.add (k v).2.2.pull⟩
end FQ.Frame.Valid
namespace FQ.Input
open NSA.ShelfModel
variable {z:Input} {a b:z.Reg} {r:z.Voices a}
private theorem pairTr67 {j:Stage} {a b c:Prop} {p q r:Sample→Prop} (h:a) (k:b)
  (A:Tr j a p) (B:Tr j b q) (C:Tr j c r) (f:∀ i, p i → q i → r i):c:=
 C.mpr (((A.mp h).and (B.mp k)).mono fun i h=>f i h.1 h.2)
set_option maxHeartbeats 1400000 in
theorem valid_zero:z.Valid (0:z.Cmd r):=
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd r _ (O (Z (Y (T b c)) d)) (λ e _ f=>let D:=Z (Z (Y (T (T b c) e)) (T d e)) f;zb (finish _ _ (tr67 (Z D (zr D))) (λ _=>Frame.Valid.zero)))))))
set_option maxHeartbeats 1900000 in
theorem Valid.add {t u:z.Cmd r} (h:z.Valid t) (k:z.Valid u):z.Valid (t+u):=
 let ht67:=h; let hu67:=k
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd r _ (O (Z (Y (T b c)) d)) (λ e _ f=>zd t _ (O (Z (zj (Z (Y (T b c)) d) e) f)) (λ g _ h=>zd u _ (O (zj (Z (zj (Z (Y (T b c)) d) e) f) g)) (λ i _ j=>let D:=Z (Z (Y (T (T (T (T b c) e) g) i)) (T (T (T d e) g) i)) (T (T f g) i);let E:=Z D (T h i);zb (pairTr67 ht67 hu67 (tr67 E) (tr67 (Z D j)) (tr67 (Z D (zr (Z E j)))) (λ _ h k=>Frame.Valid.add h k)))))))))
set_option maxHeartbeats 1900000 in
theorem Valid.waitCmd {t:z.Cmd r} (h:z.Valid t) {d} (hd:0≤d):
  z.Valid (z.waitCmd t d):=
 let ht67:=h
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ e=>zd r _ (O (Z (Y (T b c)) e)) (λ f _ g=>zd t _ (O (Z (zj (Z (Y (T b c)) e) f) g)) (λ h _ i=>zx d _ (zs ℝ) (λ _ j=>let D:=Z (Z (Y (T (T (T b c) f) h)) (T (T e f) h)) (T g h);zb (pairTr67 ht67 hd (tr67 (Z D i)) (ple (rep_std _ (0:ℝ)) j) (tr67 (Z D (zr (Z (Z D i) j)))) (λ _ h k=>Frame.Valid.shift h k)))))))))
set_option maxHeartbeats 1900000 in
theorem Valid.stereo {s:z.Voices b} {t:z.Cmd r} {u:z.Cmd s}
  (h:z.Valid t) (k:z.Valid u):z.Valid (z.stereo t u):=
 let ht67:=h; let hu67:=k
 (zc (λ _=>zx z.2 _ (zs Frame) (λ F c=>zd a.1 _ (O (Y c)) (λ d A e=>zd r _ (O (Z (Y (T c d)) e)) (λ f R g=>zd t _ (O (Z (zj (Z (Y (T c d)) e) f) g)) (λ h _ i=>zd b.1 _ (O (Y (T (T (T c d) f) h))) (λ j B k=>zd s _ (O (Z (Y (T (T (T (T c d) f) h) j)) k)) (λ l S m=>zd u _ (O (Z (zj (Z (Y (T (T (T (T c d) f) h) j)) k) l) m)) (λ n _ o=>let p:=T (T (T (T (T (T c d) f) h) j) l) n;let q:=T (T (T (T (T e f) h) j) l) n;let v:=T (T k l) n;let w:=T (T (T (T g h) j) l) n;let y:=T m n;have P:Rep n.stage (z.pairShape a.1 b.1) (λ x=>(A (f (h (j (l (n x)))))).prod (B (l (n x)))):=zr (Z (Z (Y p) q) v); have Q:Rep n.stage (z.prodVoice r s) (λ x=>(R (h (j (l (n x))))).prod (S (n x))):=zr (Z (Z (Z (Z (Y p) q) v) w) y); let D:=T (T (T i j) l) n;let E:=Z (Y p) q;zb (pairTr67 ht67 hu67 (tr67 (Z (Z E w) D)) (tr67 (Z (Z (Z (Y p) v) y) o)) (tr67 (Z (Z (Z (Y p) P) Q) (zr (Z (Z (Z (Z (Z E v) w) y) D) o)))) (λ _ h k=>Frame.Valid.stereo h k)))))))))))
set_option maxHeartbeats 1400000 in
theorem valid_tap (f:z.Map a b):z.Valid (z.tap r f):=
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ c=>zd a.1 _ (O (Y c)) (λ d _ e=>zd r _ (O (Z (Y (T c d)) e)) (λ g _ h=>zd b.1 _ (O (Y (T (T c d) g))) (λ i _ j=>zd f _ (O (Z (zj (zj (Z (Y (T c d)) e) g) i) j)) (λ k _ l=>let D:=Z (Y (T (T (T (T c d) g) i) k)) (T (T (T e g) i) k);let E:=T (T h i) k;zb (finish _ _ (tr67 (Z (Z D E) (zr (Z (Z (Z D (T j k)) E) l)))) (λ _=>Frame.Valid.tap _)))))))))
set_option maxHeartbeats 1400000 in
theorem valid_blind (mask):z.Valid (z.blind r mask):=
 (zc (λ _=>zx z.2 _ (zs Frame) (λ _ b=>zd a.1 _ (O (Y b)) (λ c _ d=>zd r _ (O (Z (Y (T b c)) d)) (λ e _ f=>zd mask _ (O (Z (Y (O (Y (T (T b c) e)))) (zs Prop))) (λ g _ h=>let D:=zj (Z (Z (Y (T (T b c) e)) (T d e)) f) g;zb (finish _ _ (tr67 (Z D (zr (Z D h)))) (λ _=>Frame.Valid.blind _))))))))
end Input
end FQ
end
noncomputable section
namespace FQ
open Gems NSA HX Growth
structure Plant (z:Input) extends Mill z where
 clear_prod {a b} {r:z.Voices a} {s:z.Voices b} {x y}
  (hr:z.Clear x r) (hs:z.Clear y s):
  z.Clear (z.prodOre x y) (z.prodVoice r s)
 mute (p:z.P) {a:z.Reg} (x:z.Ore a) {r:z.Voices a} (t:z.Cmd r):
  H.Zone a
 legal_mute:Legal (fun p a x r t (_:z.Clear x r) (_:z.Valid t)=> @mute p a x r t)
 mute_le (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t:z.Cmd r} (ht:z.Valid t):
  mute p x t≤red p (ingot x)
 mute_price {p} (hp:p∈z.marks) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t:z.Cmd r} (ht:z.Valid t):
  (pinEq z.G.v (Oracle.master.eval (z.meter p x t)) (((red p (ingot x)).dim-(mute p x t).dim).val))
 mute_zero (p) {a} {r:z.Voices a} {x} (h:z.Clear x r):
  mute p x (0:z.Cmd r)=red p (ingot x)
 mute_add (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t u:z.Cmd r} (ht:z.Valid t) (hu:z.Valid u):
  mute p x (t+u)=mute p x t ⊓ mute p x u
 mute_stereo (p) {a b} {r:z.Voices a} {s:z.Voices b} {x y}
   (hr:z.Clear x r) (hs:z.Clear y s)
   {t:z.Cmd r} {u:z.Cmd s} (ht:z.Valid t) (hu:z.Valid u):
  mute p (z.prodOre x y) (z.stereo t u)=(mute p x t).prod (mute p y u)
 mute_wait (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t:z.Cmd r} (ht:z.Valid t) {d} (hd:0≤d) (md:z.G.Mod d):
  mute p x (z.waitCmd t d)=(red p (ingot x)).rollPre (z.G.res d) (mute p x t)
 mute_tap (p) {a} {r:z.Voices a} {x} (h:z.Clear x r) {b} (f:z.Map a b):
  mute p x (z.tap r f)=(red p (ingot x)).ker f
 mute_split (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   (mask:IPred z.loc) (W:H.Zone a) (hw:W≤red p (ingot x)):
  (W ⊓ mute p x (z.blind r mask)) ⊔ (W ⊓ mute p x (z.blind r (z.flip mask)))=W
namespace Plant
variable {z:Input} (o:Plant z)
abbrev silence (p) {a} (x:z.Ore a) {r} (t:z.Cmd r)
  (_:z.Clear x r) (_:z.Valid t):=
 o.mute p x t
theorem legal_silence:Legal (@silence z o):=o.legal_mute
end Plant
end FQ
end
section
noncomputable section
open scoped Classical
namespace Apex
open Wind Gate Housing
namespace Huge
variable (e:Dial)
theorem δ_pos:0<δ e:=pow_pos e.eps_pos _
def F:=e.s⁻¹^30
theorem F_pos:0<F e:=pow_pos (inv_pos.mpr e.s_pos) _
theorem source_cone {p:Mom (I e)} :
  p∈(source e).cone↔0≤p none ∧ ∀ i,|p (some i)| ≤ p none*U e:=by
 rw [Sector.cone_rect (c:=0) (w:=fun _=>2*U e) rfl]
 simp [show p none*(2*U e)/2=p none*U e by ring]
namespace Target
variable {e} {Z:Sector (I e)} (T:Target e Z)
def fuel:Sector (I e):=
 Sector.ofRect (fun i=>T.c i/δ e) (fun _=>2*F e/δ e)
  (fun _=>div_pos (mul_pos zero_lt_two (F_pos e)) (δ_pos e))
theorem fuel_cone {p:Mom (I e)} :
  p∈T.fuel.cone↔0≤p none ∧ ∀ i,
   |p (some i)-p none/δ e*T.c i| ≤ p none/δ e*F e:=by
 rw [fuel,Sector.cone_rect (Sector.coe_ofRect ..)]
 simp [show ∀ a x d:ℝ,a*(x/d)=a/d*x by intros; ring,
  show p none/δ e*(2*F e)/2=p none/δ e*F e by ring]
private theorem share {c f q x y b:ℝ} (hc:10*f≤q*c) (hf:1≤f)
   (hq0:0<q) (hq1:q≤1) (hx: |x| ≤ f) (hy: |y-b*c| ≤ b*f)
   (hz: |x+y-c| ≤ 1) :
   1-q≤b∧b≤1+q:=by
 have cf:f<c:=by have p:=pos_of_mul_pos_right (lt_of_lt_of_le (by linarith:0<10*f) hc) hq0.le; linarith only [hc,hf,mul_le_of_le_one_left p.le hq1]
 rw [abs_le] at hx hy hz
 constructor
 · apply le_of_mul_le_mul_right _ (show 0<c+f by linarith)
   linarith [mul_nonneg hq0.le (show 0≤f by linarith)]
 · apply le_of_mul_le_mul_right _ (show 0<c-f by linarith)
   linarith [mul_le_mul_of_nonneg_right hq1 (show 0≤f by linarith)]
theorem range_problem :
   (problem e T.fuel Z).Range ((1-q e)*δ e) ((1+q e)*δ e):=by
 intro _ _ _ _ x hx y hy hz h
 obtain ⟨i,hi⟩:=T.far
 obtain ⟨hx0,hx⟩:=(source_cone e).mp hx
 obtain ⟨hy0,hy⟩:=T.fuel_cone.mp hy
 have g: |x (some i)+y (some i)-T.c i| ≤ T.w i/2:=by
   simpa only [h,one_mul] using! ((Sector.cone_rect T.eq).mp hz).2 i
 have hx1:x none≤1:=h ▸ le_add_of_nonneg_right hy0
 rw [Set.mem_Icc,← le_div_iff₀ (δ_pos e),← div_le_iff₀ (δ_pos e)]
 refine share ?_ ?_ ?_ ?_ ?_ (hy i) (g.trans (by linarith only [(T.range i).2]))
 · apply le_trans _ (mul_le_mul_of_nonneg_left hi (pow_pos e.s_pos 20).le)
   unfold F
   rw [inv_pow e.s 500,← div_eq_mul_inv,le_div_iff₀ (pow_pos e.s_pos _),mul_assoc,mul_comm (e.s⁻¹^30)]
   apply (mul_le_mul_of_nonneg_left (e.u67s_shift (by decide:30+21≤500)) (by norm_num:(0:ℝ)≤10)).trans
   exact e.u67scut (by decide) (by norm_num)
 · exact one_le_pow₀ e.u67invs1
 · exact pow_pos e.s_pos _
 · exact pow_le_one₀ e.s_pos.le e.u67s1
 · exact (hx i).trans (by exact (mul_le_of_le_one_left (U_pos e).le hx1).trans (pow_le_pow_right₀ e.u67invs1 (by decide)))
end Target
end Huge
end Apex
end
end
noncomputable section
namespace FQ.Mill
open OAI.NumberTheory.RankCircuits NSA Growth
open HX Obj
variable {z:Input} (m:Mill z)
variable {a b:z.Reg} {x:z.Ore a} {f:z.Map a b}
theorem dim_image_le (hx:z.Fine x) {c:z.G.R}
  (h:∀ w,z.Good w→(pinLe z.G.v (z.feeMap x f w) c.val)):
  ((m.ingot x).image f).dim≤c:=by
 have hh:=z.eval_le Oracle.master (z.feeMap_bounded x f) h
 exact Scale.R.le_iff.mpr (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (m.fee_ingot hx f))) hh)
theorem le_dim_image (hx:z.Fine x) {c:z.G.R}
  (h:∀ w,z.Good w→(pinLe z.G.v c.val (z.feeMap x f w))):
  c≤((m.ingot x).image f).dim:=by
 have hh:=z.le_eval Oracle.master (z.feeMap_bounded x f) h
 exact Scale.R.le_iff.mpr (AlmostLE.trans hh (AlmostEq.le (m.fee_ingot hx f)))
end FQ.Mill
end
section
noncomputable section
open scoped Classical
namespace Apex
open Wind Gate Housing
namespace Huge
variable (e:Dial)
open ACT
def h:=e.eps^4
def P:=e.eps⁻¹^10
def spec:Spec (I e):=⟨q e,h e,δ e,P e,{none}⟩
def simple {ι:Type} [Fintype ι] (A:Problem ι):Grouping A where
 X:=A.X
 Y:=A.Y
 Z:=A.Z
 gx:=id
 gy:=id
 gz:=id
 E:=A.edge
def chi:Face (I e):=(δ e)⁻¹•coord none
theorem spec_ok:(spec e).Valid where
 q_pos:=pow_pos e.s_pos _
 q_le:=show q e≤_ by exact (e.u67spow1 (by decide)).trans (e.s_small.trans (by norm_num))
 h_pos:=pow_pos e.eps_pos _
 h_le:=show h e≤q e by exact (pow_le_of_le_one e.eps_pos.le e.u67eps1 (by decide:(4:ℕ)≠0)).trans (e.u67eps_hi (by decide))
 δ_pos:=δ_pos e
 δ_le:=show δ e≤q e*h e by unfold δ q h; rw [show (6:ℕ)=2+4 from rfl,pow_add]; exact mul_le_mul_of_nonneg_right ((pow_le_of_le_one e.eps_pos.le e.u67eps1 (by decide:(2:ℕ)≠0)).trans (e.u67eps_hi (by decide))) (pow_pos e.eps_pos 4).le
 P_ge:=show 1/q e≤P e by rw [one_div]; exact (inv_anti₀ e.eps_pos (e.u67eps_hi (by decide:20≤1000000))).trans (le_self_pow₀ e.u67loweps1 (by decide))
 axes_card:=by simp [spec]
 axes_none:=by simp [spec]
namespace Target
variable {e} {Z:Sector (I e)} (T:Target e Z)
abbrev G:=simple (problem e T.fuel Z)
def D (k:T.Key):Mom (I e)
 | none=>δ e
 | some i=>T.c i-T.center k i
def width:Mom (I e)
 | none=>h e
 | some i=>(1-e.s^40)*T.side i
def fee (k:T.Key) (p:Mom (I e)):=
 ∑ i,tangent (T.center k i) (p (some i))
def dot (k:T.Key) (p:Mom (I e)):=
 ∑ i,2*T.center k i*p (some i)
theorem charge (k:T.Key) (p r) :
  T.fee k p+T.dot k r=T.fee k (p+r):=by
 unfold fee dot
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 rw [Pi.add_apply]
 unfold tangent
 ring
def B (k:T.Key):Block T.G where
 I:=Fin (l e)
 R:=Fin (T.rows k)
 J:=Unit
 x i _:=i
 y r i:=(T.rowMap ⟨k,r⟩,i)
 z r _:=T.rowMap ⟨k,r⟩
 t:=t e
 C _:=dir (T.center k)
 D:=T.D k
 w:=T.width
 Rx:=T.Rx k
 Ry:=T.Ry
 χ:=chi e
 fx _ _:=T.fee k
 fy _ _:=T.dot k
 fz _ _:=T.fee k
variable {T} {k:T.Key} {p:Mom (I e)}
theorem xbox (hp:p∈(T.B k).bx ()) :
   |p none-1| ≤ h e/2 ∧
   ∀ i,|p (some i)-T.center k i| ≤ (1-e.s^40)*T.side i/2:=
 ⟨hp none,fun _=>hp _⟩
theorem xtrim (hp:p∈(T.B k).bx ()) (i) :
  |p (some i)-T.center k i| < T.side i/2:=
 ((xbox hp).2 i).trans_lt (by
  linarith only [mul_pos (pow_pos e.s_pos 40) (T.side_pos i)])
theorem x_select (hp:p∈(T.B k).bx ()) (j:T.Key)
  (g:T.fee k p≤T.fee j p):k=j:=by
 have a (i):=tangent_knot (i:=k i) (x:=p (some i)) (w:=2*U e) (xtrim hp i) (j i)
 funext i
 by_contra ne
 exact g.not_gt (Finset.sum_lt_sum (fun i _=>(a i).1) ⟨i,Finset.mem_univ _,
  (a i).1.lt_of_ne (fun h=>ne ((a i).2 h))⟩)
theorem xcover (hp:p∈(T.B k).bx ()):p∈(source e).cone:=by
 have ph:=(xbox hp).1
 refine (source_cone e).mpr ⟨by unfold h at ph; linarith only [(abs_le.mp ph).1,e.u67eps_half (by decide:1≤4)],?_⟩
 intro i
 have g:(1-p none)*U e≤e.s^40*T.side i/2:=by
  refine (mul_le_mul_of_nonneg_right (show 1-p none≤h e/2 by linarith only [(abs_le.mp ph).1])
   (U_pos e).le).trans ?_
  have s:e.eps*U e≤e.s^40:=by
   exact (mul_le_mul_of_nonneg_right (e.u67eps_hi (by decide:60≤1000000)) (U_pos e).le).trans (e.u67s_shift (by decide))
  have a:=(mul_le_mul_of_nonneg_left s (sq_nonneg e.eps)).trans
   (mul_le_mul_of_nonneg_right (T.side_eps i) (pow_pos e.s_pos 40).le)
  unfold h
  rw [mul_comm (e.s^40)]; linarith only [a,mul_le_mul_of_nonneg_right (e.u67epspow (by decide:3≤4)) (U_pos e).le]
 linarith only [g,T.bound k i,(xbox hp).2 i,abs_sub_abs_le_abs_sub (p (some i)) (T.center k i)]
theorem xrad (hp:p∈(T.B k).bx ()):radius p≤T.Rx k:=by
 refine (near ?_).2
 intro i
 refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_radius_dir _))
 match i with
 | none=>exact (xbox hp).1.trans (by unfold h; exact (half_le_self (pow_pos e.eps_pos _).le).trans ((pow_le_of_le_one e.eps_pos.le e.u67eps1 (by decide:(4:ℕ)≠0)).trans (e.u67eps_hi (by decide))))
 | some i=>exact (xtrim hp i).le.trans (by exact (half_le_self (T.side_pos i).le).trans ((T.side_small i).trans (e.u67spow (by decide))))
theorem yhigh (hp:p∈(T.B k).by' (spec e)) :
  |p none-δ e| ≤ h e/8*δ e:=by
 refine (hp none).trans ?_
 rw [Block.wy,ite_eq_left (spec_ok e).axes_none]
 change 6*h e/P e/2≤_
 unfold P h δ
 rw [inv_pow,div_inv_eq_mul]
 linarith only [e.u67ecut (by decide:10<14) (by norm_num:(24:ℝ)≤1000000)]
theorem ylevel (hp:p∈(T.B k).by' (spec e)) :
  |p none/δ e-1| ≤ h e/8:=by
 rw [div_sub_one (δ_pos e).ne',abs_div,abs_of_pos (δ_pos e),div_le_iff₀ (δ_pos e)]
 exact yhigh hp
set_option maxRecDepth 4096 in
theorem yclose (hp:p∈(T.B k).by' (spec e)) (i) :
  |p (some i)-T.c i| ≤ F e/4:=by
 have a:=hp (some i)
 rw [Block.wy,ite_eq_right (by simp [spec])] at a
 have g: |p (some i)-(T.c i-T.center k i)| ≤ 1:=by
  refine a.trans ?_
  change t e*((1-e.s^40)*T.side i)/2≤_
  rw [mul_left_comm]
  have:t e*T.side i≤1:=by
   linarith only [T.side_pos i,T.side_upper i,(T.range i).2]
  linarith only [this,mul_nonneg (pow_nonneg e.s_pos.le 40) (mul_pos (t_pos e) (T.side_pos i)).le]
 have f:1+U e≤F e/4:=by
  calc
   _≤2*U e:=by linarith only [show 1≤U e from one_le_pow₀ e.u67invs1]
   _≤_:=by unfold F U; linarith only [e.u67up_s (by decide:20<30) (by norm_num:(8:ℝ)≤1000000)]
 have a₀:=abs_le.mp g
 have a₁:=abs_le.mp (T.center_le k i)
 rw [abs_le]
 constructor <;> linarith only [a₀.1,a₀.2,a₁.1,a₁.2,f]
theorem ycover (hp:p∈(T.B k).by' (spec e)):p∈T.fuel.cone:=by
 have v:=ylevel hp
 have r:1/2≤p none/δ e:=by unfold h at v; linarith only [(abs_le.mp v).1,e.u67eps_half (by decide:1≤4)]
 refine T.fuel_cone.mpr ⟨by linarith only [(le_div_iff₀ (δ_pos e)).mp r,δ_pos e],fun i=> ?_⟩
 refine le_trans ?_ (mul_le_mul_of_nonneg_right r (F_pos e).le)
 have b: |(p none/δ e-1)*T.c i| ≤ F e/4:=by
  rw [abs_mul]
  refine (mul_le_mul v (T.bounded i) (abs_nonneg _) ((abs_nonneg _).trans v)).trans ?_
  unfold h F
  rw [← div_eq_mul_inv,div_le_iff₀ e.eps_pos]
  have a:(1:ℝ)≤e.s⁻¹^30:=one_le_pow₀ e.u67invs1
  linarith only [mul_le_mul_of_nonneg_right a e.eps_pos.le,pow_le_of_le_one e.eps_pos.le e.u67eps1 (by decide:(4:ℕ)≠0),e.eps_pos]
 have u:=abs_le.mp (yclose hp i)
 have v':=abs_le.mp b
 rw [abs_le]
 constructor <;> linarith only [u.1,u.2,v'.1,v'.2]
theorem yrad (hp:p∈(T.B k).by' (spec e)):radius p≤T.Ry:=by
 refine (near ?_).2
 intro i
 refine le_trans ?_ T.y_threshold
 change _≤F e
 match i with
 | none =>
  have a:=yhigh hp
  have b:h e/8*δ e≤δ e:=by exact mul_le_of_le_one_left (δ_pos e).le (by unfold h; linarith only [e.u67eps_half (by decide:1≤4)])
  have c:δ e≤1:=by exact pow_le_one₀ e.eps_pos.le e.u67eps1
  have d:1≤F e:=by exact one_le_pow₀ e.u67invs1
  rw [dir_none]
  rw [abs_le]; constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,b,c,d]
 | some i=>exact (yclose hp i).trans (by linarith only [F_pos e])
theorem zcover (hp:p∈(T.B k).bz (spec e) ()):p∈Z.cone:=by
 have hp0: |p none-1| ≤ h e:=by
  have a:=hp none
  rw [Block.wz,ite_eq_left (spec_ok e).axes_none] at a
  change |p none-(1+δ e)| ≤ h e/2 at a
  have b:δ e≤h e/2:=by unfold δ h; linarith only [e.u67ecut (by decide:4<6) (by norm_num:(2:ℝ)≤1000000)]
  rw [abs_le]; constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,b,δ_pos e]
 refine (Sector.cone_rect T.eq).mpr ⟨by unfold h at hp0; linarith only [(abs_le.mp hp0).1,e.u67eps_half (by decide:1≤4)],fun i=> ?_⟩
 have a: |p (some i)-T.c i| ≤ (1-e.s^40)*T.w i/2:=by
  have b:=hp (some i)
  rw [Block.wz,ite_eq_right (by simp [spec])] at b
  change |p (some i)-(T.center k i+(T.c i-T.center k i))| ≤
   (1+t e)*((1-e.s^40)*T.side i)/2 at b
  rw [add_sub_cancel,mul_left_comm] at b
  exact b.trans <| div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (T.side_upper i) (trim40 e).le) zero_le_two
 have b: |(p none-1)*T.c i| ≤ e.s^40*T.w i/4:=by
  rw [abs_mul]
  refine (mul_le_mul hp0 (T.bounded i) (abs_nonneg _) ((abs_nonneg _).trans hp0)).trans ?_
  unfold h
  rw [← div_eq_mul_inv,div_le_iff₀ e.eps_pos]
  have a:=mul_le_mul_of_nonneg_left (T.range i).1 (pow_pos e.s_pos 40).le
  have u:=e.u67ssmall_mul (by decide:40<1000000) (by norm_num:(4:ℝ)≤1000000)
  linarith only [mul_le_mul_of_nonneg_right a e.eps_pos.le,mul_le_mul_of_nonneg_right u (sq_nonneg e.eps),e.u67epspow (by decide:3≤4)]
 have c:(1-p none)*T.w i≤e.s^40/2*T.w i:=by
  apply mul_le_mul_of_nonneg_right _ (T.w_pos i).le
  exact (show 1-p none≤h e by linarith only [(abs_le.mp hp0).1]).trans (by unfold h; linarith only [e.u67ssmall_mul (by decide:40<1000000) (by norm_num:(2:ℝ)≤1000000),pow_le_of_le_one e.eps_pos.le e.u67eps1 (by decide:(4:ℕ)≠0)])
 rw [abs_le] at a b ⊢
 constructor <;> linarith only [a.1,a.2,b.1,b.2,c]
end Target
end Huge
end Apex
end
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
variable {z:FQ.Input}
open ScaleSeq
abbrev compileScale:=EjS 5
abbrev activateScale:=EjS 8
abbrev feeScale:=EjS 10
abbrev payScale:=EjS 14
abbrev synchScale:=EjS 17
abbrev menuScale:=SlackS 550000000
abbrev Big:=HFin (EjN 12)
class Regime (z:FQ.Input):Prop where
 high:EjS 50≤z.G
 discount:Ej 15≤z.l
 lip_bound:(EjS 16).Mod z.L
 roll:hcard z.Ω=EjN 30
 age:(pinGrow 2 ((SlackN 680000000:(NSA.fixed ℝ))) z.A)
abbrev RollWidth:=Ejbits 30
instance big_small [Regime z]:z.G.Small Big:=
 Scale.small_hFin (by
  have e:EjS 12<EjS 50:=fun k=>Ej_gap (show 12<50 by decide)
   (Grow.change (Grow.change (EjS_cmp 50).2 k) (EjS_cmp 12).1)
  exact Scale.Mod.mono (show (EjS 12).Mod (Ej 12) from (EjS_cmp 12).2)
    (e.le.trans (Regime.high (z:=z))))
variable {m:Mill z}
def Bare (V:m.C.Obj):Prop:=
 m.ht V.num=0∧m.ht V.den=0
def Clean {X Y:m.C.Obj} (f:(HX.Hom (X) (Y))):Prop:=
 m.ht f.graph.zone=0
def Pigment (r:Pool z) {B:z.Reg} (U:m.C.Zone B):Prop:=
 ∃ d:r.Paint B,d.read m=U
def Plain (r:Pool z) (X:m.C.Obj):Prop:=
 Pigment r X.num∧Pigment r X.den
def charge (m:Mill z) {V:m.C.Obj} (U:V.Sub):z.G.R:=
 m.ht U.zone
theorem legal_charge:Legal (@charge z m):=by unfold charge;exact fun I=>pF fun J r x a=>pF fun J_1 r x_1 a=>pA (pA (QGauge.legal_ht m.toQGauge J_1) (pA (Obj.legal_wire J_1) (pA
  (Plot.asLegal ‹Plot x› J_1) (pA (lI r J_1) (plot_id J_1))))) (pA (pA (Obj.Sub.legal_zone J_1) (pA (Plot.asLegal ‹Plot x› J_1) (pA
 (lI r J_1) (plot_id J_1)))) ‹Plot x_1›)
section
variable {V Z:m.C.Obj} {K I:NSA.Obj.{0}} [z.G.Small K] [z.G.Small I]
def tubePow (t:(HX.Hom (Z) (V.pow K))):(HX.Hom (Z.pow I) ((V.pow I).pow K)):=
 (V.powSwap K I).hom.comp (t.pow I)
def probe (t:(HX.Hom (Z) (V.pow K))) (Y:(V.pow I).Sub):(Z.pow I).Sub:=
 (tubePow t).preimage (Y.pow K)
theorem legal_tubePow:Legal (@tubePow z m):=by
 refine lF fun J0 V hV=>?_
 refine pF fun J1 r1 U hU=>?_
 refine pF fun J2 r2 K hK=>?_
 refine pF fun J3 r3 I hI=>?_
 refine pF fun J4 r4 k hk=>?_
 refine pF fun J5 r5 i hi=>?_
 refine pF fun J6 r6 f hf=>?_
 have pV:=((((((hV.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)
 have pU:=(((((hU.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)
 have pK:=((((hK.reindex r3).reindex r4).reindex r5).reindex r6)
 have pI:=(((hI.reindex r4).reindex r5).reindex r6)
 have pk:=((hk.reindex r5).reindex r6)
 have pi:=(hi.reindex r6)
 have a:=((HX.Obj.legal_pow.map pV).app pK).app pk
 have b:=((HX.Obj.legal_pow.map pV).app pI).app pi
 have c:=((HX.Obj.legal_pow.map a).app pI).app pi
 have d:=((HX.Obj.legal_pow.map b).app pK).app pk
 have e:=((HX.Obj.legal_pow.map pU).app pI).app pi
 have s:=((((HX.Obj.legal_powSwap.map pV).app pK).app pI).app pk).app pi
 have t:=((((Hom.legal_pow.map pU).app a).app hf).app pI).app pi
 exact ((((Hom.legal_comp.map e).app c).app d).app (((HX.Obj.Iso.legal_hom.map c).app d).app s)).app t
theorem legal_probe:Legal (@probe z m):=by
 refine lF fun J0 V hV=>?_
 refine pF fun J1 r1 U hU=>?_
 refine pF fun J2 r2 K hK=>?_
 refine pF fun J3 r3 I hI=>?_
 refine pF fun J4 r4 k hk=>?_
 refine pF fun J5 r5 i hi=>?_
 refine pF fun J6 r6 f hf=>?_
 refine pF fun J7 r7 W hW=>?_
 have pV:=(((((((hV.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
 have pU:=((((((hU.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
 have pK:=(((((hK.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
 have pI:=((((hI.reindex r4).reindex r5).reindex r6).reindex r7)
 have pk:=(((hk.reindex r5).reindex r6).reindex r7)
 have pi:=((hi.reindex r6).reindex r7)
 have pf:=(hf.reindex r7)
 have b:=((HX.Obj.legal_pow.map pV).app pI).app pi
 have d:=((HX.Obj.legal_pow.map b).app pK).app pk
 have e:=((HX.Obj.legal_pow.map pU).app pI).app pi
 have a:=(((HX.Obj.Sub.legal_pow.map b).app hW).app pK).app pk
 have g:=((((((legal_tubePow.map pV).app pU).app pK).app pI).app pk).app pi).app pf
 exact (((Hom.legal_preimage.map e).app d).app g).app a
def fee (t:(HX.Hom (Z) (V.pow K))) (rate:z.G.R) (Y:(V.pow I).Sub):z.G.R:=
 charge m (probe (I:=I) t ⊥)-charge m (probe t Y)-rate*Y.dim
theorem legal_fee:Legal (@fee z m):=by
 refine lF fun J0 V hV=>?_
 refine pF fun J1 r1 U hU=>?_
 refine pF fun J2 r2 K hK=>?_
 refine pF fun J3 r3 I hI=>?_
 refine pF fun J4 r4 k hk=>?_
 refine pF fun J5 r5 i hi=>?_
 refine pF fun J6 r6 f hf=>?_
 refine pF fun J7 r7 R hR=>?_
 refine pF fun J8 r8 W hW=>?_
 have pV:=((((((((hV.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
 have pU:=(((((((hU.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
 have pK:=((((((hK.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
 have pI:=(((((hI.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
 have pk:=((((hk.reindex r5).reindex r6).reindex r7).reindex r8)
 have pi:=(((hi.reindex r6).reindex r7).reindex r8)
 have pf:=((hf.reindex r7).reindex r8)
 have pR:=(hR.reindex r8)
 have b:=((HX.Obj.legal_pow.map pV).app pI).app pi
 have e:=((HX.Obj.legal_pow.map pU).app pI).app pi
 have g:=((((((legal_probe.map pV).app pU).app pK).app pI).app pk).app pi).app pf
 have q:=legal_charge.map e
 exact (Scale.legal_sub.map ((Scale.legal_sub.map (q.app (g.app (HX.Obj.Sub.legal_bot.map b)))).app
  (q.app (g.app hW)))).app ((Scale.legal_mul.map pR).app ((HX.Obj.Sub.legal_dim.map b).app hW))
end
structure Request (m:Mill z) where
 V:m.C.Obj
 guards:NSA.Obj.{0}
 guardMap:guards→((HX.Hom (V) (V)))
 K:NSA.Obj.{0}
 [small:z.G.Small K]
 tests:NSA.Obj.{0}
 src:tests→m.C.Obj
 tube:∀ j,(HX.Hom (src j) (V.pow K))
 rate:tests→z.G.R
 target:tests→z.G.R
instance cabLaunchInst1016x1:(fun {t:Sort _} (_:t)=>t) (@Request.small):= @Request.small
def spill {V:m.C.Obj} (f:(HX.Hom (V) (V))) (Y:V.Sub):z.G.R:=(f.image Y).leak Y
theorem legal_spill:Legal (@spill z m):=by
 refine lF fun _ _ u=>pF fun _ r _ g=>pF fun _ t _ v=>?_
 have x:=(u.reindex r).reindex t
 exact ((HX.Obj.Sub.legal_leak.map x).app ((((Hom.legal_image.map x).app x).app (g.reindex t)).app v)).app v
namespace Request
variable (a:Request m) {I:NSA.Obj.{0}} [z.G.Small I]
abbrev price (j:a.tests) (Y:(a.V.pow I).Sub):z.G.R:=fee (a.tube j) (a.rate j) Y
def Sync (Y:(a.V.pow I).Sub):Prop:=
 synchScale.Tiny (charge m Y).val ∧
 ∀ j:a.guards,synchScale.Tiny (spill ((a.guardMap j).pow I) Y).val
def Good (f:(HX.Hom (a.V) (a.V))):Prop:=
 Clean f ∧
 (∀ i,f.comp (a.guardMap i)=(a.guardMap i).comp f) ∧
 ∃ g:∀ j,(HX.Hom (a.src j) (a.src j)),Legal g ∧ ∀ j,
  Clean (g j)∧(f.pow a.K).comp (a.tube j)=(a.tube j).comp (g j)
variable [Regime z]
abbrev total:=a.V.pow Big
structure Valid (r:Pool z):Prop where
 bareV:Bare a.V
 dim_mod:compileScale.Mod a.V.dim.val
 dim_visible:¬ compileScale.Tiny a.V.dim.val
 guards_small:(EjS 18).Small a.guards
 columns_small:payScale.Small a.K
 tests_small:menuScale.Small a.tests
 exists_test:Nonempty a.tests
 legal_guard:Legal a.guardMap
 legal_src:Legal a.src
 legal_tube:Legal a.tube
 legal_rate:Legal a.rate
 legal_target:Legal a.target
 target_pos (j):0<a.target j
 target_mod (j):compileScale.Mod (a.target j).val
 target_visible (j):¬ compileScale.Tiny (a.target j).val
 rate_mod (j):payScale.Mod (a.rate j).val
 epi (j):(a.tube j).Surjective
 bare_src (j):Bare (a.src j)
 price_top (j):
  a.price (I:=Big) j ⊤ ≤ (a.target j/1000)*a.total.dim
 price_mono (j) {Y Y':a.total.Sub}:
  a.Sync Y→a.Sync Y'→Y≤Y' →
  (pinLe feeScale.v ((a.price j Y).val) ((a.price j Y').val))
 plain_V:Plain r a.V
 plain_den:∃ d:∀ j,r.Paint (a.src j).wire,
  Legal d ∧ ∀ j,(d j).read m=(a.src j).den
 plain_guard:∃ d:a.guards → r.Paint ((HX.Obj.prod (a.V) (a.V))).wire,
  Legal d ∧ ∀ i,(d i).read m=(a.guardMap i).graph.zone
 plain_tube:∃ d:∀ j,r.Paint ((HX.Obj.prod (a.src j) (a.V.pow a.K))).wire,
  Legal d ∧ ∀ j,(d j).read m=(a.tube j).graph.zone
end Request
end Flux
end
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
namespace Request
open Housing ScaleSeq
variable {m:Mill z} (a:Request m)
set_option synthInstance.maxSize 2048 in
structure Setup where
 e:(NSA.fixed Env)
 S:(zn (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)))
 tolInv:(NSA.fixed ℝ)
 veto:Geo.Veto tolInv e S
 action:Action e S a.V
 good_scalar:∀ s:(zn (zu (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)) S) (λ q=>Housing.Stock.Scalar q.2)),(zw (zu (zu (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)) S) (λ q=>Housing.Stock.Scalar q.2) s) (λ q=>Housing.Scalar q.1.2 q.2))→a.Good (action.scalar s)
 good_gate:∀ g:(zn (zu (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)) S) (λ q=>Housing.Stock.Table q.2)),(zw (zu (zu (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)) S) (λ q=>Housing.Stock.Table q.2) g) (λ q=>Housing.Gate q.1.2 q.2))→a.Good (action.gate g)
 activate:∀ g:(zn (zu (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)) S) (λ q=>Housing.Stock.Table q.2)),(zw (zu (zu (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)) S) (λ q=>Housing.Stock.Table q.2) g) (λ q=>Housing.Gate q.1.2 q.2))→(zw (zu (zu (zu (zu Prog.empty (λ q=>Housing.Env) e) (λ q=>Housing.Stock (Housing.Env.d q.2)) S) (λ q=>ℝ) tolInv) (λ q=>Housing.Stock.Table q.1.2) g) (λ q=>Housing.Ready q.1.1.1.2 q.1.1.2 (q.1.2⁻¹) q.2)) →
  activateScale.Tiny (action.gate g).ker.dim.val
 double:(Hom.id a.V+Hom.id a.V).Injective
variable [Regime z]
def Answer (t:Template m.C):Prop:=
 ∃ (s:a.total.Sector) (u:t.N→s.obj.Sub),
  a.Sync s.lo∧a.Sync s.hi ∧
  (∀ j,a.price j s.hi-a.price j s.lo ≤
   10*a.target j*s.obj.dim) ∧
  1 ≤ s.obj.dim ∧
  Legal u ∧
  (∀ i,a.Sync (s.up (t.emit u i))) ∧
  t.penalty u ≤ s.obj.dim/100
end Request
def Theorem:Prop:=
 (∀ {z:FQ.Input} (m:Mill z) (r:Pool z),r.Prediction m) ∧
 ∀ {z:FQ.Input} [Regime z] {m:Mill z} (r:Pool z)
  (a:Request m),a.Valid r→a.Setup → ∀ t:Template m.C,a.Answer t
end Flux
end
end OAI.NumberTheory.EllipticRank
end
