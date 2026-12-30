import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P115
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P118
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RankCircuits
namespace Square
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth HX ScaleSeq RankCircuits.HX.Obj
lemma Span.qe8 {z:Plates true} [Rooted z] (b:Span z):
  b.amount<=z.unit:=by
 rw [Span.amount]
 refine (dcj _ (z.mass_nonneg _)).trans ?_
 refine le_trans (Sub.dim_mono le_top) ?_
 rw[Sub.dim_top,z.dim_V_mass (show z.Width 1 from ⟨XZ,z.d.mod_one⟩),dc7,XU]
lemma CW (z:Plates true) [Rooted z]:Grow z.G.v (Ej 12) 1:=by
 rw [Rooted.mid (z:=z)]
 have e:=(Ej_gap (i:=12) (j:=17) (by decide)).lt_of_mod
   (J6 _) (zero_le_two.trans (dcC 17))
 exact(M4 (zero_le_two.trans (dcC 12)) e.le).trans (HQ 17).2
lemma Zl (i:ℕ):Grow (Ej 12) (Slack i) 1:=by
 have l:=(Slack_growth i).2.2.1
 rw [Slack_zero,← Ej_zero] at l
 exact(M4 (C8 i).le (l.trans (dd9 12).1)).trans (J6 _)
lemma Yl {z:Plates true} [Rooted z] {c:Quote} (h:z.Client c):
  AlmostEq (Ej 12) c.floor (z.G.res c.floor).val/\Grow (Ej 12) c.floor 1:=by
 have t:=(Rooted.mesh (z:=z)).law.floor h
 have m:Grow (Ej 12) c.floor 1:=(M4 t.1 t.2).trans (Zl _)
 exact⟨(A1 (G:=z.G) (m.change (CW z))).shrink (CW z),m⟩
set_option maxHeartbeats 510000 in
lemma Watered.qD9 {z:Plates true} [z.G.Small Quota] (w:Watered z):GainLaw z:=by
 have:=w.rooted
 intro b c f hc _
 have m:=(Rooted.mesh (z:=z)).law
 have hy:=(m.width Rooted.roomy hc).2
 have h:=b.qGd hc.1 hy f
 have g:z.G.res c.floor*_<=_:=b.qGe hc.1 hy
 have r:0<=z.rate:=z.Q.δ_nonneg
 unfold Span.gain
 rcases le_total (z.G.res c.floor*b.amount) (z.height (b.guard c.s c.y).zone) with t|t
 · have k:=Scale.R.val_le.mpr (sub_nonneg.mpr (t.trans h))
   rw [T1] at k
   exact W5 k
 have u:0<=z.height (b.guard c.s c.y).zone:=z.Q.ht_nonneg _
 rw [AV,FU] at g
 have mf:=Yl (z:=z) hc
 have m₁:=mf.1.grow mf.2
 have m₂:Grow (Ej 12) z.unit.val 1:=by
   rw [w.unit]
   exact ((A1 (G:=z.G) (CW z)).shrink (CW z)).grow (J6 _)
 have a₀:=Scale.R.val_le.mpr b.qfa
 have u₀:=Scale.R.val_le.mpr u
 rw [T1] at a₀ u₀
 have ma:=m₂.boundedBy a₀ (Scale.R.val_le.mpr b.qe8)
 have ts:=Scale.R.val_le.mpr t
 rw [T2] at ts
 have mb:=(m₁.mulOne ma).boundedBy u₀ ts
 have tiny:=w.rebate.mul_bounded mb
 have le:=Scale.R.val_le.mpr g
 have j:=Scale.R.val_le.mpr h
 simp only [dbX,T2,da7] at le j ⊢
 exact AlmostLE.balance (x:=z.rate.val*(z.height (b.guard c.s c.y).zone).val)
   (y:=0) (AlmostEq.le (show AlmostEq (Ej 12) _ 0 by
    unfold AlmostEq
    rw [sub_zero]
    exact tiny)) (by linarith only[le,j])
end
section
open NSA Growth HX
section
open ScaleSeq RankCircuits.HX.Obj
section
variable{G:TD}{κ:Sig G}{C:HX G κ}{I:SB.{0}}[G.Small I]{X Y Z:C.Obj}
def fR (X:C.Obj) (i:I) :=
 Hom.id ((HX.Obj.pi (λ _:I=>X))) + -((Hom.single _ i).comp (Hom.eval _ i))
def TV (X Y:C.Obj) (i:I):
  (WD (((HX.Obj.prod (((HX.Obj.pi (λ _:I=>X)))) Y))) (((HX.Obj.prod (((HX.Obj.pi (λ _:I=>X)))) Y)))) :=
 ((fR X i).comp (Hom.fst ..)).pair (Hom.snd ..)
def zhb (X Y:C.Obj) (i:I):Spell (TV X Y i) :=
 let s:Spell (fR X i) := .add (.id _) (.neg (.comp (.single _ i (T4 λ _ _ _=>C4 X _)) (.eval _ i)))
 .pair (.comp s (.fst ..)) (.snd ..)
lemma qZ2 {i:I} {f g:I->((WD X Z))}
  (lf:LD f) (lg:LD g) (h:f i=0) (e:∀ j,i≠j -> g j=f j)
  (v:(WD Y Z)):
  ((-(Hom.copi g)).copair v).comp (TV _ _ i) =
    (-(Hom.copi f)).copair v:=by
 have d:(Hom.copi g).comp (fR X i)=Hom.copi f:=by
  have lx:LD (λ _:I=>X):=T4 λ _ _ _=>C4 X _
  refine Hom.pi_left_ext (A:=λ _:I=>X) ?_ lx
  intro j
  apply Hom.ext;intro x
  by_cases hj:i=j
  · subst j
    simp (disch:=assumption) [fR,h]
  · simp (disch:=assumption) [fR,e _ hj]
 apply Hom.ext;intro x
 rw [← d]
 simp[TV]
end
lemma Params.zpA (z:Params) (f:z.Cart) (i A):z.replace f i A i=A:=by
 (refine(askAt (ad (ad (ad (ad (ad (ad start z.k) z.L) (EjN 14)) f) i) A) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,f⟩,i⟩,A⟩);simp
namespace Plates
variable(z:Plates true)[z.G.Small Quota]
private lemma Mm (c:Quote) (f:z.Cart):
  LD (λi:Quota=>(z.br c.s (f i)).comp (z.ev c.s c.x)):=by
 exact T4 λJ _ a=>(((((Hom.legal_comp J).app (C4 (z.V c.x) J)).app
  (C4 (z.X c.s) J)).app (C4 (z.X c.s) J)).app
  (((z.legal_br J).app (C4 c.s J)).app ((G4 f J).app a))).app
  (C4 (z.ev c.s c.x) J)
lemma qxg (c:Quote) (f:z.Cart) (i:Quota):
  (z.N7 c f).comp
   (((Hom.single _ i).comp (Hom.fst ..)).pair (Hom.snd ..)) =
   z.row c.s c.x c.y (f i):=by
 apply Hom.ext;intro x
 have lx:LD (λ _:Quota=>z.V c.x):=T4 λ _ _ _=>C4 (z.V c.x) _
 have lf:=Mm z c f
 simp(disch:=assumption) [row,toll,N7,emitCols]
lemma qxh [Rooted z] {c:Quote} (hs:z.Live c.s)
   {f:z.Cart} {i:Quota} (h:f i=0) (A):
   (z.N7 c (z.replace f i A)).comp (TV _ _ i)=z.N7 c f:=by
 apply qZ2 (Mm z c f) (Mm z c (z.replace f i A))
 · rw [h,z.br_zero hs]
   apply Hom.ext;intro x;simp
 · intro j hj
   rw[show z.replace f i A j=f j by unfold Params.replace;revert hj;(refine(askAt (ad (ad (ad (ad (ad (ad (ad start (EjN 14)) i) j) z.toParams.k) z.toParams.L) f) A) _).use ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,i⟩,j⟩,cap3⟩,cap4⟩,f⟩,A⟩);simp +contextual [Ne.symm]]
end Plates
namespace Span
variable{z:Plates true}(b:Span z)
def kO (c:Quote) (A:z.branch) :=
 (z.row c.s c.x c.y A).preimage (z.restrict b.L c.s.mu) ⊓
  (z.restrict b.U c.x).prod (z.restrict b.U c.y)
variable[Rooted z][z.G.Small Quota]
lemma qHv {c:Quote} (hs:z.Live c.s) (hx:z.Width c.x) (hy:z.Wide c.y)
  {f:z.Cart} {i:Quota} (h:f i=0) {A} (a:z.CheapB A):
  z.height (b.kO c A).zone ≤
   z.costCart c f b.L - z.costCart c f b.U +
   (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥):=by
 refine le_trans ?_ (z.qps (zhb _ _ _) (z.qxh hs h A)
  (z.yT _ _ hs hy) (L:=z.restrict b.L _) (U:=z.restrict b.U _)
   _ (z.zqe bot_le _))
 have k:=z.qxg c (z.replace f i A) i
 rw [z.zpA] at k
 have r:=z.uH (.pair (.comp (.single _ i (T4 λ _ _ _=>C4 (z.V c.x) _)) (.fst ..)) (.snd ..)) k
  (z.zqe b.le _) (b.syncU.row hs hx hy a)
 have d:z.height ((z.restrict b.U c.x).prod (z.restrict b.U c.y)).zone=0 :=
  (z.Q.ht_prod _ _).trans ((congrArg₂ _ (b.syncU.iJ _) (b.syncU.iJ _)).trans
   (add_zero _))
 rw [d,sub_zero] at r
 exact r
set_option maxHeartbeats 1100000 in
lemma qHw {c:Quote} (hc:z.Client c) (pos:0<b.amount)
  (big:(Grow (Ej 12) 1 b.amount.val)) (paid:b.Paid c) {A} (a:z.Buys c A)
  {v:z.G.R} (h:v<=z.height (b.kO c A).zone):
  (AlmostLE (Slack 600000000) ((v/b.amount).val) (z.limit c)):=by
 obtain ⟨f,⟨_,i,e,k⟩,p⟩:=paid
 have m:=(Rooted.mesh (z:=z)).law
 obtain ⟨x,y⟩:=m.width Rooted.roomy hc
 have g:=h.trans (b.qHv hc.1 x.width y e (m.cheap Rooted.roomy hc a))
 have u:v/b.amount<=b.gain c f/b.amount+z.G.res c.floor +
   (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥)/b.amount:=by
  rw [gain,sub_div,mul_div_cancel_right₀ _ pos.ne',sub_add_cancel, <- add_div]
  exact LY g pos.le
 have v:c.floor+50*z.target c<=z.limit c:=by
  unfold Quote.floor Params.target Params.limit
  rw [sub_mul]
  linarith only [TZ (zero_le_one.trans z.bound_K0.1) c.s.self_pos.le,TZ c.s.mu_pos.le c.s.nu_pos.le]
 have pos₀:=Scale.R.val_le.mpr pos.le
 rw [T1] at pos₀
 have excess:=(k A a).mul_right_nonneg
  (inv_nonneg.mpr pos₀) (Grow.invBound big)
 have floor:=(Yl (z:=z) hc).1.symm.le
 have small:=(floor.add excess).shrink (Zl 600000000)
 have t:=Scale.R.val_le.mpr u
 simp only [dbX,da7,E3] at t p ⊢
 simp only [JJ,sub_mul] at t p ⊢
 exact AlmostLE.absorb p small (by linarith only[t,v])
end Span
end
open HX.Obj
section
variable{G:TD}{κ:Sig G}{C:HX G κ}{o:Obs G}{X Y Z X' Y' Z':C.Obj}{r:Trace X X'}{s:Trace Y Y'}{t:Trace Z Z'}{L U:X.Sub}{K V:Y.Sub}{f:(WD X Y)}{f':(WD X' Y')}
lemma Sends.zhQ (h:Sends r s f f') (hs:Frames s K V):
   f'.ker=r.down (f.preimage K):=by
 apply Sub.ext;intro x'
 rw [Hom.mem_ker,mem_down]
 constructor
 · intro k
   obtain ⟨x,m⟩:=h.source.lift x'
   exact ⟨_,Hom.mem_preimage.mpr ((hs.lower_iff (h.sends m)).mpr k),m⟩
 · rintro ⟨_,a,m⟩
   exact(hs.lower_iff (h.sends m)).mp (Hom.mem_preimage.mp a)
end
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
lemma value {c:Quote} (hs:b.paper.Live c.s) (hx:b.paper.Wide c.x) (hy:b.paper.Wide c.y)
  {A} (a:b.paper.CheapB A):
  z.height (b.paper.MM c.s c.x c.y A)<=z.height (b.kO c A).zone:=by
 erw [← b.paper.zsh,(b.zwT hs hx hy a).zhQ (b.fx (b.slim hs.mu)),
  ((b.ax (b.slim hx.width)).prod (b.ax (b.slim hy.width))).down_zone,inf_comm]
 change z.height ((b.kO c A).zone⊔b.L.prod b.L)<=_
 have i:=z.Q.ht_whereIn_plain (b.kO c A).zone (Knobs.id _) (b.L.prod b.L)
 have d:z.Q.ht b.L=0:=b.syncL.ht
 rw [Zone.image_knob_id,z.Q.ht_prod,d,add_zero,add_zero] at i
 exact le_trans (JU (z.Q.ht_nonneg _)) i
lemma sale [z.G.Small Quota] {q} (m:b.Mint q):MeshSale b.paper q:=by
 intro j c hx hy A a
 have d:b.paper.Client c:=m.quoted j
 exact b.qHw (m.quoted j) m.pos m.big (m.paid j) a (b.value d.1 hx hy (a.cheap d hy))
end Span
end
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth HX ScaleSeq
namespace Params
def kZ (z:Params) (s:Slot) (x y:(ND ℝ)) (A:z.branch) :=
 A=0 \/ ∃ B,A=z.booked B/\z.Dyad s/\z.OkB B ∧
  ((AlmostLE z.sharp.v (x+z.htB B+z.logSize z.bookingNum) y))
private lemma qkQ {x y u v a g:(ND ℝ)}
  (hu: |u-x| <= quoteMesh⁻¹)
  (hv: |v - (y+8*quoteMesh⁻¹)| <= quoteMesh⁻¹)
  (h:(AlmostLE ((EjS 54).v) (x+a+g) y)):
  u+a+g+(Ej 0)⁻¹<=v:=by
 obtain ⟨_,i⟩:=abs_le.mp hu
 obtain ⟨j,_⟩:=abs_le.mp hv
 have high:quoteMesh<=Ej 0:=by
  rw [Ej_zero,← Slack_zero]
  exact (Slack_growth 590000000).2.2.1
 have pos:=C8 590000000
 have m:=inv_anti₀ pos high
 have k:x+a+g-y<=quoteMesh⁻¹:=by
  have im:(EjS 54).Mod quoteMesh :=
   (show (EjS 54).Mod (Ej 54) from (HQ _).2).of_between pos.le
    (high.trans (dd9 54).1)
  have v:=(Much.mul_bounded h im).lt_bound daS
  refine le_trans (KJ _ 0) ?_
  rw [← one_div,le_div_iff₀ pos]
  exact v.le
 linarith only[i,j,k,m,show 0<=quoteMesh⁻¹ by (linarith)]
variable{z:Params}{q:QuoteSheet}{s:Slot}{x y:(ND ℝ)}{A:z.branch}
private lemma wide_near (hx:z.Wide x) (w:z.floorWide<=y) (h:(AlmostEq z.G.v x y)):
  z.Wide y :=
 ⟨⟨((zero_lt_one.trans z.gaps_floorWide.1).le.trans w),
  AlmostEq.grow (Scale.Tiny.mono h (by letI:PrismAPI:=prismAPI;exact z.dLeG)) hx.1.2⟩,w⟩
lemma Net.fills (n:z.Net q)
   (G:z.G=SlackS 600000000) (sharp:z.sharp=EjS 54) (r:z.roomy=false)
   (hs:z.Live s) (hx:z.Wide x) (hy:z.Wide y)
   (m:(Grow z.G.v 1 s.mu))
   (h:z.kZ s x y A):
   ∃ j,let c:Quote:=q.ask j
     z.Peer s c.s/\((AlmostEq z.G.v x c.x))/\((AlmostEq z.G.v y c.y)) ∧
     z.Wide c.x/\z.Wide c.y/\z.Buys c A:=by
 have gm:Much z.G.v 1 quoteMesh:=by
   rw [G]
   exact (Slack_gap (i:=590000000) (j:=600000000) (by decide)).shrink (KW _).1
 have tiny:z.G.Tiny quoteMesh⁻¹:=gm.invTiny
 have pq:=C8 590000000
 have mp:=(inv_pos.mpr pq).le
 have m8:z.G.Mod (8:Hy ℝ):=by convert (B35.twoMod z.G).pow 3 using 1;norm_num
 have dust:z.G.Tiny (8*quoteMesh⁻¹):=by rw [WU];exact tiny.mul_mod m8
 have zjY {v w:Hy ℝ} (g: |v-w| <= quoteMesh⁻¹):AlmostEq z.G.v w v :=
   dcp (Grow.trans_much (ddf (g.trans (le_abs_self _))) tiny)
 have d:=HY Scale.v (z.d_small r)
 have k:z.Client (Quote.mk s x (y+8*quoteMesh⁻¹)):=by
   rw [Client,Quote.zs1,Quote.x_mk,Quote.y_mk]
   have hi:s.mu⁻¹<=quoteMesh:=(B35.far (g:=z.G) m.invBound gm pq).le
   have m0:=inv_anti₀ (inv_pos.mpr s.mu_pos) hi
   rw [inv_inv] at m0
   have b:Much z.d.v 1 z.ledge:=by rw [z.d_small r];exact z.qNn.2.2.1
   have p:=zero_lt_one.trans z.qNn.1
   refine ⟨hs,m0,hx.2,(B35.far hx.width.2 b p).le,?_,?_⟩
   · exact hy.2.trans (YZ (TZ (by norm_num) mp))
   · exact (B35.far (hy.width.2.add (dust.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)).mod) b p).le
 obtain ⟨j,j'⟩:=n.2 _ k
 refine ⟨j, ?_⟩
 generalize hc:q.ask j=c at j' ⊢
 have lc:=hc ▸ n.1 j
 clear hc
 simp only [Quote.zs1,Quote.x_mk,Quote.y_mk] at j'
 obtain ⟨a,b,t,u,v,dy⟩:=j'
 have i:(AlmostEq z.G.v x (Quote.x c)):=zjY u
 have l:(AlmostEq z.G.v y (Quote.y c)):=by
   refine AlmostEq.trans ?_ (zjY v)
   apply dcp
   unfold AlmostEq
   rw [ddc];exact dust
 obtain ⟨ls,_,wx,_,wy,_⟩:=lc
 refine ⟨⟨hs,ls,m,zjY a,zjY b,zjY t⟩,
   i,l,wide_near hx wx i,wide_near hy wy l,?_⟩
 rcases h with h | ⟨B,o,f,k,h⟩
 · exact Or.inl h
 rw [sharp] at h
 exact Or.inr ⟨B,o,dy f,k,qkQ u v h⟩
end Params
namespace Plates
variable(z:Plates true)[Pages z]
private lemma qWM {s} (hs:z.Live s) (tiny:(Much z.G.v s.mu 1)) (x y A):
  z.height (z.MM s x y A)=0:=by
 have e:(⊤ : (z.X s).Sub) = ⊥ := by
  rw [← Obj.Sub.dim_eq_zero,Obj.Sub.dim_top,z.dim_X_mass hs,
   show z.G.res s.mu=0 by apply Scale.res_eq;change z.G.Tiny (s.mu-0);rwa [sub_zero],mul_zero]
 have k (a:(z.X s).El ⊤):a=0:=by
  rw [← Obj.Sub.mem_bot, <- e]
  exact Obj.Sub.mem_top
 have h:z.MM s x y A=(z.v x).prod (z.v y):=by
  apply Zone.ext;intro a
  rw [z.qVJ,Zone.mem_prod]
  constructor
  · rintro ⟨h,g,_⟩;exact ⟨h,g⟩
  · rintro ⟨h,g⟩;exact ⟨h,g,(k _).trans (k _).symm⟩
 rw [h,Chassis.height,z.Q.ht_prod]
 change z.height (z.v x)+z.height (z.v y)=_
 rw[z.ht_v,z.ht_v,zero_add]
variable (G:z.G=SlackS 600000000) (sharp:z.sharp=EjS 54)
 (r:z.roomy=false) (unit:z.unit=1)
include G sharp r unit
private lemma zOw {s x y A} {q} (n:z.Net q) (sale:MeshSale z q)
   (hs:z.Live s) (hx:z.Wide x) (hy:z.Wide y)
   (h:z.kZ s x y A):
   z.height (z.MM s x y A)<=z.G.res (y*s.nu+z.K0*s.self):=by
 by_cases m:(Grow z.G.v 1 s.mu)
 swap
 · rw [z.qWM hs m x y A]
   exact Scale.res_weak_pos _ (NV
    (TZ hy.width.1 s.nu_pos.le)
    (TZ (zero_le_one.trans z.bound_K0.1) s.self_pos.le))
 obtain ⟨j,p,xx,yy,wx,wy,b⟩:=n.fills G sharp r hs hx hy m h
 let c:Quote:=q.ask j
 change z.Peer s c.s at p
 change (AlmostEq z.G.v x c.x) at xx
 change (AlmostEq z.G.v y c.y) at yy
 have cheap:=b.cheap (n.1 j) wy
 rw [z.qbJ hs hx.1 wx.1 hy.1 wy.1 xx yy,z.qbG p wx.1 wy.1 cheap]
 have gap:=sale j wx wy A b
 rw [unit,div_one] at gap
 have v:=hy.width.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have nu:=(z.nu29 hs).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have mk:z.G.Mod z.K0:=z.bound_K0.2.change (B35.twoMod _)
 have t:=(z.t29 hs).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have sm:z.G.Mod s.self:=by
   refine C1 ?_ s.self_pos.le s.self_bounds.2
   rw [JJ]
   exact t.mul ((t.mul (B35.twoMod _)).mul (hs.mod.2.1.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)))
 have same:AlmostEq z.G.v (y*s.nu+z.K0*s.self) (z.limit c) :=
   (yy.mul p.nu v nu).add (p.self.mul_left mk)
 change z.height (z.MM c.s c.x c.y A)<=_
 change AlmostLE (Slack 600000000) (z.height (z.MM c.s c.x c.y A)).val (z.limit c) at gap
 have small:Grow (Slack 600000000) z.G.v 1:=by rw [G];exact (KW _).1
 exact Scale.R.le_iff.mpr ((gap.shrink small).trans
   (same.symm.trans (A1 ((v.mul nu).add (mk.mul sm)))).le)
lemma upgrade:Upgrade z:=by
 intro q n sale
 constructor
 · intro s x hs hx
   rw [← z.qIx hs x]
   exact z.zOw G sharp r unit n sale hs hx hx (.inl rfl)
 · intro s x y A hs hx hy d a k
   exact z.zOw G sharp r unit n sale hs hx hy (.inr ⟨A,rfl,d,a,k⟩)
end Plates
end
open NSA Growth HX ScaleSeq
variable(z:Plates true)[Rooted z]
def roll:Rolling z where
 printing:=Span.printing
 pages b:=show Pages b.paper from ⟨⟩
 total:=Span.total
 grid:=Span.grid
 strut _ _ _:=rfl
lemma zrl:(roll z).Sound where
 bounded h:=Span.bounded _ _ h
 cuts h:=Span.cuts _ _ h
 price _ m:=Span.sale _ m
lemma zrm:(roll z).SoundScan:=by
 intro b
 obtain ⟨c,d,e,i⟩:=b.fill
 refine ⟨c,d,e,?_⟩
 intro s hs _ p hp I _ t A lt la h f _
 exact (CZ (CZ (b.current hs hp lt la h f) (c.current hs hp lt la h f))
  (d.current hs hp lt la h f)).trans (i _)
end RankCircuits.Square
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Testable-> ZF
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Player
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth ScaleSeq HX Lab HX.Obj Tally Dither
namespace Stock
variable{G:Scale}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}{V:C.Obj}
variable{T:SB.{0}}[HFinite T][ZF T][Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
variable(hi:Bool)(U W:(room T pos).Ray)
open Notch
omit [Deep G] in
private lemma triangle(A B C:E.Cut):A.gap C<=A.gap B+B.gap C:=by
 unfold Cut.gap;(linarith only[Cut.triangle A B C,Cut.triangle C B A])
lemma follows(s p)(fix:(RankCircuits.XTR.Lab.Ray.Near (Q3 G) ((z.X full).pull p) (z.X full)))(e:(RankCircuits.XTR.Lab.Ray.Near (Q3 G) (U.pull p) W)):
  z.tray.Follows (peak G) (repeatOn p) (z.tune U s) (z.tune W s):=by
 intro i
 let a:=(z.tray.up ((z.tune U s).cut i)).pull (repeatOn p)
 let b:=(z.tune (U.pull p) s).cut i
 let c:=(z.tune W s).cut i
 change (Much _ (a.gap (z.tray.up c)) _)
 have h:(Much (peak G) (a.gap (z.tray.up b)) z.tray.share):=z.qCw U s p fix i
 have g:(Much (peak G) (b.gap c) 1):=
  Cut.gap_wall.mpr ((z.zKm s (e.mono (KE G (by decide:509100000<=509999900)))).high
    (z.ZQ ..).integral (z.ZQ ..).integral i)
 have u:(z.tray.up b).gap (z.tray.up c)=z.tray.share*b.gap c:=by
  rw[Cut.gap,Tray.leak_up,Tray.leak_up,<-MV];rfl
 have k:Much (peak G) ((z.tray.up b).gap (z.tray.up c)) z.tray.share:=by
  rw[u,WU];simpa only[dbr] using g.mul_cancel_right z.tray.share_pos.ne'
 exact(h.add k).of_bound (Cut.gap_nonneg _ _) (triangle a (z.tray.up b) (z.tray.up c))
end RankCircuits.XTR.Player.Stock
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Testable-> ZF
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.Scale-> sC,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Tropic RankCircuits.Tropic.Steps
section
open RankCircuits.NSA.Pin21
namespace RFS.Init.Setup
open RankCircuits RankCircuits.Square NSA Classical IPred
variable(u:Setup)
def shade(p:IPred u.h.I):u.params.mat:=
 u.params.k.panelMask (by refine(im (ad (ad (ad pS u.h.1) u.d.5) p) _).pick ?_;exact(λρ i=>ρ.2 (i.1)))
def pane(i:u.h.I):u.params.mat:=
 u.shade (by refine(im (ad (ad pS u.h.1) i) _).pick ?_;exact(λρ j=>j=ρ.2))
lemma zxh:u.shade fullP=1:=by
 (refine(askAt (ad (ad pS u.h.I) u.d.S) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);ext;simp[Matrix.diagonal_apply,Matrix.one_apply]
lemma zxg:u.shade emptyP=0:=by
 (refine(askAt (ad (ad pS u.h.I) u.d.S) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);ext;simp[Matrix.diagonal_apply]
set_option maxHeartbeats 500000 in
lemma zxo{p:IPred u.h.I}{i:u.h.I}(hi:i∉p):
  u.shade (plus i p)=u.pane i+u.shade p:=by
 (revert hi;refine(askSt (aB (aB (aB (aB pS u.h.I) p) i) u.d.S) _).use ?_;rintro⟨⟨⟨⟨_,cap0⟩,p⟩,i⟩,cap4⟩ hi)
 change ¬ p i at hi
 ext ⟨j,a⟩ b
 by_cases e:j=i <;> simp[Matrix.diagonal_apply,e,hi]
lemma zcW(i:u.h.I):u.pane i*u.pane i=u.pane i:=by
 (refine(inspectHeld (hold (ad (ad (ad pS u.h.I) u.d.S) i) u.params.finite.out) _).use ?_;rintro⟨⟨⟨⟨_,I⟩,U⟩,i⟩,ft⟩;letI:=ft;letI:=Fintype.ofFinite (I×U))
 ext a b
 simp[Matrix.diagonal_apply]
 grind
lemma zcP{i j:u.h.I}(h:i≠j):u.pane i*u.pane j=0:=by
 (revert h;refine(inspectHeld (hold (ad (ad (ad (ad pS u.h.I) i) j) u.d.S) u.params.finite.out) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,i⟩,j⟩,U⟩,ft⟩ h;letI:=ft;letI:=Fintype.ofFinite (I×U))
 ext ⟨a,x⟩ b
 by_cases e:a=i <;> simp[Matrix.diagonal_apply,e]
 grind
def qRE(p:HPerm u.h.I):HPerm u.params.L:=
 (by refine(im (ad (ad (ad pS u.h.1) u.d.5) p) _).pick ?_;exact(λρ=>Equiv.prodCongr ρ.2 (Equiv.refl ρ.1.2)))
def swing(p:HPerm u.h.I):u.params.mat:=
 u.params.k.pm (u.qRE p)
def yD(i j:u.h.I):u.params.mat:=
 u.swing (by refine(im (ad (ad (ad pS u.h.1) i) j) _).pick ?_;exact(λρ=>Equiv.swap ρ.1.2 ρ.2))
lemma zwg(g:Gate):
  u.send (Op.gate g)=u.swing (u.h.move (std g)):=by
 rw[u.zwe]
 (refine(askAt (ad (ad (ad pS u.h.I) u.d.S) u.h.move) _).use ?_;rintro⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩)
 ext ⟨i,a⟩ ⟨j,b⟩
 simp
lemma zFG(p:HPerm u.h.I)(i:u.h.I):
  u.swing p*u.pane i=u.pane (p i)*u.swing p:=by
 (refine(inspectHeld (hold (ad (ad (ad (ad pS u.h.I) u.d.S) p) i) u.params.finite.out) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,U⟩,p⟩,i⟩,ft⟩;letI:=ft;letI:=Fintype.ofFinite (I×U))
 ext ⟨a,x⟩ ⟨b,y⟩
 by_cases e:a=p b <;> simp[e]
 split_ifs <;> rfl
lemma zFv(i j:u.h.I):u.yD i j*u.yD i j=1:=by
 unfold yD swing
 rw[<-NF.pm_mul]
 convert u.params.k.pm_one (I:=u.params.L) using 2
 (refine(askAt (ad (ad (ad (ad pS u.h.I) u.d.S) i) j) _).use ?_;rintro⟨⟨⟨⟨_,cap0⟩,cap1⟩,i⟩,j⟩)
 ext;all_goals simp
lemma zFt(i j:u.h.I):
  u.yD i j*u.pane i=u.pane j*u.yD i j:=by
 let p:HPerm u.h.I:=(by refine(im (ad (ad (ad pS u.h.1) i) j) _).pick ?_;exact(λρ=>Equiv.swap ρ.1.2 ρ.2))
 have e:p i=j:=by unfold p;(refine(askAt (ad (ad (ad pS u.h.I) i) j) _).use ?_;rintro⟨⟨⟨_,cap0⟩,i⟩,j⟩);simp
 have h:=u.zFG p i
 rw[e] at h
 unfold yD
 exact h
lemma zwf(g:Gate)(i:u.h.I):
  u.send (Op.gate g)*u.pane i=u.pane (u.h.move (std g) i)*u.send (Op.gate g):=by
 rw[u.zwg,u.zFG]
lemma zwr{A:u.d.R}(h:A.Pure)(i:u.h.I):
  u.send A*u.pane i=u.pane i*u.send A:=by
 rw[u.ko h]
 (refine(inspectHeld (hold (ad (ad (ad (ad pS u.h.I) u.d.S) A) i) u.params.finite.out) _).use ?_;rintro⟨⟨⟨⟨⟨_,I⟩,U⟩,A⟩,i⟩,ft⟩;letI:=ft;letI:=Fintype.ofFinite (I×U))
 ext ⟨a,x⟩ ⟨b,y⟩
 by_cases e:a=b <;> simp[e]
end RFS.Init.Setup
end
section
open RankCircuits.NSA Pin21 RankCircuits.Growth
namespace RFS.Init.Play
open RankCircuits RankCircuits.Square NSA Growth HX HX.Obj EllipticRank.Casting.StageSize ScaleSeq IPred
instance small_hall (h:Hall):floorG.Small h.I where
 finite:=inferInstance
 mod:=by
  exact(M4 (Op.cast_nonneg _) (h.bound.trans
   (Q_strictMono.monotone (show 100000000<=509999999 by decide)))).trans
   ((X5 (Q_Slack_gap 600000000)).change (KW 600000000).2)
variable(u:Play){x:(nF ℝ)}
lemma wo(hx:u.z.Width x)(p):u.z.Pass x x (u.shade p):=by
 refine⟨hx,hx,NF.ok_panelMask .., ?_⟩
 unfold Params.ht Setup.shade
 rw[NF.ht_panelMask,zero_div,add_zero]
 (apply W5;linarith only[])
lemma z8(hx:u.z.Width x)(i):u.z.Pass x x (u.pane i):=
 u.wo hx _
lemma Np(hx:u.z.Width x)(i j):u.z.Pass x x (u.yD i j):=by
 refine⟨hx,hx,NF.ok_pm .., ?_⟩
 unfold Params.ht Setup.yD Setup.swing
 rw[NF.ht_pm,zero_div,add_zero]
 (apply W5;linarith only[])
lemma qMp(hx:u.z.Width x):u.z.vx x x 0=0:=
 u.z.vx_zero (by simpa only[u.zxg] using u.wo hx emptyP)
def lane(x)(i):=u.z.vx x x (u.pane i)
def flip(x)(i j):=u.z.vx x x (u.yD i j)
set_option maxHeartbeats 520000 in
lemma qiT:lL u.shade:=by
 classical
 let g:Arr (IPred u.h.I) u.params.mat:=
  (by refine(imB1 (aB (aB (aB pS u.h.I) u.d.S) u.params.k) _).pick ?_
      exact λt (p:t.1.1.2->Prop)=>Matrix.diagonal λi:t.1.1.2×t.1.2=>
       if p i.1 then (1:t.2.K) else 0)
 have e:u.shade=ieval g:=by
  funext p
  (refine(askSt (aB (aB (aB (aB pS u.h.I) u.d.S) u.params.k) p) _).use ?_;intro t)
  ext a b;simp[Matrix.diagonal_apply]
 rw[e]
 exact G4 g
lemma qik(x:nF ℝ):lL (λp=>u.z.vx x x (u.shade p)):=
 λI=>A4 λJ _ _ h=>(((u.z.legal_vx J).app (C4 x J)).app (C4 x J)).app ((qiT u J).app h)
lemma legal_lane(x):lL (u.lane x):=by
 have e:u.lane x=λi=>u.z.vx x x (u.shade (plus i emptyP)):=by
  funext i
  unfold lane
  refine HY (u.z.vx x x) ?_
  unfold Setup.pane
  refine HY u.shade ?_
  (refine(askSt (aB (aB pS u.h.I) i) _).use ?_;rintro⟨⟨_,I⟩,i⟩)
  ext;simp[eq_comm]
 rw[e]
 exact λI=>A4 λJ _ _ h=>(qik u x J).app (((IPred.legal_plus J).app h).app (C4 emptyP J))
lemma zFe(hx:u.z.Width x):((HX.Hom.sum (λi=>u.lane x i)))=Hom.id _:=by
 have e:=Hom.sum_of_steps (λp=>u.z.vx x x (u.shade p)) (u.lane x)
  (λp i hi=>by
   rw[u.zxo hi,u.z.vx_add (u.z8 hx i) (u.wo hx p)]
   rfl) (qik u x) (u.legal_lane x)
 rw[u.zxh,u.zxg,u.qMp hx,add_zero,u.z.vx_one hx] at e
 exact e.symm
lemma stereo(hx:u.z.Width x):Stereo (u.lane x) (u.flip x) where
 legal_p:=u.legal_lane x
 full:=u.zFe hx
 square i:=by
  unfold lane
  rw[<-u.z.vx_mul (u.z8 hx i) (u.z8 hx i),u.zcW]
 disj {i j} h:=by
  unfold lane
  rw[<-u.z.vx_mul (u.z8 hx i) (u.z8 hx j),u.zcP h,u.qMp hx]
 inj i j:=by
  have s:=u.Np hx i j
  have eq:(u.flip x i j).comp (u.flip x i j)=Hom.id _:=by
   unfold flip
   rw[<-u.z.vx_mul s s,u.zFv,u.z.vx_one hx]
  intro _ a b h
  simpa[<-Hom.comp_apply,eq] using HY (λt=>u.flip x i j t) h
 move i j:=by
  unfold flip lane
  have s:=u.Np hx i j
  rw[<-u.z.vx_mul s (u.z8 hx i),<-u.z.vx_mul (u.z8 hx j) s,u.zFt]
end RFS.Init.Play
open RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RFS.Init.Play
open RankCircuits RankCircuits.Square NSA Growth HX HX.Obj
structure Channel (u:Play) where
 band:u.h.I->u.z.C.Zone u.z.w
 legal_band:lL band
 good (i):GoodCut u.z.toPlates u.z.grid (band i)
local instance (u:Setup):EllipticRank.Casting.StageSize.floorG.Light u.primes:=u.stage.light_finish
namespace Channel
variable{u:Play}(C D:u.Channel){x y:(nF ℝ)}
def crop(x)(i):=u.z.restrict (C.band i) x
lemma legal_crop(x):lL (C.crop x):=by
 exact λI=>A4 λJ _ _ h=>((u.z.legal_restrict J).app ((C.legal_band J).app h)).app (C4 x J)
def mix(x):=mux (u.lane x) (C.crop x)
def level:u.z.G.R:=ravg λi=>u.z.mass (C.band i)
lemma zMy{A}(h:u.z.Pass x y A)(i):
  (u.z.vx x y A).image (C.crop x i)<=C.crop y i:=by
 rw[C9]
 intro _ a ha
 obtain⟨b,hb,_,rfl⟩:=Obj.mem_hull.mp ha
 rw[G5,u.z.vx_view h]
 exact Obj.mem_hull.mpr ⟨_,(C.good i).track A (dce _ hb),_,rfl⟩
lemma Wh(hx:u.z.Width x)(i):MonoTrack (u.lane x) (u.flip x) (C.crop x i) where
 lane j:=C.zMy (u.z8 hx j) i
 stable a b:=C.zMy (u.Np hx a b) i
lemma quD(hx:u.z.Width x):
  (C.mix x⊓D.mix x).dim=ravg λi=>(C.crop x i⊓D.crop x i).dim:=
 (u.stereo hx).dim_inf (C.Wh hx) (D.Wh hx) (C.legal_crop x) (D.legal_crop x)
lemma Fc(hx:u.z.Width x):
  (C.mix x).dim=u.z.G.res x*C.level:=by
 letI:ZF u.h.I:=E2 u.z.G u.h.I
 rw[mix,(u.stereo hx).dim_avg (C.Wh hx) (C.legal_crop x),level,<-ravg_mul _ (by exact λI=>A4 λJ _ _ h=>((Sub.legal_dim J).app (C4 (u.z.V 1) J)).app ((C.legal_crop 1 J).app h))]
 apply HY ravg
 exact funext λi=>((C.good i).dim_restrict hx).trans (WU ..)
lemma qRx:C.level=(C.mix 1).dim:=by
 rw[C.Fc ⟨XZ,u.z.d.mod_one⟩,dc7,FU]
lemma Mq(u:Play):(u.z.V 1).dim=1:=by
 rw[u.z.dim_V_mass ⟨XZ,u.z.d.mod_one⟩,u.z.unit_eq,dc7,FU]
lemma qRz:0<=C.level:=C.qRx.symm ▸ Sub.dim_nonneg _
lemma level_le:C.level<=1:=C.qRx ▸ ((C.mix 1).dim_le.trans_eq (Mq u))
lemma qIB(x i):u.z.height (C.crop x i).zone=0:=by
 rw[crop,u.z.zPo]
 exact u.z.Q.ht_zero_inf (C.good i).ht (u.z.ht_v _)
lemma qIE(hx:u.z.Width x)(i):
  u.z.height ((u.lane x i).image (C.crop x i)).zone=0:=by
 obtain⟨_,e⟩:=u.z.vx_desc (u.z8 hx i)
 rw[lane,e,ddd]
 exact u.z.Q.ht_zero_image_sup (C.qIB ..) u.z.ht_den _
lemma qIF(hx:u.z.Width x):u.z.height (C.mix x).zone=0:=by
 have lp:=u.legal_lane x
 have lu:=C.legal_crop x
 letI:ZF u.h.I:=E2 u.z.G u.h.I
 have l:lL (λi=>(u.lane x i).image (C.crop x i)):=
   λ _=>A4 λJ _ _ a=>
     B1 (B1 (B1 (B1 (Hom.legal_image J)
       (C4 (u.z.V x) J)) (C4 (u.z.V x) J)) (B1 (lp J) a)) (B1 (lu J) a)
 have w:lL (λ _:u.h.I=>(u.z.V x).wire):=
   λ _=>A4 λJ _ _ _=>C4 _ J
 have a:lL (λ _:u.h.I=>u.z.V x):=
   λ _=>A4 λJ _ _ _=>C4 _ J
 have b:lL (λi=>((u.lane x i).image (C.crop x i)).zone):=
   λ _=>A4 λJ _ _ h=>((Sub.legal_zone J).app (C4 (u.z.V x) J)).app ((l J).app h)
 rw[mix,mux,Sub.join_eq,Hom.codiag,ddd,Sub.zone_pi]
 refine u.z.Q.ht_zero_image_sup ?_ u.z.ht_den _
 rw[u.z.Q.ht_pi (λi=>((u.lane x i).image (C.crop x i)).zone) w b]
 calc
   _=Scale.sum (λ _:u.h.I=>(0:u.z.G.R)):=by
     apply HY Scale.sum;exact funext (C.qIE hx)
   _=0:=by simp
 all_goals assumption
end RFS.Init.Play.Channel
end
namespace RFS.Init.Play
open RankCircuits RankCircuits.Square NSA Growth HX HX.Obj
variable{u:Play}{s:Slot}{x:(nF ℝ)}
lemma qg(hs:u.z.Live s)(i):
  u.lane s.mu i=u.z.ver s (u.pane i):=by
 have h:=u.z.ev_vx hs (u.z8 hs.mu i)
 rw[u.z.ev_self hs,Hom.id_comp,Hom.comp_id] at h
 exact h
namespace Channel
variable(C D:u.Channel)
lemma qyF(hs:u.z.Live s)(hx:u.z.Width x):
  (u.z.ev s x).image (C.mix x)<=C.mix s.mu:=
 image_mux_le _ id
  (λi=>by rw[qg hs];exact u.z.ev_vx hs (u.z8 hx i))
  (λi=>(C.good i).ev hs hx) (u.legal_lane x) (C.legal_crop x)
def Wave(A:u.d.R):Prop:=∀ ⦃s⦄,u.z.Live s →
 (u.z.ver s (u.send A)).image (C.mix s.mu)<=D.mix s.mu
lemma zNn{A:u.d.R}(h:A.Rat u.d.n)(g:u.h.I->u.h.I)(e:∀i,D.band (g i)=C.band i)(pass:∀i,u.send A*u.pane i=u.pane (g i)*u.send A):
   C.Wave D A:=by
 intro s hs
 have k:=u.zv8 h
 unfold mix
 refine image_mux_le _ g (λi=> ?_) (λi=> ?_) (u.legal_lane s.mu) (C.legal_crop s.mu)
 · rw[qg hs,qg hs,<-u.z.ver_mul hs k (u.z8 hs.mu i).cheap,
    pass,u.z.ver_mul hs (u.z8 hs.mu _).cheap k]
 · rw[crop,crop,e]
   exact(C.good i).br hs ((u.z.cheapB_vert _).mpr k)
lemma zNp{A:u.d.R}(h:A.Rat u.d.n)(p:A.Pure):C.Wave C A:=
 C.zNn _ h id (λ _=>rfl) (u.zwr p)
lemma zNl(g:Gate)(e:∀i,D.band (u.h.move (std g) i)=C.band i):
  C.Wave D (Op.gate g):=
 C.zNn D (Op.rat_gate _) _ e (u.zwf g)
end RFS.Init.Play.Channel
end
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
open Quote Stamp
section
variable(F:Frame){a b c:Shape F.g}
def white(a:Shape F.g)(y:Bundle F.C b)(g:b.Hom c):ℝ:=
 bid F y (a:=a) (c:=a.prod c)
  (λ _=>(LinearMap.fst _ _ _).prod (g.comp (LinearMap.snd _ _ _)))
def predict(d:Dye F a):ℝ:=
 (white F a d.batch d.lock+white F a d.batch (c:=a.prod d.trap)
  (d.out.prod d.lock))/2 -
 bid F d.batch (a:=a) (c:=a.prod d.trap) (λ _=>
  ((LinearMap.fst _ _ _)+d.out.comp (LinearMap.snd _ _ _)).prod
   (d.lock.comp (LinearMap.snd _ _ _)))
end
open NSA.ShelfModel NSA.Transfer NSA.Tiny
section
variable{a b c:z.Reg}[z.G.Small z.Ω]{j:ShelfModel.Stage}
 {F:Sample->Frame} {A B L:∀i,Shape (F i).g}
 {y:z.Ore b} {Y:∀i,Bundle (F i).C (B i)}
lemma qbT{U V:Obj}[ZF U](q:V)(i:U):
  opack (λ _:U=>q) i=q:=by
 apply opack_apply (f:=λ _:U=>q)
 exact T4 λJ _ _=>C4 q J
set_option maxHeartbeats 440000 in
lemma qbU{H:∀i,((A i).prod (B i)).Hom (L i)}{r:NSA.Arr z.Ω (z.Map (z.pair a b) c)}{q:z.Map (z.pair a b) c}(hf:rR j z.f F)(ha:rR j a.val A)(hb:rR j b.val B)(hc:rR j c.val L)(hy:rR j y Y)(hq:rR j q H)(he:∀i,r i=q):
  rR j (KA y r) (λl=>bid (F l) (a:=A l) (c:=L l) (Y l) (λ _=>H l)):=by
 have:=E2 z.G z.Ω
 have e:r=opack (λ _:z.Ω=>q):=
  arr_ext λi=>(he i).trans (qbT q i).symm
 have hΩ:rR j z.Ω (λi=>(F i).roll.Ω):=zt (zm zk hf)
 have hp:=zPK (a:=a) (b:=b) hf ha hb
 have hm:=zHg (a:=z.pair a b) (b:=c) hf hp hc
 have ht:rR j r (λl (_:(F l).roll.Ω)=>H l):=by
  rw[e]
  exact opack_rep _ _ _ _ _ _ hΩ hm (λ _ t _ _=>hq.reidx t)
 exact zr (zm (zm (zm (zm (zm (zm zk hf) ha) hb) hc) hy) ht)
set_option maxHeartbeats 440000 in
lemma qdg{G:∀i,(B i).Hom (L i)}{g:NSA.Arr z.Ω (z.Map b c)}{q:z.Map b c}(hf:rR j z.f F)(ha:rR j a.val A)(hb:rR j b.val B)(hc:rR j c.val L)(hy:rR j y Y)(hq:rR j q G)(he:∀i,g i=q):
  rR j (KA y (blank a g)) (λl=>white (F l) (A l) (Y l) (G l)):=by
 have hi:rR j (Knobs.id (K:=z.knobs) a)
   (λi=>(LinearMap.id:(A i).Hom (A i))):=zr (zm (zm zk hf) ha)
 have pr:=zPM (a:=a) (b:=a) (c:=b) (d:=c) hf ha ha hb hc hi hq
 exact qbU (a:=a) (b:=b) (c:=z.pair a c) (r:=blank a g)
  hf ha hb (zPK (a:=a) (b:=c) hf ha hc) hy pr
  (λi=>(qhi g a i).trans (HY (λh=>(Knobs.id (K:=z.knobs) a).prod h) (he i)))
lemma qda{x y:z.Map a b}{X Y:∀i,(A i).Hom (B i)}(hf:rR j z.f F)(ha:rR j a.val A)(hb:rR j b.val B)(hx:rR j x X)(hy:rR j y Y):
  rR j (x+y) (λi=>X i+Y i):=
 zr (zm (zm (zm (zm (zm zk hf) ha) hb) hx) hy)
set_option maxHeartbeats 720000 in
lemma qch{H:∀i,(B i).Hom (A i)}{G:∀i,(B i).Hom (L i)}{x:z.Map b a}{w:z.Map b c}(hf:rR j z.f F)(ha:rR j a.val A)(hb:rR j b.val B)(hy:rR j y Y)(hc:rR j c.val L)(hx:rR j x H)(hw:rR j w G):
  rR j (ink y (opack (λ _=>x)) (opack (λ _=>w)))
   (λi=>predict (F i) (a:=A i) ⟨B i,Y i,L i,H i,G i⟩):=by
 have:=E2 z.G z.Ω
 let f:NSA.Arr z.Ω (z.Map b a):=opack λ _=>x
 let g:NSA.Arr z.Ω (z.Map b c):=opack λ _=>w
 have fe (i:z.Ω):f i=x:=qbT x i
 have ge (i:z.Ω):g i=w:=qbT w i
 have hp:=zPK (a:=a) (b:=b) hf ha hb
 have hd:=zPK (a:=a) (b:=c) hf ha hc
 have t₁:=qdg (a:=a) (b:=b) (c:=c) (g:=g) hf ha hb hc hy hw ge
 have hj:=zJF (a:=b) (b:=a) (c:=c) hf hb ha hc hx hw
 have t₂:=qdg (a:=a) (b:=b) (c:=z.pair a c) (g:=joint f g) hf ha hb hd hy hj
  (λi=>(jointVal f g i).trans (congrArg₂ (Knobs.Arr.pair (K:=z.knobs)) (fe i) (ge i)))
 have hu:rR j (Knobs.fst (K:=z.knobs) a b)
   (λi=>LinearMap.fst (F i).g.𝕜 (A i).Sig (B i).Sig):=zr (zm (zm (zm zk hf) ha) hb)
 have hv:rR j (Knobs.snd (K:=z.knobs) a b)
   (λi=>LinearMap.snd (F i).g.𝕜 (A i).Sig (B i).Sig):=zr (zm (zm (zm zk hf) ha) hb)
 have cx:=oV (a:=z.pair a b) (b:=b) (c:=a) hf hp hb ha hx hv
 have cw:=oV (a:=z.pair a b) (b:=b) (c:=c) hf hp hb hc hw hv
 have hu':rR j (Knobs.fst (K:=z.knobs) a b+Knobs.Arr.comp (K:=z.knobs) x (Knobs.snd (K:=z.knobs) a b))
   (λi=>LinearMap.fst (F i).g.𝕜 (A i).Sig (B i).Sig+(H i).comp (LinearMap.snd _ _ _)):=
  qda (a:=z.pair a b) (b:=a) hf hp ha hu cx
 have ht:=zJF (a:=z.pair a b) (b:=a) (c:=c) hf hp ha hc hu' cw
 have t₃:=qbU (a:=a) (b:=b) (c:=z.pair a c) (r:=test f g) hf ha hb hd hy ht
  (λi=>(zQB f g i).trans (congrArg₂ (aY (kx:=z.sig)) (fe i) (ge i)))
 exact Lift.rep_map₂ (· - ·) (Lift.rep_map₂ (· / ·) (Lift.rep_map₂ (· + ·) t₁ t₂)
  (rep_std j (2:ℝ))) t₃
end
lemma qbR{j:ShelfModel.Stage}{F:Sample->Frame}{A:∀i,Shape (F i).g}{P:∀i,(B:Shape (F i).g)->Dye (F i) B->ℝ}{D:∀i,Dye (F i) (A i)}{B:z.Reg}{d:Raw z B.val}{p:(Transfer.Prog.readType ((_:PUnit.{1})×Frame) (λρ=>(B:Shape (ρ.2).g)->Dye (ρ.2) B->ℝ) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (z.2)))}(hf:rR j z.f F)(hb:rR j B.val A)(hp:rR j p P)(hd:rR j d D):
  rR j (show nF ℝ from by
   refine(imB1 (aB (aB (aB (aB pS z.2) p) B.1) d) _).pick ?_
   exact(λρ=>ρ.1.1.2 ρ.1.2 ρ.2)) (λi=>P i (A i) (D i)):=by
 let R:=(_:PUnit.{1})×Frame
 let Q:=(ρ:R)×((B:Shape ρ.2.g)->Dye ρ.2 B->ℝ)
 let W:=(ρ:Q)×Shape ρ.1.2.g
 have b₁:=zm (Γ:=PUnit.{1}) (α:=λ _=>Frame) zk hf
 have b₂:=zm (Γ:=R) (α:=λρ=>(A:Shape ρ.2.g)->Dye ρ.2 A->ℝ) b₁ hp
 have b₃:=zm (Γ:=Q) (α:=λρ=>Shape ρ.1.2.g) b₂ hb
 have b₄:=zm (Γ:=W) (α:=λρ=>Dye ρ.1.1.2 ρ.2) b₃ hd
 unfold Image.pick
 exact Transfer.Prog.rep_read _ _ _ _ _ _ _ b₄
set_option maxHeartbeats 60000 in
lemma prediction(m:Mill z)(r:Pool z):r.qcj m:=by
 have:=r.small
 have:=E2 z.G z.Ω
 let plan:(Transfer.Prog.readType ((_:PUnit.{1})×Frame) (λρ=>(B:Shape (ρ.2).g)->Dye (ρ.2) B->ℝ) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (z.2))):=
  (by refine(im (ad pS z.2) _).pick ?_;exact(λρ x=>predict ρ.2))
 refine⟨plan,?_⟩
 intro B d v
 let f:(Arr z.Ω (z.Map d.src B)):=opack (λ _=>d.out)
 let g:(Arr z.Ω (z.Map d.src d.trap)):=opack (λ _=>d.lock)
 have vv:v=ink d.batch f g:=by
  let C:=(aB (aB (aB (aB (aB (aB (aB pS z.f) B.val) d.src.val) d.batch) d.trap.val) d.out) d.lock)
  obtain⟨j,s,w⟩:=C.ok
  have hi:=qch (a:=B) (b:=d.src) (c:=d.trap) (x:=d.out) (w:=d.lock) (y:=d.batch)
      (F:=λi=>(s i).1.1.1.1.1.1.2) (A:=λi=>(s i).1.1.1.1.1.2)
      (B:=λi=>(s i).1.1.1.1.2) (Y:=λi=>(s i).1.1.1.2)
      (L:=λi=>(s i).1.1.2) (H:=λi=>(s i).1.2) (G:=λi=>(s i).2)
      w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
  have hplan:rR j plan (λi B=>predict (s i).1.1.1.1.1.1.2 (a:=B)):=by
   unfold plan Image.pick
   exact zr (zm zk w.1.1.1.1.1.1.2)
  have hraw:rR j d.raw (λi=>
    (⟨(s i).1.1.1.1.2,(s i).1.1.1.2,(s i).1.1.2,(s i).1.2,(s i).2⟩ :
     Dye (s i).1.1.1.1.1.1.2 (s i).1.1.1.1.1.2)):=by
   unfold Pool.Paint.raw Image.pick
   exact zr (C.sound w)
  have hv:rR j v (λi=>predict (s i).1.1.1.1.1.1.2 (a:=(s i).1.1.1.1.1.2)
    ⟨(s i).1.1.1.1.2,(s i).1.1.1.2,(s i).1.1.2,(s i).1.2,(s i).2⟩):=by
   exact qbR (z:=z) (B:=B) (p:=plan) (d:=d.raw)
    w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 hplan hraw
  exact(hv.eq_iff hi).mpr (.of_forall λ _=>rfl)
 rw[vv]
 have he:Eligible d.batch r:=d.allowed
 obtain⟨sm,ok⟩:=JZ d.batch f g m r d.fine he
 have e:mist d.batch f g m=λ _=>d.read m:=by
  funext i
  have fe:f i=d.out:=qbT d.out i
  have ge:g i=d.lock:=qbT d.lock i
  rw[mist,fe,ge]
  rfl
 rw[e] at ok
 obtain⟨W,hW⟩:=ok.lower
 rw[FG,Zone.travel_comm] at hW
 exact⟨sm,(m.ht_change (d.read m) W).trans hW,
  by simpa[FG] using ok.upper (d.read m)⟩
end EllipticRank.Flux
end
namespace EllipticRank.Desk
open RankCircuits NSA Growth ScaleSeq HX Casting Square RankCircuits.NSA.Pin21
namespace Roost
open FQ
variable(z:Roost){x y:(nF ℝ)}{s:Slot}
open Flux
local instance:z.H.G.Light z.H.primes:=(z.raw .high).g_small
local instance:(z.input .high).G.Light (z.input .high).marks:=(z.input .high).marks_light
lemma mesh:MeshLaw z.M.toParams:=
 MeshParameters.law z.ready.watered.rooted.mesh
variable{c:Quote}{f:Arr Quota z.qaN}
lemma qmf(h:z.M.Client c):
  z.M.cashBound c<=2*Slack 580000000:=by
 linarith [z.mesh.slack h,(z.mesh.floor h).2,(z.mesh.target h).2,
  C8 580000000]
lemma Aw(h:z.M.Client c):
  |z.M.cashBound c| <= 2*Slack 580000000:=by
 rw[dd4]
 · exact z.qmf h
 ·
  unfold Params.cashBound
  have p:=(daS.trans z.M.toParams.gaps_floorWide.1).le.trans h.2.2.2.2.1
  have n:0<=z.M.K0:=by linarith only [z.ready.watered.rooted.mesh.large]
  exact NV (TZ p c.s.nu_pos.le) (TZ (HK n (by norm_num)) c.s.self_pos.le)
lemma cA(j:ℕ):(EjS j).Mod (Slack 580000000):=by
 have s:=(Slack_growth 580000000).2.2.1
 rw[Slack_zero,<-Ej_zero] at s
 exact C1 (show (EjS j).Mod (Ej j) from (HQ j).2)
  (C8 _).le (s.trans (dd9 j).1)
lemma qKf{i j:ℕ}(h:i<j):Much (Ej i) (Ej j)⁻¹ 1:=by
 have t:=(Ej_gap h).mul_cancel_right (inv_ne_zero (castEj_pos j).ne')
 rwa[FU,mul_inv_cancel₀ (castEj_pos j).ne'] at t
lemma Wz{b:nF ℝ}(j:ℕ)(cb: |b| <= 2*Slack 580000000):
  (EjS j).Mod b:=
 (ddf (cb.trans (le_abs_self _))).trans ((Z5 _).mulOne (cA j))
lemma qtR{G:sC}(e:EjS 1<=G){b:nF ℝ}{x:G.R}(n:0<=x)(m:x<=G.res b)(cb: |b| <= 2*Slack 580000000):
  (EjS 1).Mod x.val:=by
 have p:=Wz 1 cb
 have e':eG (EjS 1).v b (G.res b).val:=(A1 (p.mono e)).shrink e
 have y:(EjS 1).Mod (G.res b).val:=e'.grow p
 exact y.of_between (show 0<=x.val from n) (show x.val<=(G.res b).val from m)
lemma qtM{G:sC}(e:EjS 13<=G){x:G.R}{g:nF ℝ}(m:G.Mod g)(l:x<=G.res g)(r:1*x+G.res ((Ej 15)⁻¹)*x>=G.res g)(u:(EjS 1).Mod x.val):eG (Ej 13) g x.val:=by
 have s:Grow G.v (Ej 13) 1:=(HQ 13).2.change e
 have a:=(A1 m).shrink s
 have b:Much (Ej 13) (Ej 15)⁻¹ 1:=qKf (by decide)
 have p:G.Mod (Ej 15)⁻¹:=b.grow.expand s
 have t:Much (Ej 13) (G.res ((Ej 15)⁻¹)).val 1:=by
  have u':=(A1 p).shrink s
  simpa only[sub_add_cancel] using (Much.add u'.symm b)
 have k:Grow (Ej 13) x.val 1:=(u.mono (CX (by decide:1<13)).le).change (HQ 13).1
 have w:eG (Ej 13) (x.val+(G.res ((Ej 15)⁻¹)).val*x.val) x.val:=by
  unfold eG
  rw[ddc]
  exact t.mul_bounded k
 rw[FU] at r
 exact a.trans (AlmostLE.antisymm ((W5 (daJ.mpr r)).trans w.le)
  (W5 (daJ.mpr l)))
lemma qtI:2*Ej 13<(EjN 14:nF ℝ)*(Ej 13)⁻¹:=by
 rw[<-JJ,lt_div_iff₀ (castEj_pos 13)]
 exact(Ej_gap (by decide:13<14)).lt_of_mod
   (((Z5 _).mulOne (J6 _)).mulOne (J6 _)) (castEj_pos 14).le
lemma qtF{a b x y:nF ℝ}(r:a<=b+(Ej 13)⁻¹)(h:eG (Ej 12) a x)(k:eG (Ej 12) b y):
  lE (Ej 12) x y:=by
 have t:eG (Ej 12) (b+(Ej 13)⁻¹) b:=by
  unfold eG
  rw[ddc]
  exact qKf (by decide)
 exact h.symm.le.trans ((W5 r).trans (t.trans k).le)
private def qgG:nF ℝ:=by
 have b:BelowHorizon z.sound.bar:=by rw[z.sound.size.bar];exact StageSize.R.below
 exact(StageSize.U.mid (StageSize.U.mid (Scale.of z.sound.bar b))).v
private def qgE:nF ℕ:=by
 refine(im (ad (ad (ad MB z.sound.primes) z.qgG) z.sound.n) _).pick ?_
 exact λρ=> ∏ p∈ρ.1.1.2, ↑p ^ ⌈ρ.1.2 * ↑ρ.2⌉₊
private def qgz(a:z.qaN):z.qaN:=
 iconst z.sound.k.Gal (show z.qa4 from z.sound.k.nn z.qgE•1)*a
private def qgC(c:Quote)(a:z.qaN):=
 a=0 \/ ∃b:z.qaN,a=z.qgz b ∧
  (∃k:nF ℕ,c.s.m z.sound.n=2^k)/\(∀σ,NF.OK (b σ)) ∧
  c.x+NF.heightAll b/z.sound.n+hlog z.qgE/z.sound.n+(Ej 0)⁻¹<=c.y
lemma qhS(h:z.M.Filled c f):∀i,z.qgC c (f i):=h
lemma qg1(h:z.M.Filled c f):z.H.Filled c f:=z.qhS h
private def qgD(c:Quote):=c.y*c.s.nu+z.sound.K0/100000000*c.s.self
lemma qgN(c:Quote):z.M.cashBound c=z.qgD c:=rfl
lemma zLo(h:z.M.Client c)(hf:z.M.Filled c f):
  z.H.costCart c f ⊥ <= z.H.G.res (z.M.cashBound c):=by
 rw[z.qgN,<-XU (z.H.G.res _)]
 exact z.ready.sale .high .solo (z.OA h) (z.qg1 hf)
lemma zLp(h:z.M.Client c)(hf:z.M.Filled c f):
  (EjS 1).Mod (z.H.costCart c f ⊥).val:=by
 have nn:0<=z.H.costCart c f ⊥ := z.H.Q.ht_isWeight.nonneg _
 exact qtR (CX (by decide:1<50)).le nn (z.zLo h hf) (z.Aw h)
abbrev padWire:=
 @Knobs.prod z.H.sigX.toKnobs (Knobs.pi λ _:Quota=>z.H.w) z.H.w
def stencil(a:(z.I0 .high).U):z.pool.Paint z.padWire where
 src:=(z.paint a).src
 batch:=(z.paint a).batch
 trap:=(z.paint a).trap
 out:=z.t.out
 lock:=(z.paint a).lock
 fine:=(z.paint a).fine
 allowed:=(z.paint a).allowed
lemma znB(a):
  (z.stencil a).read z.high=(z.NA .high a).image z.t.out:=by
 let t:=z.NA .high a
 have e:t.ker (0:z.H.sigX.Arr _ (z.I0 .high).zcm)=t:=by
  apply Zone.ext;intro x;simp
 exact HY (·.image z.t.out) e
lemma qg5(h:z.M.Client c)(hf:z.M.Filled c f):
  z.H.costCart c f ⊥ = z.high.ht ((z.stencil (z.t.cart c f)).read z.high):=by
 rw[znB,<-z.signed.mask (z.OA h) (z.qg1 hf)]
 have hb:(z.H.X c.s).hull ⊥ = ⊥ := by
  apply db1;simp[Obj.hull]
 rw[Plates.costCart,hb];rfl
abbrev zaY:=(prediction z.high z.pool).choose
def TR{u:Input}(p:(Transfer.Prog.readType ((_:PUnit.{1})×Frame) (λρ=>(B:Gems.Shape (ρ.2).g)->Dye (ρ.2) B->ℝ) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (u.2))))(B s:u.Reg)(x:u.Ore s)(t:u.Reg)(f:u.Map s B)(g:u.Map s t):(nF ℝ):=
 (by refine(imB1 (aB (aB (aB (aB (aB (aB (aB (aB pS u.2) p) B.1) s.1) x) t.1) f) g) _).pick ?_
     exact(λρ=>ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 { src:=ρ.1.1.1.1.2,batch:=ρ.1.1.1.2,trap:=ρ.1.1.2,out:=ρ.1.2,lock:=ρ.2 }))
def amount(a:(z.I0 .high).U):(nF ℝ):=
 TR (u:=z.input .high) z.zaY z.padWire (z.I0 .high).zcm
  ((z.I0 .high).note ((z.I0 .high).mask a))
  (z.I0 .high).zcm z.t.out 0
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Tiny
set_option maxHeartbeats 600000 in
lemma qX7{u:Input}(a:(Transfer.Prog.readType ((_:PUnit.{1})×Frame) (λρ=>(B:Gems.Shape (ρ.2).g)->Dye (ρ.2) B->ℝ) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (u.2))))(B s t:u.Reg)(f:u.Map s B)(g:u.Map s t)(I:oI.{0})(w:Arr I (u.Ore s)):
  ∃z:Arr I (nF ℝ), ∀i,z i=TR (u:=u) a B s (w i) t f g:=by
 refine(askSt (aB (aB (aB (aB (aB (aB (aB (aB (aB pS u.2) a) B.1) s.1) t.1) f) g) I) w) _).use ?_
 rintro⟨⟨⟨⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,B⟩,s⟩,t⟩,f⟩,g⟩,I⟩,w⟩
 exact⟨λi=>a B (Dye.mk s (w i) t f g),λ _=>rfl⟩
private lemma chart_exists:∃b:Arr (z.I0 .high).U (nF ℝ), ∀a,b a=z.amount a:=by
 obtain⟨w,h⟩:=Playhouse.qb7 (z.I0 .high)
 obtain⟨b,g⟩:=qX7 (u:=z.input .high) z.zaY z.padWire (z.I0 .high).zcm
  (z.I0 .high).zcm z.t.out 0 _ w
 exact⟨b,λa=> by rw[g,h];rfl⟩
def chart:Arr (z.I0 .high).U (nF ℝ):=(z.chart_exists).choose
lemma qnp(a):z.chart a=z.amount a:=(z.chart_exists).choose_spec a
set_option maxHeartbeats 680000 in
lemma qfR{u:Input}(p:(Transfer.Prog.readType ((_:PUnit.{1})×Frame) (λρ=>(B:Gems.Shape (ρ.2).g)->Dye (ρ.2) B->ℝ) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (u.2)))){r:Pool u}(B:u.Reg)(d:r.Paint B):
  TR (u:=u) p B d.src d.batch d.trap d.out d.lock =
   (show nF ℝ from by
    refine(imB1 (aB (aB (aB (aB pS u.2) p) B.1) d.raw) _).pick ?_
    exact(λρ=>ρ.1.1.2 ρ.1.2 ρ.2)):=by
 refine(askSt (aB (aB (aB (aB (aB (aB (aB (aB pS u.2) p) B.1) d.src.1) d.2) d.trap.1) d.4) d.5) _).use ?_
 rintro⟨⟨⟨⟨⟨⟨⟨⟨_,F⟩,p⟩,B⟩,s⟩,x⟩,t⟩,f⟩,g⟩
 rfl
lemma zLr{u:Input}(r:Pool u)(m:Mill u)(t:r.qcj m)(B:u.Reg)(d:r.Paint B):
  let a:=TR (u:=u) t.choose B d.src d.batch d.trap d.out d.lock
  u.G.Mod a/\m.ht (d.read m)<=u.G.res a/\u.G.res a<=(1+m.δ)*m.ht (d.read m):=by
 dsimp only
 rw[qfR (u:=u) t.choose B d]
 exact t.choose_spec B d
def guess(c:Quote)(f:Arr Quota z.qaN):=z.chart (z.t.cart c f)
lemma qGl(h:z.M.Client c)(hf:z.M.Filled c f):
  z.H.G.Mod (z.guess c f) ∧
  z.H.costCart c f ⊥ <= z.H.G.res (z.guess c f) ∧
  z.H.G.res (z.guess c f)<=(1+z.high.δ)*z.H.costCart c f ⊥ := by
 rw[z.qg5 h hf,guess,z.qnp]
 exact zLr z.pool z.high (prediction z.high z.pool) z.padWire (z.stencil (z.t.cart c f))
lemma qGk(h:z.M.Client c)(hf:z.M.Filled c f):
  (eG (Ej 13) (z.guess c f) ((z.H.costCart c f ⊥).val)):=by
 obtain⟨m,l,r⟩:=z.qGl h hf
 have d:z.high.δ=z.H.G.res ((Ej 15)⁻¹):=z.toPlayhouse.δ .high
 rw[d,AV] at r
 exact qtM (CX (by decide:13<50)).le m l r (z.zLp h hf)
def bid(c:Quote)(f:Arr Quota z.qaN):=Ej 12*z.guess c f
lemma Qu(h:z.M.Client c)(hf:z.M.Filled c f):
  (eG (Ej 12) (z.bid c f) ((z.M.costCart c f ⊥).val)):=by
 have a:(eG (Ej 12) (z.bid c f) (Ej 12*(z.H.costCart c f ⊥).val)):=by
  unfold bid
  exact((z.qGk h hf).shrink (X5 (Ej_gap (by decide:12<13)))).mul_left (J6 _)
 exact a.trans ((z.zJE h hf).shrink
  ((X5 (Ej_gap (by decide:12<17))).change (HQ 17).2))
lemma qiw(h:z.M.Client c)(hf:z.M.Filled c f):
   |z.bid c f| <= Ej 13:=by
 have p:Grow (Ej 12) (z.H.costCart c f ⊥).val 1:=
   ((z.zLp h hf).mono (CX (by decide:1<12)).le).change (HQ 12).1
 have u:=((z.qGk h hf).shrink (X5 (Ej_gap (by decide:12<13)))).bounded p
 exact((Ej_gap (by decide:12<13)).lt_of_mod
   (((J6 _).mulOne u).absLeft) (castEj_pos 13).le).le
open FlightRep NSA.Transfer
set_option maxHeartbeats 450000 in
lemma qYd(p:Params)(X:p.branch):
  ∃m:Arr p.branch p.branch, ∀Y,m Y=X*Y:=by
 obtain⟨j,k,L,A,_,h,l,u,_,d⟩:=getB p X X
 have t:=TQ (NF.rep_Gal h) (NF.rep_mat h l l)
 obtain⟨m,v⟩:=(TQ t t).exists_represented
  (λi Y=>letI:=d i;letI:=Fintype.ofFinite (L i);A i*Y)
 refine⟨m,λY=> ?_⟩
 obtain⟨r,B,w⟩:=t.exists_rep Y
 exact(P8 (t.reidx r) (t.reidx r) (v.reidx r) w).unique
  (mulB (h.reidx r) (l.reidx r) (u.reidx r) w p.finite.out (λi=>d (r i)))
private lemma market{B:Type}(zero:B)(ok:B->Prop)(hz:ok zero)(n:ℕ)(s:(Fin n->B)->ℝ){L δ:ℝ}(bd:∀f,(∀i,ok (f i)) -> |s f| <= L)(gap:2*L<n*δ):
   ∃f,(∀i,ok (f i)) ∧
     ∃i,f i=zero /\ ∀b,ok b->s (Function.update f i b) <= s f+δ:=by
 by_contra! h
 have make (k:ℕ) (hk:k<=n):
     ∃f,(∀i,ok (f i))/\(∀i:Fin n,k <= i.val->f i=zero) ∧
     -L+k*δ <= s f:=by
   induction k with
   | zero=>exact⟨_,λ _=>hz,λ _ _=>rfl,
       by simpa using (ddj.mp (bd (λ _=>zero) (λ _=>hz))).1⟩
   | succ k ih=>
     obtain⟨f,hf,free,lo⟩:=ih (by omega)
     let i:Fin n:=⟨k,hk⟩
     obtain⟨b,hb,better⟩:=h f hf i (free i AY)
     refine⟨Function.update f i b, ?_, ?_,by push_cast;linarith⟩
     · intro j;by_cases e:j=i <;> simp[e,hb,hf]
     · intro j hj
       rw[Function.update_of_ne (by rintro rfl;exact Nat.not_succ_le_self _ hj),free j (by omega)]
 obtain⟨f,hf,_,lo⟩:=make n AY
 linarith[(ddj.mp (bd f hf)).2]
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny NSA.ShelfModel
section
variable{n:nF ℕ}{X:oI.{0}}
private abbrev jC(n:nF ℕ)(X:oI.{0}):=Arr (HFin n) X
private def Mp(f:jC n X)(i:HFin n)(x:X):jC n X:=by
 refine(imB1 (aB (aB (aB (aB (aB pS n) X) f) i) x) _).pick ?_
 exact λρ=>Function.update ρ.1.1.2 ρ.1.2 ρ.2
private def yM(u:Arr X (ND Prop))(f:jC n X):=∀i,Truth (u (f i))
private def zfq(u:Arr X (ND Prop))(v:Arr (jC n X) (nF ℝ))(z0:X)(δ:nF ℝ)(f:jC n X):=
 yM u f /\ ∃i,f i=z0 /\ ∀x,Truth (u x)->v (Mp f i x)<=v f+δ
variable{j:Stage}{N:Sample->ℕ}{B:Sample->Type}
 {u:Arr X (ND Prop)} {v:Arr (jC n X) (nF ℝ)} {z0:X} {δ:nF ℝ}
 {f:jC n X} {U:∀i,B i->Prop} {V:∀i,(Fin (N i)->B i)->ℝ}
 {Z:∀i,B i} {D:Sample->ℝ} {F:∀i,Fin (N i)->B i}
 (hn:Rep j n N) (hb:Rep j X B)
include hn hb
lemma zpl(hu:Rep j u U)(hf:Rep j f F):
  Tr j (yM u f) (λi=>∀t,U i (F i t)):=
 tr_all _ _ _ (λi t=>U i (F i t)) (rep_hfin hn)
  λ _ r _ h=>rep_truth (P8 (hb.reidx r) (zs Prop) (hu.reidx r)
   (P8 (rep_hfin (hn.reidx r)) (hb.reidx r) (hf.reidx r) h))
lemma zpo(hf:Rep j f F){k:HFin n}{K:∀i,Fin (N i)}(hk:Rep j k K){x:X}{Y:∀i,B i}(hx:Rep j x Y):
  Rep j (Mp f k x) (λi=>Function.update (F i) (K i) (Y i)):=by
 exact zr (zm (zm (zm (zm (zm zk hn) hb) hf) hk) hx)
lemma zpn(hu:Rep j u U)(hv:Rep j v V)(hz:Rep j z0 Z)(hd:Rep j δ D)(hf:Rep j f F):
  Tr j (zfq u v z0 δ f) (λi=>(∀t,U i (F i t)) ∧
   ∃k,F i k=Z i /\ ∀x,U i x->V i (Function.update (F i) k x)<=V i (F i)+D i):=by
 have c:=TQ (rep_hfin hn) hb
 have e:=P8 c (zs ℝ) hv hf
 refine za (zpl hn hb hu hf) (tr_ex _ _ _ (λi k=>F i k=Z i /\ ∀x,U i x →
  V i (Function.update (F i) k x)<=V i (F i)+D i) (rep_hfin hn) ?_)
 intro k r K hk
 refine za (ze (P8 (rep_hfin (hn.reidx r)) (hb.reidx r) (hf.reidx r) hk) (hz.reidx r))
  (tr_all _ _ _ (λi x=>U (r i) x->V (r i) (Function.update (F (r i)) (K i) x) ≤
    V (r i) (F (r i))+D (r i)) (hb.reidx r) ?_)
 intro x t Y hx
 have b:=(hb.reidx r).reidx t
 have h:=zpo ((hn.reidx r).reidx t) b ((hf.reidx r).reidx t) (hk.reidx t) hx
 exact zh (rep_truth (P8 b (zs Prop) ((hu.reidx r).reidx t) hx))
  (ple (P8 ((c.reidx r).reidx t) (zs ℝ) ((hv.reidx r).reidx t) h)
   (pa ((e.reidx r).reidx t) ((hd.reidx r).reidx t)))
end
set_option maxHeartbeats 1250000 in
lemma qnB{n:nF ℕ}{X I:oI.{0}}(u:Arr I (Arr X (ND Prop)))(v:Arr I (Arr (jC n X) (nF ℝ)))(z0:X)(L δ:nF ℝ)(gap:2*L<(n:nF ℝ)*δ)(oz:∀j,Truth (u j z0))(bd:∀j f,yM (u j) f -> |v j f| <= L):
   ∃w:Arr I (jC n X), ∀j,zfq (u j) (v j) z0 δ (w j):=by
 obtain⟨j,N,B,hn,hb⟩:=pair_rep_hy n X
 obtain⟨r,T,ht⟩:=(rep_std j Type).exists_rep I
 have n1:=hn.reidx r
 have b1:=hb.reidx r
 obtain⟨s,Z,hz⟩:=b1.exists_rep z0
 obtain⟨t,U,hu⟩:=(TQ (ht.reidx s) (TQ (b1.reidx s) (zs Prop))).exists_rep u
 have b2:=(b1.reidx s).reidx t
 have n2:=(n1.reidx s).reidx t
 have t2:=(ht.reidx s).reidx t
 obtain⟨r3,V,hv⟩:=(TQ t2 (TQ (TQ (rep_hfin n2) b2) (zs ℝ))).exists_rep v
 obtain⟨r4,l,hl⟩:=(rep_std r3.stage ℝ).exists_rep L
 obtain⟨r5,d,hd⟩:=(rep_std r4.stage ℝ).exists_rep δ
 have i':=((t2.reidx r3).reidx r4).reidx r5
 have b':=((b2.reidx r3).reidx r4).reidx r5
 have n':=((n2.reidx r3).reidx r4).reidx r5
 have z':=(((hz.reidx t).reidx r3).reidx r4).reidx r5
 have u':=((hu.reidx r3).reidx r4).reidx r5
 have v':=(hv.reidx r4).reidx r5
 have l':=hl.reidx r5
 have w:=TQ (rep_hfin n') b'
 let R:=λi=>r3 (r4 (r5 i))
 have a:∀k f,yM (u k) f -> -L<=v k f/\v k f<=L:=λk f h=>ddj.mp (bd k f h)
 have g:=(plt (pm (zs (2:ℝ)) l') (pm (phnat n') hd)).mp gap
 have o:=(tr_all _ _ _ (λi k=>U (R i) k (Z (t (R i)))) i'
   (λk q _ h=>rep_truth (P8 (b'.reidx q) (zs Prop)
    (P8 (i'.reidx q) (TQ (b'.reidx q) (zs Prop)) (u'.reidx q) h) (z'.reidx q)))).mp oz
 have e:=(tr_all _ _ _ (λi k=>∀f,(∀x,U (R i) k (f x)) →
   -l (r5 i)<=V (r4 (r5 i)) k f/\V (r4 (r5 i)) k f<=l (r5 i)) i'
    (λk q y h=>tr_all _ _ _ (λi f=>(∀x,U (R (q i)) (y i) (f x)) →
     -l (r5 (q i))<=V (r4 (r5 (q i))) (y i) f/\V (r4 (r5 (q i))) (y i) f<=l (r5 (q i))) (w.reidx q)
     (λf a _ hf=>by
      have uk:=P8 (i'.reidx q) (TQ (b'.reidx q) (zs Prop)) (u'.reidx q) h
      have vk:=P8 (i'.reidx q) (TQ (w.reidx q) (zs ℝ)) (v'.reidx q) h
      have vf:=P8 ((w.reidx q).reidx a) (zs ℝ) (vk.reidx a) hf
      have ll:=(l'.reidx q).reidx a
      exact zh (zpl ((n'.reidx q).reidx a) ((b'.reidx q).reidx a) (uk.reidx a) hf)
       (za (ple (pn ll) vf) (ple vf ll))))).mp a
 let test:=λi k f=>(∀t,U (R i) k (f t)) ∧
   ∃a,f a=Z (t (R i)) /\ ∀x,U (R i) k x->V (r4 (r5 i)) k (Function.update f a x) ≤
    V (r4 (r5 i)) k f+d i
 refine(tr_ex _ _ _ (λi g=>∀k,test i k (g k)) (TQ i' w) ?_).mpr ?_
 · intro g q y h
   refine tr_all _ _ _ (λi k=>test (q i) k (y i k)) (i'.reidx q) ?_
   intro k a K hk
   have it:=(i'.reidx q).reidx a
   have wt:=(w.reidx q).reidx a
   have bt:=(b'.reidx q).reidx a
   exact zpn ((n'.reidx q).reidx a) bt
    (P8 it (TQ bt (zs Prop)) ((u'.reidx q).reidx a) hk)
    (P8 it (TQ wt (zs ℝ)) ((v'.reidx q).reidx a) hk)
    ((z'.reidx q).reidx a) ((hd.reidx q).reidx a) (P8 it wt (h.reidx a) hk)
 · apply(g.and (o.and e)).mono
   rintro i ⟨gap',oz',bd'⟩
   exact Classical.axiomOfChoice λk=>market _ _ (oz' k) _ _ (λf h=>ddj.mpr (bd' k f h)) gap'
open NSA.ShelfModel NSA.Transfer.Prog NSA.Tiny NSA.Lift
private def zl0{k:StationField}{L:Type}(f:Row k L->Row k L)(z0:Row k L)(n:ℕ)(b ε:ℝ)(c:QuoteData)(a:Row k L):=
 a=z0 \/ ∃B,a=f B/\(∃i:ℕ,c.s.m n=2^i)/\(∀σ,Integral (B σ)) ∧
  c.x+(⨆ σ,rowHt (B σ))/n+b+ε⁻¹<=c.y
set_option maxHeartbeats 750000 in
lemma zl1{p:Params}{j:ShelfModel.Stage}{k:Sample->StationField}{L:Sample->Type}
  {book:Arr p.branch p.branch} (e:∀B,book B=p.booked B)
  {c:Quote} {a:p.branch} {F:∀i,Row (k i) (L i)->Row (k i) (L i)}
  {Z A:∀i,Row (k i) (L i)} {N:Sample->ℕ} {C:Sample->QuoteData} {D E:Sample->ℝ}
  (h:Rep j p.k k) (l:Rep j p.L L) (m:Rep j book F) (w:Rep j (0:p.branch) Z)
  (hn:Rep j p.n N) (hd:Rep j (p.logSize p.bookingNum) D) (he:Rep j (Ej 0) E)
  (hc:Rep j c C) (ha:Rep j a A):
  Tr j (p.Buys c a) (λi=>zl0 (F i) (Z i) (N i) (D i) (E i) (C i) (A i)):=by
 have t:=TQ (NF.rep_Gal h) (NF.rep_mat h l l)
 have cs:Rep j c.s (λi=>(C i).s):=zr (zm zk hc)
 have cx:Rep j c.x (λi=>(C i).x):=zr (zm zk hc)
 have cy:Rep j c.y (λi=>(C i).y):=zr (zm zk hc)
 unfold Params.Buys
 simp only[<-e]
 refine zo (ze ha w) (tr_ex _ _ _ (λi B=>A i=F i B ∧
  (∃m:ℕ,(C i).s.m (N i)=2^m)/\(∀σ,Integral (B σ)) ∧
  (C i).x+(⨆ σ,rowHt (B σ))/N i+D i+(E i)⁻¹<=(C i).y) t ?_)
 intro B r b u
 have h':=h.reidx r
 have l':=l.reidx r
 have ok:Tr r.stage (p.OkB B) (λi=>∀σ,Integral (b i σ)):=
  tr_all _ _ _ (λi σ=>Integral (b i σ)) (NF.rep_Gal h') λ _ s _ hs=>
   NF.rep_OK (h'.reidx s) (l'.reidx s) (l'.reidx s)
    (P8 ((NF.rep_Gal h').reidx s) ((NF.rep_mat h' l' l').reidx s) (u.reidx s) hs)
 have dy:Tr r.stage (p.Dyad c.s) (λi=> ∃m:ℕ,(C (r i)).s.m (N (r i))=2^m):=
  tr_ex _ _ _ (λi m=>(C (r i)).s.m (N (r i))=2^m) (zs ℕ) λ _ s _ hm=>
   ze (rep_map₂ Stamp.m ((cs.reidx r).reidx s) ((hn.reidx r).reidx s)) (ppow (zs (2:ℕ)) hm)
 have d:=pd (NF.rep_heightAll h' l' u) (phnat (hn.reidx r))
 exact za (ze (ha.reidx r) (P8 (t.reidx r) (t.reidx r) (m.reidx r) u))
  (za dy (za ok (ple (pa (pa (pa (cx.reidx r) d) (hd.reidx r)) (pii (he.reidx r))) (cy.reidx r))))
set_option maxHeartbeats 440000 in
lemma qkP(p:Params):
  ∃u:Arr Quotes (Arr p.branch (ND Prop)), ∀c a,Truth (u c a)↔p.Buys c a:=by
 obtain⟨book,e⟩:=qYd p (p.vert (p.natMat p.bookingNum))
 obtain⟨j,N,D,hn,hd⟩:=pair_rep_hy p.n (p.logSize p.bookingNum)
 obtain⟨r,E,he⟩:=(rep_std j ℝ).exists_rep (Ej 0)
 obtain⟨s,k,h⟩:=(rep_std r.stage StationField).exists_rep p.k
 obtain⟨t,L,l⟩:=(rep_std s.stage Type).exists_rep p.L
 have u:=TQ (NF.rep_Gal (h.reidx t)) (NF.rep_mat (h.reidx t) l l)
 obtain⟨a,Z,w⟩:=u.exists_rep (0:p.branch)
 obtain⟨b,F,m⟩:=((TQ u u).reidx a).exists_rep book
 let d:=λi=>r (s (t (a (b i))))
 have v:=(u.reidx a).reidx b
 obtain⟨M,mM⟩:=(TQ (zs QuoteData) (TQ v (zs Prop))).exists_represented
  (λi=>zl0 (F i) (Z (b i)) (N (d i)) (D (d i)) (E (s (t (a (b i))))))
 refine⟨M,λc A=> ?_⟩
 obtain⟨x,C,hc⟩:=(rep_std b.stage QuoteData).exists_rep c
 obtain⟨y,Q,hq⟩:=(v.reidx x).exists_rep A
 have cy:=hc.reidx y
 have hM:=P8 (zs QuoteData) (TQ (v.reidx x) (zs Prop)) (mM.reidx x) hc
 exact(rep_truth (P8 ((v.reidx x).reidx y) (zs Prop) (hM.reidx y) hq)).trans
  (zl1 (p:=p) e (((((h.reidx t).reidx a).reidx b).reidx x).reidx y)
   ((((l.reidx a).reidx b).reidx x).reidx y) ((m.reidx x).reidx y)
   (((w.reidx b).reidx x).reidx y)
   (((((((hn.reidx r).reidx s).reidx t).reidx a).reidx b).reidx x).reidx y)
   (((((((hd.reidx r).reidx s).reidx t).reidx a).reidx b).reidx x).reidx y)
   ((((((he.reidx s).reidx t).reidx a).reidx b).reidx x).reidx y) cy hq).symm
set_option maxHeartbeats 520000 in
lemma zpB(p:Params)(f:p.Cart)(i:Quota)(a:p.branch):
  p.replace f i a i=a:=by
 refine(askSt (aB (aB (aB (aB (aB (aB pS (EjN 14)) p.k) p.L) f) i) a) _).use ?_
 rintro⟨⟨⟨⟨⟨⟨_,n⟩,k⟩,L⟩,f⟩,i⟩,a⟩
 exact Function.update_self i a f
set_option maxHeartbeats 520000 in
lemma zpy(p:Params)(f:p.Cart){i j:Quota}(a:p.branch)(h:j≠i):
  p.replace f i a j=f j:=by
 revert h
 refine(askSt (aB (aB (aB (aB (aB (aB (aB pS (EjN 14)) p.k) p.L) f) i) a) j) _).use ?_
 rintro⟨⟨⟨⟨⟨⟨⟨_,n⟩,k⟩,L⟩,f⟩,i⟩,a⟩,j⟩ h
 exact Function.update_of_ne h a f
set_option maxHeartbeats 410000 in
lemma qnm{X Y:oI.{0}}(r:nF ℝ)(c:Arr Quotes (Arr X Y))(h:Arr Y (nF ℝ)):
  ∃v:Arr Quotes (Arr X (nF ℝ)), ∀q x,v q x=r*h (c q x):=by
 refine(askSt (aB (aB (aB (aB (aB pS X) Y) r) c) h) _).use ?_
 rintro⟨⟨⟨⟨⟨_,X⟩,Y⟩,r⟩,c⟩,h⟩
 exact⟨λq x=>r*h (c q x),λ _ _=>rfl⟩
set_option maxHeartbeats 450000 in
lemma zFp(p:Params)(f:p.Cart)(i:Quota)(a:p.branch):
  Mp (n:=EjN 14) (X:=p.branch) f i a=p.replace f i a:=by
 refine(askSt (aB (aB (aB (aB (aB (aB pS (EjN 14)) p.k) p.L) f) i) a) _).use ?_
 rintro⟨⟨⟨⟨⟨⟨_,n⟩,K⟩,L⟩,f⟩,i⟩,a⟩
 rfl
lemma qiq(p:Params){I:oI.{0}}(q:Arr I Quotes)(v:Arr Quotes (Arr p.Cart (nF ℝ)))(bd:∀j f,p.Filled (q j) f -> |v (q j) f| <= Ej 13):
  ∃s:Arr I p.Cart, ∀j,p.Filled (q j) (s j) ∧
   ∃i,s j i=0 /\ ∀x,p.Buys (q j) x →
    v (q j) (p.replace (s j) i x)<=v (q j) (s j)+(Ej 13)⁻¹:=by
 obtain⟨u,eu⟩:=qkP p
 have h (j:I) (a:p.branch):Truth (icomp u q j a)↔p.Buys (q j) a:=by
  rw[icomp_apply];exact eu _ _
 have g (j:I) (f:p.Cart) (hf:yM (n:=EjN 14) (icomp u q j) f):p.Filled (q j) f:=
  λi=>(h j (f i)).mp (hf i)
 obtain⟨s,hs⟩:=qnB (n:=EjN 14) (icomp u q) (icomp v q) 0 (Ej 13) ((Ej 13)⁻¹) qtI
  (λj=>(h j _).mpr (.inl rfl))
  (λj f hf=>by rw[icomp_apply];exact bd j f (g j f hf))
 refine⟨s,λj=> ?_⟩
 obtain⟨ready,i,zero,t⟩:=hs j
 refine⟨g j _ ready,i,zero,λx e=> ?_⟩
 have a:=t x ((h j x).mpr e)
 rw[icomp_apply,zFp p] at a
 exact a
def Best(c:Quote)(f:Arr Quota z.qaN):Prop:=
 z.M.Filled c f /\ ∃i:Quota,f i=0 /\ ∀a,z.M.Buys c a →
  z.bid c (z.M.replace f i a)<=z.bid c f+(Ej 13)⁻¹
lemma zpz(hf:z.M.Filled c f)(i:Quota){a}(ha:z.M.Buys c a):
   z.M.Filled c (z.M.replace f i a):=by
 intro j
 by_cases e:j=i
 · subst j
   rw[zpB z.M.toParams]
   exact ha
 · rw[zpy z.M.toParams _ _ e]
   exact hf j
lemma qir(h:z.M.Client c)(b:z.Best c f):z.M.Saturated c f:=by
 obtain⟨hf,i,zero,hb⟩:=b
 refine⟨hf,i,zero,λa ha=> ?_⟩
 exact qtF (hb a ha) (z.Qu h (z.zpz hf i ha)) (z.Qu h hf)
def sheet:=z.mesh.exists_net.choose
lemma net:z.M.Net z.sheet:=z.mesh.exists_net.choose_spec
abbrev Tests:=z.sheet.J
abbrev quote(j:z.Tests):Quote:=z.sheet.ask j
lemma X2(j:z.Tests):z.M.Client (z.quote j):=z.net.1 j
lemma zyh:∃u:(Arr z.Tests z.M.Cart), ∀j,z.Best (z.quote j) (u j):=by
 obtain⟨v,e⟩:=qnm (Ej 12) z.t.cart z.chart
 have h:∀c f,v c f=z.bid c f:=e
 obtain⟨w,a⟩:=qiq z.M.toParams z.sheet.ask v
  (λj f hf=>by rw[h];exact z.qiw (z.X2 j) hf)
 refine⟨w,λj=> ?_⟩
 obtain⟨u,i,t,b⟩:=a j
 exact⟨u,i,t,λx hx=>by simpa only[h] using b x hx⟩
def order:=z.zyh.choose
lemma saturated(j:z.Tests):z.M.Saturated (z.quote j) (z.order j):=
 z.qir (z.X2 j) (z.zyh.choose_spec j)
lemma filled(j:z.Tests):z.M.Filled (z.quote j) (z.order j):=(z.saturated j).1
end EllipticRank.Desk.Roost
open RankCircuits.NSA Pin21
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth
namespace RFS.Init
open RankCircuits Square NSA Growth ScaleSeq NumberField EllipticRank.Casting
variable{κ:ℝ}{d:Script}
open InfinitePlace in
lemma qpJ(e:Invites d):IsTotallyComplex d.K:=by
 obtain⟨i,hi⟩:=e.complex
 constructor
 intro v
 rw[<-not_isReal_iff_isComplex]
 intro h
 have g:=HY (embedding_of_isReal h) hi
 rw[map_pow,map_neg,map_one] at g
 linarith[KU (embedding_of_isReal h i)]
lemma zlE(p:HPrime)(hp:(nf d).Ram p):
  p∈Igneous.Camp.main.primes:=by
 have h:p.num <= std ((discr d.K).natAbs:ℝ):=by
  (revert hp;refine(askSt (aB pS p) _).use ?_;rintro⟨_,p⟩ hp)
  have dv:(p.val:ℤ).natAbs ∣ (discr d.K).natAbs:=Int.natAbs_dvd_natAbs.mpr hp
  rw[Int.natAbs_natCast] at dv
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero d.K)) dv
 rw[Igneous.Camp.mem_primes]
 exact h.trans (((Q_large 100000000).2.lt_of_mod
  (trop_std ((discr d.K).natAbs:ℝ)).1 (UW _).le).le)
open StageSize Igneous.Camp in
private lemma limits(big:10^12<=κ)(e:Invites d)(h:Hall)(k:Kit d.K)(u:(nf d).kits)(hk:(nf d).kitCost u=std k.cost):
  StageLimits (data κ d h u main.primes) where
 complex:=by
  dsimp only [data]
  (refine(askSt start _).use ?_;rintro _);exact qpJ e
 bound_K0:=by
  change 10^12 <= std κ/\(Grow 2 (std κ) 1)
  exact⟨by simpa only[std_pow,std_ofNat] using std_le.mpr big,by (exact(trop_std κ).left)⟩
 bar:=rfl
 n:=e.precision
 lanes:=by
  change (hcard (lanes d h):(nF ℝ))<=_
  rw[lanes,hcard_prod,UQ]
  refine(mul_le_mul h.bound e.spectators (U5 _) (UW _).le).trans ?_
  exact((Cloud_gap (i:=640000000) (j:=650000000) (by decide)).lt_of_mod
    ((X5 (Q_Cloud_gap 100000000 650000000)).mulOne (J6 _))
    (Cloud_pos _).le).le
 q_mem:=main.standard_mem two
 small:=inferInstanceAs (main.u.Light main.primes)
 num p hp:=(main.mem_primes p).mp hp
 log_dg:=by
  change U.Mod (hlog (nf d).dg)
  rw[show hlog (nf d).dg=std (Real.log (Module.finrank ℚ d.K)) by (refine(askSt start _).use ?_;rintro _);rfl]
  (exact J2 _ _)
 rd:=by
  change U.Mod (nf d).rd
  rw[show (nf d).rd=std (rdLog d.K) by (refine(askSt start _).use ?_;rintro _);rfl]
  (exact J2 _ _)
 kit:=by
  change U.Mod ((nf d).kitCost u)
  rw[hk]
  (exact J2 _ _)
 ram _:=zlE _
lemma build(big:10^12<=κ)(e:Invites d)(h:Hall):
  ∃u:Setup,u.κ=κ/\u.d=d/\u.h=h:=by
 obtain⟨k,_⟩:=AdFrame.kit d.K
 have hF:=rep_std .first (field d)
 obtain⟨u,hu⟩:=(NF.rep_kits hF).exists_represented (λ _=>k)
 have hk:=(NF.rep_kitCost hF hu).unique (rep_std .first k.cost)
 exact⟨⟨κ,d,h,e,big,u,_,limits big e h k u hk,Igneous.Camp.main.standard_mem⟩,rfl,rfl,rfl⟩
end RFS.Init
end
namespace RFS.Init
section
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
structure Port extends Play where
 W:WC d.wt
 [sound:W.Sound]
 rc:RCPortal venue W
instance rinst8b950b96:rankInstanceType (@Port.sound):= @Port.sound
namespace Port
variable(u:Port){X:u.z.C.Obj}{Y:HPrime->u.z.H.Obj}
def KR(a:u.z.curve.Bundle X Y)(A:u.W.Bundle)(l:u.rc.cold.Link X A.obj)(k:∀v,(u.rc.hot v).Link (Y (std v.1)) (A.loc v)):Prop:=
 ∃r:u.rc.Link a A,r.cold=l/\r.hot=k
variable{u}
def KR.link{a:u.z.curve.Bundle X Y}{A l k}(h:u.KR a A l k):u.rc.Link a A where
 cold:=l
 hot:=k
 fits:=by obtain⟨r,-⟩:=h;exact r.fits
 base:=by obtain⟨r,rfl,rfl⟩:=h;exact r.base
 red:=by obtain⟨r,rfl,rfl⟩:=h;exact r.red
 matchCoat:=by obtain⟨r,rfl,rfl⟩:=h;exact r.matchCoat
end Port
structure Tile (u:Port) (s:Stamp) extends toFace:u.W.Face where
 coat (w:ℝ):u.W.Coat toFace
 enf:toFace.Bases
 near:∀ᶠ v in cofinite,enf v=base v
 le_enf (v):base v<=enf v
 ram (v):(enf v).down (s.ram u.d v.1)<=base v
 fee_id (w w'):(coat w).bundle.Fee (coat w').bundle obj.id (max (w-w') 0*s.nu)
 cold:u.rc.cold.Link (u.z.X (lip s)) obj
 hot (v):(u.rc.hot v).Link (u.z.Y (lip s) (std v.1) .canon) (loc v)
 deep (v):(u.rc.hot v).Link (u.z.Y (lip s) (std v.1) .sep) (loc v)
 changeY (v):
  (hot v).map (deep v) (u.z.changeY (lip s) (std v.1) .canon .sep)=(loc v).id
 can_wire (w):u.KR (u.z.slot (lip s) (std w) .canon) (coat w).bundle cold hot
 sep_wire (w):u.KR (u.z.slot (lip s) (std w) .sep)
  ((coat w).bundle.modify enf near) cold deep
namespace Tile
variable{u:Port}{s:Stamp}(t:Tile u s)
abbrev can(w):=(t.coat w).bundle
abbrev sep(w):=(t.can w).modify t.enf t.near
def link(w):u.rc.Link (u.z.slot (lip s) (std w) .canon) (t.can w):=
 (t.can_wire w).link
def GA(w):u.rc.Link (u.z.slot (lip s) (std w) .sep) (t.sep w):=
 (t.sep_wire w).link
end Tile
structure World extends Port where
 tile (s:Stamp):Tile toPort s
end
namespace Tile
open Filter RankCircuits NSA Growth HX RankCircuits.Square
variable{u:Port}{s:Stamp}(t:Tile u s)
def action:BAction u.d t.obj:=u.rise t.cold
abbrev act:=t.action.act
def warm(v:FinPlace u.d.K)(T:u.d.Bop):(t.loc v).Hom (t.loc v):=
 (t.can 0).hot (t.can 0) (t.act T) v
end RFS.Init.Tile
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RFS.Init
section
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
open scoped CastFees
def factor(κ:ℝ):ℝ:=2*(κ+2)
def ceiling(κ:ℝ)(s:Stamp):ℝ:=factor κ*s.t^2/s.a
namespace Play
variable(u:Play)(s:Stamp)
lemma factor_pos:0<factor u.κ:=by
 unfold factor;linarith[u.big]
@[simp] theorem DG:(lip s).mu=std s.width:=by (refine(askSt start _).use ?_;rintro _);rfl
@[simp] theorem RU:(lip s).nu=std s.nu:=by (refine(askSt start _).use ?_;rintro _);rfl
lemma dim_X:(u.z.X (lip s)).dim=u.z.G.ofReal s.width:=by
 rw[u.z.dim_X (u.Q0 s),DG,ddP]
lemma YX:
  u.z.tax (lip s) <= std (ceiling u.κ s):=by
 have h:=MX (lip s).self_bounds.2
  (show 0<=u.z.K0+2 by (linarith only [u.z.bound_K0.left]))
 refine h.trans (le_of_eq ?_)
 rw[LO,YJ]
 change (std u.κ+(2:(nF ℝ)))*_=_
 (refine(askSt start _).use ?_;rintro _);unfold ceiling factor;ring
lemma Ga(w:ℝ)(X):
  (lE 2 ((u.z.slot (lip s) (std w) .canon).d X) (u.z.G.ofReal (ceiling u.κ s+max w 0*s.nu))):=by
 have h:=u.z.slot_upper_canon (u.MO s) (x:=std w) (by (exact J2 _ _)) X
 rw[RU] at h
 have e:std (ceiling u.κ s+max w 0*s.nu) =
   std (ceiling u.κ s)+max (std w) 0*(std s.nu:(nF ℝ)):=by (refine(askSt start _).use ?_;rintro _);rfl
 have b:=ddI (u.YX s) (max (std w) 0*(std s.nu:(nF ℝ)))
 apply RC.zeM (g:=u.z.u.v)
 change lE _ _ (std (ceiling u.κ s+max w 0*s.nu))
 rw[e]
 exact dd3 h (.of_le (ddI (u.YX s) _))
lemma qAU(w:ℝ):RC.Fits (u.z.slot (lip s) (std w) .canon):=by
 have hs:=u.Q0 s
 have b:(lE 2 ((u.z.slot (lip s) (std w) .canon).vol) _):=
   u.Ga s w ⊤
 refine⟨by rw[u.dim_X];exact(dcM _ _).bdd, ?_,
   ⟨_,(dcM _ _).bdd,u.Ga s w⟩⟩
 have hv:=u.z.slot_vol_canon hs (x:=std w) (by (exact J2 _ _))
 have hl:=u.z.intercept_lower hs
 rw[DG,RU] at hl
 rw[RU] at hv
 have low:lE 2 (-(u.z.G.ofReal s.width*u.z.G.ofReal s.nu) +
    u.z.G.ofReal w*u.z.G.ofReal s.nu) (u.z.slot (lip s) (std w) .canon).vol:=by
   apply RC.zeM (g:=2)
   have l:lE 2 (-(std s.width*std s.nu)) (u.z.intercept (lip s)):=Much.toWeaker hl
   have k:=dd3 ((l.add (W5 (le_refl (std w*std s.nu:nF ℝ))))) (Much.toWeaker (AlmostEq.le (dcp hv)))
   exact k
 have W:=(dcM u.z.G w).bdd
 have U:=(dcM u.z.G s.nu).bdd
 have L:=(dcM u.z.G s.width).bdd
 exact RC.qjQ low b ((L.mulOne U).negLeft.add (W.mulOne U))
   (dcM _ _).bdd
lemma width{w:ℝ}(hw:0<=w):u.z.Width (std w):=
 ⟨std_le.mpr hw,by (exact J2 _ _)⟩
lemma dim_V{w:ℝ}(hw:0<=w):(u.z.V (std w)).dim=u.z.G.ofReal w:=by
 rw[u.z.dim_V (u.width hw),ddP]
lemma qA7{w:ℝ}(hw:0<=w):RC.Fits (u.z.sec (std w)):=by
 refine⟨by rw[u.dim_V hw];exact(dcM _ _).bdd,
   by rw[u.z.sec_vol];(exact Grow.zero _),
   ⟨0,by (exact Grow.zero _),λX=> .of_le (u.z.sec_upper X)⟩⟩
lemma port[RCPortalTheory]:∃v:Port,v.toPlay=u:=by
 obtain⟨W,i,⟨P⟩⟩:=RCPortalTheory.create u.venue u.d.wt (λ _=>rfl)
  (by change Much 2 1 u.z.bar;exact Much.toWeaker (Settings.on_u u.z.toSettings).2) u.has ⟨_,_,_,u.qA7 (w:=0) AY⟩
 exact⟨@Port.mk u W i P,rfl⟩
end Play
namespace Tile
variable{u:Port}{s:Stamp}(t:Tile u s)
lemma volume:t.obj.vol=s.width:=by
 have h:=t.cold.st_vol
 rw[u.dim_X] at h
 exact h.unique (dcM _ _)
lemma upper_zero:(t.can 0).mass<=ceiling u.κ s:=by
 obtain⟨U, -,e⟩:=(t.link 0).attain (t.can 0).deg_top
 have h:=u.Ga s 0 U
 rw[max_self,zero_mul,add_zero] at h
 exact le_trans (YZ (t.link 0).bias_nonneg)
  ((e.le (dcM _ _)).mpr h)
end Tile
end
namespace Play
open Filter RankCircuits NSA Growth HX RankCircuits.Square
variable(u:Play)
lemma zMj(s:Stamp){A:u.d.R}(h:A.Good u.d.n)(x y:ℝ)(w:x+A.cost u.d.n<=y):
   (lE 2 ((u.z.slot (lip s) (std x) .canon).pole (u.z.slot (lip s) (std y) .canon)
    (u.H2 (lip s) (u.d.lift A))) ((0:u.z.G.R))):=by
 rw[u.Tj]
 let a:=u.z.ht (u.send A)
 have ha:(lE 2 a (std (A.cost u.d.n))):=u.send_ht h
 have az:0<=a:=u.z.ht_nonneg _
 have ma:u.z.u.Mod (std x+a):=(J2 _ _).add (Grow.weaken (ha.upperGrow az (trop_std _).1))
 have ok:u.z.OK (u.send A):=u.send_ok h.integral
 have p:=u.z.slot_ver (x:=std x) (u.MO s) (by (exact J2 _ _)) ma
   u.z.worn_canon u.z.worn_canon ok (.of_le AY) (λ _ _=>ok.flies ..)
 have q:=(u.z.slot_price_width (y:=std y) (u.Q0 s) ma (by (exact J2 _ _))
   u.z.worn_canon).comp p
 rw[Hom.id_comp,zero_add] at q
 have hw:=(((M3 x).add (M3 _)).le (M3 y)).mp w
 rw[show (lip s).nu=std s.nu by (refine(askSt start _).use ?_;rintro _);rfl] at q
 have hx:lE 2 (std x+a) (std y):=
   ((W5 (le_refl (std x:nF ℝ))).add ha).trans hw
 have k:Much 2 (max (std x+a - std y) 0*std s.nu) 1:=
   Much.mul_bounded hx (trop_std _).1
 rw[max_comm] at k
 apply RC.zeM (g:=2)
 exact dd3 (Much.toWeaker q.pole) (C5 k).le
end RFS.Init.Play
end
namespace RFS.Init.Tile
open Filter RankCircuits NSA Growth HX RankCircuits.Square Play
variable{u:Port}{s:Stamp}(t:Tile u s)(v:FinPlace u.d.K)
lemma pO:(t.hot v).base=t.base v:=(t.link 0).base v
lemma Cz:(t.deep v).base=t.enf v:=(t.GA 0).base v
def Z4(T:u.d.Bop)(g:(t.loc v).Hom (t.loc v)):Prop:=
 ∀w w',(t.can w).Sync (t.can w') (t.act T) v g
variable{T:u.d.Bop}
lemma wZ(h:T.Rat)(k:u.Flies (lip s) v.1 .sep .sep T):
  t.Z4 v T ((t.deep v).map (t.deep v) (u.F5 _ _ _ _ T)):=
 λw w'=>without_expected_type (t.GA w).sync (t.GA w') v
  (u.z.slot_spec_br (u.Q0 _) (u.has _) _ _ u.z.valid_sep u.z.valid_sep (u.FA h) k)
lemma Ys(h:T.Rat)(k:u.Flies (lip s) v.1 .canon .canon T):
  t.Z4 v T ((t.hot v).map (t.hot v) (u.F5 _ _ _ _ T)):=
 λw w'=>without_expected_type (t.link w).sync (t.link w') v
  (u.z.slot_spec_br (u.Q0 _) (u.has _) _ _ u.z.valid_canon u.z.valid_canon (u.FA h) k)
lemma qes(h:T.Rat)(k:u.Flies (lip s) v.1 .canon .sep T):
  t.Z4 v T ((t.hot v).map (t.deep v) (u.F5 _ _ _ _ T)):=
 λw w'=>without_expected_type (t.link w).sync (t.GA w') v
  (u.z.slot_spec_br (u.Q0 _) (u.has _) _ _ u.z.valid_canon u.z.valid_sep (u.FA h) k)
variable{t v}{g:(t.loc v).Hom (t.loc v)}
lemma Z4.eq(h:t.Z4 v T g):t.warm v T=g:=
 (h 0 0).hot
lemma Z4.warm(h:t.Z4 v T g):t.Z4 v T (t.warm v T):=
 h.eq.symm ▸ h
lemma Z4.mul{U:u.d.Bop}{g':(t.loc v).Hom (t.loc v)}(h:t.Z4 v T g)(k:t.Z4 v U g')(ht:T.Rat)(hu:U.Rat):
  t.Z4 v (T*U) (g*g'):=by
 intro w w'
 rw[act,t.action.act_mul ht hu]
 exact(h 0 w').comp (k w 0)
lemma Z4.div{U:u.d.Bop}(e:Tower.Iso (t.loc v) (t.loc v))(h:t.Z4 v T e.hom)(k:t.Z4 v (T*U) g)(ht:T.Rat)(hu:U.Rat):
  t.Z4 v U (e.inv.comp g):=by
 intro w w'
 refine(h w' 0).of_comp_injective e.bijective.1 ?_
 rw[show (t.act T).comp (t.act U)=t.act (T*U) from (t.action.act_mul ht hu).symm,
   show e.hom.comp (e.inv.comp g)=g from Tower.Hom.ext λx=>e.right (g x)]
 exact k w 0
end RFS.Init.Tile
section
open RankCircuits.NSA.Pin21
namespace RFS.Init
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace Play
open ScaleSeq
lemma qmF(s:Stamp)(j:ℤ)(h:s.t=2^j)(n:ℕ)(hj:0<=n+j):
   ∃m:ℕ, ⌈((2^n:ℕ):ℝ)*s.t⌉₊ = 2^m:=by
 refine⟨(n+j).toNat, ?_⟩
 suffices ((2^n:ℕ):ℝ)*s.t=((2^(n+j).toNat:ℕ):ℝ) by rw[this,Nat.ceil_natCast]
 rw[h]
 push_cast
 rw[<-zpow_natCast,<-zpow_add₀ (by norm_num),
   <-zpow_natCast,Int.toNat_of_nonneg hj]
lemma qwl(u:Play)(s:Stamp)(j:ℤ)(h:s.t=2^j):
  u.z.Dyad (lip s):=by
 unfold Params.Dyad
 rw[show u.z.n=2^Qbits 1000000000 from u.invites.precision]
 have hj:std (- (j:ℝ))<=(Qbits 1000000000:(nF ℝ)):=by
  exact((logQ_large 1000000000).2.1.lt_of_mod
   (trop_std _).1 (logQ_large _).1.le).le.trans (Qbits_cmp _).1
 (revert hj;refine(askSt (aB pS (Qbits 1000000000)) _).use ?_;rintro⟨_,cap0⟩ hj)
 exact qmF s j h _ (neg_le_iff_add_nonneg.mp (by exact_mod_cast hj))
lemma zHr(u:Play)(s:Stamp):
  ∃t:Stamp,s<=t/\u.z.Dyad (lip t)/\ceiling u.κ t<=4*ceiling u.κ s:=by
 obtain⟨j,h,k⟩:=exists_mem_Ico_zpow s.t_pos (show (1:ℝ)<2 by norm_num)
 let t:={ s with t:=2^(j+1),t_pos:=by positivity }
 have ht:t.t<=2*s.t:=by
  change (2:ℝ)^(j+1)<=_
  rw[zpow_add₀ (by norm_num),zpow_one];linarith
 refine⟨t,⟨Band.subset_iff.mpr ⟨AY,AY⟩,k.le⟩,u.qwl t (j+1) rfl, ?_⟩
 refine(LY
  (MX (pow_le_pow_left₀ t.t_pos.le ht 2) u.factor_pos.le)
  s.pos.le).trans ?_
 unfold ceiling
 exact(le_of_eq (by ring))
end RFS.Init.Play
end
section
open RankCircuits.Growth
namespace RFS.Init
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
lemma OC:∀{s t},s<=t->lip s<=lip t:=by
 intro s t h;exact std_le.mpr h
namespace World
variable(u:World){s t:Stamp}
def res(s t):(RFS.Stage.Obj.Hom ((u.tile s).obj) ((u.tile t).obj)):=
 (u.tile s).cold.map (u.tile t).cold (u.z.res (lip s) (lip t))
def rhot(s t v):(RFS.Tower.Hom ((u.tile s).loc v) ((u.tile t).loc v)):=
 ((u.tile s).hot v).map ((u.tile t).hot v) (u.z.resY (lip s) (lip t) (std v.1) .canon)
lemma res_surj(h:t <= s):Function.Surjective (u.res s t):=
 (u.tile s).cold.surjective (u.tile t).cold (u.z.res_surj (u.Q0 s) (OC h))
lemma res_act(h:t <= s){T:u.d.Bop}(k:T.Rat):
  (u.res s t).comp ((u.tile s).act T)=((u.tile t).act T).comp (u.res s t):=by
 change (u.res s t).comp ((u.tile s).cold.map _ (u.H2 _ T)) =
  ((u.tile t).cold.map (u.tile t).cold (u.H2 _ T)).comp _
 rw[res,<-dcD,<-dcD,
   u.zgg (u.Q0 s) (OC h) k]
lemma spec(h:t <= s)(w w' v):
  ((u.tile s).can w).Spec ((u.tile t).can w') (u.res s t) v (u.rhot s t v):=
 ((u.tile s).link w).spec ((u.tile t).link w') v
  (u.z.slot_spec_res (M:= .canon) (u.Q0 s) (OC h) (u.has v.1) _ _ u.z.valid_canon)
lemma spec_sep(h:t <= s)(w w' v):
  ((u.tile s).sep w).Spec ((u.tile t).sep w') (u.res s t) v (u.rhot s t v):=by
 have hs:((u.tile s).sep w).Spec ((u.tile t).sep w') (u.res s t) v _:=
  ((u.tile s).GA w).spec ((u.tile t).GA w') v
   (u.z.slot_spec_res (M:= .sep) (u.Q0 s) (OC h) (u.has v.1) _ _ u.z.valid_sep)
 have g:((u.tile s).sep w).Sync ((u.tile t).sep w') (u.res s t) v (u.rhot s t v):=
  (u.spec h w w' v).sync
 rwa[g.unique hs.sync]
lemma onto(h:t <= s)(v):
  (u.rhot s t v).Onto ((u.tile s).base v) ((u.tile t).base v):=by
 have eq:=(u.z.resY_surj_canon (u.Q0 s) (OC h) (u.has v.1)).range
 have k:=(((u.tile s).link 0).hot v).zaJ (((u.tile t).link 0).hot v)
  (u.z.resY (lip s) (lip t) (std v.1) .canon) (eq.symm ▸ RC.brief_top)
 erw [eq,<-RC.Heat.Link.base,
  ((u.tile s).link 0).base,((u.tile t).link 0).base] at k
 exact k
lemma res_fee(h:t <= s)(w):
  ((u.tile s).sep w).Fee ((u.tile t).sep w) (u.res s t) (ceiling u.κ t):=by
 have b:=u.z.slot_res (u.Q0 s) (OC h) (x:=std w) (by (exact J2 _ _)) u.z.worn_sep
 exact((u.tile s).GA w).fee ((u.tile t).GA w) _ (by exact RC.zeM (dd3 b.pole (.of_le (u.YX t))))
end RFS.Init.World
end
namespace RFS.Init.Tile
open Filter RankCircuits NSA Growth HX RankCircuits.Square Conjectures.Bsd.SeedC03.HeckeWeil.AR Topology
section
variable{H:Stage}[H.Strict]{M:H.Motion}{X:Tower M}{L K:X.Lat}{d:ℝ}
private lemma le_down(h:∀w,w<d->L<=K.down w):L<=K.down d:=by
 rw[<-sup_eq_right]
 symm
 refine eq_of_len_eq le_sup_right (UJ (len_mono le_sup_right) ?_)
 have c:Continuous (λw=>len (K.down w)):=by simp_rw [Tower.Lat.len_down];fun_prop
 exact ge_of_tendsto (c.continuousWithinAt (s:=Set.Iio d) (x:=d))
  (eventually_nhdsWithin_of_forall (λw hw=>len_mono (sup_le (h w hw) (K.down_anti hw.le))))
lemma down_le(h:∀w,d<w->K.down w<=L):K.down d<=L:=by
 have a:K<=L.down (-d):=le_down λw hw=>by
  simpa only[Tower.Lat.down_down,neg_add_cancel,Tower.Lat.down_zero] using
   Tower.Lat.down_mono w (h (-w) (lt_neg.mpr hw))
 simpa only[Tower.Lat.down_down,neg_add_cancel,Tower.Lat.down_zero] using Tower.Lat.down_mono d a
end
open Play
variable{u:Port}{s:Stamp}(t:Tile u s)(v:FinPlace u.d.K)
def span(d:ℝ):=
 (u.F5 (lip s) v.1 .canon .canon (u.mint v.1 d)).range
def DQ(d:ℝ):=(t.hot v).lat (span (s:=s) v d)
lemma Kv(w:ℝ):
  RC.Brief ((u.z.Y (lip s) (std v.1) .canon).rollIm (u.z.G.res (std w))):=by
 rw[ddP]
 exact RC.brief_rollIm _ (dcM _ w).bdd
lemma zBH{d:ℝ}(hd:0<=d){w:ℝ}(hw: -s.lo v.1 (-d)<w):
  (u.z.Y (lip s) (std v.1) .canon).rollIm (u.z.G.res (std w)) <= span v d:=
 u.qWp s v.1 (.inl rfl) hd hw
lemma Da{d:ℝ}(hd:0<=d):RC.Brief (span (s:=s) v d):=by
 obtain⟨w,hw⟩:=exists_gt (-s.lo v.1 (-d))
 exact(Kv v w).mono (zBH v hd hw)
lemma qMz{w:ℝ}(hw:0<=w):
  (t.hot v).lat ((u.z.Y (lip s) (std v.1) .canon).rollIm (u.z.G.res (std w))) =
   (t.base v).down w:=by
 rw[ddP,<-t.pO]
 exact(t.hot v).base_down hw
variable{d:ℝ}
lemma zBK(hd:0<=d):t.DQ v d<=t.base v:=by
 rw[<-t.pO]
 exact(t.hot v).lat_le_base (Da v hd)
lemma zBL(hd:0<=d):
  t.DQ v d<=(t.base v).down (s.lo v.1 d):=by
 refine le_down λw hw=> ?_
 rcases le_total w 0 with h|h
 · exact(t.zBK v hd).trans (by simpa using (t.base v).down_anti h)
 rw[<-t.qMz v h]
 exact(t.hot v).lat_le (Da v hd) (u.qWq s v.1 (.inl rfl) hd hw)
lemma zBJ(hd:0<=d):
  (t.base v).down (-s.lo v.1 (-d))<=t.DQ v d:=by
 have h:s.lo v.1 (-d)<=0:=sub_nonpos.mpr <|
  (dcB _ _).trans <| (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) s.pos.le).trans <|
  HK (TZ s.t_pos.le (prime_log_pos _).le) s.pos.le
 refine down_le λw hw=> ?_
 rw[<-t.qMz v ((neg_nonneg.mpr h).trans hw.le)]
 exact(t.hot v).lat_le (Kv v w) (zBH v hd hw)
lemma wY(hd:0<=d):
  (t.warm v (u.mint v.1 d)).Onto (t.base v) (t.DQ v d):=by
 rw[(t.Ys v (u.XO _ _) (u.PT _ _ _ hd)).eq,<-t.pO]
 exact(t.hot v).zaJ _ _ (Da v hd)
lemma zMS(hd:0<=d):
  ∃e:Tower.Iso (t.loc v) (t.loc v),e.hom=t.warm v (u.mint v.1 d):=by
 obtain⟨e,h,-⟩:=(t.wY v hd).iso rfl
 exact⟨e,h⟩
lemma vY{T:u.d.Bop}(h:T.Rat):
  t.Z4 v T (t.warm v T):=by
 obtain⟨d,hd,c⟩:=u.qBK (lip s) v.1 h
 obtain⟨e,he⟩:=t.zMS v hd
 have k:=u.XO v.1 d
 have p:t.Z4 v (u.mint v.1 d) e.hom:=he.symm ▸
  (t.Ys v k (u.PT _ _ _ hd)).warm
 exact(Z4.div e p (t.wZ v (k.mul h) c) k h).warm
lemma zMV{T U:u.d.Bop}(h:T.Rat)(k:U.Rat):
  t.warm v (T*U)=t.warm v T*t.warm v U:=
 ((t.vY v h).mul (t.vY v k) h k).eq
end Tile
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace World
variable(u:World){s l r:Stamp}
private def radius(s v)(c:(nF ℝ)):(RFS.Tower.Hom ((u.tile s).loc v) ((u.tile s).loc v)):=
 ((u.tile s).hot v).map ((u.tile s).hot v) (u.z.radY (lip s) (std v.1) .canon c)
lemma zwQ(s v c):
  (u.radius s v c).Sends ((u.tile s).base v) ((u.tile s).base v):=by
 have k:((u.tile s).hot v).base=(u.tile s).base v:=((u.tile s).link 0).base v
 rw[<-k]
 exact((u.tile s).hot v).sends ((u.tile s).hot v) _
private lemma through(h:l <= s)(v c x):
  u.rhot s l v (u.radius s v c x)=u.radius l v c (u.rhot s l v x):=by
 rw[<-ddL,<-ddL]
 unfold radius rhot
 rw[<-ddB,<-ddB,
   u.z.resY_radY (u.Q0 s) (OC h) (u.has v.1) u.z.valid_canon c]
lemma zqr(h:Stamp.Bifurcates s l r)(v):
  ∀y∈(u.tile l).base v, ∀z∈(u.tile r).base v,
    ∃x∈(u.tile s).base v,u.rhot s l v x=y/\u.rhot s r v x=z:=by
 let c:=(lip l).b
 have mid:c=(lip r).a:=by simp[c,h.mid]
 have left:u.radius l v c=((u.tile l).loc v).id:=by
  rw[radius,(u.z.radY_on (u.Q0 l) (u.has v.1) u.z.valid_canon).of_ge (by exact AY),
    RC.Heat.Link.map_id]
 have right:u.radius r v c=0:=by
  rw[radius,(u.z.radY_on (u.Q0 r) (u.has v.1) u.z.valid_canon).of_le mid.le,
    RC.Heat.Link.map_zero]
 intro y hy z hz
 obtain⟨a,ha,rfl⟩:=(u.onto h.upper v).lift z hz
 obtain⟨b,hb,eb⟩:=(u.onto h.lower v).lift _
  (((u.tile l).base v).sg.sub_mem hy ((u.onto h.lower v).sends ha))
 refine⟨_,((u.tile s).base v).sg.add_mem (u.zwQ s v c hb) ha, ?_, ?_⟩
 · rw[map_add,u.through h.lower,left,Tower.id_apply,eb,sub_add_cancel]
 ·rw[map_add,u.through h.upper,right,Tower.Hom.zero_apply,zero_add]
end RFS.Init.World
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RFS.Init
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace Port
variable(u:Port)(s:Stamp)
abbrev oS(w:ℝ):=u.z.slot (lip s) (std w) .canon
abbrev UE(w:ℝ):=u.z.slot (lip s) (std w) .sep
abbrev turn(p):=u.z.changeY (lip s) p .canon .sep
lemma short(w):RC.ShortShrink (u.UE s w) (u.oS s w) (u.turn s):=by
 have hs:=u.Q0 s
 have fin:Set.Finite {p | ¬ Unram u.d.K p}:=cofinite_unram u.d.K
 refine .mk' (u.z.slot_shrink hs _ u.z.worn_canon u.z.worn_sep (u.z.under_sep _))
   (u.kS s) fin.toFinset ?_
 intro p hp k
 rcases u.escape p with ⟨q,n,e⟩|h
 · exact(k q (fin.mem_toFinset.mpr n) e).elim
 have has:u.z.Has p:=u.z.roof.pays_subset hp
 have e:=u.z.changeY_comp hs has u.z.valid_sep u.z.valid_canon u.z.valid_sep
   (u.fade _ _ h) (u.z.under_sep _ p has)
 rw[u.z.changeY_self hs has u.z.valid_sep] at e
 apply Hom.Surjective.range
 intro _ a
 refine⟨u.z.changeY (lip s) p .sep .canon a, ?_⟩
 have z:=Hom.congr e a
 erw [Hom.comp_apply,ddH] at z
 exact z
lemma qA8(w):RC.Fits (u.UE s w):=
 (u.qAU s w).larger u.rc (u.short s w)
lemma cost{A B:u.W.Bundle}(w w')(l:u.rc.Link (u.oS s w) A)(m:u.rc.Link (u.oS s w') B):
  A.Fee B (l.cold.map m.cold (Hom.id _)) (max (w-w') 0*s.nu):=by
 have b:=(u.z.slot_price_width (u.Q0 s) (x:=std w) (y:=std w')
  (J2 _ _) (J2 _ _) u.z.worn_canon).pole
 rw[Play.RU,max_comm,show max (std w - std w':(nF ℝ)) 0*std s.nu =
  std (max (w-w') 0*s.nu) by (refine(askSt start _).use ?_;rintro _);rfl] at b
 unfold oS at *
 exact l.fee m _ (by exact RC.zeM b)
lemma depth{A:u.W.Bundle}(l:u.rc.Link (u.UE s 0) A)(v):
  (A.base v).down (s.ram u.d v.1)<=l.zyz (u.turn s) v:=by
 apply Tile.down_le
 intro w h
 rw[<-l.base v,<-RC.Heat.Link.base_down _ ((s.ram_nonneg ..).trans h.le)]
 apply RC.Heat.Link.lat_le _ (RC.brief_rollIm _ (dcM _ _).bdd)
 rw[<-ddP]
 exact u.range_changeY s v.1 h
def zvz{F:u.W.Face}(a:u.rc.Seed (u.UE s 0) F)(w):
  u.rc.Seed (u.UE s w) F where
 cold:=a.cold
 hot:=a.hot
 fits:=u.qA8 s w
 base:=a.base
 red v U:=by
  have e:(u.UE s w).red (std v.1)=(u.UE s 0).red (std v.1):=
   (u.z.slot_red (M:= .sep) (u.Q0 s) (u.has v.1) _ u.z.valid_sep).trans
    (u.z.slot_red (M:= .sep) (u.Q0 s) (u.has v.1) _ u.z.valid_sep).symm
  rw[e];exact λ{_ _} b c=>a.red v U b c
lemma zHY{F:u.W.Face}(a:u.rc.Seed (u.UE s 0) F):
   Nonempty (Tile u s):=by
 let l w:=u.rc.link (u.zvz s a w)
 let B w:=(l w).shrunk (u.short s w)
 let m w:=(l w).shrink (u.short s w)
 refine⟨{
   toFace:=(B 0).face
   coat:=λw=>(B w).coat
   enf:=F.base
   near:=((l 0).zyG (u.short s 0)).mono (λ _ h=>h.symm)
   le_enf:= ?_
   ram:=u.depth s (l 0)
   fee_id:= ?_
   cold:=a.cold
   hot:=(m 0).hot
   deep:=a.hot
   changeY:=(l 0).zyF (u.short s 0)
   can_wire:=λw=>⟨m w,rfl,rfl⟩
   sep_wire:=λw=>⟨l w,rfl,rfl⟩
 }⟩
 · intro v
   rw[<-a.base v]
   exact(a.hot v).lat_le_base (u.kS s v.1)
 · intro w w'
   change (B w).Fee (B w') F.obj.id _
   rw[<-a.cold.map_id]
   exact u.cost s w w' (m w) (m w')
lemma qGU:Nonempty (Tile u s):=
 u.zHY s (u.rc.origin _ (u.qA8 s 0))
end Port
lemma Play.world[RCPortalTheory](u:Play):∃v:World,v.toPlay=u:=by
 obtain⟨v,rfl⟩:=u.port
 exact⟨⟨v,λs=>Classical.choice (v.qGU s)⟩,rfl⟩
end RFS.Init
end
namespace RFS.Init.Tile
open Filter RankCircuits NSA Growth HX RankCircuits.Square Play
variable{u:Port}{s:Stamp}(t:Tile u s)(v:FinPlace u.d.K)
lemma zMU{m:Mode}(hm:Plain m)
  (l:(u.rc.hot v).Link (u.z.Y (lip s) (std v.1) m) (t.loc v))
  (align:∀{A:u.d.Bop},A.Rat->u.Flies (lip s) v.1 m .sep A →
   t.Z4 v A (l.map (t.deep v) (u.F5 _ _ _ _ A)))
  {T:u.d.Bop} (h:T.Rat) (g:u.Preserves v.1 m T v.2):
  (t.warm v T).Sends l.base l.base:=by
 obtain⟨d,hd,c₀⟩:=u.qBK (lip s) v.1 h
 have c:=u.qBO _ _ hm c₀
 have a:=u.qBM _ _ (u.Q0 s) hm h hd c g
 have b:=HY (l.map (t.deep v)) a
 have p:=u.XO v.1 d
 have pe:l.map l ((u.venue.panels v.1).proj v.2 _)=(t.loc v).id:=u.rc.panel v l
 rw[l.map_comp l,l.map_comp l,<-(align (p.mul h) c).eq,
  <-(align p (u.qBU _ _ hm (u.PT _ _ _ hd))).eq,pe,
  t.zMV v p h] at b
 obtain⟨e,he⟩:=t.zMS v hd
 rw[<-he] at b
 intro x hx
 have hb:=e.bijective.1 (HY (λf=>f x) b)
 rw[show (t.warm v T) x=_ from hb]
 exact l.sends l _ hx
lemma enf_maps{T:u.d.Bop}(h:T.Rat)(k:T.IntegralAt v.2):
  (t.warm v T).Sends (t.enf v) (t.enf v):=by
 rw[<-t.Cz]
 have ne:Mode.sep≠Mode.canon:=by (refine(askSt start _).use ?_;rintro _);simp
 exact t.zMU v (.inr rfl) _ (t.wZ v) h ⟨k,λe=>(ne e).elim⟩
lemma base_maps{T:u.d.Bop}(h:T.Rat)(k:T.IntegralAt v.2)(m:T.BlockConst v.2):
  (t.warm v T).Sends (t.base v) (t.base v):=by
 rw[<-t.pO]
 exact t.zMU v (.inl rfl) _ (t.qes v) h ⟨k,λ _=>m⟩
lemma zMW:t.warm v 1=1:=by
 apply(t.vY v u.d.rat_one 0 0).unique
 rw[act,t.action.act_one]
 exact((t.can 0).spec_id v).sync
private lemma cancel(d:ℝ):
  t.warm v (u.mint v.1 d)*t.warm v (u.mint v.1 (-d))=1:=by
 rw[<-t.zMV v (u.XO _ _) (u.XO _ _),mint,mint,<-map_mul,<-u.d.pow_add,add_neg_cancel,u.d.pow_zero,map_one,t.zMW]
lemma zMT(d:ℝ):
  (t.warm v (u.mint v.1 d)).Sends (t.base v) ((t.base v).down (s.lo v.1 d)):=by
 rcases le_total 0 d with h|h
 · exact(t.wY v h).sends.mono AY (t.zBL v h)
 have z:=neg_nonneg.mpr h
 have r:t.base v<=(t.DQ v (-d)).down (s.lo v.1 d):=by
  simpa[Tower.Lat.down_down] using Tower.Lat.down_mono (s.lo v.1 d) (t.zBJ v z)
 intro x hx
 obtain⟨y,hy,rfl⟩:=((t.wY v z).down (s.lo v.1 d)).lift x (r hx)
 rw[show (t.warm v _) (t.warm v _ y)=y from HY (λf=>f y) (t.cancel v d)]
 exact hy
def board:Board u.d u.W s where
 toFace:=t.toFace
 toBAction:=t.action
 coat:=t.coat
 enf:=t.enf
 enf_fin:=t.near
 hot:=t.warm
 sync h w w' v:=t.vY v h w w'
 pow_pos v _ h:=(t.wY v h).sends.mono AY (t.zBK v h)
 pow_lo:=t.zMT
lemma olden:t.board.Olden where
 rank_vert p h:=(u.zqR t.cold).range h p
 integral h w w' hw:=without_expected_type
  (t.link w).integral (t.link w') _ (u.zMj s h w w' hw)
 enf_maps h v:=t.enf_maps v h
 base_maps h v:=t.base_maps v h
lemma footprint(U):
  (t.deep v).Models (u.z.paint _ _ .sep U) (t.red v (t.cold.cut U)):=by
 intro _ _ a b
 have h:=(t.GA 0).red v U a b
 rw[u.z.slot_red (M:=.sep) (u.Q0 s) (u.has _) _ u.z.valid_sep] at h
 exact h
def slip:GaugeSlip u.rc s t.toFace t.enf t.action t.warm where
 cold:=t.cold
 can:=t.hot
 sep:=t.deep
 base_can:=t.pO
 base_sep:=t.Cz
 changeY:=t.changeY
 red:=t.footprint
 H2 _:=rfl
 F5 h v:=(t.wZ v h.rat (u.flies_sep _ _ h.integralAt)).eq.symm
end Tile
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
namespace World
variable(u:World){s t:Stamp}
lemma zpW(h:t <= s):
  (u.tile s).board.Inter (u.tile t).board (u.res s t):=
 λ _ _=>u.res_act h (u.d.rat_lift (u.d.rat_pow ..))
lemma radial(X:∀s,(u.tile s).obj.Cut)(r:ℝ)(st:∀s,(u.tile s).board.Stable (X s))(l:∀s,len (X s)=s.width*r)(send:∀{s t},t <= s->(u.res s t).map (X s)<=X t)(s):(u.tile s).board.Cal (X s):=by
 refine Board.calibrate (λs=>(u.tile s).board) X r st l ?_ s
 intro s t v h i
 refine Board.rate_pair (u.zpW h.lower) (u.zpW h.upper)
   (u.spec h.lower 0 0 i) (u.spec h.upper 0 0 i) (u.zqr h i)
   ?_ (send h.lower) (send h.upper) ?_ (st s) (st t) (st v)
 · change (u.tile s).obj.vol=(u.tile t).obj.vol+(u.tile v).obj.vol
   rw[Tile.volume,Tile.volume,Tile.volume,h.width]
 · change len (X s)=len (X t)+len (X v)
   rw[l,l,l,h.width,AV]
def old(s:Stamp):Plate u.d u.W s where
 toBoard:=(u.tile s).board
 calibrated:=u.radial (λ _=>⊤) 1 (λt=>(u.tile t).board.stable_top)
  (λt=>by rw[XU];exact(u.tile t).volume)
  (λ _=>le_top) s
 fee_id w w':=by
  rw[show (u.tile s).board.obj.vol=s.width from (u.tile s).volume,s.rate_mul]
  exact(u.tile s).fee_id w w'
 fee_pow:=(u.tile s).olden.power
 pow_other:=(u.tile s).olden.pow_other
 le_enf:=(u.tile s).le_enf
 ram:=(u.tile s).ram
end World
structure World.Wrap (u:World) (s:Stamp) where
 thick:Stamp
 le:s<=thick
 dress:(u.old thick).Dress (u.old s) (u.res thick s)
 upper:(dress.plate.can 0).mass<=6*ceiling u.κ s
structure Cutting extends World where
 wrap (s):toWorld.Wrap s
namespace Cutting
variable(u:Cutting){s t:Stamp}
def plate(s):Plate u.d u.W s:=(u.wrap s).dress.plate
lemma volume(s):(u.plate s).obj.vol=s.width:=(u.tile s).volume
lemma full(s):(u.plate s).Full:=(u.wrap s).dress.full
lemma upper(s w):
  ((u.plate s).can w).mass<=w*s.nu+6*ceiling u.κ s:=by
 rw[(u.plate s).mass_width 0 w,Plate.capacity,u.volume,s.rate_mul,sub_zero]
 rw[GV _ (w*s.nu)]
 exact CZ AY (u.wrap s).upper
lemma rsync(h:t <= s)(w w' v):
  ((u.plate s).can w).Sync ((u.plate t).can w') (u.res s t) v (u.rhot s t v):=
 WC.Bundle.Sync.recoat
  (A:=(u.tile s).can w) (B:=(u.tile t).can w')
  (a:=(u.plate s).coat w) (b:=(u.plate t).coat w')
  (u.spec h w w' v).sync
  ((u.wrap s).dress.spec w v).sync
  ((u.wrap t).dress.inv w' v).sync
end RFS.Init.Cutting
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RFS.Init
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
structure Strip (u:Cutting) (x:(nF ℝ)) where
 width:u.z.Width x
 bdd:(Grow 2 x 1)
 B:u.W.Bundle
 link:u.rc.Link (u.z.sec x) B
variable{u:Cutting}
section
variable{x:(nF ℝ)}
namespace Strip
set_option maxHeartbeats 390000 in
lemma exists_of(u:Cutting)(h:0<=x)(b:(Grow 2 x 1)):Nonempty (Strip u x):=by
 have hx:u.z.Width x:=⟨h,Grow.weaken b⟩
 have r:eG 2 x (u.z.G.res x).val:=
  Much.toWeaker (A1 (Grow.weaken b))
 have f:RC.Fits (u.z.sec x):=
  ⟨by rw[u.z.dim_V hx];exact r.grow b,by rw[u.z.sec_vol];(exact Grow.zero _),
   ⟨0,by (exact Grow.zero _),λX=> .of_le (u.z.sec_upper X)⟩⟩
 obtain⟨B,⟨l⟩⟩:=u.rc.has _ f
 exact⟨⟨hx,b,B,l⟩⟩
variable(X:Strip u x)
lemma vol:HasSt x X.B.obj.vol:=by
 have h:=X.link.cold.st_vol
 rw[u.z.dim_V X.width] at h
 have p:eG 2 x (u.z.G.res x).val:=
  Much.toWeaker (A1 (Grow.weaken X.bdd))
 exact p.trans h
lemma semistable:X.B.Semistable:=
 X.link.semistable (λU=> .of_le (u.z.sec_upper U)) (by rw[u.z.sec_vol];(apply W5;linarith only[]))
def ev(s:Stamp):(RFS.Stage.Obj.Hom X.B.obj ((u.plate s).obj)):=
 X.link.cold.map (u.tile s).cold (u.z.ev (lip s) x)
def ey(s:Stamp)(v:FinPlace u.d.K):
  (RFS.Tower.Hom (X.B.loc v) ((u.plate s).loc v)):=
 (X.link.hot v).map ((u.tile s).hot v) (u.z.ey (lip s) (std v.1) x)
lemma sync(s w v):X.B.Sync ((u.plate s).can w) (X.ev s) v (X.ey s v):=by
 have h:X.B.Sync ((u.tile s).can w) (X.ev s) v (X.ey s v):=
  X.link.sync ((u.tile s).link w) v
   (u.z.slot_spec_ev (u.Q0 s) (u.has v.1) X.width (std w))
 exact WC.Bundle.Sync.recoat (A:=X.B) (B:=(u.tile s).can w) (a:=X.B.coat) (b:=(u.plate s).coat w) h
  (X.B.spec_id v).sync ((u.wrap s).dress.inv w v).sync
lemma res_ev{s t}(h:t <= s):(u.res s t).comp (X.ev s)=X.ev t:=by
 change ((u.tile s).cold.map (u.tile t).cold _).comp
  (X.link.cold.map (u.tile s).cold (u.z.ev _ _))=_
 rw[<-dcD,u.z.res_ev (u.Q0 s) (OC h) X.width]
 rfl
lemma ev_inj(s:Stamp)(h:x <= std s.width):
  Function.Injective (X.ev s):=
 X.link.cold.injective (u.tile s).cold
  (u.z.ev_inj (u.Q0 s) X.width (by rw[Play.DG];exact W5 h))
lemma ev_surj(s:Stamp)(h:std s.width<=x):
  Function.Surjective (X.ev s):=
 X.link.cold.surjective (u.tile s).cold
  (u.z.ev_surj (u.Q0 s) X.width (by rw[Play.DG];exact W5 h))
lemma faithful:∃s:Stamp,Function.Injective (X.ev s):=by
 obtain⟨r,h⟩:=bdd_by_real X.bdd
 obtain⟨n,hn⟩:=exists_nat_gt r
 refine⟨Stamp.long n,X.ev_inj _ ((le_abs_self _).trans (h.trans ?_))⟩
 rw[Stamp.long_width]
 change std r<=(std (n+1:ℝ):(nF ℝ))
 exact std_le.mpr (by linarith)
lemma integral{w:ℝ}(s:Stamp)(h:x <= std w):
  X.B.Integral ((u.plate s).can w) (X.ev s):=by
 have k (t:Stamp):X.B.Integral ((u.old t).can w) (X.ev t):=by
  have q:=u.z.slot_ev (u.MO t) X.width (y:=std w) (J2 _ _) (W5 h)
  exact X.link.integral ((u.tile t).link w) (u.z.ev (lip t) x) (by exact RC.zeM q.pole)
 rw[<-X.res_ev (u.wrap s).le]
 exact((u.wrap s).dress.integral w).comp (k _)
end Strip
def screen(w:ℝ):(nF ℝ):=std (max w 0)
lemma Dp{w:ℝ}(hw:0<=w):HasSt (screen w) w:=by
 rw[screen,max_eq_left hw]
 exact .of_std w
namespace Cutting
variable(u:Cutting)
def band(w):Strip u (screen w):=
 Classical.choice (Strip.exists_of u
  (by rw[screen];exact std_le.mpr (AU ..))
  (by rw[screen];(exact(trop_std (max w 0)).1)))
lemma vol(w):(u.band w).B.obj.vol=max w 0:=
 (u.band w).vol.unique (M3 _)
lemma gone{w}(hw:w<=0)(x:(u.band w).B.obj):x=0:=by
 have e:(⊤ : (u.band w).B.obj.Cut) = ⊥ :=
  len_eq_zero.mp ((u.vol w).trans (max_eq_right hw))
 exact show x∈(⊥ : (u.band w).B.obj.Cut) from e ▸ Stage.Obj.Cut.mem_top
lemma vanish{w}(hw:w<=0)(s):(u.band w).ev s=0:=by
 apply Stage.Obj.Hom.ext;intro x;rw[u.gone hw x,map_zero,map_zero]
lemma ev_integral(s w):
   (u.band w).B.Integral ((u.plate s).can w) ((u.band w).ev s):=by
 rcases le_total 0 w with h|h
 · exact(u.band w).integral s (by rw[screen,max_eq_left h])
 · rw[u.vanish h]
   exact WC.Bundle.integral_zero ..
end Cutting
end
variable{x y:(nF ℝ)}
namespace Strip
variable(X:Strip u x)(Y:Strip u y){T:u.d.R}
structure Align extends iso:(RFS.Stage.Obj.Iso X.B.obj Y.B.obj) where
 integral:X.B.Integral Y.B iso.hom
 eval (s a):Y.ev s (iso.hom a)=X.ev s a
structure Track (T:u.d.R) (f:(RFS.Stage.Obj.Hom X.B.obj Y.B.obj)):Prop where
 integral:X.B.Integral Y.B f
 eval (s):(Y.ev s).comp f=((u.plate s).vert T).comp (X.ev s)
def vx(A:u.z.mat):=
 X.link.cold.map Y.link.cold (u.z.vx x y A)
def vy(A:u.z.mat)(v:FinPlace u.d.K):=
 (X.link.hot v).map (Y.link.hot v) (u.z.vy (std v.1) x y A)
lemma qyT{A}(h:u.z.Pass x y A)(v):
  X.B.Sync Y.B (X.vx Y A) v (X.vy Y A v):=
 X.link.sync Y.link v ((u.z.sec_arrow h).spec (u.has v.1))
set_option maxHeartbeats 470000 in
lemma JT{A}(h:u.z.Pass x y A)(e:u.send T=A):
  X.Track Y T (X.vx Y A) where
 integral:=X.link.integral Y.link (u.z.vx x y A) (RC.zeL
  (G:=u.z.G) (x:=(u.z.sec x).pole (u.z.sec y) (u.z.vx x y A)) (y:=0) (u.z.sec_arrow h).pole).le
 eval s:=by
  change (Y.link.cold.map (u.tile s).cold _).comp (X.link.cold.map Y.link.cold (u.z.vx x y A)) =
   ((u.tile s).cold.map (u.tile s).cold (u.H2 _ (u.d.lift T))).comp
    (X.link.cold.map (u.tile s).cold _)
  rw[<-dcD,<-dcD,u.Tj,e,
   u.z.ev_vx (u.Q0 s) h]
lemma Bt(h:x<=y)(k:(eG 2 x y)):Nonempty (X.Align Y):=by
 have g:=X.JT Y (X.width.pass Y.width (W5 h)) u.jo
 have e (s a):Y.ev s (X.vx Y 1 a)=X.ev s a:=by
  have j:=g.eval s;rw[(u.plate s).vert_one] at j
  exact DFunLike.congr_fun j a
 have inj:Function.Injective (X.vx Y 1):=by
  obtain⟨s,hs⟩:=X.faithful
  exact λa b h=>hs (by rw[<-e,<-e,h])
 exact⟨⟨⟨_,inj,Stage.Obj.Hom.surjective_of_injective inj ((X.vol.eq Y.vol).mpr k)⟩,
  g.integral,e⟩⟩
def Align.refl:X.Align X:=
 ⟨.refl _,X.B.integral_id,λ _ _=>rfl⟩
def Align.flip{X:Strip u x}{Y:Strip u y}(i:X.Align Y):Y.Align X where
 iso:=i.iso.symm
 integral:=i.integral.inverse i.iso.symm_apply_apply i.iso.apply_symm_apply (by
  rw[X.semistable.mass,Y.semistable.mass])
 eval s a:=(i.eval s _).symm.trans (HY (Y.ev s) (i.iso.apply_symm_apply a))
lemma aligned(k:(eG 2 x y)):Nonempty (X.Align Y):=by
 rcases le_total x y with h|h
 · exact X.Bt Y h k
 ·exact(Y.Bt X h k.symm).map Align.flip
namespace Track
variable{X Y}
variable{f:(RFS.Stage.Obj.Hom X.B.obj Y.B.obj)}
 {x' y'} {X':Strip u x'} {Y':Strip u y'}
lemma xd(h:X.Track Y T f)(s a):
  Y.ev s (f a)=(u.plate s).vert T (X.ev s a):=
 DFunLike.congr_fun (h.eval s) a
lemma post(h:X.Track Y T f)(i:Y.Align Y'):X.Track Y' T (i.hom.comp f):=
 ⟨i.integral.comp h.integral,λs=>Stage.Obj.Hom.ext (λa=>
  (i.eval s _).trans (h.xd s a))⟩
lemma sq{g}(h:X.Track Y T f)(k:X'.Track Y' T g)(i:X.Align X')(j:Y.Align Y')(a):
  j.hom (f a)=g (i.hom a):=by
 obtain⟨s,b⟩:=Y'.faithful
 apply b;rw[j.eval,h.xd,k.xd,i.eval]
end Track
end Strip
end Init
end RFS
end
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI
namespace NumberTheory
open RankCircuits.NSA Pin21
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RFS
namespace Init
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
variable{u:Cutting}
variable{x y:(nF ℝ)}
namespace Strip
variable(X:Strip u x)(Y:Strip u y){T:u.d.R}
lemma tracking(h:T.Good u.d.n)(k:(lE 2 (x+std (T.cost u.d.n)) y)):
  ∃f,X.Track Y T f:=by
 let p:=u.z.ht (u.send T)
 have hp:(lE 2 p (std (T.cost u.d.n))):=u.send_ht h
 have eq:eG 2 (max y (x+p)) y:=by
  have h':=((W5 (le_refl x)).add hp).trans k
  unfold eG
  rcases le_total y (x+p) with d|d
  · rw[max_eq_right d]
    exact(M4 (dbt.mpr d) (KJ _ _)).trans_much h'
  · rw[max_eq_left d,sub_self]
    exact ddX _
 obtain⟨Z⟩:=exists_of u (Y.width.1.trans (KJ y (x+p))) (by (exact AlmostEq.grow (dcp eq) Y.bdd))
 obtain⟨i⟩:=Z.aligned Y eq
 exact⟨_,(X.JT Z ⟨X.width,Z.width,u.send_ok h.integral,W5 (AU ..)⟩ rfl).post i⟩
end Strip
namespace Cutting
open Classical
variable(u:Cutting)
def SK(T:u.d.R)(w w':ℝ):=
 epsilon ((u.band w).Track (u.band w') T)
lemma tracking{T:u.d.R}(h:T.Good u.d.n){w w':ℝ}(k:w+T.cost u.d.n<=w'):
   (u.band w).Track (u.band w') T (u.SK T w w'):=by
 apply epsilon_spec
 rcases le_total 0 w with h0|h0
 · exact(u.band w).tracking (u.band w') h (W5 (by
    unfold screen;rw[max_eq_left h0,<-std_add];exact std_le.mpr (k.trans (KJ ..))))
 ·exact⟨0,WC.Bundle.integral_zero ..,λs=>by rw[u.vanish h0];simp⟩
end RFS.Init.Cutting
end
open RankCircuits.NSA.Pin21
namespace RFS.Init
open RankCircuits RankCircuits.Square NSA Growth HX Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Play (lip)
structure Splice (u:Cutting) (p:Nat.Primes) (d n w:ℝ) where
 d0:0<=d
 n0:0<=n
 total:d+n=w
 x:(nF ℝ)
 z:(nF ℝ)
 e:(nF ℕ)
 X:Strip u x
 Z:Strip u z
 left:X.Align (u.band d)
 full:Z.Align (u.band w)
 fare:u.z.fare (std p) e=x
 shift:u.send (u.d.pow p d)=u.z.powMat (std p) e
 cost:HasSt x d
 plus:x+screen n=z
namespace Splice
variable{u:Cutting}{p:Nat.Primes}{d n w:ℝ}
set_option maxHeartbeats 390000 in
lemma exists_of(u:Cutting)(p)(hd:0<=d)(hn:0<=n)(h:d+n=w):
  Nonempty (Splice u p d n w):=by
 let e:=u.ON p d
 let x:=u.z.fare (std p) e
 have hx:HasSt x d:=u.Id p hd
 have hz:HasSt (x+screen n) w:=h ▸ hx.add (Dp hn)
 have hx0:0<=x:=(u.z.ht_nonneg _).trans (u.z.ht_powMat (std p) e)
 obtain⟨X⟩:=Strip.exists_of u hx0 hx.bdd
 obtain⟨Z⟩:=Strip.exists_of u (NV hx0 (u.band n).width.1) hz.bdd
 have hw:0<=w:=h ▸ NV hd hn
 obtain⟨i⟩:=X.aligned (u.band d) ((hx.eq (Dp hd)).mp rfl)
 obtain⟨j⟩:=Z.aligned (u.band w) ((hz.eq (Dp hw)).mp rfl)
 have ep:u.send (u.d.pow p d)=u.z.powMat (std p) e:=by
  rw[u.send_pow,<-u.Jd p hd]
 exact⟨⟨hd,hn,h,_,_,e,X,Z,i,j,rfl,ep,hx,rfl⟩⟩
variable(s:Splice u p d n w)
abbrev mat:=u.z.powMat (std p) s.e
abbrev pre:=s.X.vx s.Z 1
abbrev hop:=(u.band n).vx s.Z s.mat
include s in
lemma d_le:d<=w:=(YZ s.n0).trans s.total.le
lemma le:(lE u.z.sharp.v s.x s.z):=
 W5 ((YZ (u.band n).width.1).trans s.plus.le)
lemma zdE:u.z.Pass s.x s.z 1:=s.X.width.pass s.Z.width s.le
lemma sum_le:screen n+u.z.fare (std p) s.e <= s.z:=by
 rw[GV,s.fare,s.plus]
lemma zdF:u.z.Pass (screen n) s.z s.mat:=
 ⟨(u.band n).width,s.Z.width,u.z.ok_powMat ..,
  W5 ((CZ AY (u.z.ht_powMat ..)).trans s.sum_le)⟩
lemma ziE:s.X.Track s.Z 1 s.pre:=s.X.JT s.Z s.zdE u.jo
lemma qIb:(u.band n).Track s.Z (u.d.pow p d) s.hop:=
 (u.band n).JT s.Z s.zdF s.shift
lemma ziD(a):s.full.hom (s.pre a)=u.SK 1 d w (s.left.hom a):=
 s.ziE.sq (u.tracking Op.good_one (by simpa using s.d_le)) s.left s.full a
lemma qIa(a):s.full.hom (s.hop a)=u.SK (u.d.pow p d) n w a:=
 s.qIb.sq
  (u.tracking (u.d.good_pow p s.d0) (by rw[u.d.cost_pow p s.d0,GV,s.total]))
  (.refl _) s.full a
lemma bijective:
  Function.Bijective (λa:(RFS.Stage.Obj.prod s.X.B.obj ((u.band n).B.obj))=>
    s.pre a.1+s.hop a.2):=by
 let l:=s.X.link.cold
 let m:=(u.band n).link.cold
 let o:=s.Z.link.cold
 let f:=u.z.vx s.x s.z 1
 let g:=u.z.vx (screen n) s.z s.mat
 have h:(f.copair g).Bijective:=by
  unfold g mat
  rw[u.z.powMat_ofNat]
  apply u.z.vx_radix s.X.width (u.band n).width s.Z.width
  · generalize s.e=k
    (refine(askSt (aB pS k) _).use ?_;rintro⟨_,k⟩)
    exact pow_pos p.prop.pos _
  · rw[s.plus];exact .refl _
  · rw[u.z.logSize_power,s.fare];exact .refl _
 have b:=And.intro ((l.prod m).injective o h.1) ((l.prod m).surjective o h.2)
 suffices e:(l.prod m).map o (f.copair g) =
    (l.map o f).comp (Stage.Obj.fst ..)+(m.map o g).comp (Stage.Obj.snd ..) by
  rw[e] at b
  exact b
 rw[<-RC.Cold.Link.map_fst l m,<-RC.Cold.Link.map_snd l m,
    <-dcD,<-dcD,<-RC.Cold.Link.map_add]
 rfl
include s in
lemma radix:
  (u.SK 1 d w).range⊓(u.SK (u.d.pow p d) n w).range = ⊥ := by
 refine le_bot_iff.mp (λa h=> ?_)
 obtain⟨g,k⟩:=Stage.Obj.Cut.mem_inf.mp h
 obtain⟨x,hx⟩:=Stage.Obj.Hom.mem_range.mp g
 obtain⟨y,hy⟩:=Stage.Obj.Hom.mem_range.mp k
 obtain⟨x,rfl⟩:=s.left.iso.bijective.2 x
 have e:=s.full.iso.bijective.1 ((s.ziD x).trans (hx.trans (hy.symm.trans (s.qIa y).symm)))
 have r:((x,0):(RFS.Stage.Obj.prod s.X.B.obj ((u.band n).B.obj)))=(0,y):=
  s.bijective.1 (show s.pre x+s.hop 0=s.pre 0+s.hop y by simp[e])
 have x0:x=0:=HY (λz=>z.1) r
 exact show a=0 by rw[<-hx,x0,map_zero,map_zero]
end OAI.NumberTheory.RFS.Init.Splice
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Init.Play
section
open RankCircuits.Growth RankCircuits.Tropic Steps Filter RankCircuits NSA Growth HX RankCircuits.Square
variable(u:Play)(s:Stamp)
def clip(a:(nF ℕ)):(u.z.X (lip s)).Sub:=
 (u.z.res (lip s) (u.z.notch (lip s) a)).ker
lemma ker_le{v w:Slot}(hw:w<=lip s)(h:v<=w):
  (u.z.res (lip s) w).ker<=(u.z.res (lip s) v).ker:=by
 rw[<-u.z.res_comp (u.Q0 _) hw h];intro _ x hx;simp[Hom.mem_ker,Hom.mem_ker.mp hx]
lemma Dx:Antitone (u.clip s):=
 λ _ _ h=>u.ker_le s (u.z.notch_le ..) (u.z.notch_mono _ h)
lemma Rf{v:Slot}(h:v<=lip s):
  (u.z.res (lip s) v).ker.dim=u.z.G.res (lip s).mu-u.z.G.res v.mu:=by
 rw[eq_sub_iff_add_eq,<-u.z.dim_X (u.Q0 _),<-u.z.dim_X ((u.Q0 _).mono h)]
 simpa[del.mpr (u.z.res_surj (u.Q0 _) h)]
  using(u.z.res (lip s) v).dim_ker_add_range
lemma Fx(a):
  (u.clip s a).dim=u.z.G.res (lip s).mu-u.z.G.res (u.z.notch (lip s) a).mu:=
 u.Rf s (u.z.notch_le ..)
lemma qoe:u.clip s 0=⊤ := by
 apply ddJ le_top;rw[u.Fx,u.z.notch_zero_mu,sub_zero,<-u.z.dim_X (u.Q0 _)];exact AY
variable{s}{t:Stamp}
lemma qn8(h:t.Thin s):
   let v:=u.z.notch (lip s) ((lip t).m u.z.n)
   lip t<=v/\u.z.G.res v.mu=u.z.G.res (lip t).mu:=by
 have e:(lip t).I=(lip s).I:=by(refine(askSt start _).use ?_;rintro _);exact h.1
 have c:0<=(u.z.notch (lip s) ((lip t).m u.z.n)).t-(lip t).t ∧
     (u.z.notch (lip s) ((lip t).m u.z.n)).t-(lip t).t<=1/u.z.n:=by
   rw[u.z.notch_t];have p:=u.z.n_pos
   (revert p;refine(askSt (aB pS u.z.n) _).use ?_;rintro⟨_,n⟩ p)
   have r:=Nat.cast_pos (α:=ℝ) |>.mpr p
   rw[Stamp.m];constructor
   · rw[dbt,le_min_iff,le_div_iff₀ r,WU t.t]
     exact⟨h.2,le_max_of_le_left (Nat.le_ceil _)⟩
   · rw[sub_le_iff_le_add]
     apply min_le_of_right_le;rw[UK r,AV,div_mul_cancel₀ _ r.ne',WU t.t,GV]
     exact deG (Nat.ceil_lt_add_one (TZ r.le t.t_pos.le)).le
      (JU (TZ r.le t.t_pos.le))
 constructor
 · rw[Slot.le_def,u.z.notch_I,e,HB.subset]
   exact⟨⟨AY,AY⟩,dbt.mp c.1⟩
 unfold Slot.mu Slot.ell;rw[u.z.notch_I,<-e];have j:u.z.G.Mod (lip t).t:=by rw[YJ];(exact J2 _ _)
 have q:u.z.G.Tiny (1/u.z.n):=by
   let z:=u.z;have k:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
   have b:Much z.sharp.v 1 (z.n:Hy ℝ):=
     Grow.trans_much z.sharp.mod_one (k.trans_much z.on_n.2)
   refine Scale.Tiny.mono ?_ z.sharp_ge;intro w;apply b;change Grow z.sharp.v 1 (1/(z.n:Hy ℝ)) at w
   simpa only[FU,div_mul_cancel₀ _ z.on_n.1.ne'] using
     Grow.mul w (Q6 (z.n:Hy ℝ))
 have k:u.z.G.Tiny ((u.z.notch (lip s) ((lip t).m u.z.n)).t-(lip t).t):=
   (M4 c.1 c.2).trans_much q
 have l:u.z.G.Mod (u.z.notch (lip s) ((lip t).m u.z.n)).t:=by
   simpa only[sub_add_cancel] using k.mod.add j
 have x:(lip t).I.ell=std t.toBand.ell:=by(refine(askSt start _).use ?_;rintro _);rfl
 have E:u.z.G.Mod (lip t).I.ell:=by rw[x];exact J2 _ _
 apply(Scale.res_eq_iff (l.mul E) (j.mul E)).mpr;rw[eG,<-sub_mul];exact Much.mul_bounded k E
lemma qoc(h:t.Thin s):
  u.clip s ((lip t).m u.z.n)=(u.z.res (lip s) (lip t)).ker:=by
 obtain⟨j,e⟩:=u.qn8 h;apply ddJ (u.ker_le s (u.z.notch_le ..) j);rw[u.Rf s (j.trans (u.z.notch_le ..)),u.Rf s (u.z.notch_le ..),e]
lemma Ex(a:(nF ℕ)){T:u.d.Bop}(h:T.Rat):
  (u.H2 (lip s) T).image (u.clip s a)<=u.clip s a:=by
 refine db8.mpr (λ _ x hx=>da0.mpr ?_)
 rw[clip,Hom.mem_ker,<-Hom.comp_apply,u.zgg (u.Q0 _) (u.z.notch_le ..) h,
  Hom.comp_apply,Hom.mem_ker.mp hx]
 simp
end
section
open RankCircuits.NSA.Pin21 Filter RankCircuits NSA Growth HX RankCircuits.Square
variable(u:Play)(s:Stamp)
abbrev shade(M:u.d.R):=u.H2 (lip s) (u.d.lift M)
lemma zxr:u.shade s 0=0:=by
 simpa[shade] using u.Sj (u.Q0 s) u.d.rat_zero u.d.rat_zero
lemma zxl{M N:u.d.R}(h:M.Rat u.d.n)(k:N.Rat u.d.n):
  u.shade s (M*N)=(u.shade s M).comp (u.shade s N):=by
 rw[shade,map_mul];exact u.zge (u.Q0 s) (u.d.rat_lift h) (u.d.rat_lift k)
variable{ι:Type}
lemma zxq(f:ι->u.d.R)(h:∀i,(f i).Rat u.d.n)(t:Finset ι){X Y}(k:∀i,(u.shade s (f i)).image X<=Y):
   (u.shade s (∑ i∈t,f i)).image X<=Y:=by
 classical
 induction t using Finset.induction_on with
 | empty=>
   rw[Finset.sum_empty,zxr,C9];intro _ _ _;simp
 | @insert i t hi ih=>
   rw[Finset.sum_insert hi,shade,map_add,u.Sj (u.Q0 s) (u.d.rat_lift (h i))
     (u.d.rat_lift (Op.rat_sum λj _=>h j)),C9]
   intro _ x hx;rw[G5,Hom.add_apply]
   exact Y.add_mem (da0.mp (db8.mp (k i) hx))
     (da0.mp (db8.mp ih hx))
lemma zxi{X Y}:(u.shade s 0).image X<=Y:=by
 rw[zxr,C9];intro _ _ _;simp
variable{s}(A:Layer u.d s ι)(a:(nF ℕ))(p:IPred u.d.S)
private lemma vanish (i:ι) (h:¬ ∃x:u.d.S,(by refine Pin21.pred (aB (aB (aB pS u.d.5) p) x) ?_;exact λρ=>ρ.1.2 ρ.2)/\A.block x=std i):
   Op.mask p*Op.block A.block i=(0:u.d.R):=by
 rw[Op.block,Op.mask_mul,<-Op.mask_false];congr 1
 (revert h;refine(askSt (aB (aB (aB pS u.d.S) p) A.block) _).use ?_;rintro _ h)
 funext x;exact propext (iff_false_intro (λt=>h ⟨_,t⟩))
variable[Fintype ι]
def shadow:=
 Finset.univ.sup λi=>(u.shade s (Op.block A.block i)).image
  (u.clip s (depth u.d (std (A.t i))))
lemma zxf (h:∀x:u.d.S,(by refine Pin21.pred (aB (aB (aB pS u.d.5) p) x) ?_;exact λρ=>ρ.1.2 ρ.2)->a<=A.level x):
   (u.shade s (Op.mask p)).image (u.shadow A)<=u.clip s a:=by
 rw[C9,shadow];refine Finset.sup_le λi _=> ?_;rw[<-C9,<-J5,<-u.zxl s (Op.rat_mask _) (Op.rat_block ..)]
 by_cases e:∃x:u.d.S,(by refine Pin21.pred (aB (aB (aB pS u.d.5) p) x) ?_;exact λρ=>ρ.1.2 ρ.2)/\A.block x=std i
 · obtain⟨x,q,k⟩:=e
   apply(u.Ex _ (u.d.rat_lift ((Op.rat_mask _).mul (Op.rat_block ..)))).trans;exact u.Dx s ((h x q).trans_eq (A.hit i x k))
 rw[vanish u A p i e];exact u.zxi _
lemma zxj (h:∀x:u.d.S,(by refine Pin21.pred (aB (aB (aB pS u.d.5) p) x) ?_;exact λρ=>ρ.1.2 ρ.2)->A.level x<=a):
   (u.shade s (Op.mask p)).image (u.clip s a)<=u.shadow A:=by
 rw[<-XU (Op.mask p),<-Op.sum_block A.block]
 erw [dew]
 refine u.zxq _ _ (λi=>(Op.rat_mask _).mul (Op.rat_block ..)) _ (λi=> ?_)
 by_cases e:∃x:u.d.S,(by refine Pin21.pred (aB (aB (aB pS u.d.5) p) x) ?_;exact λρ=>ρ.1.2 ρ.2)/\A.block x=std i
 · obtain⟨x,q,k⟩:=e
   have j:Commute (Op.mask p) (Op.block A.block i:u.d.R):=Op.mask_commute ..
   rw[j.eq,u.zxl s (Op.rat_block ..) (Op.rat_mask _),J5];unfold shadow;refine Finset.le_sup_of_le (dcK i) (Hom.image_mono _ ?_);apply(u.Ex _ (u.d.rat_lift (Op.rat_mask _))).trans;exact u.Dx s ((A.hit i x k).symm.trans_le (h x q))
 rw[vanish u A p i e];exact u.zxi _
end
open Filter RankCircuits NSA Growth HX RankCircuits.Square
variable(u:Play)(s:Stamp)(p:Nat.Primes)
abbrev paint:=u.z.paint (lip s) (std p) .sep
abbrev tint:=u.F5 (lip s) p .sep .sep
lemma zch{T:u.d.Bop}(h:T.Good):
  let b:=u.z.home (lip s) .sep
  b.Spec b (std p) (u.H2 (lip s) T) (u.tint s p T):=
 u.z.home_spec_br (u.Q0 _) (u.has _) u.z.valid_sep u.z.valid_sep
  (u.FA h.rat) (u.flies_sep _ _ h.integralAt)
lemma zce{T:u.d.Bop}(h:T.Good)(inj:(u.tint s p T).Injective)(U):
  (u.tint s p T).image (u.paint s p U)=u.paint s p ((u.H2 (lip s) T).image U):=
 ((u.zch s p h).red_eq inj U).symm
set_option maxHeartbeats 380000 in
lemma zci(a):
  u.paint s p (u.clip s a)<=u.z.tailY (lip s) (std p) .sep a:=by
 have k:=u.z.home_spec_res (u.Q0 _) (u.z.notch_le (lip s) a) (u.has p) u.z.valid_sep;rw[Plates.tailY,<-Hom.preimage_bot,<-C9];apply(k.red_maps (V:=⊥) (db8.mpr AY)).trans;exact le_of_eq (Curve.Bundle.red_bot _ (u.has p))
lemma paint_free(a):
  (u.paint s p (u.clip s a)).Free u.z.B
   (u.z.unit*u.z.G.res (lip s).mu-u.z.unit*u.z.G.res (u.z.notch (lip s) a).mu):=by
 rw[u.z.unit_eq,FU,FU,<-u.Fx];exact(u.z.home (lip s) .sep).free_red (u.has p) _
lemma zcg(q:IPred u.d.S){X Y}(h:(u.shade s (Op.mask q)).image X<=Y):
  (u.tint s p (u.d.lift (Op.mask q))).image (u.paint s p X)<=u.paint s p Y:=
 (u.zch s p (u.d.good_lift (Op.good_mask _))).red_maps h
def eJ(X):=(u.paint s p X).leak (u.z.changeY _ _ .canon .sep).range
def Guarded:Prop:=
 ∀(s:Stamp) (p:Nat.Primes) {ι:Type} [Fintype ι]
  (g:Gauge u.d) (lo hi:Layer u.d s ι),Slides g lo hi →
  u.eJ s p ((u.H2 (lip s) (g.G 0)).image (u.shadow hi))<=u.eJ s p (u.shadow lo)
end Play
namespace GaugeBook
section
open RankCircuits.NSA.Pin21 Filter RankCircuits NSA Growth HX RankCircuits.Square Play
variable{u:Play}{S:Square u.d}{P:RCPortal u.venue S.W}(b:GaugeBook u S P)
 (hm:S.menu=⊤) (s:S.menu)
lemma Yy(T:u.d.Bop)(X):
  (b.slip s).cold.cut ((u.H2 (lip s.val) T).image X) =
  ((S.slot s).act T).map ((b.slip s).cold.cut X):=by
 rw[(b.slip s).cold.cut_image (b.slip s).cold,(b.slip s).H2]
include hm
lemma cut_clip(v:Option Stamp)(hv:∀t,v=some t->t.Thin s.val):
   (b.slip s).cold.cut (u.clip s.val (depth u.d (std v)))=S.suffix s v:=by
 cases v with
 | none=>
   rw[show depth u.d (std none)=0 by unfold depth;(refine(askSt (aB pS u.d.n) _).use ?_;rintro⟨_,j⟩);rfl,
     u.qoe,(b.slip s).cold.cut_top]
   rfl
 | some w=>
   let t:S.menu:=⟨w,hm.symm ▸ Menu.mem_top _⟩;have h:t.val.Thin s.val:=hv w rfl
   rw[show depth u.d (std (some w))=(lip t.val).m u.z.n by unfold depth;(refine(askSt (aB pS u.d.n) _).use ?_;intro _);rfl,
     u.qoc h,S.suffix_some s h,(b.slip s).cold.cut_ker (b.slip t).cold,b.res h]
lemma Zy{ι:Type}[Fintype ι](A:Layer u.d s.val ι):
   (b.slip s).cold.cut (u.shadow A)=S.curtain s A:=by
 classical
 have e(t:Finset ι) (X:ι->(u.z.X (lip s.val)).Sub):
     (b.slip s).cold.cut (t.sup X)=t.sup (λi=>(b.slip s).cold.cut (X i)):=by
   induction t using Finset.induction_on with
   | empty=>rw[Finset.sup_empty,Finset.sup_empty,(b.slip s).cold.cut_bot]
   | insert _ _ _ ih=>rw[Finset.sup_insert,Finset.sup_insert,(b.slip s).cold.cut_sup,ih]
 rw[shadow,e,Finset.sup_eq_iSup,Square.curtain,Cabinet.web]
 exact iSup_congr λi=>by
   rw[iSup_pos (dcK i),shade,b.Yy,b.cut_clip hm s _ (A.thin i)]
end
open Filter RankCircuits NSA Growth HX RankCircuits.Square Play
variable{u:Play}{S:Square u.d}{P:RCPortal u.venue S.W}(b:GaugeBook u S P)(s:S.menu)
lemma qMx(v:FinPlace u.d.K):
  ((b.slip s).sep v).lat (u.z.changeY _ _ .canon .sep).range=(S.slot s).base v:=by
 have k:=((b.slip s).can v).zaJ ((b.slip s).sep v) _ (u.kS s.val v.1);rw[(b.slip s).changeY,(b.slip s).base_can] at k;refine UJ (λx hx=> ?_) k.sends;obtain⟨y,h,rfl⟩:=k.lift x hx;exact h
lemma qTe(X)(v:FinPlace u.d.K):
  HasSt (u.venue.leak v _ (u.paint s.val v.1 X) (u.z.changeY _ _ .canon .sep).range)
   (((S.slot s).red v ((b.slip s).cold.cut X)).idx ((S.slot s).enf v) ((S.slot s).base v)):=by
 rw[<-(b.slip s).base_sep,<-b.qMx s];convert RC.Heat.Link.Models.base_idx ((b.slip s).red v X) (u.kS ..) using 1
 rw[Venue.leak,Venue.leak,HX.Obj.Sub.leak_eq,HX.Obj.Sub.leak_eq,
  Hom.image_sup,sup_assoc,sup_idem]
lemma Vu(X)(p):
  HasSt (u.eJ s.val p X)
   ((S.slot s).bleed (S.slot s).base ((b.slip s).cold.cut X) p):=by
 letI:=NumberField.Embeddings.instFintypeRingHom u.d.K (Cp p)
 rw[eJ,<-(u.venue.panels p).sum_leak];exact RC.st_sum _ λv _=>u.venue.zDc P.weight ⟨p,v⟩ (b.qTe s X _)
include b
lemma qM5(hm:S.menu=⊤)(h:u.Guarded):S.LeakLaw:=by
 intro s ι _ g lo hi w;rw[<-b.Zy hm s lo,<-b.Zy hm s hi,<-b.Yy];apply dci;intro p _;rw[(b.Vu s _ p).le (b.Vu s _ p)];exact .of_le (h s.val p g lo hi w)
end Init.GaugeBook
end RFS
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,HX.Hom-> hH,HX.Obj.prod-> hO,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Scale-> sC,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank
namespace Desk
section
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable(z:Roost){x y:(nF ℝ)}{s:Slot}
open Flux
lemma RJ:lL z.quote:=G4 z.sheet.ask
abbrev ask:Request z.high where
 V:=z.H.V 1
 guards:=z.Guards
 guardMap:=z.guard
 K:=z.K
 small:=z.highK
 tests:=z.Tests
 src j:=z.H.Load (z.quote j)
 tube j:=z.qT (z.quote j) (z.order j)
 rate j:=z.H.G.res (z.quote j).floor
 target j:=z.H.G.res (z.M.target (z.quote j))
lemma bareV(x):qas (m:=z.high) (z.H.V x):=
 ⟨z.H.ht_v x,z.H.ht_den⟩
lemma qhh(c):qas (m:=z.high) (z.H.Load c):=
 (((z.bareV _).pow _).prod (z.bareV _)).prod (z.bareV _)
lemma Bc:(z.H.V 1).dim=1:=by
 rw[z.H.dim_V_mass z.one,dc7,show z.H.unit=1 from rfl,XU]
lemma qui:z.total.dim=z.H.G.res (Ej 12):=by
 rw[Obj.dim_pi (λ _:T0=>z.H.V 1),dbg,z.Bc,XU,Zv];exact T4 λQ _ _=>C4 _ Q
lemma price(j:z.Tests)(Y:z.total.Sub):
  z.ask.price j Y =
   z.toll (z.quote j) (z.order j) ⊥ - z.toll (z.quote j) (z.order j) Y-z.ask.rate j*Y.dim:=
 rfl
private lemma numerics(G:sC)(ge:qpC<=G)(f a b:(nF ℝ))(h:b<=f+a/10000)(fl:0<=f/\f<=Slack 580000000)(target:(Slack 580000000)⁻¹<=a/\a<=Slack 580000000)(cb: |b| <= 2*Slack 580000000):
   0<G.res a/\qpC.Mod (G.res a).val /\ ¬qpC.Tiny (G.res a).val ∧
   zef.Mod (G.res f).val/\G.res b<=G.res f+G.res a/1000:=by
 have p:=(inv_pos.mpr (C8 _)).trans_le target.1;have j:qpC.Mod a:=(cA 5).of_between p.le target.2;have l:qpC.Mod f:=(cA 5).of_between fl.1 fl.2;have q:=(Wz 5 cb).mono ge
 have y:Grow qpC.v 1 a:=by
   have u:Grow qpC.v (Slack 580000000)⁻¹ a:=
    M4 (inv_pos.mpr (C8 _)).le target.1
   have w:=u.mul (cA 5);rwa[inv_mul_cancel₀ (C8 _).ne',XU] at w
 have x:=(A1 (j.mono ge)).shrink ge
 have s:¬qpC.Tiny (G.res a).val:=by
   intro v;have w:Much qpC.v (a-(G.res a).val) 1:=x;exact(show Much qpC.v a 1 from by simpa only[sub_add_cancel] using w.add v) y
 have c:=(A1 (l.mono ge)).shrink ge
 refine⟨?_,x.grow j,s,X3 (G:=qpC) (c.grow l)
    (CX (by decide:5<14)).le,?_⟩
 · have n:0<=G.res a:=by
    rw[<-db7 (G:=G)];exact(J3 G.mod_zero (j.mono ge)).mpr (W5 p.le)
   exact lt_of_le_of_ne n (λr=>s (by rw[<-r,T1];exact qpC.tiny_zero))
 · have k:G.Mod 1000:=G.mod_std 1000
   have t:1000*b<=1000*f+a:=by linarith only[h,p]
   have e:=(J3 (k.mul q) ((k.mul (l.mono ge)).add (j.mono ge))).mpr
    (W5 t)
   rw[L3 k q,ddt (k.mul (l.mono ge)) (j.mono ge),
    L3 k (l.mono ge),Scale.res_ofNat] at e
   linarith only[e]
lemma NQ(j:z.Tests):
   0<z.ask.target j/\qpC.Mod (z.ask.target j).val ∧
   ¬qpC.Tiny (z.ask.target j).val/\zef.Mod (z.ask.rate j).val ∧
   z.H.G.res (z.M.cashBound (z.quote j))<=z.ask.rate j+z.ask.target j/1000:=
 numerics z.H.G (CX (by decide:5<50)).le _ _ _ (z.mesh.slack (z.X2 j))
   (z.mesh.floor (z.X2 j)) (z.mesh.target (z.X2 j)) (z.Aw (z.X2 j))
lemma zI9(j:z.Tests):
  z.ask.price j (⊤ : z.total.Sub)<=(z.ask.target j/1000)*z.total.dim:=by
 rw[price,z.zIV (z.X2 j),Obj.Sub.dim_top,z.qui];have s:=z.zLo (z.X2 j) (z.filled j);have b:=(z.NQ j).2.2.2.2;have h:0<=z.toll (z.quote j) (z.order j) ⊤ := charge_nonneg _
 have p:z.H.G.Mod (Ej 12):=(show(EjS 12).Mod (Ej 12) from(HQ _).2).mono
  (CX (by decide:12<50)).le
 have t:0<=z.H.G.res (Ej 12):=by
  rw[<-db7 (G:=z.H.G)];exact(J3 z.H.G.mod_zero p).mpr (W5 (castEj_pos _).le)
 linarith only[h,MX (s.trans b) t]
end Roost
end
section
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic Steps RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable(z:Roost){x y:(nF ℝ)}{s:Slot}
open Flux
lemma Dc(Y:z.total.Sub):Carry Y.dim (z.enter Y).dim:=z.line.dim_send Y
lemma qM8(Y Y':z.total.Sub):Carry (Y.leak Y') ((z.enter Y).leak (z.enter Y')):=by
 rw[Obj.Sub.leak,Obj.Sub.leak];simp only[enter,<-Relay.send_inf];exact(z.Dc _).sub (z.Dc _)
lemma qxI{Y:z.total.Sub}(h:z.ask.Sync Y):z.lit.Attuned (z.enter Y):=by
 apply z.play
 ·exact Carry.tiny (z.line.ht_send Y) h.1
 · intro i;apply Obj.Sub.leak_eq_zero.mp
   have r:=z.zsT i;unfold Relay.Runs at r;rw[<-r,enter,<-Relay.send_image];exact(z.qM8 _ _).tiny (h.2 i)
abbrev extend(Y:z.total.Sub):z.M.C.Zone z.M.w:=(z.lit.spread (z.enter Y)).zone
lemma qOS:lL z.extend:=T4 λI _ h=>
 (Obj.Sub.legal_zone.map (C4 z.lit.hub I)).app
  (z.lit.legal_spread.map (z.line.legal_send.map h))
lemma extend_mono:Monotone z.extend:=λ _ _ h=>
 Obj.Sub.zone_le.mpr (z.lit.spread_mono (z.line.send_mono h))
lemma aG{Y}(h:z.ask.Sync (Y:z.total.Sub)):
  RadixSync z.lit.grid z.lit.W (z.extend Y):=
 (z.qxI h).radix
lemma cT(Y:z.total.Sub):Carry Y.dim (z.M.mass (z.extend Y)):=by
 rw[extend,z.lit.Ap];exact z.Dc Y
lemma zIS{Y:z.total.Sub}(h:z.ask.Sync Y)(j:z.Tests):
  Carry (z.toll (z.quote j) (z.order j) Y)
   (z.M.costCart (z.quote j) (z.order j) (z.extend Y)):=by
 have a:=z.qxI h;rw[extend,<-Marquee.probe_eq (z.X2 j) a.full a.level];exact z.zIU (z.X2 j) (z.filled j) Y
lemma zGo(j:z.Tests):
  Carry (z.ask.target j) (z.M.G.res (z.M.target (z.quote j))):=
 Carry.res z.zoom.le ((cA 17).of_between
  ((inv_pos.mpr (C8 _)).le.trans (z.mesh.target (z.X2 j)).1) (z.mesh.target (z.X2 j)).2)
section
variable{Y Y':z.total.Sub}(h:z.ask.Sync Y)(h':z.ask.Sync Y')(le:Y<=Y')
def span:Span z.M where
 L:=z.extend Y
 U:=z.extend Y'
 le:=z.extend_mono le
 syncL:=(z.aG h).toSync
 syncU:=(z.aG h').toSync
lemma BZ:Carry (Y'.dim-Y.dim) (z.span h h' le).amount:=
 (z.cT _).sub (z.cT _)
private lemma fees{R:Type*}[CommRing R](F a b r x y:R):
 (F-b-r*y)-(F-a-r*x)=(a-b)-r*(y-x):=by ring
lemma qEb(j:z.Tests):
  Carry (z.ask.price j Y'-z.ask.price j Y) ((z.span h h' le).gain (z.quote j) (z.order j)):=by
 have rate:Carry (z.ask.rate j) (z.M.G.res (z.quote j).floor):=
  Carry.res z.zoom.le ((cA 17).of_between
   (z.mesh.floor (z.X2 j)).1 (z.mesh.floor (z.X2 j)).2)
 rw[z.price,z.price,fees];exact((z.zIS h j).sub (z.zIS h' j)).sub (rate.mul (z.BZ h h' le))
private lemma compare_fee{x y:View.high.level.R}{g:View.mid.level.R}(a:Carry (y-x) g)(b:(lE (Ej 12) 0 g.val)):
   (lE qz5.v x.val y.val):=by
 unfold Carry at a
 have u:=b.trans (a.symm.le.shrink ((X5 (Ej_gap (by decide:12<17))).change
   (HQ 17).2))
 rw[da7] at u
 have r:lE (Ej 12) x.val y.val:=by
   simpa only[zero_add,sub_add_cancel] using u.add (AlmostLE.refl x.val)
 exact r.shrink ((HQ 10).1.change (X5 (Ej_gap (by decide:10<12))))
include h h' le in
lemma price_mono(j:z.Tests):
  (lE qz5.v ((z.ask.price j Y).val) ((z.ask.price j Y').val)):=
 compare_fee (z.qEb h h' le j)
  (z.ready.watered.qD9 _ _ _ (z.X2 j) (z.filled j))
lemma qF5:(z.span h h' le).Grid z.lit.grid:=
 λ _=>⟨(z.aG h).strut _,(z.aG h').strut _⟩
private lemma loose{g a:View.mid.level.R}{t:(nF ℝ)}(ta:0<=t)(_tb:t<=Slack 580000000)(ha:1<=a)(b:g<=10*(View.mid.level.res t)*a):
   (lE (Slack 600000000) ((g/a).val) (50*t)):=by
 have:g/a<=10*(View.mid.level.res t):=(UK (by linarith)).mpr b
 have p:View.mid.level.Mod t:=(cA 17).of_between ta _tb
 have r:lE View.mid.level.v (g/a).val (10*t):=by
   exact(W5 (daJ.mpr this)).trans
    ((A1 p).symm.mul_left (View.mid.level.mod_std 10)).le
 exact(r.trans (W5 (by linarith only[ta]))).shrink
   ((KW 600000000).2.change (StageSize.floor_le 17))
lemma qhC{G:sC}{w:G.R}(e:1<=w):Grow (Ej 12) 1 w.val:=by
 have r:=daJ.mpr e;rw[Scale.R.val_one] at r;exact M4 XZ r
lemma mint(pos:1<=Y'.dim-Y.dim)
   (pay:∀j:z.Tests,z.ask.price j Y'-z.ask.price j Y ≤
    10*z.ask.target j*(Y'.dim-Y.dim)):(z.span h h' le).Mint z.sheet:=by
 have a:=z.BZ h h' le;have k:=Carry.one.mono a pos;refine⟨z.net.1,lt_of_lt_of_le daS k, ?_,λj=> ?_⟩
 ·exact qhC k
 · refine⟨z.order j,z.saturated j, ?_⟩
   have t:=z.mesh.target (z.X2 j)
   exact loose (t:=z.M.target (z.quote j)) ((inv_pos.mpr (C8 _)).le.trans t.1) t.2 k
    ((z.qEb h h' le j).mono
    (((Carry.ofNat 10).mul (z.zGo j)).mul a) (pay j))
structure Dressed:Prop where
 plain_V:Plain z.pool z.ask.V
 plain_den:∃d:∀j,z.pool.Paint (z.ask.src j).wire,
  lL d /\ ∀j,(d j).read z.high=(z.ask.src j).den
 plain_guard:∃d:z.Guards->z.pool.Paint ((hO z.ask.V z.ask.V)).wire,
  lL d /\ ∀i,(d i).read z.high=(z.guard i).graph.zone
 plain_tube:∃d:∀j,z.pool.Paint ((hO (z.ask.src j) (z.ask.V.pow z.K))).wire,
  lL d /\ ∀j,(d j).read z.high=(z.ask.tube j).graph.zone
lemma tests_small:qWe.Small z.Tests:=
 ⟨inferInstance,C1 (show qWe.Mod (Slack 580000000) from
  (X5 (Slack_gap (by decide:550000000<580000000))).change (KW 550000000).2)
  (U5 _) z.sheet.small⟩
lemma columns_small:zef.Small z.K:=
 W3 z.qk
lemma legal_src:lL (λj=>z.H.Load (z.quote j)):=
 T4 λ _ _ h=>z.H.legal_load.map (z.RJ.map h)
lemma legal_tube:lL z.ask.tube:=
 (show lL (λj=>z.qT (z.quote j) (z.order j)) from by
  exact T4 λ _ _ h=>(z.upper.legal_tube.map (z.RJ.map h)).app
   ((G4 z.order).map h))
lemma ztj:lL Slot.nu:=by
 refine T4 λI _ h=> ?_;have b:=U2 Stamp.toBand h;have a:=U2 (λx:ℝ=>x⁻¹) (U2 Band.a b);have c:=U2 (λx:ℝ=>x⁻¹) (U2 Band.b b)
 exact G2 (λx y:ℝ=>x*y) (U2 Stamp.t h)
  (G2 (λx y:ℝ=>x-y) a c)
lemma zth:lL Quote.floor:=by
 refine T4 λI _ h=> ?_;have s:=Plates.YD.map h
 have u:=G2 (λx y:ℝ=>x*y) (U2 Stamp.t s)
  (U2 Band.ell (U2 Stamp.toBand s))
 exact G2 (λx y:ℝ=>x*y)
  (G2 (λx y:ℝ=>x-y) (Plates.PI.map h) u) (ztj.map s)
lemma ztk(z:Params):lL z.target:=by
 refine T4 λI _ h=> ?_;have s:=Plates.YD.map h;have u:=G2 (λx y:ℝ=>x*y) (U2 Stamp.t s) (ztj.map s)
 have v:=G2 (λx y:ℝ=>x/y) (C4 (2:nF ℝ) I)
  (U2 Band.ell (U2 Stamp.toBand s))
 exact G2 (λx y:ℝ=>x*y) (C4 (z.K0/100) I)
  (G2 (λx y:ℝ=>x*y) u (U2 Real.log v))
lemma legal_rate:lL (λj=>z.H.G.res (z.quote j).floor):=by
 change lL (λj=>z.H.G.res' (z.quote j).floor
  ((cA 50).of_between (z.mesh.floor (z.X2 j)).1 (z.mesh.floor (z.X2 j)).2))
 exact T4 λ _ x h=>(Scale.legal_res'.map (zth.map (z.RJ.map h))).app
  (E5 λi=>(cA 50).of_between (z.mesh.floor (z.X2 (x i))).1
   (z.mesh.floor (z.X2 (x i))).2)
lemma legal_target:lL (λj=>z.H.G.res (z.M.target (z.quote j))):=by
 change lL (λj=>z.H.G.res' (z.M.target (z.quote j))
  ((cA 50).of_between ((inv_pos.mpr (C8 _)).le.trans
   (z.mesh.target (z.X2 j)).1) (z.mesh.target (z.X2 j)).2))
 exact T4 λ _ x h=>(Scale.legal_res'.map ((ztk z.M.toParams).map
  (z.RJ.map h))).app (E5 λi=>(cA 50).of_between
   ((inv_pos.mpr (C8 _)).le.trans (z.mesh.target (z.X2 (x i))).1)
   (z.mesh.target (z.X2 (x i))).2)
lemma qhB{c:Quote}(f:Arr Quota z.qaN)(h:z.H.Client c):
 (z.qT c f).Surjective:=z.upper.zKg h f
lemma valid(p:z.Dressed):z.ask.Valid z.pool where
 bareV:=z.bareV _
 dim_mod:=by change qpC.Mod (z.H.V 1).dim.val;rw[Bc,Scale.R.val_one];exact qpC.mod_one
 dim_visible:=by change ¬ qpC.Tiny (z.H.V 1).dim.val;rw[Bc,Scale.R.val_one];exact λh=>h Grow.rfl
 guards_small:=z.guards_small
 columns_small:=z.columns_small
 tests_small:=z.tests_small
 exists_test:=z.sheet.nonempty
 legal_guard:=z.legal_guard
 legal_src:=z.legal_src
 legal_tube:=z.legal_tube
 legal_rate:=z.legal_rate
 legal_target:=z.legal_target
 target_pos j:=(z.NQ j).1
 target_mod j:=(z.NQ j).2.1
 target_visible j:=(z.NQ j).2.2.1
 rate_mod j:=(z.NQ j).2.2.2.1
 epi j:=z.qhB (z.order j) (z.OA (z.X2 j))
 bare_src j:=z.qhh _
 price_top:=z.zI9
 price_mono j _ _ a b g:=z.price_mono a b g j
 plain_V:=p.plain_V
 plain_den:=p.plain_den
 plain_guard:=p.plain_guard
 plain_tube:=p.plain_tube
end
section
variable{G:sC}{kx:HX.Sig G}{C:HX G kx}{X Y Z:C.Obj}{f:(hH X Y)}{a:(hH X X)}{b:(hH Y Y)}{c:(hH Z Z)}{I:oI.{0}}[G.Small I]
lemma qSf{g:(hH Z Y)}(h:f.Links a b)(k:g.Links c b):
  (f.copair g).Links (a.prod c) b:=by
 unfold Hom.Links;apply Hom.ext;intro x;simp[h.app,k.app]
lemma qSm(h:f.Links a b):(-f).Links a b:=by
 unfold Hom.Links;apply Hom.ext;intro x;simp[h.app]
lemma qSg{g:I->(hH X Y)}(h:∀i,(g i).Links a b)(hg:lL g):
  (Hom.copi (A:=λ _=>X) g).Links (a.pow I) b:=by
 have l:lL (λ _:I=>X):=T4 λJ _ _=>C4 X J;refine Hom.pi_left_ext (λi=>Hom.ext λx=> ?_) l;simpa(disch:=assumption) using(h i).app x
lemma qSi(i:I):(Hom.eval (λ _=>X) i).Links (a.pow I) a:=by
 unfold Hom.Links;apply Hom.ext;intro x;simp
lemma qSj:(Hom.id X).Links a a:=by simp[Hom.Links]
lemma qSk(h:f.Links a b)(hf:f.Bijective):
  (f.inv hf).Links b a:=by
 unfold Hom.Links;apply Hom.ext;intro x;apply hf.1;simp[h.app]
end
lemma clean_prod{d:Input}{m:Mill d}{X Y:m.C.Obj}{a:(hH X X)}{b:(hH Y Y)}(h:Clean a)(k:Clean b):Clean (a.prod b):=
 have hx:qas X:=⟨h.UL,h.TL⟩;have hy:qas Y:=⟨k.UL,k.TL⟩;have p:=hx.prod hy
 (h.comp (.spell (.fst X Y) p hx) p hx).pair
  (k.comp (.spell (.snd X Y) p hy) p hy) p hx hy
variable(j:Jam z.H z.upper.grid)
lemma qSe(hs:z.H.Extra s)(tag:Hy (Fin 4))(i:(nF ℕ)):
  (Marquee.Q8 (z:=z.H) z.ribbon s tag i).Links (j.op z.upper.stage) (j.op (z.upper.g7 hs)):=by
 have e:=j.ev (.inr hs) z.upper.stage (z.upper.g7 hs);unfold Marquee.Q8
 split
 · next h=>exact(j.br h.2 ((show z.H.Ribbon from z.ribbon).dO i)).comp e
 ·exact e
lemma qSl(i:z.H.Ports):(z.H.jA i).Links j.first (j.op z.upper.stage):=
 j.vx (z.H.zK z.upper.stage i)
lemma link_pick(tag:Hy (Fin 4))(pad:z.H.K6)(k:(nF ℕ))(i:z.H.Ports):
  (z.upper.pick z.ribbon tag pad k s i).Links j.first (j.op z.upper.stage):=by
 unfold Marquee.pick;split
 ·exact j.strut z.one z.upper.stage (z.upper.TG pad)
 split
 · next h=>exact(j.vx (z.upper.session h.2)).comp ((z.qSe j h.2 _ _).comp (z.qSl j i))
 ·exact j.vx (z.H.iP z.upper.stage (by(nlinarith only[(Params.EB z.H.toParams).left])) k)
lemma qSp:z.upper.T6.Links (j.op z.upper.stage) (j.first.pow z.H.Ports):=
 qSk (qSg (z.qSl j) z.H.pE) _
lemma qSc(i:z.Guards):(z.guard i).Links j.first j.first:=by
 have k:(z.upper.select z.ribbon M5 o9 (ifst i)).Links j.first (j.op z.upper.stage):=by
  unfold Marquee.select;exact z.link_pick j _ _ _ _
 exact(qSi (isnd i)).comp ((z.qSp j).comp k)
variable{c:Quote}{f:Arr Quota z.qaN}
private def qjZ:nF ℝ:=by
 have b:BelowHorizon z.sound.bar:=by rw[z.sound.size.bar];exact StageSize.R.below
 exact(StageSize.U.mid (StageSize.U.mid (Scale.of z.sound.bar b))).v
private def qjY:nF ℕ:=by
 refine(im (ad (ad (ad NSA.Pin21.start z.sound.primes) z.qjZ) z.sound.n) _).pick ?_;exact λρ=> ∏ p∈ρ.1.1.2, ↑p ^ ⌈ρ.1.2 * ↑ρ.2⌉₊
private def qjV(a:z.qaN):z.qaN:=
 iconst z.sound.k.Gal (show z.qa4 from z.sound.k.nn z.qjY•1)*a
private def qjW(c:Quote)(a:z.qaN):=
 a=0 \/ ∃b:z.qaN,a=z.qjV b ∧
  (∃k:nF ℕ,c.s.m z.sound.n=2^k)/\(∀σ,NF.OK (b σ)) ∧
  c.x+NF.heightAll b/z.sound.n+hlog z.qjY/z.sound.n+(Ej 0)⁻¹<=c.y
lemma qky(h:z.M.Filled c f):∀i,z.qjW c (f i):=h
lemma qjX(h:z.M.Filled c f):z.H.Filled c f:=z.qky h
def WR(h:z.H.Client c):=
 (((j.op (h.wide rfl).1.width).pow Quota).prod (j.op (h.wide rfl).2.width)).prod
  (j.op (z.upper.YA h))
lemma qN7:lL (@WR z j):=by
 refine T4 λ _ _ h=>A4 λI r w _=> ?_;have q:=h.reindex r;have x:=Plates.OI.map q;have y:=Plates.PI.map q;have u:=(Plates.cN z.H.toParams).map q;have p:=z.H.legal_V.map x;have b:=z.H.legal_V.map y;have c:=z.H.legal_V.map u;have e:=C4 Quota I;have i:=E5 λ _:I=>(inferInstance:z.H.G.Small Quota);have a:=((HX.Obj.legal_pow.map p).app e).app i;have k:=(j.legal_op.map x).app (E5 λi=>((w i).wide rfl).1.width);have l:=(j.legal_op.map y).app (E5 λi=>((w i).wide rfl).2.width)
 have s:=(j.legal_op.map u).app (E5 λi=>z.upper.YA (w i));have f:=((((Hom.legal_pow.map p).app p).app k).app e).app i;have g:=(((((Hom.legal_prod.map a).app a).app b).app b).app f).app l;have t:=(HX.Obj.legal_prod.map a).app b;exact(((((Hom.legal_prod.map t).app t).app c).app c).app g).app s
lemma qSo(h:z.H.Client c){f:Arr Quota z.qaN}(hf:z.H.Filled c f):
  (z.qT c f).Links (z.WR j h) (j.first.pow z.K):=
 let col:=λi=>(j.br h.live ((hf i).cheap h (h.wide rfl).2)).comp
  (j.qSQ h.live (h.wide rfl).1.width)
 let issue:=qSf (qSm (qSg col (cX z.H c f))) (j.qSQ h.live (h.wide rfl).2.width)
 let zips:=qSf (j.vx (h.live.mu.pass z.upper.stage (W5 (by
  linarith only[HB.ell_pos c.s.I,h.live.f5.ports,Slot.ell_lt c.s]))))
  (j.vx (z.H.VG h.live.mu.1 (z.upper.YA h) z.upper.stage
   (W5 (by unfold Params.Y9;linarith only[]))))
 (z.qSp j).comp (zips.comp (issue.prod qSj))
lemma qhw(h:z.H.Client c):Clean (m:=z.high) (z.WR j h):=
 have k:Clean (m:=z.high) (j.op (h.wide rfl).1.width):=j.clean _
 clean_prod (clean_prod (k.pow (z.bareV _) (z.bareV _) _) (j.clean _)) (j.clean _)
lemma good:z.ask.Good j.first:=
 ⟨j.clean _,λi=>Eq.symm (z.qSc j i),
  λi=>z.WR j (z.OA (z.X2 i)),
   T4 λ _ x h=>((z.qN7 j).map (z.RJ.map h)).app
    (E5 λi=>z.OA (z.X2 (x i))),
  λi=>⟨z.qhw j (z.OA (z.X2 i)),Eq.symm (z.qSo j (z.OA (z.X2 i)) (z.qjX (z.filled i)))⟩⟩
lemma setup(h:z.piece.Premiere):Nonempty z.ask.Setup:=
 h.setup z.ask rfl z.good
end Roost
end
end OAI.NumberTheory.EllipticRank.Desk
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> hH,NSA.Scale-> sC
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
section
open RankCircuits.NSA
open RankCircuits Growth HX RankCircuits.HX.Obj
namespace RankCircuits.HX.Palette
variable{G:sC}{k:Sig G}{H:HX G k}{I:Type}
 (P:Palette H I) (s:Set I) {X Y:H.Obj}
lemma Ij(f:(hH X Y))(U:X.Sub):P.part s (f.image U)=f.image (P.part s U):=by
 have e:(P.proj s Y).comp f=f.comp (P.proj s X):=by
  apply Hom.ext;intro x;rw[vS,vS,P.natural_apply]
 rw[<-image_proj,<-image_proj,<-vc,e,vc]
lemma qJC(U:X.Sub):P.part s ⊤ ⊓ U=P.part s U:=by refine vt ?_ (le_inf (P.part_mono s le_top)<|P.part_le s U);rw[<-image_proj _ _ U];intro o x h;obtain⟨j,k⟩:=Sub.mem_inf.mp h;exact ql.mpr ⟨_,k,P.proj_of s j⟩
end RankCircuits.HX.Palette
end
end OAI.NumberTheory
end
