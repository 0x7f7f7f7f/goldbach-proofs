import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P112
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal
variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {E:Geo} {u:Param} {a:ActData E u} {n k:ℕ}
namespace Leaf
variable (x:Leaf a n k)
def gap (i:Step n k) (b:Bool) (M N:x.scene.Cut):ℝ :=
 ∑ w∈(x.event i b).ev,
  dist (x.scene.dose.bar x.scene.slot w u.P
   ((x.scene.P.vert (Op.gate ((x.event i b).gate w))).map M))
   (x.scene.dose.bar x.scene.slot w u.P N)
def toll (i:Step n k) (b:Bool) (M N:x.scene.Cut):ℝ :=
 proxy u x.s a.script.g (x.event i b).ev.card
  (x.scene.dose.cost x.scene.slot M)
  (x.scene.dose.cost x.scene.slot N)
  (x.gap i b M N)
def credit (M:x.scene.Cut):=pair (indic M) (x.scene.showFlag x.scene.signal)
open MeasureTheory
omit [TapeTheory] [FlagTheory] [PriceTheory] in
private lemma window_size:volume.real window<=1e21:=by
 norm_num [window,Real.volume_real_Ioc,Param.C0]
variable {J K:x.scene.Flag}
lemma credit_integral (hj:x.scene.Test J) :
  (∫ t in window,x.credit (cut J t))=pair J (x.scene.showFlag x.scene.signal):=by
 rw [← spread_pair,
  hj.simple.spread_eq (by simp) hj.cap,ind_top,pair_anchor_left,
  (x.S.embed_realize x.scene.slot).len_push,x.len_signal]
 simp only [mul_zero,zero_add]
 rfl
lemma cost_small (hj:x.scene.Test J) :
  SmallIntegral window (λt=>x.scene.dose.cost x.scene.slot (cut J t)) (u.X^52*x.s) :=
 ⟨hj.simple.integrableOn _,hj.cost.trans (by change scale x.scene.q*_<=_*scale x.scene.q;(rw [mul_comm];exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u.X0 (by decide)) (scale_pos _).le))⟩
set_option maxRecDepth 4096 in
lemma toll_small (hj:x.scene.Test J) (hk:x.scene.Test K)
   {i} (b) (h:x.scene.Tracks J (x.switch i) K) :
   SmallIntegral window (λt=>x.toll i b (cut J t) (cut K t)) (x.s/1e200):=by
 refine proxy_small window_size x.pos a.script.g_pos (x.event i b).card_pos
   (x.event i b).mass (x.cost_small hj) (x.cost_small hk) ?_
 simp_rw [gap,dist_comm _ (x.scene.dose.bar _ _ _ (cut K _))]
 have t:=discrepancy (x.event i b).ne x.pos window ?_ (h _ _ (x.realizes i b))
 · convert t using 1
   funext w
   refine Finset.sum_congr rfl λ _ _ => ?_
   rw [x.scene.cut_screen,x.scene.cut_screen,Scene.targetFlag,BAction.cut_route]
   rfl
 · intro w
   rw [rate_F,(x.scene.grade w).total_eq]
   have e:total x.scene.Cut=_:=x.scene.vol
   change u.P*total x.scene.Cut<=_
   rw [e,actSlot_width]
   change u.P*(x.s*_)<=_
   (linarith only [mul_pos x.pos u.P_pos])
set_option maxRecDepth 4096 in
lemma harvest (h:x.scene.Active) :
  ∃ (M:x.scene.Cut) (N:Step n k->x.scene.Cut),
   x.scene.S.Mask x.scene.slot M/\(∀ i,x.scene.S.Mask x.scene.slot (N i)) ∧
   Ahead x.s (x.credit M) (λi b=>x.toll i b M (N i)):=by
 obtain ⟨J,hj,sig,tr⟩:=h
 choose K hk track using (λi=>tr (x.switch i))
 obtain ⟨t,-,good⟩:=ahead measurableSet_Ioc window_size x.dim x.pos
  (hj.simple.integrableOn x.credit)
  (by
   rw [x.credit_integral hj]
   exact le_trans (by change scale x.scene.q/_<=_;(have:=(scale_pos x.scene.q);bound)) sig)
  (λi b=>x.toll_small hj (hk i) b (track i))
 exact ⟨_,_,hj.mask t,λi=>(hk i).mask t,good⟩
end Leaf
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
section
open RankCircuits.NSA.Pin21 RankCircuits NSA Pas Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
variable{A:SB.{0}}
namespace Tape
variable {D:Script} {S:Square D} {t:Tape S} [t.Register]
 [HIdx A] {p q:HP D.S A} {X:t.Cut}
lemma qgj (t:Tape S) [t.Register] (I:Set ℕ) (ho:hpOrth p q):
  t.Auto I (Op.swap ho) :=
 .qZU (qFK ..) (zkm ..) (zFC ..)
lemma Fresh.swap (h:t.Fresh q X) (ho:hpOrth p q):
  t.Fresh p ((t.act (Op.swap ho)).map X):=by
 rintro _ hr hp ⟨f,rfl⟩
 have hg:=(qFK (K:=D.K) (G:=Gate) ho D.n).rat
 have hr':(inflate q f).Rat D.n:=by simpa using hr
 have hp':(inflate q f).Pure:=by simpa using hp
 rw [Stable, <- Hom.mul_map, <- t.act_mul hr hg,zFz,
  t.act_mul hg hr',Hom.mul_map]
 exact(t.act _).map_mono (h hr' hp' ⟨_,rfl⟩)
end Tape
end
section
open RankCircuits NSA Pas Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[FlagTheory.{1}]{D:Script}{S:Square D}
namespace Tape
variable{t:Tape S}[t.Valid]{x:F t.Cut}
lemma zCY (h:∀ r,t.Small (cut x r)):0 <= spread t.ht x:=by
 rw [spread_eq_integral t.ht_top]
 exact MeasureTheory.integral_nonneg λr=>(h r).ht_nonneg
lemma zC1 {f:D.R} (hf:f.Good D.n) (hc:f.cost D.n=0)
  (hb:Function.Bijective (t.act f)) (hx:Simple x)
  (h:∀ r,t.Small (cut x r)):
  spread t.ht (warp (t.act f) x) <= spread t.ht x:=by
 rw [spread_eq_integral t.ht_top,spread_eq_integral t.ht_top]
 refine MeasureTheory.integral_mono ((hx.warp _).integrable t.ht_bot t.ht_top)
  (hx.integrable t.ht_bot t.ht_top) ?_
 intro r
 dsimp
 rw [cut_warp hb]
 simpa[hc] using t.ht_map_le hf (h r)
end Tape
namespace Arch
open Param
variable{A:SB.{0}}
section
variable(t:Tape S)(m:Meter (F t.Cut))(p:HP D.S A)
structure Candidate (x:F t.Cut):Prop where
 simple:Simple x
 cap:InCap (-C0) C0 x
 recipe:∃ I:Finset ℕ, ∀ r,t.Recipe m I (cut x r)
 spare:∃ (B:SB.{0}) (u:HP D.S B),SmallPort B D.n ∧
  ∀ q:HP D.S A,hpOrth q u->hpOrth q p /\ ∀ r,t.Fresh q (cut x r)
structure Symmetric (J:Set ℕ) (X:F t.Cut):Prop where
 gate ⦃g:Gate⦄ : g.On Jᶜ -> ∀ r,t.Stable (Op.gate g) (cut X r)
 pure ⦃f:D.R⦄ : f.Good D.n->f.cost D.n<=0->f.Pure →
  ∀ r,t.Stable f (cut X r)
structure Clean (T:Finset ℕ) (x:F t.Cut):Prop extends Candidate t m p x where
 avoids:∃ I:Finset ℕ,Disjoint I T /\ ∀ r,t.Recipe m I (cut x r)
 fresh (r):t.Fresh p (cut x r)
end
variable {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} {p:HP D.S A}
 {x X:F t.Cut}
lemma Candidate.small (h:Candidate t m p x) (hm:t.Calibrated m) (r):
 t.Small (cut x r):=(h.recipe.choose_spec r).small hm
lemma Candidate.qDw [HIdx A] (h:Candidate t m p x)
   (hm:t.Calibrated m) (hA:SmallPort A D.n) (hs:Room D.S D.n)
   {J} (hX:Symmetric t J X):
   ∃ y,Candidate t m p y/\(∀ r,t.Fresh p (cut y r)) ∧
    dist y X=dist x X/\spread t.ht y <= spread t.ht x:=by
 obtain ⟨B,u,hB,hu⟩:=h.spare
 obtain ⟨q,hq⟩:=hs.fresh hB hA u
 obtain ⟨ho,hf⟩:=hu q hq.symm
 let f:D.R:=Op.swap ho.symm
 obtain ⟨I,hI⟩:=h.recipe
 have ha:t.Auto I f:=t.qgj I ho.symm
 have hc:f.cost D.n=0:=qqk ..
 refine ⟨warp (t.act f) x,⟨h.simple.warp _,h.cap.warp _,⟨I,λr => ?_⟩, ?_⟩, ?_, ?_,
   Tape.zC1 ha.good hc ha.bij h.simple (h.small hm)⟩
 · rw [cut_warp ha.bij]
   exact .map ha (hI r)
 · refine ⟨_,hpPair u q hq,hB.prod hA, ?_⟩
   intro a oa
   have oa₁:hpOrth a u:=by simpa using oa.sub_right hpFst
   have oa₂:hpOrth a q:=by simpa using oa.sub_right hpSnd
   obtain ⟨o',sp⟩:=hu a oa₁
   refine ⟨o',λr => ?_⟩
   rw [cut_warp ha.bij]
   exact (sp r).map ha.rat (zFA ho.symm) (o'.pair oa₂ _)
 · intro r
   rw [cut_warp ha.bij]
   exact (hf r).swap ho.symm
 ·simpa[warp_eq (hX.pure ha.good hc.le (zkm _))] using dist_warp (t.act f) x X
lemma Candidate.clean [HIdx A] (h:Candidate t m p x)
   (hm:t.Calibrated m) (hA:SmallPort A D.n) (hs:Room D.S D.n)
   {J T:Finset ℕ} (hX:Symmetric t J X) (d:Disjoint J T):
   ∃ z,Clean t m p T z/\dist z X=dist x X/\spread t.ht z <= spread t.ht x:=by
 obtain ⟨y,hy,hf,hd,hc⟩:=h.qDw hm hA hs hX
 obtain ⟨I,hI⟩:=hy.recipe
 obtain ⟨g,e,hg,a,he⟩:=Gate.avoid I T d
 let z:=warp (t.act (gate g)) y
 have hb:=t.act_gate_bijective g
 have ecut (r):cut z r=t.motion g (cut y r):=cut_warp hb y r
 have recp (r):t.Recipe m (I.map e.toEmbedding) (cut z r):=by
   rw [ecut,Finset.coe_map]
   exact (hI r).rename hm a
 refine ⟨z,⟨⟨hy.simple.warp _,hy.cap.warp _,⟨_,recp⟩, ?_⟩,⟨_,he,recp⟩, ?_⟩, ?_, ?_⟩
 · obtain ⟨B,u,hB,hu⟩:=hy.spare
   exact ⟨B,u,hB,λq hq=>⟨(hu q hq).1,λr=>by
    rw [ecut];exact ((hu q hq).2 r).motion _⟩⟩
 · intro r
   rw [ecut];exact (hf r).motion _
 · simpa [z,hd,warp_eq (hX.gate hg)] using dist_warp (t.act (gate g)) y X
 ·exact(Tape.zC1 (good_gate _) (cost_gate ..) hb hy.simple (hy.small hm)).trans hc
def yB (t:Tape S) (c:ℝ) (X x:F t.Cut) :=
 dist x X^2+spread t.ht x/c
lemma Candidate.qYP [HIdx A] (h:Candidate t m p x)
   (hm:t.Calibrated m) (hA:SmallPort A D.n) (hs:Room D.S D.n)
   {J T:Finset ℕ} (hX:Symmetric t J X) (d:Disjoint J T)
   {c ε:ℝ} (hc:0<c) (hε:0<ε):
   ∃ z,Clean t m p T z /\ ∀ y,Candidate t m p y →
     yB t c X z<= yB t c X y+ε:=by
 let s:=yB t c X '' {y | Candidate t m p y}
 have hb:BddBelow s:=by
   refine ⟨0,?_⟩
   rintro _ ⟨y,hy:Candidate _ _ _ _,rfl⟩
   exact NV (KU _) (HK (Tape.zCY (hy.small hm)) hc.le)
 obtain ⟨_,⟨y,hy,rfl⟩,hmin⟩:=exists_lt_of_csInf_lt (s:=s) ⟨_,_,h,rfl⟩
   (lt_add_of_pos_right _ hε)
 obtain ⟨z,hz,hd,hc'⟩:=Candidate.clean hy hm hA hs hX d
 refine ⟨z,hz,λw hw => ?_⟩
 calc
   _<= yB t c X y:=by unfold yB;rw [hd];gcongr
   _ <= sInf s+ε:=hmin.le
   _<=_:=ddI (csInf_le hb ⟨_,hw,rfl⟩) _
end Arch
end
namespace Arch
open RankCircuits EC Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Param
section
variable(u:Param)
def mist:=1/u.L^(1/4:ℝ)
def tol:=1/u.P^(20*A)
def full:=tilt (rows u)
def half:Fin (rows u)->ℝ:=(1/2:ℝ)•full u
variable {u} [FlagTheory.{1}]
 {E:Geo} {D:ActData E u} {S:Square D.script}
 (t:Tape S) (m:Meter (F t.Cut))
 (J:ArchKit D.arena) {s:ℝ} (W:Workshop D s)
 {M:Type} (l:Layout u M)
structure Start (Y Y₀:F t.Cut):Prop where
 candidate:Candidate t m W.port Y₀
 close:dist Y₀ (clip Y (-C0) C0) <= mist u
 spread_le:spread t.ht Y₀<=fund u s*mist u^2
variable[t.Register]
def blocks:=t.blocks W.K7
def T (i:Fin u.cap) (β:M->ℤ):=warp (t.act (W.B4 J l i β))
def step (i:Fin u.cap) (β:M->ℤ) :=
 (blocks t W).step (full u) (T t J W l i β)
def movement (i:Fin u.cap) (β:M->ℤ) (z:F t.Cut) (o:Fin (rows u)->ℝ) :=
 let H:=(blocks t W).add z o
 dist (T t J W l i β H) H
structure Comparator (Y X:F t.Cut):Prop where
 close:dist X (clip Y (-C0) C0) <= mist u
 symm:Symmetric t l.y.bits X
 motion (i:Fin u.cap) (β:M->ℤ) (hβ:∀ x, |β x| <= u.r):
  movement t J W l i β X (half u)<=tol u
def fZ:Prop :=
 ∀ (i:Fin u.cap) (β:M->ℤ) (z:F t.Cut),
   SimpleOn {U | t.Small U} z->InCap (-C0) C0 z->(blocks t W).Fits z →
     let z':=step t J W l i β z
     let R:=(blocks t W).flag (full u)
     spread t.ht z' <= spread t.ht z +
       fund u s*(Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z' R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R+tol u)
end
end RFS.Arch
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Tick
variable(d e:Tick G)(U V:H.model.Zone A)
def push:H.model.Zone A :=
 Band.uC (H:=H) (λa=>∃ b,(U).contains b/\d.run b=a)
lemma KP (E:H.Ticket A):d.push (H.zone E)=(H.zone (E.move d.mod)) :=
 Band.DF (U:=H.band (E.move d.mod)) (mem_move E d)
lemma mem_push (a:H.model.Pin o A):
  ((d.push U).contains a) ↔ ∃ b,(U).contains b/\d.run b=a:=by
 obtain⟨E,rfl⟩:=H.gH U;rw[KP];exact mem_move E d a
lemma legal_push:LD (@push _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λI bR2 U hU => ?_;let A:=λj=>bX0 (bR1 (bR2 j));have hA:AD A:=((bH0.reindex bR1).reindex bR2);let d:=λj=>bX1 (bR2 j);have hd:AD d:=(bH1.reindex bR2)
 obtain ⟨E,h,rfl⟩:=H.GP hU.asLegal
 simp only [KP]
 have hv:AD (λi=>(d i).val):=hd
 have e:=((((Card.legal_move (b:=b) I).app ((H.qPP I).app hA)).app (plot_iff_legal.mpr h)).app hv).app
  (E5 λi=>(d i).mod)
 exact((H.legal_zone I).app hA).app e
def ker:H.model.Zone A :=
 Band.uC (H:=H) (λp=>((U).contains p)/\d.run p=0)
lemma ker_zone (E:H.Ticket A):d.ker (H.zone E)=H.zone (H.kernel E d) :=
 Band.DF (U:=H.band (H.kernel E d)) (d.qVU E)
lemma legal_ker:LD (@ker _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λI bR2 U hU => ?_;let A:=λj=>bX0 (bR1 (bR2 j));have hA:AD A:=((bH0.reindex bR1).reindex bR2);let d:=λj=>bX1 (bR2 j);have hd:AD d:=(bH1.reindex bR2)
 obtain ⟨E,h,rfl⟩:=H.GP hU.asLegal
 simp only [ker_zone]
 exact((H.legal_zone I).app hA).app ((((H.qPi I).app hA).app (plot_iff_legal.mpr h)).app hd)
@[simp] theorem mem_ker (a:H.model.Pin o A):
  ((d.ker U).contains a)↔((U).contains a)/\d.run a=0:=by
 obtain ⟨E,rfl⟩:=H.gH U
 rw[ker_zone];exact d.qVU E a
lemma rank:(d.push U).dim=U.dim - (d.ker U).dim:=by
 obtain ⟨E,rfl⟩:=H.gH U
 rw[ker_zone,KP];exact d.quE E
def pull:H.model.Zone A :=
 Band.uC (H:=H) (λa=>((U).contains a)/\((V).contains (d.run a)))
private lemma zke (a:H.model.Pin o A):
   ((U⊓(V⊔d.ker (U⊔V))).contains a)↔((U).contains a)/\((d.push V).contains (d.run a)):=by
 rw [Zone.mem_inf,Zone.mem_sup,mem_push]
 constructor
 · rintro ⟨h,b,k,c,l,rfl⟩
   exact ⟨h,b,k,by rw [run_add,((mem_ker ..).mp l).2,add_zero]⟩
 · rintro ⟨h,b,k,e⟩
   refine ⟨h,b,k,a-b,(mem_ker ..).mpr ⟨?_,by simp [e]⟩,by abel⟩
   exact Zone.mem_sup.mpr ⟨_,h,_,V.neg_mem k,by abel⟩
lemma pull_push:d.pull U (d.push V)=U⊓(V⊔d.ker (U⊔V)):=by
 apply Band.DF
 exact zke d U V
lemma Rk (E:H.Ticket A):d.push (H.zone (E.move d.e9))=(H.zone E):=by
 rw[KP,Card.back]
@[simp] theorem mem_pull (a:H.model.Pin o A):
  ((d.pull U V).contains a)↔((U).contains a)/\((V).contains (d.run a)):=by
 obtain ⟨E,rfl⟩:=H.gH V
 rw [← d.Rk E,pull_push]
 exact zke ..
lemma legal_pull:LD (@pull _ _ _ _ H):=by
 refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 V hV => ?_;let A:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hA:AD A:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let d:=λj=>bX1 (bR2 (bR3 j));have hd:AD d:=((bH1.reindex bR2).reindex bR3);let U:=λj=>bX2 (bR3 j);have hU:AD U:=(bH2.reindex bR3)
 obtain ⟨E,h,e⟩:=H.GP hV.asLegal
 have k:V=λi=>(d i).push (H.zone ((E i).move (d i).e9)):=by simp [Rk,e]
 change AD (λi=>(d i).pull (U i) (V i))
 rw [k]
 simp only [pull_push]
 have hv:AD (λi=>(d i).val):=hd
 have hn:AD (λi => -(d i).val):=U2 (λx:ℝ => -x) hv
 have r:=((((Card.legal_move (b:=b) I).app ((H.qPP I).app hA)).app (plot_iff_legal.mpr h)).app hn).app
  (E5 λi=>(d i).e9)
 have w:=((H.legal_zone I).app hA).app r
 have sp:=(HX.Zone.legal_sup (C:=H.model) I).app hA
 have t:=(((legal_ker (H:=H) I).app hA).app hd).app ((sp.app hU).app w)
 exact(((HX.Zone.legal_inf (C:=H.model) I).app hA).app hU).app ((sp.app w).app t)
lemma dim_pull:(d.pull U V).dim=U.dim - (d.push U).leak V:=by
 have e:d.push (d.pull U V)=d.push U⊓V:=by
  apply HX.Zone.ext;intro x;simp only [Zone.mem_inf,mem_push,mem_pull]
  constructor
  · rintro ⟨a,⟨h,k⟩,rfl⟩;exact ⟨⟨a,h,rfl⟩,k⟩
  · rintro ⟨⟨a,h,rfl⟩,k⟩;exact ⟨a,⟨h,k⟩,rfl⟩
 have k:d.ker (d.pull U V)=d.ker U:=by apply HX.Zone.ext;intro x;simp +contextual
 rw [Zone.leak,← e,d.rank U,d.rank (d.pull U V),k]
 abel
section
variable(tiny:G.Tiny d.val)
include tiny
lemma zID:d.push U=U:=by
 have z:d.ker U = ⊥ := by
   apply UJ _ bot_le
   intro o a k
   exact Zone.mem_bot.mpr (d.zIB tiny a ((mem_ker ..).mp k).2)
 apply dbw
 · intro o a k
   obtain ⟨b,h,rfl⟩:=(mem_push ..).mp k
   exact d.run_mem U h
 ·simp[rank,z]
lemma zIE (a:H.model.Pin o A):((U).contains (d.run a))↔((U).contains a):=by
 refine ⟨λh => ?_,d.run_mem U⟩
 rw [← d.zID U tiny,mem_push] at h
 obtain ⟨b,k,l⟩:=h
 rwa[sub_eq_zero.mp (d.zIB tiny (a-b) (by simp[l]))]
end
private lemma congr_le (h:G.res d.val=G.res e.val) (l:d.val<=e.val)
  (a:H.model.Pin o A):((U).contains (d.run a))↔((U).contains (e.run a)):=by
 let k:Tick G:=⟨e.val-d.val,sub_nonneg.mpr l,e.mod.sub d.mod⟩
 have t:G.Tiny k.val:=by
  change G.Tiny (e.val-d.val)
  exact ((Scale.res_eq_iff e.mod d.mod).mp h.symm)
 have eq:d+k=e:=Subtype.ext (show d.val+(e.val-d.val)=_ by abel)
 rw[← eq,← run_run,k.zIE U t]
variable(h:G.res d.val=G.res e.val)
include h
lemma YW (a:H.model.Pin o A):((U).contains (d.run a))↔((U).contains (e.run a)):=by
 rcases le_total d.val e.val with l|l
 · exact congr_le d e U h l a
 ·exact(congr_le e d U h.symm l a).symm
lemma Pk:d.pull U V=e.pull U V:=by
 apply HX.Zone.ext;intro x;rw[mem_pull,mem_pull,d.YW e V h]
lemma Sk:d.push U=e.push U:=by
 apply UJ
 · intro o a m
   obtain ⟨b,k,rfl⟩:=(mem_push ..).mp m
   rw [d.YW e _ h,mem_push]
   exact ⟨b,k,rfl⟩
 · intro o a m
   obtain ⟨b,k,rfl⟩:=(mem_push ..).mp m
   rw [e.YW d _ h.symm,mem_push]
   exact⟨b,k,rfl⟩
end EllipticRank.Engine.Tick
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
structure Float {W:C.Obj} (F:V.Flag->W.Flag) (c:G.R):Prop where
 legal:LD F
 mod:ledgerD.Mod c.val
 one:1<=c
 dim:W.dim<=c*V.dim
 excess:∀ Y Z r,(F Y).excess (F Z) r<=c*Y.excess Z r
 bound (a:(ND ℝ)) (ma:ledgerD.Mod a) (na:1<=a):
  ∃ b:(ND ℝ),ledgerD.Mod b/\1<=b ∧
   ∀ Y:V.Flag,Y.Within (-a) a->(F Y).Within (-b) b
set_option maxHeartbeats 600000 in
lemma Float.surf {W:C.Obj} {F:V.Flag->W.Flag} {c:G.R} (k:Float F c)
   (h:Surf T f X m) {L:TD} (le:L<=T):
   Surf L f (λS x=>F (X S x)) (c*m):=by
 have lf:LD F:=k.legal
 have lx:LD X:=h.legal
 let Y S x:=F (X S x)
 have ly:LD Y:=by exact λI=>A4 λJ r x a=>A4 λJ_1 r x_1 a=>B1 (lf J_1) (B1 (B1 (lx J_1) (B1 (T3 ‹AD x› J_1) (B1 (G4 r J_1) (XX J_1)))) ‹AD x_1›)
 have cn:0<c:=zero_lt_one.trans_le k.one
 have compare {x y:G.R} (nn:0<=y) (d:y<=c*x):
    0<=(y/(c*m)).val/\(y/(c*m)).val<=(x/m).val:=by
   have p:0<c*m:=PU cn h.pos
   have u:y/(c*m)<=x/m :=
    (LY d p.le).trans
     (mul_div_mul_left x m cn.ne').le
   exact ⟨HK nn p.le,u⟩
 have tail S r:ex (Y S) (Y ∅) r<=c*ex (X S) (X ∅) r:=by
   unfold ex;refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (ly.app (C4 S)) (ly.app (C4 ∅)) r)) (Sums.mul_left _ _ (Sums.self _ _ (D5 (lx.app (C4 S)) (lx.app (C4 ∅)) r))) True.intro ?_;intro;exact k.excess ..
 have dist (S T') (p:HPerm (Sea A))
    (t:Small T m (d2 (X S) (λx=>X T' (p x)))):
    Small L (c*m) (d2 (Y S) (λx=>Y T' (p x))):=by
   have lp:LD (λi:Sea A=>p i):=(Current.permAt (I:=Sea A)).app (C4 p)
   have yp:LD (λi=>Y T' (p i)):=T4 λQ _ hi =>
    (ly.map (C4 T' Q)).app (lp.map hi)
   have xp:LD (λi=>X T' (p i)):=T4 λQ _ hi =>
    (lx.map (C4 T' Q)).app (lp.map hi)
   have d:d2 (Y S) (λx=>Y T' (p x))<=c*d2 (X S) (λx=>X T' (p x)):=by
    rw [← ex_zero,← ex_zero];unfold ex;refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (ly.app (C4 S)) yp 0)) (Sums.mul_left _ _ (Sums.self _ _ (D5 (lx.app (C4 S)) xp 0))) True.intro ?_;intro;exact k.excess ..
   obtain ⟨a,b⟩:=compare (d2_nn (ly.app (C4 S)) yp) d
   exact (M4 a b).trans_much (Scale.Tiny.mono t le)
 change Surf L f Y _
 have d:ledgerD.Mod W.dim.val:=by
   exact (M4 (show 0<=W.dim.val from W.dim_nonneg)
    (show W.dim.val<=c.val*V.dim.val from k.dim)).trans (k.mod.mul h.mass)
 have big:¬ ledgerD.Tiny (c*m).val:=by
   intro z;apply h.big
   exact dey z (show 0 <= m.val from h.pos.le)
    (show m.val<=(c*m).val from le_mul_of_one_le_left h.pos.le k.one)
 refine ⟨h.coarse,d,
   PU cn h.pos,k.mod.mul h.size,
   big,ly,?_,λ _ _ _ b=>HY F (h.reads _ _ _ b),
   ?_,?_,λS g a b=>dist S S _ (h.gate S g a b),λS p=>dist _ _ _ (h.perm S p)⟩
 · obtain ⟨a,ma,na,u⟩:=h.bounded
   obtain ⟨b,mb,nb,d⟩:=k.bound a ma na
   exact ⟨b,mb,nb,λ _ _=>d _ (u ..)⟩
 · intro S
   obtain ⟨a,b⟩:=compare (YF _ (ly.app (C4 S)) (ly.app (C4 ∅))) (tail S (1/1000000))
   exact (M4 (KU _) (pow_le_pow_left₀ a b 2)).trans (h.escape S)
 · intro S i j a
   obtain ⟨u,v⟩:=compare (YF _ (ly.app (C4 S)) (ly.app (C4 ∅))) (tail S (G.res (Q (i+2))/2))
   exact(M4 u v).trans_much (h.tail S i j a)
end RankCircuits.XTR.Reef
end
section
open RankCircuits.NSA.Plot renaming reindex->qi
open RankCircuits.NSA.Plot renaming app->qa
open RankCircuits.NSA renaming plot_fun->qf
open RankCircuits.NSA.Transfer.Prog renaming plot_read->qr
open RankCircuits.NSA.Transfer.Prog renaming plot_push->qs
open RankCircuits.NSA renaming legal_auto->ql
open RankCircuits.NSA renaming plot_proof->qp
namespace EllipticRank.PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
lemma zAN (g k:File p) (l:Line R) (m:Line T)
   (f:(WD (on h X R) (on h X T)))
   (q:Claim letters->Claim letters)
   (mem:∀ {c},c∈k.val ↔ ∃ b∈g.val,q b=c)
   (map:∀ c:Safe p,c.val∈g.val →
    ∃ x:W0 p (carrier c), ∃ d,
     see (cr c.val) d x.val=q c.val ∧
     scan l x=(scan m (parse c)).comp f):
   sol l k=f.preimage (sol m g):=by
 apply Obj.Sub.ext;intro a
 rw [G5,mem_sol,mem_sol]
 constructor
 · intro h c s
   obtain ⟨x,d,e,r⟩:=map c s
   have t:=mem.mpr ⟨_,s,rfl⟩
   have z:=h ⟨_,k.prop.2 _ t⟩ t
   rw [Rh _ _ _ x e,r,Hom.comp_apply] at z
   exact Hom.mem_preimage.mpr z
 · rintro h ⟨b,_⟩ s
   obtain ⟨j,t,e⟩:=mem.mp s
   change _=b at e
   subst b
   let c:Safe p:=⟨j,g.prop.2 _ t⟩
   obtain ⟨x,d,e,r⟩:=map c t
   rw [Rh _ _ _ x e,r,Hom.comp_apply]
   exact Hom.mem_preimage.mp (h c t)
def shift{d} (hd:D.Mod d) (g:File p):File p:=⟨_,g.prop.shift hd⟩
set_option maxHeartbeats 510000 in
lemma sol_shift {d} (hd:D.Mod d) (g:File p) (l:Line R):
  sol l (shift hd g)=sol l g:=by
 rw [zAN g (shift hd g) l l (Hom.id _) (λc=>c.shift d) (λ{c}=>Guard.mem_shift g.val d (c:=c))]
 · apply Obj.Sub.ext;intro a;rw [G5,ddH]
 intro c _
 refine ⟨parse c,c.val.offset+d,?_,(Hom.comp_id _).symm⟩
 rw[←shift_see,uP]
lemma price_shift {d} (hd:D.Mod d) (g:File p):
  price (shift hd g)=price g :=
 UJ (price_le (λl=>(sol_shift hd g l).ge))
  (price_le (λl=>(sol_shift hd g l).le))
variable{u v:Op letters}
def act (s:Stable (budget p) u) (x:W0 p A):W0 p A :=
 ⟨_,s x.prop⟩
def load (s:Stable (budget p) u) (g:File p):File p :=
 ⟨_,s.load g.prop⟩
lemma IX (s:Stable (budget p) u) (g:File p) (l:Line R) (m:Line T)
  (f:Arr R T)
  (e:∀ c:Safe p,c.val∈g.val →
   scan l (act s (parse c))=(scan m (parse c)).comp (run h X f)):
  sol l (load s g)=(run h X f).preimage (sol m g) :=
 zAN _ _ _ _ _ _ u.mem_load λc i=>⟨_,c.val.offset,
  by unfold act;dsimp;rw[←Op.run_see,uP],e c i⟩
def KD (s:Stable (budget p) u) :=
 ∀ ⦃R:Wire D⦄ (l:Line R), ∃ (m:Line R) (f:Arr R R),
  ∀ {A} (x:W0 p A),scan l (act s x)=(scan m x).comp (run h X f)
def Spread (s:Stable (budget p) u) :=
 ∀ ⦃R:Wire D⦄ (l:Line R) (t:Rack D), ∃ f:Arr R (span t),
  ∀ {A} (x:W0 p A),e5 x<=t →
   scan l (act s x)=(scan (line t) x).comp (run h X f)
variable{s:Stable (budget p) u}{t:Stable (budget p) v}
lemma KD.spread (σ:KD s):Spread s:=by
 intro _ l t
 obtain ⟨m,f,e⟩:=σ l
 refine ⟨(qU t m).comp f,λx i => ?_⟩
 rw[run_comp,e,iX m x i,dap]
lemma KD.mul (σ:KD s) (τ:KD t):KD (s.mul t):=by
 intro _ l
 obtain ⟨m,f,e⟩:=σ l
 obtain ⟨n,k,e'⟩:=τ m
 refine ⟨n,k.comp f,λx => ?_⟩
 have q:act (s.mul t) x=act s (act t x):=Subtype.ext (Op.mul_act ..)
 rw[q,run_comp,e,e',dap]
lemma Spread.zero:Spread (p:=p) Stable.zero:=by
 intro _ l t
 refine ⟨0,λx _ => ?_⟩
 rw [show act Stable.zero x=empty p _ from Subtype.ext (Op.zero_act ..),Hn,run_zero]
 apply Hom.ext;intro x;simp
lemma Spread.one:Spread (p:=p) Stable.one:=by
 intro _ l t
 refine ⟨qU t l,λx i => ?_⟩
 rw [show act Stable.one x=x from Subtype.ext (Op.one_act ..)]
 exact iX l x i
lemma Spread.sub (σ:Spread s) (τ:Spread t):Spread (s.sub t):=by
 intro _ l a
 obtain ⟨f,e⟩:=σ l a
 obtain ⟨k,e'⟩:=τ l a
 refine ⟨f-k,λx i => ?_⟩
 have q:act (s.sub t) x=less (act s x) (act t x):=Subtype.ext (Op.sub_act ..)
 rw [q,Kn,e x i,e' x i,run_sub]
 apply Hom.ext;intro x;simp
lemma Spread.of_eq(σ:Spread s) (e:u=v):Spread t:=by subst v;exact σ
lemma Spread.add (σ:Spread s) (τ:Spread t):Spread (s.add t) :=
 (σ.sub (Spread.zero.sub τ)).of_eq (by simp)
lemma Spread.price_le (σ:Spread s) (g:File p):price (load s g)<=price g:=by
 let l:=line (spine (load s g))
 obtain ⟨f,e⟩:=σ l (spine g)
 exact qHp _ _ _ _ f (IX s g _ _ _ (λc i=>e _ (leg c i)))
lemma Spread.zuu (σ:Spread s) (g:File p) (x:W0 p A):
  scope (load s g) (act s x) <= scope g x:=by
 let l:=line (spine (load s g)⊔e5 (act s x))
 obtain ⟨f,e⟩:=σ l (spine g⊔e5 x)
 exact zm4 _ _ _ _ f _ _
  (IX s g _ _ _ (λc i=>e _ ((leg c i).trans le_sup_left)))
  (e x le_sup_right)
end EllipticRank.PlateBuild
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.PlateBuild
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
open scoped Classical
def pad (l:Line R) (U:Region letters):Arr R R :=
 ⟨λi j=>if Key.store (l j)∈U/\i=j then 1 else 0,by exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a=>plot_ite (qa (qa (legal_and J_1) (Transfer.Prog.plot_readProp ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×Set (Alphabet.Store ρ.2))×Alphabet.Store ρ.1.2) (λρ=>ρ.2∈ρ.1.2) (qs ((ρ:(_:PUnit.{1})×Alphabet)×Set (Alphabet.Store ρ.2)) (λρ=>Alphabet.Store ρ.1.2) (ql _ J_1) (qr ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Key ρ.2) (λρ=>Alphabet.Store ρ.1.2) (λρ=>ρ.2.store) (qs ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Key ρ.2) (ql _ J_1) (qa (G4 l J_1) ‹AD x_1›)))))) (qa (qa (qa (legal_internal_eq J_1) (ql R.ix J_1)) (qi ‹AD x› r)) ‹AD x_1›)) (ql 1 J_1) (ql 0 J_1)⟩
lemma zud (l m:Line R) (x y:W0 p A) (U:Region letters)
   (onR:∀ i j,Key.store (l j)∈U->cell x i (l j)=cell y i (m j))
   (offR:∀ i j,Key.store (l j)∉U->cell x i (l j)=0):
   scan l x=(scan m y).comp (run h X (pad l U)):=by
 unfold scan;rw [←run_comp]
 refine HY _ (MatZ.eq_of_entries λi j => ?_)
 rw [MatZ.comp_entry,Integer.sum_eq_single j _ ?_ ?_]
 · by_cases h:Key.store (l j)∈U
   · simp [form,pad,h,onR i j h]
   · simp [form,pad,h,offR i j h]
 · intro k e;simp [pad,e]
 ·exact λI=>qf λJ r x a=>qa (qa (Integer.legal_mul J) (qa (qa (qa (qa (qa (qa (qa (MatZ.legal_entry J) (ql A.ix J)) (ql R.ix J)) (qp λi=>A.small)) (qp λi=>R.small)) (ql (form m y) J)) (ql i J)) ‹AD x›)) (qa (qa (qa (qa (qa (qa (qa (MatZ.legal_entry J) (ql R.ix J)) (ql R.ix J)) (qp λi=>R.small)) (qp λi=>R.small)) (ql (pad l U) J)) ‹AD x›) (ql j J))
lemma stable_cut(U:Region letters):Stable (budget p) (cut U):=λ _ _ hx=>hx.cut U
lemma Gn (l:Line R) (U) (x:W0 p A):
   scan l (act (stable_cut U) x)=(scan l x).comp (run h X (pad l U)) :=
 zud l l _ _ U (λ _ _ e=>Subtype.ext (by simp [cell,act,Expr.row_cut,e]))
   (λ _ _ e=>Subtype.ext (by simp[cell,act,Expr.row_cut,e]))
variable(f:Socket letters){d:(ND ℝ)}
def XK(d:(ND ℝ)) (l:Line R):Line R:=opack (λj=>Key.rename f d (l j))
lemma bo (d:(ND ℝ)) (l:Line R) (j):
  XK f d l j=Key.rename f d (l j) :=
 by
 letI:=E2 D R.ix
 exact opack_apply (f:=λj=>Key.rename f d (l j)) (by exact λI=>qf λJ r x a=>qr ((ρ:(_:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Socket ρ.2)×ℝ)×Alphabet.Key ρ.1.1.2) (λρ=>Alphabet.Key ρ.1.1.1.2) (λρ=>Alphabet.Key.rename ρ.1.1.2 ρ.1.2 ρ.2) (qs ((_:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Socket ρ.2)×ℝ) (λρ=>Alphabet.Key ρ.1.1.2) (ql _ J) (qa (G4 l J) ‹AD x›))) j
lemma zss:KD (p:=p) (Stable.peek f):=by
 intro R l
 refine ⟨XK f 0 l,Little.id R,λx => ?_⟩
 rw [run_id,Hom.comp_id]
 unfold scan
 refine HY _ (MatZ.eq_of_entries λi j=>Subtype.ext ?_)
 simp [kJ,bo,act]
 rw[bo,Key.tag_rename]
lemma Gw (md:D.Mod d) (x:W0 p A) (i) (j:Key letters):
  cell (act (Stable.post f md) x) i (j.rename f d)=cell x i j :=
 Subtype.ext (by simp[cell,act];rw[Key.tag_rename])
lemma zue (md:D.Mod d) (x:W0 p A) (l:Line R):
  scan (XK f d l) (act (Stable.post f md) x)=scan l x:=by
 unfold scan;refine HY _ (MatZ.eq_of_entries λ _ _ => ?_)
 simp[form,bo,Gw f md]
private lemma zdf (f:qCx.Socket) (d:ℝ) (k:qCx.Key):
   ∃ a:qCx.Key,k.store∈Set.range f->a.rename f d=k:=by
 by_cases h:k.store∈Set.range f
 · obtain ⟨x,h⟩:=h
   refine ⟨⟨k.tag,k.time-d,x⟩,λ _ => ?_⟩
   simp [Alphabet.Key.rename,h]
 ·exact⟨k,λe=>(h e).elim⟩
lemma qgI (d:(ND ℝ)) {I:SB} (l:(Arr I (keys letters))):
  ∃ m:(Arr I (keys letters)), ∀ j,Key.store (l j)∈f.range →
   Key.rename f d (m j)=l j:=by
 let m:Arr I (keys letters):=by
  refine (imB1 (adB1 (adB1 (adB1 (adB1 start I) f) l) d) _).pick ?_
  exact λt j=>(zdf t.1.1.2 t.2 (t.1.2 j)).choose
 refine ⟨m,λj => ?_⟩
 refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start I) f) l) d) j) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,f⟩,l⟩,d⟩,j⟩
 exact(zdf f d (l j)).choose_spec
lemma Ym (md:D.Mod d):KD (p:=p) (Stable.post f md):=by
 intro R l
 obtain ⟨m,k⟩:=qgI f d l
 refine ⟨m,pad l f.range,λx => ?_⟩
 apply zud
 · intro i j t;rw [←k j t];exact Gw f md x i _
 · intro i j t
   exact Subtype.ext (by simp[cell,act,Expr.row_post_off _ _ _ _ _ _ t])
lemma zCZ (i:Socket letters) (md:D.Mod d):
  Spread (p:=p) ((Stable.post i md).mul (Stable.peek f)) :=
 ((Ym i md).mul (zss f)).spread
lemma zAL (md:D.Mod d) (l:Line R) (g:File p):
  sol (XK f d l) (load (Stable.post f md) g)=sol l g:=by
 rw [IX _ _ _ l (Little.id R),run_id]
 · apply Obj.Sub.ext;intro a;rw [G5,ddH]
 intro c _
 rw [run_id,Hom.comp_id]
 exact zue f md _ _
lemma zi1 (md:D.Mod d) (g:File p):
  price (load (Stable.post f md) g)=price g:=by
 refine UJ ((Ym f md).spread.price_le g) ?_
 let l:=line (spine g)
 refine le_trans ?_ (DJ (XK f d l))
 rw [height,zAL f md]
 exact AY
lemma zuv (md:D.Mod d) (g:File p) (x:W0 p A):
  scope (load (Stable.post f md) g) (act (Stable.post f md) x)=scope g x:=by
 refine UJ ((Ym f md).spread.zuu g x) ?_
 let l:=line (spine g⊔e5 x)
 refine le_trans ?_ (eH (XK f d l))
 rw [reach,zue f md,zAL f md]
 exact AY
end EllipticRank.PlateBuild
end
namespace EllipticRank.PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}{g k:File p}{x y:W0 p A}{U:Region letters}(l:Line R)
abbrev panel (l:Line R) (U:Region letters):(WD (on h X R) (on h X R)) :=
 run h X (pad l U)
lemma zc0 (i:x.val.On U):(scan l x).comp (panel l U)=scan l x :=
 (Gn l U x).symm.trans (HY _ (Subtype.ext i.cut_eq))
lemma Dj (i:x.val.On Uᶜ):(scan l x).comp (panel l U)=0 :=
 (Gn l U x).symm.trans ((HY _ (Subtype.ext i.cut_zero)).trans (Hn l))
lemma panel_pre (g:File p) (U:Region letters):
  (panel l U).preimage (sol l g)=sol l (load (stable_cut U) g) :=
 (IX _ _ _ _ _ (λ _ _=>Gn ..)).symm
lemma Qb(i:g.val.On U):load (stable_cut U) g=g:=Subtype.ext i.cut_eq
lemma Ck (i:g.val.On Uᶜ):(panel l U).preimage (sol l g) = ⊤ := by
 apply Obj.Sub.ext;intro a
 simp only [G5,mem_sol,Obj.Sub.mem_top,iff_true]
 intro c s
 have h:(parse c).val.On Uᶜ :=
  (Guard.expr_see_on (cr c.val) c.val.offset _).mp (by rw [uP];exact i _ s)
 rw [test,G5,←Hom.comp_apply,Dj l h]
 simp
lemma qHq (i:g.val.On Uᶜ) (k:File p):
  height l g+height l (load (stable_cut U) k)<=height l (merge g k):=by
 have e:p.length ((panel l U).preimage (sol l g)) -
   p.length ((panel l U).preimage (sol l (merge g k))) ≤
   p.length (sol l g) - p.length (sol l (merge g k)) :=
  qJo (pad l U) (J8 ..) (J8 ..) (by rw [AH];exact inf_le_left)
 rw [AH,Hom.preimage_inf,Ck _ i,top_inf_eq,panel_pre] at e
 rw [height,height,height,AH]
 linarith only[e]
lemma zi3 (i:g.val.On Uᶜ) (k:File p):
  price g+price (load (stable_cut U) k)<=price (merge g k):=by
 let t:=spine g⊔spine (load (stable_cut U) k)
 rw [iW (t:=t) (g:=g) le_sup_left,
  iW (t:=t) (g:=load (stable_cut U) k) le_sup_right]
 exact(qHq _ i k).trans (DJ _)
lemma zi2 (i:g.val.On U) (j:k.val.On Uᶜ):
  price (merge g k)=price g+price k :=
 UJ (ziZ _ _) (by
  have w:=zi3 (show g.val.On Uᶜᶜ by simpa) k
  rwa[Qb j] at w)
lemma Ql (i:g.val.On U) (j:k.val.On Uᶜ) (m:x.val.On U) (n:y.val.On Uᶜ):
   reach l (merge g k) (less x y)=reach l g x⊔reach l k y:=by
 rw [reach,AH,Kn,reach,reach]
 apply UJ
 · rw [C9,Obj.Sub.le_iff]
   intro a s
   obtain ⟨s,t⟩:=Obj.Sub.mem_inf.mp s
   rw [G5,Hom.sub_apply]
   exact Obj.Sub.sub_mem _
     (Obj.Sub.le_iff.mp le_sup_left (Hom.mem_image.mpr ⟨_,s,rfl⟩))
     (Obj.Sub.le_iff.mp le_sup_right (Hom.mem_image.mpr ⟨_,t,rfl⟩))
 apply sup_le
 · rw [C9,Obj.Sub.le_iff]
   intro a s
   rw [G5,W6]
   refine ⟨panel l U a,?_,?_⟩
   · rw [←G5,Hom.preimage_inf,Ck l j,inf_top_eq,panel_pre,Qb i]
     exact s
   · rw [Hom.sub_apply,←Hom.comp_apply,zc0 l m,←Hom.comp_apply,Dj l n]
     simp
 · rw [C9,Obj.Sub.le_iff]
   intro a s
   rw [G5,W6]
   refine ⟨-(panel l Uᶜ a),?_,?_⟩
   · apply Obj.Sub.neg_mem
     rw [←G5,Hom.preimage_inf,
      Ck l (show g.val.On Uᶜᶜ by simpa),top_inf_eq,panel_pre,Qb j]
     exact s
   · rw [Hom.apply_neg,Hom.sub_apply,←Hom.comp_apply,
      Dj l (show x.val.On Uᶜᶜ by simpa),←Hom.comp_apply,zc0 l n]
     simp
lemma zuw (i:g.val.On U) (j:k.val.On Uᶜ) (m:x.val.On U) (n:y.val.On Uᶜ):
   scope (merge g k) (less x y)=scope g x⊔scope k y:=by
 apply UJ
 · rw [scope,Ql _ i j m n]
   exact sup_le_sup (eH _) (eH _)
 apply sup_le
 · refine le_trans ?_ (eH (line (spine g⊔e5 x)))
   rw [scope,Ql _ i j m n]
   exact le_sup_left
 · refine le_trans ?_ (eH (line (spine k⊔e5 y)))
   rw [scope,Ql _ i j m n]
   exact le_sup_right
end EllipticRank.PlateBuild
open RankCircuits.NSA Pin21
namespace EllipticRank.PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
open scoped Classical
def charge (p:Plate h X) (g:Guard letters) :=
 if h:(budget p).Ok g then price ⟨g,h⟩ else 0
lemma e8(g:File p):charge p g.val=price g:=dite_eq_left g.prop
lemma IM {g k:File p} (i:price g<=price k):
 charge p g.val<=charge p k.val:=by rwa[e8,e8]
lemma qny {g k:File p} (i:price g=price k):
 charge p g.val=charge p k.val:=by rwa[e8,e8]
def check {r:Sensor (port A)} {d}
  (hr:Valid p r) (md:D.Mod d) (x:W0 p A):Safe p :=
 ⟨see r d x.val,((budget p).V7 ..).mpr ⟨hr,md,x.prop⟩⟩
lemma free (g:File p) {r:Sensor (port A)} {d}
  (hr:Valid p r) (md:D.Mod d) (x:W0 p A)
  (e:∀ {R:Wire D} (l:Line R) (a:(on h X R).El ⊤),
   ((sol l g).contains a)->((qjk p A r).contains (scan l x a))):
  charge p (g.val ⊔ {see r d x.val})<=charge p g.val :=
 IM (g:=merge g (unit (check hr md x))) (price_le (λl=>by
  rw [AH,BQ,EL _ _ x rfl]
  exact le_inf AY (Obj.Sub.le_iff.mpr λ _ s=>Hom.mem_preimage.mpr (e l _ s))))
lemma XV {a:Target letters} {r:Sensor a} (s:(budget p).sense r):
  ∃ A:Wire D,port A=a:=by
 obtain ⟨I,rfl⟩:=zHm a
 exact⟨@Little.Wire.mk D I (zLG p s),rfl⟩
lemma close {r:Sensor (port A)} {d} (s:Valid p r) (md:D.Mod d)
   (x:W0 p A):
   charge p {see r 0 x.val}<=charge p {see r d x.val} :=
 IM (g:=unit (check s (d:=0) (by (exact J2 _ _)) x)) (k:=unit (check s md x))
   (price_le (λl=>by
    rw[BQ,BQ,EL _ _ x rfl,EL _ _ x rfl]))
lemma tri (g k:File p) {U} (i:g.val.On Uᶜ):
  charge p g.val+charge p (load (stable_cut U) k).val<=charge p (merge g k).val:=by
 rw[e8,e8,e8];exact zi3 i k
lemma sep (g k:File p) {U} (i:g.val.On U) (j:k.val.On Uᶜ):
  charge p (merge g k).val=charge p g.val+charge p k.val:=by
 rw[e8,e8,e8];exact zi2 i j
lemma move (g:File p) (f) {d} (md:D.Mod d):
  charge p (g.val.move f d)=charge p g.val :=
 qny ((price_shift md _).trans (zi1 f md g))
variable(p)
end PlateBuild
end EllipticRank
end
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI.NumberTheory
open RankCircuits.NSA Pin21
section
open RankCircuits.Growth
open RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
namespace Motor
def clock (t:G.R):Tick G :=
 ⟨(max t 0).val,show 0<=max t 0 from AU _ _,Scale.R.mod _⟩
variable{t u:G.R}
lemma qol (h:t<=0):clock t=0:=by
 apply Subtype.ext
 change (max t 0).val=_
 rw[max_eq_right h];rfl
lemma qoj (h:0<=t) (k:0<=u):
  clock (t+u)=clock t+clock u:=by
 apply Subtype.ext
 change (max (t+u) 0).val=(max t 0).val+(max u 0).val
 rw[max_eq_left (NV h k),max_eq_left h,max_eq_left k];rfl
lemma Ya {I:SB} [ZF I] {t:I->G.R} (h:LD t):
   ∃ d:I->Tick G,LD d /\ ∀ i,
    G.res (clock (t i)).val=G.res (d i).val:=by
 obtain ⟨d,m,rfl⟩:=h.liftRes
 refine ⟨λi=>⟨max (d i) 0,AU _ _,by (exact let _k0:=kb (Hy ℝ);let _b0:Basis _k0:=tab 11 [1,(max (ieval d i) 0),(ieval d i),(Op.sub _k0 (max (ieval d i) 0) 0),(Op.sub _k0 (max (ieval d i) 0) (ieval d i)),0];let _r7:=Op.sub _k0 (max (ieval d i) 0) 0;let _r6:=ieval d i;let _r5:=Op.sub _k0 (max (ieval d i) 0) _r6;let _r3:=ng (subp _b0 3 5 1 rfl);dah (λ _u1=>let _r4:=dbL _k0 G.v (max (ieval d i) 0) 1 _u1;let _r2 := @dah (Cmp _k0 2 (max (ieval d i) 0) _r7) (λ _u2=>lf _b0 1 false false 0 (lp (oz _r3) (lp (go _b0 5 false rfl) (sm _b0 3 false _u2))) (by dsimp only [Checked,digit,_b0,tab];rfl) _r4);let _r1:=db3 _k0 2 (max (ieval d i) 0) _r7 _r2 _r4;let _r0:=ddC _k0 _r7 _r6 true (@dah (Promo _k0 true _r7 _r6) (λ _u2=>lf _b0 3 true true 0 (lp (lp (oz (zz (subp _b0 4 2 1 rfl) _r3)) (go _b0 5 false (Step.of_zero _k0 0 false rfl))) (lp (np _b0 2 true _u2) (go _b0 4 true (Step.of_zero _k0 _r5 true (@dah (Good _k0 false false _r5) (λ _u2=>_r1 (Op.maxComp _k0 _r6 0 _u2))))))) (by dsimp only [Checked,digit,_b0,tab];rfl) (λ _u2=>_r1 (Step.sign_zero _k0 _r7 (Op.maxY _k0 _r6 0) _u2))));ddi _k0 G.v (fo _b0 0 1 G.v _u1 (λ _u2=>(ddg _k0) (Step.of_zero _k0 1 true _u2)) (ma (wk _b0 2 0 G.v (m i) (db3 _k0 2 _r7 _r6 _r0 _r1) (Mag.rootMark _k0 G.v)) (ma (wk _b0 1 3 2 _r2 _r4 (Mag.twoMark _k0 G.v)) (wk _b0 3 2 2 _r0 _r1 (Mag.twoMark _k0 G.v)))) (by dsimp only [Checked,digit,_b0,tab];rfl))))⟩,by
   refine T4 λT j hj => ?_
   exact G2 (λx y:ℝ=>max x y) ((G4 d T).app hj) (C4 0 T),λi => ?_⟩
 change G.res (max (G.res (d i)) 0).val=G.res (max (d i) 0)
 rw[deh,Scale.res_max (m i) (by (exact J2 _ _)),db7]
instance rolls (H:Motor b K):H.model.Rolls where
 run x t:=(clock t).run x
 push U t:=(clock t).push U
 pull U t V:=(clock t).pull U V
 run_nonpos _ _ h:=by rw [qol h,Tick.zOP]
 run_run _ _ _ h k:=by rw [qoj h k,Tick.run_run]
 run_add _ _ _:=Tick.run_add ..
 act_run _ _ _:=Tick.act_run ..
 run_mem _ _ _ h:=Tick.run_mem _ _ h
 mem_push _ _ _:=Tick.mem_push ..
 mem_pull _ _ _ _:=Tick.mem_pull ..
 dim_pull _ _ _:=Tick.dim_pull ..
 legal_run o t:=by
  refine T4 λ _ A ha=>A4 λT j x hx => ?_
  exact (((Tick.legal_run (H:=H) (o:=o) T).app (ha.reindex j)).app (C4 (clock t) T)).app hx
 legal_push:=by
  refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λI bR2 t ht => ?_;let A:=λj=>bX0 (bR1 (bR2 j));have hA:AD A:=((bH0.reindex bR1).reindex bR2);let U:=λj=>bX1 (bR2 j);have hU:AD U:=(bH1.reindex bR2)
  obtain ⟨d,ld,e⟩:=Ya ht.asLegal
  change AD (λi=>(clock (t i)).push (U i))
  simp only [λi=>Tick.Sk _ _ (U i) (e i)]
  exact (((Tick.legal_push (H:=H) I).app hA).app (plot_iff_legal.mpr ld)).app hU
 legal_pull:=by
  refine T4 λ _ bX0 bH0=>A4 λ _ bR1 bX1 bH1=>A4 λ _ bR2 bX2 bH2=>A4 λI bR3 V hV => ?_;let A:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hA:AD A:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let U:=λj=>bX1 (bR2 (bR3 j));have hU:AD U:=((bH1.reindex bR2).reindex bR3);let t:=λj=>bX2 (bR3 j);have ht:AD t:=(bH2.reindex bR3)
  obtain ⟨d,ld,e⟩:=Ya ht.asLegal
  change AD (λi=>(clock (t i)).pull (U i) (V i))
  simp only [λi=>Tick.Pk _ _ (U i) (V i) (e i)]
  exact((((Tick.legal_pull (H:=H) I).app hA).app (plot_iff_legal.mpr ld)).app hU).app hV
variable{d:(ND ℝ)}
lemma Za (h:0<=d) (m:G.Mod d):
  G.res (clock (G.res d)).val=G.res d:=by
 change G.res (max (G.res d) 0).val=G.res d
 have l:G.res 0<=G.res d:=(J3 G.mod_zero m).mpr (W5 h)
 rw [db7] at l
 rw[deh,max_eq_left l]
lemma SW (v:Tick G) (U:H.model.Zone A):
  U.roll (G.res v.val)=v.push U :=
 Tick.Sk _ _ _ (Za v.nonneg v.mod)
lemma ziz (v:Tick G) (U V:H.model.Zone A):
  U.rollPre (G.res v.val) V=v.pull U V :=
 Tick.Pk _ _ _ _ (Za v.nonneg v.mod)
lemma roll_mem_iff (v:Tick G) (U:H.model.Zone A) (p:H.model.Pin o A):
  ((U).contains (p.roll (G.res v.val)))↔((U).contains (v.run p)) :=
 Tick.YW _ _ _ (Za v.nonneg v.mod) _
variable(H)
lemma UV (E:H.Ticket A) {g} (hg:b.Ok g):
  H.zone (E.plus hg)<=H.zone E :=
 λ{_}=>zj6 hg
lemma Dh {E:H.Ticket A} {g} (hg:b.Ok g)
  (k:H.Knows o (E.full (H.eye A)) g) {u} (pu:H.Plays o u) (sol:H.Silent o ((EllipticRank.Engine.Op.load u E.g))):
  (H.zone (E.plus hg)).contains (H.pin o ((EllipticRank.Engine.Op.act u E.x)))↔H.Silent o ((EllipticRank.Engine.Op.load u g)) :=
 qTu k pu sol hg
lemma zrf (v:Tick G) (E:H.Ticket A) {g} (hg:b.Ok g)
  (k:H.Knows o (E.full (H.eye A)) g) {p:H.model.Pin o A} (hp:((H.zone E).contains p)):
  ((H.zone (E.plus hg)).contains (p.roll (G.res v.val))) ↔
   ((H.zone (E.plus (hg.shift v.e9))).contains p):=by
 obtain ⟨i,w,h,rfl⟩:=H.b9.mp hp
 obtain ⟨u,t,e⟩:=v.transport (E:=E) w h
 have early:H.Knows o g (g.shift (-v.val)):=by
  simpa using Knows.zLe (M:=H.toMarket) (o:=o)
   (hg.shift v.e9) v.mod v.nonneg
 rw [roll_mem_iff,e,H.Dh hg k u t,H.Dh _ (k.trans early) w.plays h]
 simpa [Guard.tick,Guard.move,Guard.load_shift,hop,← Op.mul_load] using
  zy3 (M:=H.toMarket) (o:=o) (g:=(EllipticRank.Engine.Op.load (plug i) (g.shift (-v.val)))) v.mod
end EllipticRank.Engine.Motor
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.Pin21.ask-> AB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD
namespace OAI.NumberTheory.RankCircuits
namespace Square
open RankCircuits.NSA.Pin21 NSA Growth HX Dense Obj
namespace Params
variable(z:Params)
def depth:(ND ℕ):=(by refine(im (ad (ad start z.L) z.k) _).pick ?_;exact(λρ=>Nat.log 2 (Nat.card (ρ.1.2×Arch ρ.2.K))))
def layouts:SB:=by
 refine obj (ad (ad start z.L) z.k) ?_
 exact λρ=>Layout (ρ.1.2×Arch ρ.2.K) (Nat.log 2 (Nat.card (ρ.1.2×Arch ρ.2.K)))
instance:Nonempty z.layouts:=by
 have f:HFinite z.coords:=by infer_instance
 have n:Nonempty z.coords:=by
  have n:=z.nonempty
  (revert n;refine (AB (ad (ad start z.L) z.k) _).use ?_;rintro ⟨⟨_,cap0⟩,cap2⟩ n)
  apply Nonempty.map (Prod.mk n.some);rw [← Fintype.card_pos_iff];simp [Arch,NumberField.Embeddings.card,Module.finrank_pos]
 (revert f n;refine (AB (ad (ad start z.L) z.k) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩ f n)
 exact Layout.qy8
def spot:z.layouts:=Classical.ofNonempty
def K6:SB :=
 (ProdObj (HFin (z.depth+1)) (ND (Bool×Bool×Bool)))
def run(d:(ND ℕ)) (A:Hy Letter):z.intGrid:=(by refine(im (ad (ad (ad (ad (ad start z.L) z.k) (spot z)) d) A) _).pick ?_;exact(λρ=>Layout.run ρ.1.1.2 ρ.1.2 ρ.2))
open scoped Matrix in
def paddle (i:z.K6):z.intGrid :=
 (by refine(im (ad (ad (ad (ad start z.L) z.k) i) (spot z)) _).pick ?_;exact(λρ=>let m:=if ρ.1.2.1.val=Nat.log 2 (Nat.card (ρ.1.1.1.2×Arch ρ.1.1.2.K)) then Layout.qxv ρ.2 ρ.1.2.2.1 else Layout.qBW ρ.2 ρ.1.2.1.val ρ.1.2.2.1 ρ.1.2.2.2.1;if ρ.1.2.2.2.2=true then (Mic.mat m)ᵀ else Mic.mat m))
open Glaze in
private lemma qsB {I:Type} [Fintype I] (m:Mic I) (b:Bool):
  Guard 0 (pushZ (if b then m.mat.transpose else m.mat)):=by
 split
 · exact Mic.mat_guard' _
 ·exact Mic.qVf _
lemma zb8 (i:z.K6):z.Scoped 0 (z.gloss (z.paddle i)):=by
 refine (SR (bA (ad (ad (ad (ad start z.L) z.k) i) (spot z)) z.L z.finite.out) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,L⟩,K⟩,i⟩,l⟩,f⟩
 letI := @Fintype.ofFinite _ f
 exact qsB _ _
instance:HFinite z.K6:=by (refine(AB (ad (ad start z.L) z.k) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);infer_instance
lemma qlI:hcard z.K6=(z.depth+1)*8:=by
 (refine (AB (ad (ad start z.L) z.k) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩)
 simp[Nat.card_eq_fintype_card]
instance:SMul (ND ℤ) z.intGrid:=⟨λx M=>(by refine(im (ad (ad (ad (ad start z.L) z.k) x) M) _).pick ?_;exact(λρ=>ρ.1.2•ρ.2))⟩
open scoped Matrix
def wing(s r:Bool):z.intGrid:=(by refine(im (ad (ad (ad start z.L) z.k) (spot z)) _).pick ?_;exact(λρ=>if r=true then (Mic.mat (Layout.qxv ρ.2 s))ᵀ else Mic.mat (Layout.qxv ρ.2 s)))
def PN(d:(ND ℕ)) (s a r:Bool):z.intGrid:=(by refine(im (ad (ad (ad (ad start z.L) z.k) (spot z)) d) _).pick ?_;exact(λρ=>if r=true then (Mic.mat (Layout.qBW ρ.1.2 ρ.2 s a))ᵀ else Mic.mat (Layout.qBW ρ.1.2 ρ.2 s a)))
lemma zOm (s r):∃ i,z.wing s r=z.paddle i:=by
 let u:HFin (z.depth+1) :=
  (by refine (im (ad start z.depth) _).pick ?_;exact λρ=>⟨ρ.2,Nat.lt_succ_self _⟩)
 refine ⟨ipair u (std (s,false,r)),?_⟩
 refine (AB (ad (ad (ad start z.L) z.k) (spot z)) _).use ?_
 rintro ⟨⟨⟨_,L⟩,fld⟩,l⟩
 simp
lemma qAO {d:(ND ℕ)} (hd:d<z.depth) (s a r):∃ i,z.PN d s a r=z.paddle i:=by
 let u:HFin (z.depth+1) :=
  (by refine (im (ad (ad start z.depth) d) _).pick ?_
      exact λρ=>⟨min ρ.2 ρ.1.2,Nat.lt_succ_of_le (dck ..)⟩)
 refine ⟨ipair u (std (s,a,r)),?_⟩
 revert hd
 refine (AB (ad (ad (ad (ad start d) z.L) z.k) (spot z)) _).use ?_
 rintro ⟨⟨⟨⟨_,d⟩,L⟩,fld⟩,l⟩ hd
 dsimp only at *
 simp only[min_eq_left hd.le,BJ hd.ne]
def Td (M:z.intGrid) (s t:Bool):Hy Letter :=
 (by refine (im (bA (ad (ad (ad (ad start z.L) z.k) (spot z)) M) z.L z.finite.out) _).pick ?_
     exact λρ =>
      letI:=ρ.2
      letI:=Fintype.ofFinite (ρ.1.1.1.1.2×Arch ρ.1.1.1.2.K)
      Layout.zBA ρ.1.1.2 ρ.1.2 s t)
open NSA.Tiny NSA.Transfer NSA.Transfer.Prog
open NSA.ShelfModel hiding Letter
private lemma MI {j:Stage} {I:Sample->Type} (hi:Rep j z.coords I)
  {A B:z.intGrid} {a b:∀ i,Matrix (I i) (I i) ℤ} (ha:Rep j A a) (hb:Rep j B b):
  Rep j (A+B) (λi=>a i+b i) :=
 by exact zr (zm (zm (zm zk hi) ha) hb)
private lemma VS {j:Stage} {I:Sample->Type} (hi:Rep j z.coords I)
  (fin:∀ i,Finite (I i))
  {A B:z.intGrid} {a b:∀ i,Matrix (I i) (I i) ℤ} (ha:Rep j A a) (hb:Rep j B b):
  Rep j (A*B) (λi=>letI := @Fintype.ofFinite _ (fin i);a i*b i) :=
 by refine zr (zv (y := ?_) (zm (zm (zm zk hi) ha) hb));exact fin
private lemma Oz {j:Stage} {L:Sample->Type} {K:Sample->StationField}
  {l:∀ i,Layout (L i×Arch (K i).K) (Nat.log 2 (Nat.card (L i×Arch (K i).K)))}
  {d:ND ℕ} {D:Sample->ℕ} {A:Hy Dense.Letter} {m:Sample->Dense.Letter}
  (hL:Rep j z.L L) (hK:Rep j z.k K) (hl:Rep j z.spot l) (hd:Rep j d D) (hm:Rep j A m):
  Rep j (z.run d A) (λi=>(l i).run (D i) (m i)):=by
 exact zr (zm (zm (zm (zm (zm zk hL) hK) hl) hd) hm)
set_option maxHeartbeats 480000 in
lemma qB9 (M):
  let f:=λs t=>z.wing s false*z.run z.depth (z.Td M s t)*z.wing t true
  (f false false+f false true)+(f true false+f true true)=M:=by
 let c:=bA (ad (ad (ad (ad start z.L) z.k) (spot z)) M) z.L z.finite.out
 obtain ⟨j,u,hu⟩:=c.ok
 let L:Sample->Type:=λi=>(u i).1.1.1.1.2
 let K:Sample->StationField:=λi=>(u i).1.1.1.2
 let I:=λi=>L i×Arch (K i).K
 let k:=λi=>Nat.log 2 (Nat.card (I i))
 let l:∀ i,Layout (I i) (k i):=λi=>(u i).1.1.2
 let m:∀ i,Matrix (I i) (I i) ℤ:=λi=>(u i).1.2
 have hL:Rep j z.L L:=hu.1.1.1.2
 have hK:Rep j z.k K:=hu.1.1.2
 have hl:Rep j z.spot l:=hu.1.2
 have hm:Rep j M m:=hu.2
 have hi:Rep j z.coords I:=rep_prod hL (NF.rep_arch hK)
 have fin:∀ i,Finite (I i):=λi=>by
  letI:Finite (L i):=(u i).2
  exact inferInstanceAs (Finite (L i×Arch (K i).K))
 have hd:Rep j z.depth k:=by exact zr (zm (zm zk hL) hK)
 have hw (s r:Bool):Rep j (z.wing s r)
   (λi=>if r then ((l i).qxv s).matᵀ else ((l i).qxv s).mat):=by
  exact zr (zm (zm (zm zk hL) hK) hl)
 have hf (s t:Bool):Rep j (z.Td M s t)
   (λi=>letI := @Fintype.ofFinite _ (fin i);(l i).zBA (m i) s t):=by
  exact zr (c.sound hu)
 have hr (s t:Bool):Rep j (z.run z.depth (z.Td M s t))
   (λi=>letI := @Fintype.ofFinite _ (fin i);(l i).run (k i) ((l i).zBA (m i) s t)):=by
  exact zr (zm (zm (zm (zm (zm zk hL) hK) hl) hd) (hf s t))
 have q (s t:Bool):=VS z hi fin
  (VS z hi fin (hw s false) (hr s t)) (hw t true)
 refine zf (ze (MI z hi (MI z hi (q false false) (q false true))
  (MI z hi (q true false) (q true true))) hm) ?_
 intro i
 exact @Layout.span _ _ (l i) (@Fintype.ofFinite _ (fin i)) (m i)
set_option maxHeartbeats 550000 in
lemma recovery {d} (hd:d<z.depth) (a b A):
  let f:=λs t=>z.PN d s a false*z.run d (hbit A s t)*z.PN d t b true
  (f false false+f false true)+(f true false+f true true) =
    if a=b then z.run (d+1) A else 0:=by
 let c:=bA (ad (ad (ad (ad (ad start z.L) z.k) (spot z)) d) A) z.L z.finite.out
 obtain ⟨j,u,hu⟩:=c.ok
 let L:Sample->Type:=λi=>(u i).1.1.1.1.1.2
 let K:Sample->StationField:=λi=>(u i).1.1.1.1.2
 let I:=λi=>L i×Arch (K i).K
 let k:=λi=>Nat.log 2 (Nat.card (I i))
 let l:∀ i,Layout (I i) (k i):=λi=>(u i).1.1.1.2
 let D:Sample->ℕ:=λi=>(u i).1.1.2
 let m:Sample->Dense.Letter:=λi=>(u i).1.2
 have hL:Rep j z.L L:=hu.1.1.1.1.2
 have hK:Rep j z.k K:=hu.1.1.1.2
 have hl:Rep j z.spot l:=hu.1.1.2
 have hD:Rep j d D:=hu.1.2
 have hm:Rep j A m:=hu.2
 have hi:Rep j z.coords I:=rep_prod hL (NF.rep_arch hK)
 have fin:∀ i,Finite (I i):=λi=>by
  letI:Finite (L i):=(u i).2
  exact inferInstanceAs (Finite (L i×Arch (K i).K))
 have hk:Rep j z.depth k:=by exact zr (zm (zm zk hL) hK)
 have hw (s x r:Bool):Rep j (z.PN d s x r)
    (λi=>if r then ((l i).qBW (D i) s x).matᵀ else ((l i).qBW (D i) s x).mat):=by
  exact zr (zm (zm (zm (zm zk hL) hK) hl) hD)
 have hf (s t:Bool):Rep j (hbit A s t) (λi=>bit (m i) s t):=by exact zr (zm zk hm)
 have hr (s t:Bool):Rep j (z.run d (hbit A s t))
    (λi=>(l i).run (D i) (bit (m i) s t)):=by
  exact Oz z hL hK hl hD (hf s t)
 have q (s t:Bool):=VS z hi fin
  (VS z hi fin (hw s a false) (hr s t)) (hw t b true)
 have hc:Rep j (if a=b then z.run (d+1) A else 0)
    (λi=>if a=b then (l i).run (D i+1) (m i) else 0):=by
  by_cases h:a=b
  · simp only [SJ h]
    exact Oz z hL hK hl (pa hD (po j)) hm
  · simp only [BJ h]
    exact zr (zm zk hi)
 refine ((MI z hi (MI z hi (q false false) (q false true))
  (MI z hi (q true false) (q true true))).eq_iff hc).mpr ?_
 exact ((plt hD hk).mp hd).mono λi lt =>
  @Layout.recovery _ _ (l i) (@Fintype.ofFinite _ (fin i)) (D i) lt a b (m i)
lemma run_add (d A B):z.run d (A+B)=z.run d A+z.run d B:=by
 (refine(AB (ad (ad (ad (ad (ad (ad start z.L) z.k) (spot z)) d) A) B) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,d⟩,A⟩,B⟩);exact Layout.run_add ..
lemma zsM (d x A):z.run d (ztY x A)=x•z.run d A:=by
 (refine(AB (ad (ad (ad (ad (ad (ad start z.L) z.k) (spot z)) d) x) A) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,d⟩,x⟩,A⟩);exact Layout.zsO ..
lemma run_zero (A):∃ x:(ND ℤ),z.run 0 A=x•z.wing false false:=by
 refine ⟨(by refine (im (ad start A) _).pick ?_;exact λρ=>ρ.2 [] []),?_⟩
 refine (AB (ad (ad (ad (ad start z.L) z.k) (spot z)) A) _).use ?_
 rintro ⟨⟨⟨⟨_,L⟩,K⟩,l⟩,A⟩
 exact Layout.run_zero l A
end Params
private lemma qs0 {I:Type} [Fintype I] [DecidableEq I] (a:ℤ) (M:Matrix I I ℤ):
 a•M=(a•(1:Matrix I I ℤ))*M:=by rw[Matrix.smul_mul,Matrix.one_mul]
private lemma qsZ {I:Type} [Fintype I] [DecidableEq I] (a:ℕ) (M:Matrix I I ℤ):
  (a•(1:Matrix I I ℤ))*M=M*(a•(1:Matrix I I ℤ)):=by
 rw[Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
private lemma qs1 (I:Type) [Fintype I] [DecidableEq I] (a b:ℤ):
  (a*b)•(1:Matrix I I ℤ)=(a•(1:Matrix I I ℤ))*(b•(1:Matrix I I ℤ)):=by
 rw[mul_smul,Matrix.smul_mul,Matrix.one_mul]
variable{G:TD}{κ:Sig G}{C:HX G κ}{X:C.Obj}
structure Paddle (z:Params) (X:C.Obj) where
 act:z.intGrid->((WD X X))
 legal:LD act
 one:act 1=Hom.id _
 add (M N):act (M+N)=act M+act N
 mul (M N):act (M*N)=(act M).comp (act N)
namespace Paddle
open scoped Classical
variable{z:Params}(p:Paddle z X)
lemma zero:p.act 0=0:=by
 have h:=p.add 0 0
 rw [show (0:z.intGrid)+0=0 by (refine (AB (ad (ad start z.L) z.k) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);simp] at h
 simpa using h.symm
private lemma qs6 (M:z.intGrid):LD (λa:ND ℤ=>a•M):=by
 let F:Arr (ND ℤ) z.intGrid:=by
  refine (im (ad (ad (ad start z.L) z.k) M) _).pick ?_
  exact λρ (a:ℤ)=>a•ρ.2
 have h:(λa:ND ℤ=>a•M)=ieval F:=by
  funext a
  (refine (AB (ad (ad (ad (ad start z.L) z.k) a) M) _).use ?_;intro)
  rfl
 exact h.symm ▸ G4 F
private lemma qs9:(1:ND ℤ)•(1:z.intGrid)=1:=by
 (refine (AB (ad (ad start z.L) z.k) _).use ?_;rintro ⟨⟨_,L⟩,K⟩)
 exact one_smul ℤ _
private lemma qs7 (a b:ND ℤ):
  (a+b)•(1:z.intGrid)=a•(1:z.intGrid)+b•(1:z.intGrid):=by
 (refine (AB (ad (ad (ad (ad start z.L) z.k) a) b) _).use ?_;rintro ⟨⟨⟨⟨_,L⟩,K⟩,a⟩,b⟩)
 exact add_smul a b _
private lemma qs8 (a b:ND ℤ):
  (a*b)•(1:z.intGrid)=(a•(1:z.intGrid))*(b•(1:z.intGrid)):=by
 have f:=z.finite
 refine (SR (bA (ad (ad (ad (ad start z.L) z.k) a) b) z.L f.out) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,L⟩,K⟩,a⟩,b⟩,f⟩
 exact @qs1 (L×Arch K.K) (Fintype.ofFinite _) (Classical.typeDecidableEq _) a b
def wheel:Turnstile X where
 act x:=p.act (x•1)
 legal:=T4 λ _ _ h=>p.legal.map ((qs6 (z:=z) 1).map h)
 one:=(HY p.act (qs9 (z:=z))).trans p.one
 add a b:=(HY p.act (qs7 (z:=z) a b)).trans (p.add _ _)
 mul a b:=(HY p.act (qs8 (z:=z) a b)).trans (p.mul _ _)
lemma wheel_nat (a:(ND ℕ)):p.wheel.act a=p.act (a•1):=by
 apply HY p.act
 (refine (AB (ad (ad (ad start z.L) z.k) a) _).use ?_;rintro ⟨⟨⟨_,L⟩,K⟩,a⟩)
 exact natCast_zsmul _ _
lemma scale (a:(ND ℤ)) (M):p.act (a•M)=(p.wheel.act a).comp (p.act M):=by
 change _=(p.act _).comp _
 rw [← p.mul];congr 1
 have f:=z.finite
 refine (SR (bA (ad (ad (ad (ad start z.L) z.k) a) M) z.L f.out) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,L⟩,K⟩,a⟩,M⟩,f⟩
 exact @qs0 (L×Arch K.K) (Fintype.ofFinite _) (Classical.typeDecidableEq _) a M
variable(U:X.Sub)
def X4 (M:z.intGrid):(WD U.obj U.quo) :=
 U.proj.comp ((p.act M).comp U.inc)
lemma qQw:LD (p.X4 U):=by
 refine T4 λI x h => ?_
 have o:=C4 U.obj I
 have q:=C4 U.quo I
 have t:=C4 X I
 have a:=(((Hom.legal_comp.map o).app t).app q).app (C4 U.proj I)
 have b:=(((Hom.legal_comp.map o).app t).app t).app (p.legal.map h)
 exact a.app (b.app (C4 U.inc I))
def Z7(M:z.intGrid):Prop:=(p.act M).image U<=U
lemma zEm (M):p.Z7 U M↔p.X4 U M=0:=by
 rw [Z7,G6,X4]
 constructor
 · intro h;apply HX.Hom.ext;intro y;simp;exact h (U.inc_mem _)
 · intro h x hx
   obtain ⟨x,rfl⟩:=Sub.exists_inc hx
   simpa using HY (λf:(WD U.obj U.quo)=>f x) h
lemma Ip (M N):p.X4 U (M+N)=p.X4 U M+p.X4 U N:=by
 apply HX.Hom.ext;intro y;simp[X4,p.add]
lemma zEq:p.X4 U 0=0:=by apply HX.Hom.ext;intro y;simp[X4,p.zero]
lemma zEp (a:G.Integer) (M):
  p.X4 U ((a:(ND ℤ))•M)=a•p.X4 U M:=by
 apply HX.Hom.ext;intro y
 simp only[X4,p.scale,p.wheel.small,Hom.comp_apply,Dense.smul_apply,← smul_el,Dense.map_smul]
lemma sandwich (M) {A B} (ha:p.Z7 U A) (hb:p.Z7 U B):
  p.X4 U (A*M*B) =
   ((p.act A).quoMap U U ha).comp ((p.X4 U M).comp ((p.act B).subMap U U hb)):=by
 apply HX.Hom.ext;intro y
 simp only [X4,p.mul,Hom.comp_apply]
 exact ((p.act A).quoMap_proj U U ha ((p.act M) (U.inc (((p.act B).subMap U U hb) y))) |>.trans
  (HY (λx=>U.proj ((p.act A) ((p.act M) x))) ((p.act B).inc_subMap U U hb y))).symm
private lemma qsY:LD z.run:=by
 let F:Arr (ND ℕ) (Arr (ND Letter) z.intGrid):=by
  refine (im (ad (ad (ad start z.L) z.k) z.spot) _).pick ?_
  exact λρ=>Layout.run ρ.2
 have h:z.run=λd A=>F d A:=by
  funext d A
  (refine (AB (ad (ad (ad (ad (ad start z.L) z.k) z.spot) d) A) _).use ?_;intro)
  rfl
 rw [h]
 refine T4 λI _ p=>A4 λJ t _ q => ?_
 exact (((legal_ieval.map (C4 (ND Letter) J)).app (C4 z.intGrid J)).app
  ((G4 F).map (p.reindex t))).app q
def runner:Runner U.obj U.quo where
 read d A:=p.X4 U (z.run d A)
 legal:=T4 λ _ _ h=>A4 λ _ t _ u=>(p.qQw U).map
  (((qsY (z:=z)).map (h.reindex t)).app u)
structure Loaded:Prop where
 K6 (i):p.Z7 U (z.paddle i)
 scalar (a):(p.wheel.act a).image U<=U
variable{p U}
lemma Loaded.wing (h:p.Loaded U) (s r):p.Z7 U (z.wing s r):=by
 obtain ⟨i,e⟩:=z.zOm s r
 rw[e];exact h.K6 i
lemma Loaded.zsA (h:p.Loaded U):(p.runner U).Rules z.depth where
 zero A:=by
  change p.X4 U _=0
  obtain ⟨x,e⟩:=z.run_zero A
  rw [← zEm,e,Z7,p.scale,J5]
  exact ((p.wheel.act x).image_mono (h.wing false false)).trans (h.scalar x)
 add _ A B:=by
  change p.X4 U _=_
  rw [Params.run_add,Ip];rfl
 scale _ x A:=by
  change p.X4 U _=_
  rw [Params.zsM,zEp];rfl
 recovery {d} hd:=by
  have g s a r:p.Z7 U (z.PN d s a r):=by
    obtain ⟨i,e⟩:=z.qAO hd s a r
    rw [e];exact h.K6 i
  refine ⟨(λb t=>(p.act _).subMap U U (g t b true)),
    (λa s=>(p.act _).quoMap U U (g s a false)),?_⟩
  intro a b A
  have eq:=HY (p.X4 U) (z.recovery hd a b A)
  simp only [Ip,p.sandwich U _ (g ..) (g ..)] at eq
  refine Eq.trans ?_ (Eq.trans eq ?_)
  · apply HX.Hom.ext;intro y;simp [twin,runner]
  · split
    · rfl
    ·exact zEq ..
lemma Loaded.zEk [Flat X] (h:p.Loaded U) (ready:Runner.Ready G z.depth)
  (M):p.Z7 U M:=by
 have r (A):p.X4 U (z.run z.depth A)=0:=Runner.vanish h.zsA ready A
 rw [zEm, <- z.qB9 M]
 simp only [Ip,p.sandwich U _ (h.wing ..) (h.wing ..),r]
 apply HX.Hom.ext;intro y;simp
end RankCircuits.Square.Paddle
open RankCircuits.NSA Pin21 RankCircuits.Growth
namespace RankCircuits.Square
open NSA Growth HX Obj Dense
structure Marquee (z:Plates true) where
 roomy:z.roomy=true
 grid:GridAction z.toSheets
 W:(ND ℕ)
 canopy:Canopy grid W
 hall:z.C.Zone z.w
 top (U):U<=hall
 table (A):grid.strut (z.table A)=z.track A
namespace Marquee
variable{z:Plates true}(m:Marquee z){s:Obs z.G}{x y:(ND ℝ)}
abbrev hub:=m.hall.obj
instance:Whole m.hub where
 den:=rfl
 le:=m.top
instance:(no_index z.G).Small (HFin m.W):=W3 m.canopy.mod
scoped instance sheetLucid (z:Sheets true) (x):Lucid (z.V x):=⟨rfl⟩
def paddle:Paddle z.toParams m.hub where
 act M:=m.hub.byMap _ (m.grid.strut M)
 legal:=by
  refine T4 λI _ h => ?_
  have x:=C4 m.hub I
  have p:=E5 λ _:I=>(inferInstance:m.hub.Whole)
  exact ((((Obj.legal_byMap.map x).app x).app p).app p).app (m.grid.legal_strut.map h)
 one:=by rw [GridMotor.strut_one];rfl
 add A B:=by rw [GridMotor.strut_add];exact m.hub.byMap_add m.hub (m.grid.strut A) (m.grid.strut B)
 mul A B:=by rw[GridMotor.strut_mul];exact m.hub.byMap_comp m.hub m.hub (m.grid.strut B) (m.grid.strut A)
@[simp] lemma zl9 (M) (a:m.hub.El s):
  (m.paddle.act M a).raw=z.C.act (m.grid.strut M) a.raw:=by
 exact raw_byMap ..
def wheel(a:(ND ℕ)):=m.paddle.act (a•1)
lemma qQ3:LD m.wheel:=by
 rw [show m.wheel=λi:ND ℕ=>m.paddle.wheel.act i by funext i;exact (m.paddle.wheel_nat i).symm]
 exact T4 λ _ _ h=>m.paddle.wheel.legal.map (U2 (Nat.cast:ℕ->ℤ) h)
lemma wheel_nat(a:(ND ℕ)):m.paddle.wheel.act a=m.wheel a:=Paddle.wheel_nat ..
lemma Zq (a b):m.wheel (a*b)=(m.wheel a).comp (m.wheel b):=by
 simp[← wheel_nat,UQ,Turnstile.mul]
@[simp] lemma zNL:m.wheel 1=Hom.id _:=by simp[← wheel_nat,Turnstile.one]
lemma zNH (a M):(m.wheel a).comp (m.paddle.act M)=(m.paddle.act M).comp (m.wheel a):=by
 unfold wheel;rw [← Paddle.mul,← Paddle.mul];congr 1
 have f:=z.finite
 refine (SR (bA (ad (ad (ad (ad start z.L) z.k) a) M) z.L f.out) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,L⟩,K⟩,a⟩,M⟩,f⟩
 exact @qsZ (L×Arch K.K) (Fintype.ofFinite _) (Classical.typeDecidableEq _) a M
lemma killed:m.wheel (base z.n^m.W)=0:=by
 change m.hub.byMap m.hub (m.grid.slide _)=_
 rw[m.canopy.zero];rfl
def move(i:(ND ℕ)):=m.wheel (base z.n^i)
lemma legal_move:LD m.move:=by
 exact T4 λI _ h=>m.qQ3.map
  (G2 (λa b:ℕ=>a^b) (C4 (base z.n) I) h)
lemma move_zero:m.move 0=Hom.id _:=by
 rw[move,show base z.n^(0:(ND ℕ))=1 by (refine(AB (ad start z.n) _).use ?_;rintro⟨_,cap0⟩);simp,zNL]
lemma move_add (i j):m.move (i+j)=(m.move i).comp (m.move j):=by
 unfold move;rw [← Zq];congr 1
 (refine(AB (ad (ad (ad start z.n) i) j) _).use ?_;rintro⟨⟨⟨_,cap0⟩,i⟩,j⟩);exact pow_add _ _ _
lemma qX0 {i} (h:m.W <= i):m.move i=0:=by
 obtain ⟨j,rfl⟩:∃ j,i=m.W+j:=by (revert h;refine (AB (ad (ad start m.W) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩ h);exact Nat.exists_eq_add_of_le h
 rw[move_add,show m.move _=0 from m.killed];apply Hom.ext;intro a;simp
lemma desc (x):Descends (z.V x) m.hub (Knobs.id _) :=
 ⟨m.top _,by rw[Lucid.den];exact le_trans (Zone.image_bot (Knobs.id _) |>.le) bot_le⟩
def enter(x):=(m.desc x).hom
@[simp] lemma aH (a:(z.V x).El s):(m.enter x a).raw=a.raw:=by
 exact(El.raw_hom (m.desc x) a).trans (z.C.act_id a.raw)
lemma qxL (x):(m.enter x).Injective:=λs a b h =>
 El.raw_inj.mp ((m.aH a).symm.trans ((HY (λv:m.hub.El s=>v.raw) h).trans (m.aH b)))
def bar(i:(ND ℕ)):=(m.move i).comp (m.enter 1)
lemma qN6:LD m.bar:=by
 refine T4 λI _ h => ?_
 have x:=C4 m.hub I
 have u:=C4 (z.V 1) I
 exact((((Hom.legal_comp.map u).app x).app x).app (m.legal_move.map h)).app (C4 (m.enter 1) I)
@[simp] lemma bar_zero:m.bar 0=m.enter 1:=by apply Hom.ext;intro a;simp[bar,move_zero]
lemma qhd:(m.bar (m.W-1)).Injective:=by
 rw [ddE]
 intro x hx
 have:(((z.v 1).ker (m.grid.slide (base z.n^(m.W-1)))).contains x.raw):=by
  rw [Zone.mem_ker]
  refine ⟨x.raw_num,?_⟩
  simpa [bar,move,wheel] using! HY El.raw hx
 rw [m.canopy.last,Zone.mem_bot] at this
 exact El.raw_inj.mp (by simpa)
lemma pos:0 < m.W:=by
 have:(0:(ND ℝ)) < m.W:=lt_of_le_of_ne (U5 _) m.canopy.large.nonzero.symm
 exact(hnatCast_lt (α:=ℝ)).mp (by simpa using this)
lemma QZ (i j):m.bar (i+j)=(m.move i).comp (m.bar j):=by
 rw[bar,move_add];apply Hom.ext;intro a;simp[bar]
lemma SZ{i} (h:m.W<=i):m.bar i=0:=by apply Hom.ext;intro a;simp[bar,m.qX0 h]
lemma qhc:(m.bar (m.W-1)).range<=(m.move 1).ker:=by
 intro s a ha
 obtain ⟨x,rfl⟩:=Hom.mem_range.mp ha
 have p:=m.pos
 rw [Hom.mem_ker,← Hom.comp_apply,← QZ,m.SZ (by (revert p;refine (AB (ad start m.W) _).use ?_;rintro ⟨_,cap0⟩ p);omega)]
 simp
lemma lower {U:m.hub.Sub} (contains:∀ i,i < m.W->(m.bar i).range<=U):
  z.G.res m.W*(z.V 1).dim<=U.dim:=by
 obtain ⟨i,hi,low⟩:=Legal.nat_step
  (F:=λi => - ((m.move i).image U).dim)
  (T4 λI _ h =>
   let x:=C4 m.hub I
   Scale.legal_neg.map ((Sub.legal_dim.map x).app ((((Hom.legal_image.map x).app x).app
    (m.legal_move.map h)).app (C4 U I)))) m.pos m.canopy.mod
 have sub:(m.bar (m.W-1)).range<=(m.move i).image U⊓(m.move 1).ker:=by
  refine le_inf ?_ m.qhc
  obtain ⟨j,hj,e⟩:∃ j,j < m.W/\m.W-1=i+j:=by
   refine ⟨m.W-1-i,?_⟩
   (revert hi;refine (AB (ad (ad start i) m.W) _).use ?_;rintro ⟨⟨_,i⟩,cap1⟩ hi);omega
  rw [e,QZ,Hom.range,J5]
  exact Hom.image_mono _ (contains j hj)
 have dim:(z.V 1).dim <= - ((m.move (i+1)).image U).dim - -((m.move i).image U).dim:=by
  rw [← m.qhd.rank]
  refine (Sub.dim_mono sub).trans ?_
  rw [GV i,move_add,J5]
  linarith only [(m.move 1).dim_inf_ker_add_image ((m.move i).image U)]
 refine (MX dim (Scale.res_pos_or_zero m.canopy.mod
  (U5 _))).trans (low.trans ?_)
 rw [move_zero,show (Hom.id _).image U=U by apply Sub.ext;intro x;simp [W6]]
 linarith only[((m.move m.W).image U).dim_nonneg]
private lemma TS:LD (λi:HFin m.W=>m.bar (hval i)):=by
 refine T4 λI _ h=>m.qN6.map ?_
 exact M1 _ _ _
  (X1 _ _ (X1 _ _
   (C4 Transfer.Prog.empty I) (C4 m.W I)) h)
def digits:(WD ((z.V 1).pow (HFin m.W)) m.hub) :=
 Hom.copi λi=>m.bar (hval i)
open Classical in
private lemma qs2 (z:Params) (M:z.intGrid):LD (λi:ND ℕ=>i•M):=by
 let F:Arr (ND ℕ) z.intGrid:=by
  refine (im (ad (ad (ad start z.L) z.k) M) _).pick ?_
  exact λρ (i:ℕ)=>i•ρ.2
 have h:(λi:ND ℕ=>i•M)=ieval F:=by
  funext i
  (refine (AB (ad (ad (ad (ad start z.L) z.k) M) i) _).use ?_;intro)
  rfl
 rw[h];exact G4 F
set_option maxHeartbeats 400000 in
def quf:Spell m.digits:=by
 have d (i:(ND ℕ)):=m.hub.descends m.hub (m.grid.slide (base z.n^i))
 let p (i:HFin m.W):=((Spell.ofDesc (d (hval i))).comp (Spell.ofDesc (m.desc 1))).comp
  (Spell.eval (λ _:HFin m.W=>z.V 1) i)
 have hp:LD p:=by
  refine T4 λT x h => ?_
  have w:=C4 z.w T
  have hi:AD (λi=>hval (x i)):=M1 _ _ _
   (X1 _ _ (X1 _ _
    (C4 Transfer.Prog.empty T) (C4 m.W T)) h)
  have v:=m.grid.legal_strut.map ((qs2 z.toParams 1).map
   (G2 (λa b:ℕ=>a^b) (C4 (base z.n) T) hi))
  have t:=((((Knobs.Coherent.legal_comp.map w).app w).app w).app v).app (C4 (Knobs.id z.w) T)
  have e:=plot_val ((((Spell.legal_eval T).app (C4 (HFin m.W) T)).app
   (E5 (λ _=>(inferInstance:z.G.Small (HFin m.W))))).app (PW (z.V 1) T) |>.app h)
  exact ((((Knobs.Coherent.legal_comp.map (C4 ((z.V 1).pow (HFin m.W)).wire T)).app w).app w).app t).app e
 exact Spell.sum p hp
lemma fN:m.digits.Injective:=by
 rw [Hom.injective_iff_dim_le_rank,Obj.dim_pi (λ _:HFin m.W=>z.V 1) (T4 λ _ _ _=>C4 (z.V 1) _),
  dbg (I:=HFin m.W) (z.V 1).dim,ZW]
 apply m.lower
 intro i hi
 obtain ⟨j,rfl⟩:∃ j:HFin m.W,hval j=i:=by
  (revert hi;refine (AB (ad (ad start i) m.W) _).use ?_;rintro ⟨⟨_,i⟩,cap1⟩ hi);exact ⟨⟨i,hi⟩,rfl⟩
 rw [digits,Hom.range_copi (T4 λ _ _ _=>C4 (z.V 1) _) m.TS]
 exact Sub.le_join (λj=>(m.bar (hval j)).range) j
lemma Ac [SectionPage z]:m.digits.Bijective:=by
 apply m.fN.bijective
 rw [Lucid.dim m.hub,Obj.dim_pi (λ _:HFin m.W=>z.V 1) (T4 λ _ _ _=>C4 (z.V 1) _),
  dbg (I:=HFin m.W) (z.V 1).dim,ZW,z.dim_V_mass ⟨XZ,z.d.mod_one⟩,
  dc7,XU]
 exact m.canopy.cap _
def spread (U:(z.V 1).Sub):m.hub.Sub :=
 m.digits.image (U.pow (HFin m.W))
lemma legal_spread:LD m.spread:=by
 refine T4 λI _ h => ?_
 have v:=C4 (z.V 1) I
 have p:=(((Sub.legal_pow.map v).app h).app (C4 (HFin m.W) I)).app
  (E5 λ _:I=>(inferInstance:z.G.Small (HFin m.W)))
 exact (((Hom.legal_image.map (C4 ((z.V 1).pow (HFin m.W)) I)).app
  (C4 m.hub I)).app (C4 m.digits I)).app p
lemma spread_mono:Monotone m.spread:=λ _ _ h =>
 m.digits.image_mono (by
  rw [Sub.le_iff];intro x
  rw [Sub.mem_pi,Sub.mem_pi]
  · exact λa i=>h (a i)
  all_goals exact T4 λ _ _ _=>C4 _ _)
lemma quM (U):(m.spread U).dim=z.G.res m.W*U.dim:=by
 rw [spread,m.fN.dim_image,Sub.dim_pi (λ _:HFin m.W=>U),
  dbg,ZW]
 all_goals exact T4 λ _ _ _=>C4 _ _
lemma qHo (U:(z.V 1).Sub) (h:z.height U.zone=0):
  z.height (m.spread U).zone=0:=by
 apply UJ _ (z.Q.ht_isWeight.nonneg _)
 rw [spread,← m.quf.hom,ddd,Lucid.den]
 simp only [sup_bot_eq]
 refine (z.Q.ht_isWeight.image_le ..).trans ?_
 change z.Q.ht U.zone=0 at h
 rw [Sub.zone_pi (U:=λ _:HFin m.W=>U),
  z.Q.ht_isWeight.pi (λ _:HFin m.W=>U.zone)
   (T4 λ _ _ _=>C4 (z.V 1).wire _) (T4 λ _ _ _=>C4 U.zone _),
  dbg,h,mul_zero]
 all_goals exact T4 λ _ _ _=>C4 _ _
lemma qV8 (U) (a:((z.V 1).pow (HFin m.W)).El ⊤):
  ((m.spread U).contains (m.digits a)) ↔ ∀ i,((U).contains (a.eval i)):=by
 simp only [spread,W6,m.fN.eq_iff,Sub.pow,exists_eq_right]
 exact Sub.mem_pi (T4 λ _ _ _=>C4 (z.V 1) _) (T4 λ _ _ _=>C4 U _)
lemma zCW (U):
  m.spread U=(HX.Obj.Sub.join (λi:HFin m.W=>(m.bar (hval i)).image U)) :=
 Hom.image_copi_pi (T4 λ _ _ _=>C4 (z.V 1) _) m.TS
  (T4 λ _ _ _=>C4 U _)
lemma RZ (U) (i:(ND ℕ)):(m.bar i).image U <= m.spread U:=by
 rcases lt_or_ge i m.W with lt | ge
 · obtain ⟨j,rfl⟩:∃ j:HFin m.W,hval j=i:=by
     (revert lt;refine (AB (ad (ad start i) m.W) _).use ?_;rintro ⟨⟨_,i⟩,cap1⟩ lt);exact ⟨⟨i,lt⟩,rfl⟩
   rw [zCW]
   exact Sub.le_join (λj=>(m.bar (hval j)).image U) j
 ·rw[m.SZ ge,G6];simp
lemma Ws (U) (f:(WD m.hub m.hub))
  (h:∀ i,i < m.W->(f.comp (m.bar i)).image U <= m.spread U):
  f.image (m.spread U) <= m.spread U:=by
 rw [C9]
 conv_lhs=>rw [zCW]
 refine Sub.join_le ?_ (T4 λI _ u =>
  (((Hom.legal_image.map (C4 (z.V 1) I)).app (C4 m.hub I)).app
   (m.TS.map u)).app (C4 U I))
 intro i
 rw [← C9,← J5]
 exact h _ (Runner.val_lt i)
lemma qXZ (U) (i):(m.move i).image (m.spread U) <= m.spread U :=
 m.Ws U _ λ _ _=>by rw[← QZ];exact m.RZ ..
end Marquee
namespace Params
section
variable(z:Params){x y:(ND ℝ)}
lemma NI:Much z.sharp.v 1 (z.n:ND ℝ):=by
 have u:1<=(z.T:ND ℝ):=le_of_not_gt λh =>
  z.bounds.1 (M4 (U5 _) h.le)
 exact z.bounds.2.of_bound XZ (one_le_pow₀ u)
lemma qsu:z.d<z.r:=λe=>z.gaps_d.2 (Grow.change z.gaps.2.2.2.1 e)
lemma US:z.d<=z.G:=z.qsu.le.trans z.toSettings.rG.le
lemma M7:z.Width 1:=⟨XZ,z.d.mod_one⟩
lemma Width.denseAdd {z:Params} (hx:z.Width x) (hy:z.Width y):z.Width (x+y) :=
 ⟨NV hx.1 hy.1,hx.2.add hy.2⟩
lemma Width.S8{z:Params} (hx:z.Width x):z.G.Mod x:=hx.2.mono z.US
lemma Width.LI {z:Params} (hy:z.Width y) (p:0<=x) (h:x<=y):z.Width x :=
 ⟨p,hy.2.of_between p h⟩
def I5 (x:ND ℝ):ND ℕ:=by
 refine (im (ad (ad start x) z.n) _).pick ?_
 exact λρ=>2 ^ ⌊ρ.1.2*(ρ.2:ℝ)/Real.log 2⌋₊
lemma Sy(x):0<z.I5 x:=by (refine(AB (ad (ad start x) z.n) _).use ?_;rintro⟨⟨_,x⟩,cap1⟩);positivity
lemma LS:z.I5 1=base z.n:=by (refine(AB (ad start z.n) _).use ?_;rintro⟨_,cap0⟩);simp
lemma Qy {x} (hx:0<=x):
  x - 1/z.n<=z.logSize (z.I5 x)/\z.logSize (z.I5 x)<=x:=by
 have n:0<(z.n:(ND ℝ)):=by (exact (ddZ z.toSettings).left)
 (revert hx n;refine (AB (ad (ad start x) z.n) _).use ?_;rintro ⟨⟨_,x⟩,cap2⟩ hx n)
 push_cast
 have p:0<Real.log 2:=Real.log_pos (by norm_num)
 rw [Real.log_pow,le_div_iff₀ n,UK n,sub_mul,div_mul_cancel₀ _ n.ne']
 refine ⟨?_,(le_div_iff₀ p).mp (Nat.floor_le (by positivity))⟩
 have h:∀ a:ℝ,a<(⌊a/Real.log 2⌋₊ + 1:ℝ)*Real.log 2 :=
  λa=>(deC p).mp (Nat.lt_floor_add_one _)
 have g:∀ a:ℝ,a-1<=(⌊a/Real.log 2⌋₊:ℝ)*Real.log 2:=by
  intro a
  linarith [h a,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
 exact g _
lemma MS (hx:0<=x):(AlmostEq z.sharp.v (z.logSize (z.I5 x)) x):=by
 obtain ⟨l,u⟩:=z.Qy hx
 exact dcp (AlmostEq.between ((z.NI.divTiny z.sharp.mod_one).negLeft)
  ⟨(dck ..).trans (by rwa[← dcT]),u.trans (KJ ..)⟩)
lemma qhy:0<base z.n:=by rw[← LS];exact z.Sy _
lemma Bu:(AlmostEq z.sharp.v (z.logSize (base z.n)) 1):=by
 rw[← LS];exact z.MS XZ
lemma qhz (i:(ND ℕ)):z.logSize (base z.n^i) <= i:=by
 have a:z.logSize (base z.n)<=1:=by rw [← LS];exact (z.Qy XZ).2
 have e:z.logSize (base z.n^i)=i*z.logSize (base z.n):=by
  (refine (AB (ad (ad start z.n) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩)
  exact (show ∀ n k i:ℕ,Real.log ((k^i:ℕ):ℝ)/n=i*(Real.log (k:ℝ)/n) from by
   intro n k i
   rw [Nat.cast_pow,Real.log_pow]
   ring) cap0 _ i
 rw [e]
 exact mul_le_of_le_one_right (by (exact U5 i)) a
lemma qHj (hx:0<=x) (hy:x<=1):
  ∃ a,a*z.I5 x=base z.n/\(AlmostEq z.sharp.v (z.logSize a) (1-x)):=by
 obtain ⟨a,e⟩:∃ a,a*z.I5 x=base z.n:=by
  rw [← z.LS]
  (revert hy;refine (AB (ad (ad start x) z.n) _).use ?_;rintro ⟨⟨_,x⟩,cap2⟩ hy)
  obtain ⟨a,e⟩:=pow_dvd_pow (2:ℕ) (Nat.floor_mono
   (LY (GX hy (db5 _))
    (Real.log_nonneg (by norm_num:(1:ℝ)<=2))))
  exact ⟨a,(WU ..).trans e.symm⟩
 refine ⟨a,e,?_⟩
 have h:z.logSize a+z.logSize (z.I5 x)=z.logSize (base z.n):=by
  have p:=z.qhy
  rw [← e] at p ⊢
  (revert p;refine (AB (ad (ad (ad start a) x) z.n) _).use ?_;rintro ⟨⟨⟨_,a⟩,x⟩,cap2⟩ p)
  have aa:=Nat.pos_of_mul_pos_left p;have bb:=Nat.pos_of_mul_pos_right p
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
 (apply AlmostEq.absorb (Bu z) (dcp (MS z hx));linarith only[(Settings.on_G z.toSettings).2.2,h])
lemma BK {x y} (hx:z.Width x) (hy:z.Width y) {i}
  (h:(AlmostLE z.sharp.v (x+z.logSize i) y)):z.Pass x y (z.natMat i) :=
 ⟨hx,hy,z.ok_natMat _,by (apply AlmostLE.balance h;linarith only[ht_natMat z i])⟩
lemma VG {x y w} (hx:0<=x) (hy:z.Width y) (hw:z.Width w)
  (h:(AlmostLE z.sharp.v (x+y) w)):z.Pass y w (z.natMat (z.I5 x)) :=
 z.BK hy hw (by (apply AlmostLE.absorb h (AlmostEq.le (MS z hx));linarith only[]))
lemma VU {a} (ha:z.G.Mod (a:(ND ℕ))):(AlmostEq z.sharp.v (z.logSize a) 0):=by
 have:0<=hlog (a:(ND ℝ))/\hlog (a:(ND ℝ))<=a:=by
   (refine (AB (ad start a) _).use ?_;rintro ⟨_,a⟩)
   cases a with
   | zero=>simp
   | succ _ =>
     constructor
     · exact Real.log_nonneg (by simp)
     · exact Real.log_le_self (by positivity)
 unfold logSize AlmostEq
 rw [sub_zero]
 exact z.NI.divTiny ((ha.of_between this.1 this.2).mono z.sharp_ge)
end
open Classical in
lemma SF (z:Params):LD z.natMat:=by
 let F:Arr (ND ℕ) z.mat:=by
  refine (im (ad (ad start z.L) z.k) _).pick ?_
  exact λρ (i:ℕ)=>(i:ρ.2.K)•(1:Matrix ρ.1.2 ρ.1.2 ρ.2.K)
 have h:z.natMat=ieval F:=by
  funext i
  (refine (AB (ad (ad (ad start z.L) z.k) i) _).use ?_;intro)
  rfl
 rw[h];exact G4 F
lemma Iz (z:Params):LD z.I5:=by
 let F:Arr (ND ℝ) (ND ℕ):=by
  refine (im (ad start z.n) _).pick ?_
  exact λρ (x:ℝ)=>2 ^ ⌊x*(ρ.2:ℝ)/Real.log 2⌋₊
 have h:z.I5=ieval F:=by
  funext i
  (refine (AB (ad (ad start z.n) i) _).use ?_;intro)
  rfl
 rw[h];exact G4 F
end Params
namespace Plates
variable{plain:Bool}(z:Plates plain)
def linkUp (x y w:(ND ℝ)):(WD ((HX.Obj.prod (z.V x) (z.V y))) (z.V w)) :=
 (z.vx x w 1).copair (z.vx y w (z.natMat (z.I5 x)))
lemma qPr:LD z.linkUp:=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>A4 λI t _ c => ?_
 have x:=(a.reindex r).reindex t
 have y:=b.reindex t
 have p:=((z.legal_vx.map x).app c).app (C4 (1:z.mat) I)
 have q:=((z.legal_vx.map y).app c).app (z.SF.map (z.Iz.map x))
 exact ((((Hom.legal_copair.map (z.legal_V.map x)).app (z.legal_V.map y)).app
  (z.legal_V.map c)).app p).app q
lemma sM [SectionPage z] {x y w} (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
  (e:(AlmostEq z.sharp.v (x+y) w)):(z.linkUp x y w).Bijective :=
 z.vx_radix hx hy hw (z.Sy _) e (z.MS hx.1)
end Plates
namespace Marquee
variable{z:Plates true}(m:Marquee z){s:Obs z.G}{x y:(ND ℝ)}[SectionPage z]
lemma Yc {A} (h:z.Pass x y A) (a:(z.V x).El s):
  m.enter _ (z.vx x y A a)=m.paddle.act (z.table A) (m.enter _ a):=by
 rw[← El.raw_inj,aH,zl9,aH,m.table,(z.vx_desc h).choose_spec,El.raw_hom]
lemma XF {i} (h:z.Pass x y (z.natMat i)) (a:(z.V x).El s):
  m.enter _ (z.vx x y (z.natMat i) a)=m.wheel i (m.enter _ a):=by
 rw[m.Yc h,z.table_natMat];rfl
lemma CT (h:z.Pass x y 1) (a:(z.V x).El s):
  m.enter _ (z.vx x y 1 a)=m.enter _ a:=by
 rw[m.Yc h,z.table_one,m.paddle.one];simp
include m in
lemma flat (hx:z.Width x):Flat (z.V x) where
 inj {a} ha:=by
  rw [ddE]
  intro b hb
  change a•b=0 at hb
  obtain ⟨c,cp,ce⟩:∃ c:(ND ℕ),0<c/\(c:(ND ℤ))=((a*a:z.G.Integer):(ND ℤ)):=by
   have p:0<((a*a:z.G.Integer):(ND ℤ)):=mul_self_pos.mpr
     (λe=>ha (Subtype.ext e))
   (revert p;refine (AB (ad start a.val) _).use ?_;rintro ⟨_,cap0⟩ p)
   exact (show ∀ d:ℤ,0<d -> ∃ c:ℕ,0<c/\(c:ℤ)=d from
     λd hd=>⟨_,by omega,Int.toNat_of_nonneg hd.le⟩) _ p
  have cm:z.G.Mod c:=by
   have t:=Scale.Integer.mod (a*a)
   rw [← ce] at t
   simpa using t
  have cs:=z.VU cm
  have e:z.vx x x (z.natMat c) b=0:=by
   apply m.qxL
   rw [m.XF (z.BK hx hx (by (apply AlmostLE.balance (AlmostEq.le cs);linarith only []))), <- wheel_nat,ce,m.paddle.wheel.small,
     <- smul_el,← Dense.map_smul,mul_smul,hb,smul_zero]
  have j:=(z.vx_radix (x:=0) z.toParams.width_zero hx hx cp
   (dek (zero_add _)) cs).1
  have h0:El.pair (X:=z.V 0) 0 b=0:=j (by simp [e])
  simpa using HY El.snd h0
instance:Flat m.hub where
 inj {a} ha:=by
  rw [ddE]
  intro x hx
  obtain ⟨x,rfl⟩:=m.Ac.2 x
  have:=m.flat (x:=1) z.M7
  have x0:x=0:=Flat.smul_inj ha (m.fN (by simpa [← smul_el] using hx))
  rw[x0];simp
end Marquee
namespace Params
variable(z:Params)
def yK(i:(ND ℕ)):=z.natMat (base z.n^i)
lemma zK {k:(ND ℕ)} (wk:z.Width k) (i:HFin k):
  z.Pass 1 k (z.yK (hval i)):=by
 have:(1:(ND ℝ))+hval i<=k:=by
  (refine (AB (ad (ad start k) i) _).use ?_;rintro ⟨⟨_,k⟩,i⟩)
  exact (show ∀ k:ℕ, ∀ i:Fin k,(1:ℝ)+i.val<=k from by
   intro k i;rw [GV];exact_mod_cast i.isLt) k i
 exact z.BK z.M7 wk (W5 ((CZ AY (z.qhz (hval i))).trans this))
end Params
namespace Plates
variable{plain:Bool}(z:Plates plain)
def parcel (k:(ND ℕ)) [z.G.Small (HFin k)]:(WD ((z.V 1).pow (HFin k)) (z.V k)) :=
 Hom.copi λi=>z.vx 1 k (z.yK (hval i))
end Plates
namespace Marquee
variable{z:Plates true}(m:Marquee z){s:Obs z.G}{x y:(ND ℝ)}
section
variable(U:(z.V 1).Sub)
abbrev reach(x:(ND ℝ)):=z.restrict (m.spread U).zone x
lemma legal_reach:LD m.reach:=by
 refine T4 λ _ _ h=>A4 λJ t _ u => ?_
 exact (z.legal_restrict.map ((Sub.legal_zone.map (C4 m.hub J)).app
  (m.legal_spread.map (h.reindex t)))).app u
lemma oA (a:(z.V x).El s):((m.reach U x).contains a)↔((m.spread U).contains (m.enter x a)):=by
 rw [← El.raw_sub_mem, <- El.raw_sub_mem (x:=m.enter x a),aH]
 simp [reach,Sheets.restrict,Obj.hull]
 exact Zone.mem_inf.trans ⟨And.left,λh=>⟨h,a.raw_num⟩⟩
lemma qG2 {k:(ND ℕ)} (wk:z.Width k):k < m.W:=by
 suffices (k:(ND ℝ)) < m.W by exact hnatCast_lt.mp this
 (exact Much.lt_of_mod m.canopy.large wk.2 (U5 m.W))
lemma big:1 < m.W:=m.qG2 (k:=1) (by rw[QW];exact z.M7)
variable[SectionPage z]
lemma ear {i} (hi:i < m.W):
   ∃ f:(WD m.hub (z.V 1)),
   f.image (m.spread U)<=U ∧
   ∀ (j) (a:(z.V 1).El ⊤),f (m.bar j a)=if i=j then a else 0:=by
 obtain ⟨p,rfl⟩:∃ p:HFin m.W,hval p=i:=by
   (revert hi;refine (AB (ad (ad start i) m.W) _).use ?_;rintro ⟨⟨_,i⟩,cap1⟩ hi);exact ⟨⟨i,hi⟩,rfl⟩
 refine ⟨(Hom.eval _ p).comp (m.digits.inv m.Ac),Hom.image_le_iff.mpr ?_,?_⟩
 · intro a ha
   obtain ⟨a,rfl⟩:=m.Ac.2 a
   simpa using (m.qV8 U a).mp ha p
 intro j a
 rcases lt_or_ge j m.W with h | h
 · obtain ⟨q,rfl⟩:∃ q:HFin m.W,hval q=j:=by
     (revert h;refine (AB (ad (ad start j) m.W) _).use ?_;rintro ⟨⟨_,j⟩,cap1⟩ h);exact ⟨⟨j,h⟩,rfl⟩
   rw [show m.bar _ a=m.digits (Hom.single _ q a) from
         (Hom.copi_single (f:=λq=>m.bar (hval q))
           (T4 λ _ _ _=>C4 (z.V 1) _) m.TS).symm]
   classical
   simp
   rw [Hom.eval_single]
   simp only [show hval p=hval q↔p=q by (refine (AB (ad (ad (ad start m.W) p) q) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,p⟩,q⟩);exact Fin.ext_iff.symm]
 ·rw[BJ (hi.trans_le h).ne,m.SZ h];simp
lemma qxN (h:z.Pass x y 1) (a:(z.V x).El s):
  ((m.reach U y).contains (z.vx x y 1 a))↔((m.reach U x).contains a):=by
 rw[oA,oA,m.CT h]
lemma reach_one:m.reach U 1=U:=by
 obtain ⟨f,hf,e⟩:=m.ear U m.pos
 apply Sub.ext;intro a
 rw [oA,← m.bar_zero]
 constructor
 · intro h;simpa only [e,↓reduceIte] using hf (Hom.mem_image_of_mem _ h)
 ·exact λh=>m.RZ U 0 (Hom.mem_image_of_mem _ h)
variable{k:(ND ℕ)}[z.G.Small (HFin k)]
private lemma Sb:LD (λi:HFin k=>z.vx 1 k (z.yK (hval i))):=by
 have v:LD (@hval k):=T4 λI _ h=>M1 _ _ _
  (X1 _ _ (X1 _ _
   (C4 Transfer.Prog.empty I) (C4 k I)) h)
 refine T4 λI _ a => ?_
 have d:=(z.legal_vx.map (C4 1 I)).app (C4 (k:ND ℝ) I)
 exact d.app (z.SF.map
  (G2 (λx y:ℕ=>x^y) (C4 (base z.n) I) (v.map a)))
lemma zdo (wk:z.Width k) (i:HFin k) (a:(z.V 1).El ⊤):
  m.enter k (z.parcel k (Hom.single _ i a))=m.bar (hval i) a:=by
 rw [Plates.parcel,Hom.copi_single (T4 λ _ _ _=>C4 (z.V 1) _) Sb,Params.yK,m.XF (z.zK wk i)]
 simp[bar,move]
lemma zdk (wk:z.Width k) (i:HFin k):
   ∃ f:(WD (z.V k) (z.V 1)),f.image (m.reach U k)<=U ∧
    ∀ (a:((z.V 1).pow (HFin k)).El ⊤),f (z.parcel k a)=a.eval i:=by
 obtain ⟨f,hf,e⟩:=m.ear U ((Runner.val_lt i).trans (m.qG2 wk))
 refine ⟨f.comp (m.enter k),Hom.image_le_iff.mpr ?_,?_⟩
 · intro a ha
   rw [oA] at ha
   rw [Hom.comp_apply]
   exact hf (Hom.mem_image_of_mem _ ha)
 have eq:(f.comp (m.enter k)).comp (z.parcel k)=Hom.eval _ i:=by
   classical
   refine Hom.pi_left_ext ?_ (T4 λ _ _ _=>C4 (z.V 1) _)
   intro j;apply Hom.ext;intro b
   simp only [Hom.comp_apply,m.zdo wk,e,Hom.eval_apply,Hom.eval_single]
   simp only [show hval i=hval j↔i=j by (refine (AB (ad (ad (ad start k) i) j) _).use ?_;rintro ⟨⟨⟨_,k⟩,i⟩,j⟩);exact Fin.ext_iff.symm]
 intro a
 rw[← Hom.eval_apply,← eq,Hom.comp_apply];simp
include m in
lemma CV (wk:z.Width k):(z.parcel k).Bijective:=by
 refine Hom.Injective.bijective ?_ ?_
 · rw [Hom.injective_iff_top]
   intro a b h;apply El.pi_ext;intro i
   obtain ⟨f,_,e⟩:=m.zdk ⊥ wk i
   rw [← e,← e,h]
 · rw [Obj.dim_pi (λ _:HFin k=>z.V 1) (T4 λ _ _ _=>C4 (z.V 1) _),dbg (I:=HFin k) (z.V 1).dim,
    ZW,z.dim_V_mass wk,z.dim_V_mass z.M7,dc7,XU,WU]
lemma DV (wk:z.Width k):
   (z.parcel k).image (U.pow (HFin k))=m.reach U k:=by
 apply UJ
 · rw [Plates.parcel,Hom.image_copi_pi (T4 λ _ _ _=>C4 (z.V 1) _) Sb
    (T4 λ _ _ _=>C4 U _)]
   refine Sub.join_le (λi=>Hom.image_le_iff.mpr ?_) (T4 λI _ h =>
    (((Hom.legal_image.map (C4 (z.V 1) I)).app (C4 (z.V k) I)).app
     (Sb.map h)).app (C4 U I))
   intro a ha
   rw [oA,Params.yK,m.XF (z.zK wk i),
    show m.wheel (base z.n^hval i) (m.enter _ a)=m.bar (hval i) a by simp [bar,move]]
   exact m.RZ _ _ (Hom.mem_image_of_mem _ ha)
 · rw [Sub.le_iff]
   intro a ha
   obtain ⟨b,rfl⟩:=(m.CV wk).2 a
   apply Hom.mem_image_of_mem
   rw [Sub.mem_pi (hA:=T4 λ _ _ _=>C4 (z.V 1) _)
    (hU:=T4 λ _ _ _=>C4 U _)]
   intro i
   obtain ⟨f,hf,e⟩:=m.zdk U wk i
   rw [← e]
   exact hf (Hom.mem_image_of_mem _ ha)
omit [z.G.Small (HFin k)] in
lemma quz (wk:z.Width k):
  (m.reach U k).dim=z.G.res k*U.dim:=by
 have:z.G.Small (HFin k):=W3 wk.S8
 rw [← m.DV U wk,(m.CV wk).1.dim_image,
  Sub.dim_pi (λ _:HFin k=>U),dbg,ZW]
 all_goals exact T4 λ _ _ _=>C4 _ _
end
def Full(U:(z.V 1).Sub):Prop:=∀ M,m.paddle.Z7 (m.spread U) M
variable{m}{U:(z.V 1).Sub}
lemma Full.wheel (h:m.Full U) (a):
 (m.wheel a).image (m.spread U)<=m.spread U:=h _
variable[SectionPage z]
lemma Full.vx (h:m.Full U) {A} (p:z.Pass x y A):
  (z.vx x y A).image (m.reach U x) <= m.reach U y:=by
 rw [G6]
 intro a ha
 rw [oA] at ha ⊢
 rw [m.Yc p]
 exact h _ (Hom.mem_image_of_mem _ ha)
variable{w:(ND ℝ)}
lemma Full.linkUp (h:m.Full U) (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
   (e:(AlmostEq z.sharp.v (x+y) w)):
   (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y)) <= m.reach U w:=by
 rw [G6];intro a ha
 obtain ⟨hl,hr⟩:=Sub.mem_prod.mp ha
 rw [Plates.linkUp,Hom.copair_apply]
 exact Sub.add_mem _ (h.vx (hx.pass hw (by (apply AlmostLE.balance (AlmostEq.le e);linarith only [hy.1]))) (Hom.mem_image_of_mem _ hl))
   (h.vx (z.VG hx.1 hy hw (by (exact AlmostEq.le e))) (Hom.mem_image_of_mem _ hr))
def Tip(x:(ND ℝ)):=0<=x/\x<=1
lemma Tip.width(h:Tip x) (z:Params):z.Width x:=z.M7.LI h.1 h.2
lemma Full.peel (h:m.Full U) (xs:Tip x) (ys:Tip y)
  (a:(z.V x).El ⊤) (b:(z.V y).El ⊤)
  (ab:((m.spread U).contains (m.enter x a+m.wheel (z.I5 x) (m.enter y b)))):
  ((m.reach U x).contains a)/\((m.reach U y).contains b):=by
 rw [oA,oA]
 suffices hb:((m.spread U).contains (m.enter y b)) from ⟨by
  have:=(m.spread U).sub_mem ab (h.wheel (z.I5 x) (Hom.mem_image_of_mem _ hb))
  simpa only [dcd] using this,hb⟩
 obtain ⟨n,e,k⟩:=z.qHj xs.1 xs.2
 have hx:z.Pass x 1 (z.natMat n):=z.BK (xs.width _) z.toParams.M7
  (by apply AlmostLE.balance (AlmostEq.le k);linarith only [])
 have hy:z.Pass y 1 1 :=
  (ys.width z.toParams).pass z.toParams.M7 (W5 ys.2)
 have v:=h.wheel n (Hom.mem_image_of_mem _ ab)
 rw [Hom.apply_add,← Hom.comp_apply (f:=m.wheel (z.I5 x)),
  <- Zq,e,← m.XF hx,← m.CT hy,← bar_zero] at v
 have mv (c:(z.V 1).El ⊤):
   m.wheel (base z.n) (m.bar 0 c)=m.bar 1 c:=by
  rw [bar_zero,bar,move,Hom.comp_apply]
  rw [show base z.n^(1:(ND ℕ))=base z.n by
   refine (AB (ad start z.n) _).use ?_;rintro ⟨_,n⟩;simp]
 rw [mv] at v
 obtain ⟨f,hf,ear⟩:=m.ear U m.big
 have b1:=hf (Hom.mem_image_of_mem _ v)
 rw [Hom.apply_add,ear,ear,BJ (by refine (AB start _).use ?_;intro;simp),SJ rfl,zero_add] at b1
 rw [← m.CT hy,← oA,reach_one]
 exact b1
end OAI.NumberTheory.RankCircuits.Square.Marquee
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.ad-> PB,HX.Hom-> WD,NSA.Pin21.ask-> AB,NSA.fixed-> ND,NSA.Legal-> LD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Growth
namespace RankCircuits.Square
open NSA Growth HX Obj Dense
namespace Marquee
variable{z:Plates true}(m:Marquee z){s:Obs z.G}{x y:(ND ℝ)}
variable{m}{U:(z.V 1).Sub}[SectionPage z]{w:(ND ℝ)}
lemma Full.zip (h:m.Full U) (xs:Tip x) (ys:Tip y):
  (z.linkUp x y (x+y)).image ((m.reach U x).prod (m.reach U y))=m.reach U (x+y):=by
 have hx:z.Width x:=xs.width _
 have hy:z.Width y:=ys.width _
 have hw:=hx.denseAdd hy
 apply UJ (h.linkUp hx hy hw (by (exact dek (Eq.refl (x+y)))))
 rw [Sub.le_iff]
 intro c hc
 obtain ⟨a,rfl⟩:=(z.sM hx hy hw (by (exact dek (Eq.refl (x+y))))).2 c
 apply Hom.mem_image_of_mem
 apply Sub.mem_prod.mpr
 rw [oA,Plates.linkUp,Hom.copair_apply,Hom.apply_add,
  m.CT (hx.pass hw (by (apply W5;linarith only [hy.left,(Settings.on_r z.toSettings).right,z.gaps.right.left]))),m.XF (z.VG xs.1 hy hw (by (apply W5;linarith only [(Settings.on_r z.toSettings).right,z.gaps.right.left])))] at hc
 exact h.peel xs ys _ _ hc
def lag (m:Marquee z) (U:(z.V 1).Sub) (x:(ND ℝ)) :=
 (m.reach U x).dim - z.G.res x*U.dim
variable(m U)
lemma zU {k:(ND ℕ)} (wk:z.Width k):m.lag U k=0 :=
 sub_eq_zero.mpr (m.quz U wk)
lemma qMe (xs:Tip x): -U.dim <= m.lag U x/\m.lag U x<=U.dim:=by
 have p:z.Pass x 1 1:=(xs.width z.toParams).pass z.toParams.M7 (W5 xs.2)
 have le:(z.vx x 1 1).image (m.reach U x) <= m.reach U 1 :=
  Hom.image_le_iff.mpr λ _ ha=>(m.qxN U p _).mpr ha
 rw [reach_one] at le
 have g:=Sub.dim_mono le
 rw [(z.vx_inc_inj p).dim_image] at g
 have mod:=(xs.width z.toParams).S8
 have h0:=Scale.res_pos_or_zero mod xs.1
 have h1:z.G.res x<=1:=by simpa using Scale.res_compare mod z.G.mod_one xs.2
 unfold lag
 constructor
 · linarith only [GX h1 U.dim_nonneg,(m.reach U x).dim_nonneg]
 ·exact(dcj _ (TZ h0 U.dim_nonneg)).trans g
variable{m U}
namespace Full
variable(h:m.Full U)
include h
lemma qL5 (xs:Tip x) (ys:Tip y):
  m.lag U (x+y)=m.lag U x+m.lag U y:=by
 have zip:=z.sM (x:=x) (y:=y) (w:=x+y)
  (xs.width _) (ys.width _) ((xs.width _).denseAdd (ys.width _)) (ddw _)
 have rv:=ddt (xs.width z.toParams).S8 (ys.width z.toParams).S8
 rw[lag, <- h.zip xs ys,zip.1.dim_image,Sub.dim_prod,lag,lag,rv];ring
lemma qMd (hx:z.Width x) (hy:z.Width y):
  m.lag U x+m.lag U y <= m.lag U (x+y):=by
 have hw:=hx.denseAdd hy
 have rv:=ddt hx.S8 hy.S8
 have le:=Sub.dim_mono (h.linkUp hx hy hw (by (exact dek (Eq.refl (x+y)))))
 rw [(z.sM hx hy hw (by (exact dek (Eq.refl (x+y))))).1.dim_image,Sub.dim_prod] at le
 unfold lag;rw[rv];linarith only[le]
omit h in
open NSA.Transfer NSA.Lift in
private lemma zd8 (xs:Tip x):
   ∃ f:(Arr (ND ℕ) (ND ℝ)),f 0=0 /\ ∀ i,Tip (f i) ∧
     (f i+x=f (i+1)\/f i+x=f (i+1)+1):=by
 unfold Tip at *
 have path (x:ℝ) (xs:0<=x/\x<=1):∃ f:ℕ->ℝ,f 0=0 ∧
     ∀ i,(0<=f i/\f i<=1)/\(f i+x=f (i+1)\/f i+x=f (i+1)+1):=by
   let f:=Nat.rec (motive:=λ _=>ℝ) 0
     (λ _ y=>if y+x<=1 then y+x else y+x-1)
   have e i:f (i+1)=if f i+x<=1 then f i+x else f i+x-1:=rfl
   refine ⟨f,rfl,λi=>⟨?_,?_⟩⟩
   · induction i with
     | zero=>exact ⟨AY,XZ⟩
     | succ i ih=>rw [e];split <;> constructor <;> linarith
   · rw [e];split <;> simp
 obtain ⟨r,X,hx⟩:=(rep_std .first ℝ).exists_rep x
 refine (tr_ex _ _ _ (λi (f:ℕ->ℝ)=>f 0=0 /\ ∀ n,(0<=f n/\f n<=1) ∧
   (f n+X i=f (n+1)\/f n+X i=f (n+1)+1)) (TQ (rep_std r.stage ℕ) (rep_std r.stage ℝ)) ?_).mpr ?_
 · intro f s F hf
   have e:=P8 (rep_std s.stage ℕ) (rep_std s.stage ℝ) hf (pz s.stage)
   refine tr_and _ _ _ _ (e.eq_iff (pz s.stage)) (tr_all _ _ _ _ (rep_std s.stage ℕ) ?_)
   intro n t N hn
   have a:=P8 (rep_std t.stage ℕ) (rep_std t.stage ℝ) (hf.reidx t) hn
   have b:=P8 (rep_std t.stage ℕ) (rep_std t.stage ℝ) (hf.reidx t) (pa hn (po _))
   have c:=pa a ((hx.reidx s).reidx t)
   exact tr_and _ _ _ _ (tr_and _ _ _ _ (ple (pz _) a) (ple a (po _)))
     (tr_or _ _ _ _ (c.eq_iff b) (c.eq_iff (pa b (po _))))
 ·exact((tr_and _ _ _ _ (ple (pz _) hx) (ple hx (po _))).mp xs).mono λi=>path (X i)
lemma qY7 (xs:Tip x):m.lag U x=0:=by
 have l0:m.lag U 0=0:=by
  simpa using m.zU U (k:=0) (by rw [hnatCast_zero];exact z.toParams.width_zero)
 have l1:m.lag U 1=0:=by
  simpa using m.zU U (k:=1) (by rw [QW];exact z.toParams.M7)
 obtain ⟨f,z0,orbit⟩:=zd8 xs
 have step i:m.lag U (f (i+1))=m.lag U (f i)+m.lag U x:=by
  rw [← h.qL5 (orbit i).1 xs]
  rcases (orbit i).2 with e|e
  · rw [e]
  · rw [e,h.qL5 (orbit _).1 ⟨XZ,AY⟩,l1,add_zero]
 have mf i:z.G.Mod (f i):=by (exact M4 ((orbit i).1.1) ((orbit i).1.2))
 have lf:LD (λi=>m.lag U (f i)):=by
  change LD (λi=>(m.reach U (f i)).dim - z.G.res' (f i) (mf i)*U.dim)
  refine T4 λJ _ u => ?_
  have fi:=(G4 f).map u
  have w:=(m.legal_reach.map (C4 U J)).app fi
  have l:=(Sub.legal_dim.map (z.legal_V.map fi)).app w
  have r:=(Scale.legal_res'.map fi).app (E5 λi=>mf _)
  exact (Scale.legal_sub.map l).app ((Scale.legal_mul.map r).app (C4 U.dim J))
 have t:=slope_sandwich (a:=0) (b:=0) (c:=U.dim) (d:=U.dim)
  (x:=m.lag U x) AY (by (exact Scale.R.mod _)) (by (exact Scale.R.mod _))
  (by rw [z0,l0])
  (λi _=>by simpa using m.qMe U (orbit i).1)
  (λi _=>by rw [step];exact ddw _) lf
 exact UJ (Scale.R.le_iff.mpr t.2) (Scale.R.le_iff.mpr t.1)
lemma qY6 (hx:z.Width x):m.lag U x=0:=by
 obtain ⟨k,lo,hi⟩:∃ k:(ND ℕ),(k:(ND ℝ))<=x/\x<=((k+1:(ND ℕ)):(ND ℝ)):=by
  have p:=hx.1
  (revert p;refine (AB (ad start x) _).use ?_;rintro ⟨_,x⟩ p);push_cast
  exact ⟨_,Nat.floor_le p,(Nat.lt_floor_add_one _).le⟩
 rw [G8,QW] at hi
 have wk:=hx.LI (U5 k) lo
 have ta:Tip (x-k):=⟨sub_nonneg.mpr lo,by linarith only [hi]⟩
 have tb:Tip (k+1-x):=⟨sub_nonneg.mpr hi,by linarith only [lo]⟩
 have a:=h.qMd wk (ta.width _)
 rw [m.zU U wk,h.qY7 ta,add_zero,
  show (k:(ND ℝ))+(x-k)=x by ring] at a
 have b:=h.qMd hx (tb.width _)
 rw [h.qY7 tb,add_zero,
  show x+(k+1-x)=((k+1:(ND ℕ)):(ND ℝ)) by rw [G8,QW];ring,
  m.zU U (by rw [G8,QW];exact wk.denseAdd z.toParams.M7)] at b
 exact UJ b a
lemma length (hx:z.Width x):(m.reach U x).dim=z.G.res x*U.dim :=
 sub_eq_zero.mp (h.qY6 hx)
lemma splice (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
  (e:(AlmostEq z.sharp.v (x+y) w)):
  (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y))=m.reach U w:=by
 apply Sub.eq_of_le_of_dim_ge (h.linkUp hx hy hw e)
 have eq:z.G.res w=z.G.res x+z.G.res y:=by
  rw [← ddt hx.S8 hy.S8]
  exact (Scale.res_eq_iff hw.S8 (hx.denseAdd hy).S8).mpr
   (e.symm.shrink (Scale.le_def.mp z.sharp_ge))
 rw [(z.sM hx hy hw e).1.dim_image,Sub.dim_prod,h.length hx,
  h.length hy,h.length hw,eq,AV]
end Marquee.Full
namespace Params
variable(z:Params)
def aF (j:(ND ℕ)):(ND ℕ) :=
 2^((2^j:(ND ℕ)) % logUnit z.n)
lemma qTz:0<logUnit z.n:=by
 have n:=z.NI.le_one z.toSettings.on_n.1
 (revert n;refine (AB (ad start z.n) _).use ?_;rintro ⟨_,cap0⟩ n)
 apply Nat.floor_pos.mpr
 rw [le_div_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2)),FU]
 exact (show Real.log 2<=1 by
  linarith[Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]).trans n
lemma iP {w} (hw:z.Width w) (wide:2<=w) (j):
  z.Pass 1 w (z.natMat (z.aF j)):=by
 have p:=z.qTz
 have b:z.logSize (z.aF j)<=z.logSize (base z.n):=by
  (revert p;refine (AB (ad (ad start z.n) j) _).use ?_;rintro ⟨⟨_,cap0⟩,j⟩ p)
  push_cast
  gcongr
  · norm_num
  exact (Nat.mod_lt _ p).le
 exact z.BK z.M7 hw (by
  apply AlmostLE.balance (AlmostEq.le (Bu z))
  linarith only[wide,b])
lemma qZt (j):∃ a:(ND ℕ),Turnstile.tower j=base z.n^a*z.aF j:=by
 refine ⟨(2^j:(ND ℕ))/logUnit z.n, ?_⟩
 (refine(AB (ad (ad start j) z.n) _).use ?_;rintro⟨⟨_,j⟩,cap1⟩);push_cast;rw[← pow_mul,← pow_add,Nat.div_add_mod]
def ports:(ND ℕ):=(by refine(im (ad start (loft z)) _).pick ?_;exact(λρ => ⌈ρ.2^2⌉₊ + 2))
lemma EB:
  z.loft^2+2<=z.ports/\(z.ports:(ND ℝ))<=z.loft^2+1+2:=by
 (refine (AB (ad start (loft z)) _).use ?_;rintro ⟨_,cap0⟩);push_cast
 exact⟨CZ (Nat.le_ceil _) AY,CZ (Nat.ceil_lt_add_one (KU _)).le AY⟩
abbrev Ports:=HFin z.ports
lemma Tb:z.bigger.Mod z.ports:=by
 have t:z.bigger.Mod z.loft:=X5 z.qTw.2.2
 exact (((t.pow 2).add z.bigger.mod_one).add (Z5 _)).of_between
  (U5 _) z.EB.2
lemma Nz:z.G.Mod z.ports:=by
 have br:z.bigger<z.r:=λe=>z.gaps_bigger.2 (Grow.change z.gaps.2.2.2.1 e)
 exact z.Tb.mono (br.le.trans z.toSettings.rG.le)
instance:(no_index z.G).Small z.Ports :=
 W3 z.Nz
lemma zhY (r:z.roomy=true):z.Width z.ports:=by
 unfold Width;rw[z.qrG r];exact⟨U5 _,z.Tb⟩
end Params
namespace Marquee
variable{z:Plates true}(m:Marquee z){s:Obs z.G}{x y:(ND ℝ)}
include m in
lemma stage:z.Width z.ports:=z.zhY m.roomy
variable[SectionPage z]
def T6:=(z.parcel z.ports).inv (m.CV m.stage)
def peel (f:(WD (z.V 1) (z.V z.ports))) (i:z.Ports) :=
 (Hom.eval _ i).comp (m.T6.comp f)
lemma qPI:LD m.peel:=by
 refine T4 λ _ _ u=>A4 λI t _ h => ?_
 have x:=C4 (z.V 1) I
 have y:=C4 (z.V (z.ports:ND ℝ)) I
 have w:=C4 ((z.V 1).pow z.Ports) I
 have p:=(((Hom.legal_comp.map x).app y).app w).app (C4 m.T6 I)
 have j:=(((Hom.legal_eval.map (C4 z.Ports I)).app
  (E5 λ _=>(inferInstance:z.G.Small z.Ports))).app (PW (z.V 1) I)).app h
 exact((((Hom.legal_comp.map x).app w).app x).app j).app (p.app (u.reindex t))
variable(U:(z.V 1).Sub)
def Cue(f:(WD (z.V 1) (z.V z.ports))):=∀ i,(m.peel f i).image U<=U
lemma Cue.play {m:Marquee z} {U} {f} (h:m.Cue U f):
  f.image U <= m.reach U z.ports:=by
 rw [← m.DV U m.stage,G6]
 intro a ha
 refine Hom.mem_image.mpr ⟨m.T6 (f a),?_,Hom.apply_inv ..⟩
 rw [Sub.mem_pi (hA:=T4 λ _ _ _=>C4 (z.V 1) _)
  (hU:=T4 λ _ _ _=>C4 U _)]
 intro i
 have:=h i (Hom.mem_image_of_mem _ ha)
 simpa[peel] using this
omit [SectionPage z] in
lemma TG (i):
  Descends (z.V 1) (z.V z.ports) (m.grid.strut (z.paddle i)) :=
 ⟨m.grid.image_strut (z.zb8 i) z.toParams.M7 m.stage
  (W5 (by rw [zero_div,add_zero];nlinarith only [z.toParams.EB.1])),
  m.grid.den_img _⟩
def ad(i):=(m.TG i).hom
omit [SectionPage z] in
lemma qNX:LD m.ad:=by
 let F:Arr z.K6 z.intGrid:=by
  refine (im (PB (PB (PB start z.L) z.k) z.spot) _).pick ?_
  exact λρ i =>
   let p:=if i.1.val=Nat.log 2 (Nat.card (ρ.1.1.2×Arch ρ.1.2.K)) then
    Layout.qxv ρ.2 i.2.1 else Layout.qBW ρ.2 i.1.val i.2.1 i.2.2.1
   if i.2.2.2=true then p.mat.transpose else p.mat
 have le:LD z.paddle:=by
  have h:z.paddle=ieval F:=by
   funext i
   refine (AB (PB (PB (PB (PB start z.L) z.k) i) z.spot) _).use ?_
   intro;rfl
  rw [h];exact G4 F
 refine T4 λI x h => ?_
 exact (((Descends.legal_hom.map (C4 (z.V 1) I)).app (C4 (z.V z.ports) I)).app
  (m.grid.legal_strut.map (le.map h))).app (E5 λi=>m.TG (x i))
lemma echo (M) (g:(WD (z.V 1) (z.V z.ports)))
  (eq:∀ a:(z.V 1).El ⊤, m.paddle.act M (m.enter 1 a)=m.enter _ (g a))
  (cue:m.Cue U g):
  m.paddle.Z7 (m.spread U) M:=by
 apply m.Ws
 intro i _
 rw [G6]
 intro a ha
 have good:=cue.play (Hom.mem_image_of_mem g ha)
 rw [oA] at good
 rw [Hom.comp_apply,bar,move,Hom.comp_apply, <- Hom.comp_apply, <- zNH,
  Hom.comp_apply,eq]
 exact m.qXZ U i (Hom.mem_image_of_mem _ good)
lemma qd6 (i) (cue:m.Cue U (m.ad i)):
  m.paddle.Z7 (m.spread U) (z.paddle i) :=
 m.echo U _ _ (λa=>by rw[← El.raw_inj,zl9,aH,aH,ad,El.raw_hom]) cue
lemma qZx (j)
  (cue:m.Cue U (z.vx 1 z.ports (z.natMat (z.aF j)))):
  (m.paddle.wheel.act (Turnstile.tower j)).image (m.spread U) <= m.spread U:=by
 obtain ⟨a,e⟩:=z.qZt j
 rw [wheel_nat,e,Zq,J5]
 refine ((m.move a).image_mono ?_).trans (m.qXZ U a)
 exact m.echo U _ _ (λ _ =>
  (m.XF (z.iP m.stage (by (nlinarith only[z.toParams.EB.1])) j) _).symm) cue
structure Dial (k:(ND ℕ)):Prop where
 span:logUnit z.n*m.W<=2^k
 test:Polar.Ready z.G k
 grid:Runner.Ready z.G z.depth
lemma full {k} (d:m.Dial k)
   (aF:∀ i:HFin k,m.Cue U (z.vx 1 z.ports (z.natMat (z.aF (hval i)))))
   (ad:∀ i,m.Cue U (m.ad i)):
   m.Full U:=by
 refine Paddle.Loaded.zEk (p:=m.paddle)
   ⟨λi=>m.qd6 U i (ad i),?_⟩ d.grid
 refine m.paddle.wheel.stable d.test _ ?_ (N:=base z.n^m.W)
   (by (refine (AB (PB (PB start z.n) m.W) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);positivity) ?_ (by rw [wheel_nat];exact m.killed)
 · intro j hj
   obtain ⟨i,rfl⟩:∃ i:HFin k,hval i=j:=by
    (revert hj;refine (AB (PB (PB start j) k) _).use ?_;rintro ⟨⟨_,j⟩,k⟩ hj);exact ⟨⟨j,hj⟩,rfl⟩
   exact m.qZx U _ (aF i)
 · have h:=d.span
   (revert h;refine (AB (PB (PB (PB start z.n) m.W) k) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,k⟩ h)
   push_cast at *
   rw[← pow_mul];gcongr
end RankCircuits.Square.Marquee
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> LD,NSA.Scale-> TD,NSA.Pin21.prev-> KF,NSA.Pin21.extend-> GB,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
private alias moldMapAdd:=map_add
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
namespace Assign
variable{F:Frame}{a b:Shape F.g}
private lemma zcq (v:V F)
  (x:Amp (port F a)) (y:Amp (port F b)) (i):
  zjf F (a:=a.prod b) v
   (wire F (b:=a.prod b) (.inl ..) x+wire F (b:=a.prod b) (.inr ..) y) i =
   (zjf F v x i,zjf F v y i):=by
 cases v
 · change (x.1 i,0)+(0,y.1 i)=(x.1 i,y.1 i);simp
 ·change(x.2 i,0)+(0,y.2 i)=(x.2 i,y.2 i);simp
variable {X Y:Material F} (v:V F)
 (i j:(letters F).Socket) (p:Assign X) (q:Assign Y)
lemma qXd (h:Set.range i ⊆ (Set.range j)ᶜ) (g d)
   (x:(letters F).Expr (port F a))
   (y:(letters F).Expr (port F b)):
   let I:=Alphabet.post i 0
   let J:=Alphabet.post j 0
   let r:=join (Set.range i) (p.outer i 0) (q.outer j 0)
   (r.mold (a:=a.prod b) v (I.load g ∪ J.load d)
    (Alphabet.Expr.map (route F (b:=a.prod b) (.inl ..)) (I _ x)
     + Alphabet.Expr.map (route F (b:=a.prod b) (.inr ..)) (J _ y))).Same
   ((p.mold v g x).pair (q.mold v d y)):=by
 intro I J r
 have e:r.inner i 0=p.pre (.fst _ _):=by
   funext k;unfold r inner join
   have l:(k.rename i 0).store∈Set.range i:=⟨_,rfl⟩
   simp only [SJ l,outer_rename];rfl
 have w:r.inner j 0=q.pre (.snd _ _):=by
   funext k;unfold r inner join
   have l:(k.rename j 0).store∉Set.range i:=λm=>h m ⟨_,rfl⟩
   simp only [BJ l,outer_rename];rfl
 refine ⟨.refl _,λ _=>rfl, ?_,λt=>funext λk => ?_⟩
 · have u:=((r.zdd v (I.load g) (J.load d)).trans
    ((r.zc8 v g i 0).add (r.zc8 v d j 0))).pull (X.prod Y).code
   erw [e,w,p.panel_pre (Y:=X.prod Y) v g (.fst _ _),q.panel_pre (Y:=X.prod Y) v d (.snd _ _),Test.add_pull,Test.pull_pull,Test.pull_pull] at u
   simp only [mold,Mold.pair,Block.prod,Ctx.Reindex.refl,Test.pull_pull]
   erw [Equiv.coe_refl,Test.pull_id]
   exact u
 · simp only [mold,Mold.pair,Ctx.Reindex.refl,Equiv.refl_apply,db9,
    moldMapAdd,render_map,I,J,render_post,e,w,
    AddMonoidHom.add_apply,AddMonoidHom.coe_comp]
   erw [p.render_pre (Y:=X.prod Y) x (.fst _ _),q.render_pre (Y:=X.prod Y) y (.snd _ _)]
   exact zcq (a:=a) (b:=b) v (p.render x (X.code t.1)) (q.render y (Y.code t.2)) k
end EllipticRank.Forge.Assign
end
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Forge
section
open scoped EllipticRank.FQ
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
abbrev Lab.model(L:Lab z):=L.motor.model
abbrev Plan(a:z.sig.Wire):=Card (stock z) (socket a)
namespace Plan
def nil (a:z.sig.Wire):Plan a :=
 ⟨⊥,0,(stock z).OG,(stock z).good_zero⟩
def map (E:Plan a) (f:z.sig.Arr a b):Plan b :=
 (Lab.cold z).motor.image E f
def ker (E:Plan a) (f:z.sig.Arr a b):Plan a :=
 (Lab.cold z).motor.Z9 E f
def pair (E:Plan a) (F:Plan b):Plan (prod a b) :=
 (Lab.cold z).motor.product E F
def either(E F:Plan a):=(E.pair F).map (add a)
def both(E F:Plan a):=((E.pair F).ker (sub a)).map (fst a a)
def run(E:Plan a) (d:Tick z.G):Plan a:=E.move d.mod
def lost (E:Plan a) (d:Tick z.G):Plan a :=
 (Lab.cold z).motor.kernel E d
def pre (E:Plan a) (d:Tick z.G) (F:Plan a) :=
 let H:Plan a:=F.move d.e9
 E.both (H.either ((E.either H).lost d))
end Plan
namespace Lab
variable(L:Lab z)
def zone(L:Lab z) {a:z.sig.Wire} (E:Plan a):L.model.Zone a:=L.motor.zone E
lemma legal_zone:LD (@zone z L):=L.motor.legal_zone
lemma present {I:Obj} [Testable I] {a:I->z.sig.Wire}
  {U:∀ i,L.model.Zone (a i)} (h:LD U):
  ∃ E:∀ i,Plan (a i),LD E/\U=λi=>L.zone (E i) :=
 L.motor.GP h
lemma rep (U:L.model.Zone a):∃ E,U=L.zone E :=
 L.motor.gH U
section
variable {s:AlphabetH} {G:TD} {u:Budget G s} {K:HX.Sig G}
 (M N:Motor u K) (h:M.toLayout=N.toLayout) {A B:K.Wire}
include h
private lemma zFL (E:M.Ticket A) (P:N.Ticket A) (p:HEq E P)
  (f:K.Arr A B):HEq (M.image E f) (N.image P f):=by
 rcases M with ⟨_,l,_⟩;rcases N with ⟨_,w,_⟩
 change l=w at h;cases h;cases eq_of_heq p;rfl
private lemma zFK (E:M.Ticket A) (P:N.Ticket A) (p:HEq E P)
  (f:K.Arr A B):HEq (M.Z9 E f) (N.Z9 P f):=by
 rcases M with ⟨_,l,_⟩;rcases N with ⟨_,w,_⟩
 change l=w at h;cases h;cases eq_of_heq p;rfl
private lemma zFN (E:M.Ticket A) (P:N.Ticket A) (p:HEq E P)
  (F:M.Ticket B) (Q:N.Ticket B) (r:HEq F Q):HEq (M.product E F) (N.product P Q):=by
 rcases M with ⟨_,l,_⟩;rcases N with ⟨_,w,_⟩
 change l=w at h;cases h;cases eq_of_heq p;cases eq_of_heq r;rfl
private lemma zFM (E:M.Ticket A) (P:N.Ticket A) (p:HEq E P)
  (d:Tick G):HEq (M.kernel E d) (N.kernel P d):=by
 rcases M with ⟨_,l,_⟩;rcases N with ⟨_,w,_⟩
 change l=w at h;cases h;cases eq_of_heq p;rfl
private lemma zFH {I:Obj.{0}} [G.Small I] {W:I->K.Wire}
  (E:∀ i,M.Ticket (W i)) (P:∀ i,N.Ticket (W i)) (p:HEq E P)
  (hw:LD W) (he:LD E) (hp:LD P):HEq (M.stack E hw he) (N.stack P hw hp):=by
 rcases M with ⟨_,l,_⟩;rcases N with ⟨_,w,_⟩
 change l=w at h;cases h;cases eq_of_heq p;rfl
end
variable(E:Plan a)
@[simp] theorem J9 (f:z.sig.Arr a b):
  L.zone (E.map f)=(L.zone E).image f :=
 by
  have e:E.map f=L.motor.image E f :=
   @eq_of_heq (Plan b) (E.map f) (L.motor.image E f)
    (zFL (Lab.cold z).motor L.motor (Eq.refl (layout z)) (A:=a) (B:=b) E E (@HEq.rfl (Plan a) E) f)
  exact(HY (L.zone (a:=b)) e).trans (L.motor.qJk E f).symm
@[simp] theorem ER (f:z.sig.Arr a b):
  L.zone (E.ker f)=(L.zone E).ker f :=
 by
  have e:E.ker f=L.motor.Z9 E f :=
   @eq_of_heq (Plan a) (E.ker f) (L.motor.Z9 E f)
    (zFK (Lab.cold z).motor L.motor (Eq.refl (layout z)) (A:=a) (B:=b) E E (@HEq.rfl (Plan a) E) f)
  exact(HY (L.zone (a:=a)) e).trans (L.motor.ker_zone E f).symm
@[simp] theorem zone_pair (F:Plan b):
  L.zone (E.pair F)=(L.zone E).prod (L.zone F) :=
 by
  have e:E.pair F=L.motor.product E F :=
   @eq_of_heq (Plan (prod a b)) (E.pair F) (L.motor.product E F)
    (zFN (Lab.cold z).motor L.motor (Eq.refl (layout z)) (A:=a) (B:=b) E E (@HEq.rfl (Plan a) E) F F (@HEq.rfl (Plan b) F))
  exact(HY (L.zone (a:=(prod a b))) e).trans (L.motor.zjD E F).symm
@[simp] theorem VL (F:Plan a):
  L.zone (E.either F)=L.zone E⊔L.zone F:=by
 rw[Plan.either,J9 L,zone_pair L];rfl
@[simp] theorem U6 (F:Plan a):
  L.zone (E.both F)=L.zone E⊓L.zone F:=by
 rw[Plan.both,J9 L,ER L,zone_pair L];rfl
variable(d:Tick z.G)
@[simp] theorem Nr:
  L.zone (E.run d)=(L.zone E).roll (z.G.res d.val):=by
 exact(d.KP (H:=L.motor) E).symm.trans (Motor.SW (H:=L.motor) d (L.zone E)).symm
@[simp] theorem zPd:
  L.zone (E.lost d)=d.ker (L.zone E) :=
 by
  have e:E.lost d=L.motor.kernel E d :=
   @eq_of_heq (Plan a) (E.lost d) (L.motor.kernel E d)
    (zFM (Lab.cold z).motor L.motor (Eq.refl (layout z)) (A:=a) E E (@HEq.rfl (Plan a) E) d)
  exact(HY (L.zone (a:=a)) e).trans (d.ker_zone (H:=L.motor) E).symm
@[simp] theorem Mr (F:Plan a):
  L.zone (E.pre d F)=(L.zone E).rollPre (z.G.res d.val) (L.zone F):=by
 refine Eq.trans ?_ (Motor.ziz (H:=L.motor) d (L.zone E) (L.zone F)).symm
 let H:Plan a:=F.move d.e9
 have e:d.push (L.zone H)=L.zone F:=d.Rk (H:=L.motor) F
 rw [← e,d.pull_push (H:=L.motor)]
 simp only[Plan.pre,H,U6,VL,zPd]
@[simp] theorem Kr:L.zone (Plan.nil a) = ⊥ := by
 apply bot_unique
 intro o x h
 obtain ⟨i,_,_,rfl⟩:=L.motor.b9 (E:=Plan.nil a) |>.mp h
 simp[Plan.nil]
end Lab
section
variable{I:Obj.{0}}[z.G.Small I]{w:I->z.sig.Wire}
def QV (E:∀ i,Plan (w i)) (hw:LD w) (he:LD E):Plan (pi w) :=
 (Lab.cold z).motor.stack E hw he
@[simp] theorem Lab.zPk (L:Lab z) (E:∀ i,Plan (w i)) (hw he):
  L.zone (QV E hw he)=L.model.piZone (λi=>L.zone (E i)) :=
 by
  have e:QV E hw he=L.motor.stack E hw he :=
   @eq_of_heq (Plan (pi w)) (QV E hw he) (L.motor.stack E hw he)
    (Lab.zFH (Lab.cold z).motor L.motor (Eq.refl (layout z)) (W:=w) E E (@HEq.rfl (∀ i,Plan (w i)) E) hw he he)
  exact(HY (L.zone (a:=(pi w))) e).trans (L.motor.zfg E hw he).symm
end
namespace Plan
lemma legal_map:LD (@map z):=(Lab.cold z).motor.legal_image
lemma legal_ker:LD (@ker z):=(Lab.cold z).motor.qOx
lemma legal_pair:LD (@pair z):=(Lab.cold z).motor.qPT
lemma legal_both:LD (@both z):=by
 refine T4 λ _ a ha=>A4 λ _ i x hx=>A4 λI j y hy => ?_
 have u:=(ha.reindex i).reindex j
 have p:=((Coherent.legal_prod (K:=z.knobs) I).app u).app u
 have w:=(((legal_pair (z:=z) I).app u).app u).app (hx.reindex j)
 have l:=((((legal_ker (z:=z) I).app p).app u).app (w.app hy)).app ((HX.Knobs.legal_sub (K:=z.knobs) I).app u)
 exact((((legal_map (z:=z) I).app p).app u).app l).app (((Coherent.legal_fst (K:=z.knobs) I).app u).app u)
lemma legal_run:LD (@run z):=by
 refine T4 λ _ a ha=>A4 λ _ i x hx=>A4 λI j d hd => ?_
 have hv:Plot (λl=>(d l).val):=hd
 have u:=((Lab.cold z).motor.qPP I).app ((ha.reindex i).reindex j)
 exact((((Card.legal_move (b:=stock z) I).app u).app (hx.reindex j)).app hv).app (E5 λi=>(d i).mod)
end Plan
end
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
def Plan.lockup(E:Plan a):=E.full (seeAll a)
lemma Plan.QG (E:Plan a):(stock z).Ok E.lockup :=
 E.vE ((layout z).sense_eye a)
def Method.Rg (τ:Method z) (E:Plan a):Oracle.Read :=
 τ.bill E.lockup - τ.bill E.g
private lemma zgT {P:Probe} {a:P->z.sig.Wire} {E:∀ i,Plan (a i)} (ha:Plot a) (he:Plot E):
  Plot (λi=>(E i).lockup):=by
 let H:=(Lab.cold z).motor
 exact(((Card.legal_full (B:=stock z) P).app ((H.qPP P).app ha)).app he).app ((H.qOT P).app ha)
namespace Lab
lemma Sg (L:Lab z) (E:Plan a):
  Reads z L.ω (L.τ.Rg E) (L.zone E).dim :=
 (L.reads E.QG).sub (L.reads E.ok)
def length (ω:Oracle.Eye) (v:Mode z) {a:z.sig.Wire} (E:Plan a) :=
 ((single ω v).zone E).dim
lemma GO (ω:Oracle.Eye) (v:Mode z) (E:Plan a):
 length ω v E=Firing.charge ω v E.lockup - Firing.charge ω v E.g:=rfl
lemma legal_length (ω:Oracle.Eye):LD (@length z ω):=by
 refine T4 λP v hv => ?_
 refine A4 λQ r a ha => ?_
 refine A4 λT s E h => ?_
 have hv':=(hv.reindex r).reindex s
 have ha':=ha.reindex s
 apply plot_reads (r:=λi =>
   Firing.invoice (v (r (s i))) (E i).lockup - Firing.invoice (v (r (s i))) (E i).g)
 · exact zgM (zP hv' (zgT ha' h)) (zP hv' h.1)
 · intro i
   rw [GO]
   exact(Firing.reads ω _ (E i).QG).sub (Firing.reads ω _ (E i).ok)
lemma integrate (L:Lab z) (E:Plan a):
  (L.zone E).dim=L.τ.apply λv=>length L.ω v E :=
 (L.τ.sub (legal_charge L.ω E.QG) (legal_charge L.ω E.ok)).symm
lemma qJX (L:Lab z) (E F:Plan a):
  (L.zone E).leak (L.zone F) =
   L.τ.apply λv=>((single L.ω v).zone E).leak ((single L.ω v).zone F):=by
 simp only [HX.Zone.leak, <- U6]
 have h (T:Plan a):LD (λv=>length L.ω v T):=by
  exact T4 λP _ hv=>(((legal_length L.ω P).app hv).app constPlot).app constPlot
 rw [integrate L,integrate L,← L.τ.sub (h E) (h (E.both F))]
 rfl
end Lab
abbrev localAt(v:z.loc):=Lab.single Oracle.master (hot z v)
abbrev ambient:=Lab.hot
lemma fI (E:Plan a):
  ((ambient z).zone E).dim =
   reval (cloud z) λv=>Lab.length Oracle.master (hot z v) E :=
 Lab.integrate _ _
lemma nM {E F:Plan a}
  (h:∀ v,(localAt v).zone E<=(localAt v).zone F):
  (ambient z).zone E<=(ambient z).zone F:=by
 rw [← HX.Zone.leak_eq_zero,Lab.qJX]
 change reval (cloud z) (λv=>((localAt v).zone E).leak ((localAt v).zone F))=0
 simp[HX.Zone.leak_eq_zero.mpr (h _)]
lemma O8 {E F:Plan a}
  (h:∀ v,(localAt v).zone E=(localAt v).zone F):
  (ambient z).zone E=(ambient z).zone F :=
 UJ (nM λv=>(h v).le) (nM λv=>(h v).ge)
end EllipticRank.Forge
end
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine
def Mold.invoice {F:Frame} {v:V F} {a:Shape F.g} (m:Mold F v a):
  Oracle.Reader :=
 λw=>(F.reader.table w).cost v m.lock - (F.reader.table w).cost v m.block
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
def zur (v:Mode z) (a:z.sig.Wire):Obj.{1} :=
 (obj (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) (λρ=>Mold ρ.1.1.2 ρ.1.2 ρ.2))
abbrev Scene(v:Mode z) (a:z.sig.Wire):Type 1:=zur v a
section
variable{v:Mode z}
namespace Scene
variable(m:Scene v a)
def map(f:z.sig.Arr a b):Scene v b:=(by refine(im (GB (GB (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) b.1 (Q2 (Y1 W1 C3))) m (Q2 (Y1 (Y1 (Y1 W1 qh3) C3) L2))) f (Q2 (Y1 (Y1 (Y1 W1 qh4) C3) L2))) _).pick ?_;exact(λρ=>Mold.map ρ.1.2 ρ.2))
def ker(f:z.sig.Arr a b):Scene v a:=(by refine(im (GB (GB (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) b.1 (Q2 (Y1 W1 C3))) m (Q2 (Y1 (Y1 (Y1 W1 qh3) C3) L2))) f (Q2 (Y1 (Y1 (Y1 W1 qh4) C3) L2))) _).pick ?_;exact(λρ=>Mold.ker ρ.1.2 ρ.2))
def pair(n:Scene v b):Scene v (prod a b):=(by refine(im (GB (GB (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) b.1 (Q2 (Y1 W1 C3))) m (Q2 (Y1 (Y1 (Y1 W1 qh3) C3) L2))) n (Q2 (Y1 (Y1 (Y1 W1 qh4) qh3) L2))) _).pick ?_;exact(λρ=>Mold.pair ρ.1.2 ρ.2))
def Same(n:Scene v a):=(pred (GB (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) m (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) n (Q2 (Y1 (Y1 (Y1 W1 qh3) C3) L2))) (λρ=>Mold.Same ρ.1.2 ρ.2))
def invoice:Oracle.Read:=(by refine(im (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) m (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) _).pick ?_;exact(λρ=>Mold.invoice ρ.2))
private lemma ztB:m.Same m:=by
 (refine(askWire (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) m (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) _ (d:=?_)).use ?_;(constructor;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) UF)));intro i);exact .refl _
private lemma ztD {m n o:Scene v a}:m.Same n->n.Same o->m.Same o:=by
 (refine(askWire (GB (GB (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) m (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) n (Q2 (Y1 (Y1 (Y1 W1 qh3) C3) L2))) o (Q2 (Y1 (Y1 (Y1 W1 qh4) qh3) C3))) _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh4) qh3) C3) L2));(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh4) qh3) L2) UF));exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh4) qh3) C3) UF)))));intro i h g);exact h.trans g
end Scene
def Y2 {x:Bed z} (p:Firing x) (v:Mode z)
  (g:Guard (abc z)) (u:Expr (socket a)):Scene v a :=
 (by refine(im (GB (fgG z (GB (GB (GB (GB (GB start z.f C2) a.val (Q2 (Y1 W1 UF))) x (Q2 (Y1 W1 L2))) p (Q2 (Y1 (Y1 W1 C3) UF))) v (Q2 (Y1 W1 qh3))) g qh4) u (Q2 (Y1 (Y1 W1 (u0 z qh5)) (dataV (Y1 (Y1 W1 qh5) qh4))))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 (Y1 W1 qh6) C3) qh5)));exact(λρ=>Assign.mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))
namespace Plan
def i8(E:Plan a):=root E.g⊔E.x.support
lemma Od (E:Plan a):(stock z).Fits E.i8 :=
 (stock z).qBa (qA5 E.ok) E.good.1
def shoot (E:Plan a) {x:Bed z} (p:Firing x) (v:Mode z):Scene v a :=
 Y2 p v E.g E.x
end Plan
def Depicts (ω:Oracle.Eye) (m:Scene v a) (E:Plan a) :=
 ∃ (x:Bed z) (p:Firing x),p.Free ω v E.i8/\(E.shoot p v).Same m
namespace Depicts
variable{ω:Oracle.Eye}{m n:Scene v a}{E:Plan a}
lemma shoot {x:Bed z} {p:Firing x}
  (h:p.Free ω v E.i8):Depicts ω (E.shoot p v) E :=
 ⟨_,_,h,Scene.ztB _⟩
lemma same (h:Depicts ω m E) (s:m.Same n):Depicts ω n E:=by
 obtain ⟨x,p,d,t⟩:=h
 exact⟨_,_,d,Scene.ztD t s⟩
lemma zAC {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {A:∀ t,Shape (F t).g}
  (hF:Val C z.f F) (ha:Val C a.val A):
  Val C (socket a) (a:=λt=>(letters (F t)).Target) (λt=>port (F t) (A t)):=by
 apply K1;apply Y1;apply Y1;apply W1;exact hF;exact ha;rfl;rfl
private lemma zyb {x:Bed z} {p:Firing x} {g:Guard (abc z)} {u:Expr (socket a)} {f:z.sig.Arr a b}
   {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)} {G:∀ t,(letters (F t)).Guard} {U:∀ t,(letters (F t)).Expr (port (F t) (A t))} {M:∀ t,Mold (F t) (V0 t) (A t)} {B:∀ t,Shape (F t).g} {K:∀ t,(A t).Hom (B t)}
   (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hp:Val C p P) (hg:Val C g G) (hu:Val C u U) (hm:Val C m M) (hb:Val C b.val B) (hf:Val C f K):
   (Y2 p v g u).Same m →
   (Y2 p v g ((patch f).map u)).Same (m.map f) ∧
   (Y2 p v (g ⊔ {see (seeAll b) 0 ((patch f).map u)}) u).Same (m.ker f):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hp) hv) hg) hu) rfl vT)) hm));(apply andV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) hb) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hb) hx) hp) hv) hg) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) ha) rfl vT)) (K1 (Y1 (Y1 W1 hF) hb) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hb) hf) rfl vT)) hu) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) hb) hm) hf) rfl vT)));exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hp) hv) (K1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (u0 z hF)))) hg) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (u0 z hF)))) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) hb) rfl vT)) (K1 (Y1 (Y1 W1 hF) hb) rfl vT)) C2) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) ha) rfl vT)) (K1 (Y1 (Y1 W1 hF) hb) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hb) hf) rfl vT)) hu) rfl vT)) rfl vT)) rfl vT)) rfl vT)) hu) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) hb) hm) hf) rfl vT))))));intro t h)
 constructor
 · change ((P t).mold (V0 t) (G t) (Alphabet.Expr.map (route (F t) (K t)) (U t))).Same ((M t).map (K t))
   rw [Assign.qXc]
   exact h.map _
 ·exact((P t).qXa (V0 t) (G t) (U t) (K t)).trans (h.ker _)
private lemma zyc {x:Bed z} {p:Firing x} {g:Guard (abc z)} {u:Expr (socket a)} {f:z.sig.Arr a b}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)} {G:∀ t,(letters (F t)).Guard}
  (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hp:Val C p P) (hg:Val C g G):
  (Y2 p v g u).Same m →
  (Y2 p v g ((patch f).map u)).Same (m.map f) ∧
  (Y2 p v (g ⊔ {see (seeAll b) 0 ((patch f).map u)}) u).Same (m.ker f):=by
 let Z:=(GB (GB (GB (GB C u (Q2 (Y1 (Y1 W1 (u0 z hF)) (dataV (Y1 (Y1 W1 hF) ha))))) m (Q2 (Y1 (Y1 (Y1 W1 (KF hF)) (KF hv)) (KF ha)))) b.val (Q2 (Y1 W1 (KF (KF hF))))) f (Q2 (Y1 (Y1 (Y1 W1 (KF (KF (KF hF)))) (KF (KF (KF ha)))) UF)))
 exact zyb (z:=z) (v:=v) (a:=a) (x:=x) (p:=p) (g:=g) (u:=u) (m:=m) (b:=b) (f:=f) (C:=Z) (KF (KF (KF (KF hF)))) (KF (KF (KF (KF hv)))) (KF (KF (KF (KF ha)))) (KF (KF (KF (KF hx)))) (KF (KF (KF (KF hp)))) (KF (KF (KF (KF hg)))) qh3 C3 L2 UF
private lemma zya {x:Bed z} {p:Firing x} {g:Guard (abc z)} {u:Expr (socket a)} {f:z.sig.Arr a b}:
  (Y2 p v g u).Same m →
  (Y2 p v g ((patch f).map u)).Same (m.map f) ∧
  (Y2 p v (g ⊔ {see (seeAll b) 0 ((patch f).map u)}) u).Same (m.ker f):=by
 let Z:=(fgG z (GB (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) p (Q2 (Y1 (Y1 W1 qh3) UF))) g qh4)
 exact zyc (z:=z) (v:=v) (a:=a) (x:=x) (p:=p) (g:=g) (u:=u) (m:=m) (b:=b) (f:=f) (C:=Z)  qh5 qh4 qh3 C3 L2 UF
lemma map (h:Depicts ω m E) (f:z.sig.Arr a b):
  Depicts ω (m.map f) (E.map f):=by
 obtain ⟨x,p,d,t⟩:=h
 refine ⟨x,p,d.down (sup_le_sup_left (E.x.support_map (patch f)) _),?_⟩
 unfold Plan.shoot at t ⊢
 change (Y2 p v E.g ((patch f).map E.x)).Same (m.map f)
 exact(zya (f:=f) t).1
lemma ker (h:Depicts ω m E) (f:z.sig.Arr a b):
   Depicts ω (m.ker f) (E.ker f):=by
 obtain ⟨x,p,d,t⟩:=h
 refine ⟨x,p,d.down ?_,?_⟩
 · change root (E.g ⊔ {see (seeAll b) 0 ((patch f).map E.x)})⊔E.x.support ≤
    root E.g⊔E.x.support
   rw [TW,NE]
   exact sup_le (sup_le le_sup_left ((E.x.support_map _).trans le_sup_right)) le_sup_right
 · unfold Plan.shoot at t ⊢
   change (Y2 p v (E.g ⊔ {see (seeAll b) 0 ((patch f).map E.x)}) E.x).Same (m.ker f)
   exact(zya (f:=f) t).2
private lemma zye {n:Scene v b} {x y:Bed z} {p:Firing x} {q:Firing y}
  {g h:Guard (abc z)} {u:Expr (socket a)} {w:Expr (socket b)} {i j:Socket (abc z)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)} {G:∀ t,(letters (F t)).Guard} {U:∀ t,(letters (F t)).Expr (port (F t) (A t))} {M:∀ t,Mold (F t) (V0 t) (A t)} {B:∀ t,Shape (F t).g} {Y:∀ t,Material (F t)} {Q:∀ t,Assign (Y t)} {H:∀ t,(letters (F t)).Guard} {W:∀ t,(letters (F t)).Expr (port (F t) (B t))} {N:∀ t,Mold (F t) (V0 t) (B t)} {I:∀ t,(letters (F t)).Socket} {J:∀ t,(letters (F t)).Socket}
  (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hp:Val C p P) (hg:Val C g G) (hu:Val C u U) (hm:Val C m M) (hb:Val C b.val B) (hy:Val C y Y) (hq:Val C q Q) (hh:Val C h H) (hw:Val C w W) (hn:Val C n N) (hi:Val C i I) (hj:Val C j J):
  (Y2 p v g u).Same m->(Y2 q v h w).Same n->i.Apart j →
  (Y2 (Firing.stitch i j p q) v (Op.load (plug i) g⊔Op.load (plug j) h)
   ((patch (inl a b)).map (Op.act (plug i) u)+(patch (inr a b)).map (Op.act (plug j) w))).Same (m.pair n):=by
 have hApart:Pin21.Rel C (i.Apart j) (λt=>∀ a∈Set.range (I t),a∈(Set.range (J t))ᶜ):=by
  apply laterV
  · (apply everyV;(case h=>exact(Q2 (Y1 W1 (u0 z hF))));(case q=>exact λt=>t.2∈Set.range (I t.1)->t.2∈(Set.range (J t.1))ᶜ);(case k=>intro;apply laterV;(apply impV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z (KF hF);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF hF);exact KF hi;rfl;rfl);exact UF);(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z (KF hF);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF hF);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF hF);exact KF hj;rfl;rfl);rfl;rfl);exact UF));rfl))
  · rfl
 have hpab:Val C (prod a b).val (a:=λt=>Shape (F t).g) (λt=>(A t).prod (B t)):=by
  exact(K1 (Y1 (Y1 (Y1 W1 hF) ha) hb) rfl vT)
 have hopI:Val C (plug i) (a:=λt=>(letters (F t)).Op) (λt=>Alphabet.post (I t) 0):=by
  exact(K1 (Y1 (Y1 (Y1 W1 (u0 z hF)) hi) C2) rfl vT)
 have hopJ:Val C (plug j) (a:=λt=>(letters (F t)).Op) (λt=>Alphabet.post (J t) 0):=by
  exact(K1 (Y1 (Y1 (Y1 W1 (u0 z hF)) hj) C2) rfl vT)
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hp) hv) hg) hu) rfl vT)) hm));(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) hb) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hb) hy) hq) hv) hh) hw) rfl vT)) hn));(apply impV;exact hApart;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) hpab) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hpab) (K1 (Y1 (Y1 (Y1 W1 hF) hx) hy) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hx) hy) (K1 (Y1 (Y1 W1 (u0 z hF)) hi) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hx) hp) hi) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hy) hq) hj) rfl vT)) rfl vT)) hv) (K1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (u0 z hF)))) (K1 (Y1 (Y1 (Y1 W1 (u0 z hF)) hopI) hg) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 (u0 z hF)) hopJ) hh) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) hpab) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) ha) rfl vT)) (K1 (Y1 (Y1 W1 hF) hpab) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hpab) (K1 (Y1 (Y1 (Y1 W1 hF) ha) hb) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) ha) rfl vT)) hopI) hu) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) hb) rfl vT)) (K1 (Y1 (Y1 W1 hF) hpab) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hb) hpab) (K1 (Y1 (Y1 (Y1 W1 hF) ha) hb) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) hb) rfl vT)) hopJ) hw) rfl vT)) rfl vT)) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) hb) hm) hn) rfl vT)))))));intro r s t l)
 exact(Assign.qXd (V0 r) (I r) (J r) (P r) (Q r) (λ{_}=>l _) (G r) (H r) (U r) (W r)).trans (s.pair t)
private lemma zyg {n:Scene v b} {x y:Bed z} {p:Firing x} {q:Firing y}
  {g h:Guard (abc z)} {u:Expr (socket a)} {w:Expr (socket b)} {i j:Socket (abc z)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)} {G:∀ t,(letters (F t)).Guard} {U:∀ t,(letters (F t)).Expr (port (F t) (A t))} {M:∀ t,Mold (F t) (V0 t) (A t)} {B:∀ t,Shape (F t).g} {Y:∀ t,Material (F t)} {Q:∀ t,Assign (Y t)}
  (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hp:Val C p P) (hg:Val C g G) (hu:Val C u U) (hm:Val C m M) (hb:Val C b.val B) (hy:Val C y Y) (hq:Val C q Q):
  (Y2 p v g u).Same m->(Y2 q v h w).Same n->i.Apart j →
  (Y2 (Firing.stitch i j p q) v (Op.load (plug i) g⊔Op.load (plug j) h)
   ((patch (inl a b)).map (Op.act (plug i) u)+(patch (inr a b)).map (Op.act (plug j) w))).Same (m.pair n):=by
 let Z:=(fgI z (fgI z (GB (GB (fgG z C h hF) w (Q2 (Y1 (Y1 W1 (u0 z (KF hF))) (KF (zAC (a:=b) hF hb))))) n (Q2 (Y1 (Y1 (Y1 W1 (KF (KF hF))) (KF (KF hv))) (KF (KF hb))))) i (KF (KF (KF hF)))) j (KF (KF (KF (KF hF)))))
 exact zye (z:=z) (v:=v) (a:=a) (x:=x) (p:=p) (g:=g) (u:=u) (m:=m) (b:=b) (y:=y) (q:=q) (h:=h) (w:=w) (n:=n) (i:=i) (j:=j) (C:=Z) (KF (KF (KF (KF (KF hF))))) (KF (KF (KF (KF (KF hv))))) (KF (KF (KF (KF (KF ha))))) (KF (KF (KF (KF (KF hx))))) (KF (KF (KF (KF (KF hp))))) (KF (KF (KF (KF (KF hg))))) (KF (KF (KF (KF (KF hu))))) (KF (KF (KF (KF (KF hm))))) (KF (KF (KF (KF (KF hb))))) (KF (KF (KF (KF (KF hy))))) (KF (KF (KF (KF (KF hq))))) qh4 qh3 C3 L2 UF
private lemma zyf {n:Scene v b} {x y:Bed z} {p:Firing x} {q:Firing y}
  {g h:Guard (abc z)} {u:Expr (socket a)} {w:Expr (socket b)} {i j:Socket (abc z)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)} {G:∀ t,(letters (F t)).Guard}
  (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hp:Val C p P) (hg:Val C g G):
  (Y2 p v g u).Same m->(Y2 q v h w).Same n->i.Apart j →
  (Y2 (Firing.stitch i j p q) v (Op.load (plug i) g⊔Op.load (plug j) h)
   ((patch (inl a b)).map (Op.act (plug i) u)+(patch (inr a b)).map (Op.act (plug j) w))).Same (m.pair n):=by
 let Z:=(GB (GB (GB (GB (GB C u (Q2 (Y1 (Y1 W1 (u0 z hF)) (dataV (Y1 (Y1 W1 hF) ha))))) m (Q2 (Y1 (Y1 (Y1 W1 (KF hF)) (KF hv)) (KF ha)))) b.val (Q2 (Y1 W1 (KF (KF hF))))) y (Q2 (Y1 W1 (KF (KF (KF hF)))))) q (Q2 (Y1 (Y1 W1 (KF (KF (KF (KF hF))))) UF)))
 exact zyg (z:=z) (v:=v) (a:=a) (x:=x) (p:=p) (g:=g) (u:=u) (m:=m) (b:=b) (y:=y) (q:=q) (h:=h) (w:=w) (n:=n) (i:=i) (j:=j) (C:=Z) (KF (KF (KF (KF (KF hF))))) (KF (KF (KF (KF (KF hv))))) (KF (KF (KF (KF (KF ha))))) (KF (KF (KF (KF (KF hx))))) (KF (KF (KF (KF (KF hp))))) (KF (KF (KF (KF (KF hg))))) qh4 qh3 C3 L2 UF
private lemma zyd {n:Scene v b} {x y:Bed z} {p:Firing x} {q:Firing y}
  {g h:Guard (abc z)} {u:Expr (socket a)} {w:Expr (socket b)} {i j:Socket (abc z)}:
  (Y2 p v g u).Same m->(Y2 q v h w).Same n->i.Apart j →
  (Y2 (Firing.stitch i j p q) v (Op.load (plug i) g⊔Op.load (plug j) h)
   ((patch (inl a b)).map (Op.act (plug i) u)+(patch (inr a b)).map (Op.act (plug j) w))).Same (m.pair n):=by
 let Z:=(fgG z (GB (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) p (Q2 (Y1 (Y1 W1 qh3) UF))) g qh4)
 exact zyf (z:=z) (v:=v) (a:=a) (x:=x) (p:=p) (g:=g) (u:=u) (m:=m) (b:=b) (y:=y) (q:=q) (h:=h) (w:=w) (n:=n) (i:=i) (j:=j) (C:=Z)  qh5 qh4 qh3 C3 L2 UF
lemma pair {n:Scene v b} {F:Plan b} (h:Depicts ω m E) (k:Depicts ω n F):
   Depicts ω (m.pair n) (E.pair F):=by
 obtain ⟨x,p,d,s⟩:=h;obtain ⟨y,q,e,t⟩:=k
 let i:=L (abc z)
 let j:=R (abc z)
 have l:i.Apart j:=LR
 let g:=(EllipticRank.Engine.Op.load (plug i) E.g)⊔(EllipticRank.Engine.Op.load (plug j) F.g)
 let r:=(patch (inl a b)).map ((EllipticRank.Engine.Op.act (plug i) E.x))+(patch (inr a b)).map ((EllipticRank.Engine.Op.act (plug j) F.x))
 refine ⟨_,_,(d.stitch e l).down ?_,?_⟩
 · change root g⊔r.support<=_
   refine sup_le ?_ ?_
   · rw [TW]
     exact sup_le_sup ((zrC _ _).trans (JP _ le_sup_left))
      ((zrC _ _).trans (JP _ le_sup_left))
   · exact (Expr.support_add _ _).trans (sup_le_sup
      ((Expr.support_map _ _).trans ((Lp _ _).trans (JP _ le_sup_right)))
      ((Expr.support_map _ _).trans ((Lp _ _).trans (JP _ le_sup_right))))
 · change (Y2 (Firing.stitch i j p q) v g r).Same _
   unfold Plan.shoot at s t
   exact zyd s t l
end Depicts
end
variable{ω:Oracle.Eye}{v:Mode z}{m:Scene v a}
open Classical
private lemma znk {Γ:Type*} {C:Context Γ} {x y:Oracle.Read} {X Y:Γ->Oracle.Reader}
  (hx:Val C x (a:=λ _=>Oracle.Reader) X) (hy:Val C y (a:=λ _=>Oracle.Reader) Y):
  Val C (x-y) (a:=λ _=>Oracle.Reader) (λt w=>X t w - Y t w) :=
 ⟨λh=>rep_arrLift (rep_std _ Oracle.World) (λu v:ℝ=>u-v) (hx.get h) (hy.get h)⟩
private lemma znF {x:Bed z} {p:Firing x} {g:Guard (abc z)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)} {G:∀ t,(letters (F t)).Guard}
  (hF:Val C z.f F) (hv:Val C v V0) (hx:Val C x X) (hp:Val C p P) (hg:Val C g G):
  Val C (p.panel v g).play.reader (a:=λ _=>Oracle.Reader)
   (λt w=>Db.fare ((F t).reader.table w) (V0 t) (Slab.play (X t) ((P t).panel (V0 t) (G t)))):=by
 exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 (Y1 W1 hF) hx) rfl vT)) hv) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) hx) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hx) hp) hv) hg) rfl vT)) rfl vT)) rfl vT)
private lemma paid {F:Frame} {v:V F} {a:Shape F.g} {X:Material F} {p:Assign X}
  {g:(letters F).Guard} {u:(letters F).Expr (port F a)} {m:Mold F v a}
  (h:(p.mold v g u).Same m):m.invoice=λw =>
   Db.fare (F.reader.table w) v (Slab.play X (p.panel v (g ∪ {⟨_,eye F a,0,u⟩}))) -
   Db.fare (F.reader.table w) v (Slab.play X (p.panel v g)):=by
 funext w
 let j:=(F.reader.blanket w).toInvariant
 exact congrArg₂ (· - ·) (((p.qXb v g u).trans h.lock).cost j).symm (h.block.cost j).symm
private lemma zx8 {x:Bed z} {p:Firing x} {g:Guard (abc z)} {u:Expr (socket a)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)} {G:∀ t,(letters (F t)).Guard} {U:∀ t,(letters (F t)).Expr (port (F t) (A t))} {M:∀ t,Mold (F t) (V0 t) (A t)}
  (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hp:Val C p P) (hg:Val C g G) (hu:Val C u U) (hm:Val C m M):
  (Y2 p v g u).Same m->m.invoice =
   (p.panel v (g ⊔ {see (seeAll a) 0 u})).play.reader - (p.panel v g).play.reader:=by
 have e:Val C (g ⊔ {see (seeAll a) 0 u}) (a:=λt=>(letters (F t)).Guard)
   (λt=>G t ∪ {⟨_,eye (F t) (A t),0,U t⟩}):=by
  exact(K1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (u0 z hF)))) hg) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (u0 z hF)))) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (u0 z hF)) (K1 (Y1 (Y1 W1 hF) ha) rfl vT)) (K1 (Y1 (Y1 W1 hF) ha) rfl vT)) C2) hu) rfl vT)) rfl vT)) rfl vT)
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hp) hv) hg) hu) rfl vT)) hm));(apply eqV;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) hm) rfl vT);exact znk (znF hF hv hx hp e) (znF hF hv hx hp hg))));intro t h)
 exact paid (p:=P t) (g:=G t) (u:=U t) h
private lemma zx9 {x:Bed z} {p:Firing x} {g:Guard (abc z)} {u:Expr (socket a)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Material (F t)} {P:∀ t,Assign (X t)}
  (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hp:Val C p P):
  (Y2 p v g u).Same m->m.invoice =
   (p.panel v (g ⊔ {see (seeAll a) 0 u})).play.reader - (p.panel v g).play.reader:=by
 let Z:=(GB (GB (fgG z C g hF) u (Q2 (Y1 (Y1 W1 (u0 z (KF hF))) (KF (Depicts.zAC (a:=a) hF ha))))) m (Q2 (Y1 (Y1 (Y1 W1 (KF (KF hF))) (KF (KF hv))) (KF (KF ha)))))
 exact zx8 (z:=z) (v:=v) (a:=a) (x:=x) (p:=p) (g:=g) (u:=u) (m:=m) (C:=Z) (KF (KF (KF hF))) (KF (KF (KF hv))) (KF (KF (KF ha))) (KF (KF (KF hx))) (KF (KF (KF hp))) C3 L2 UF
private lemma zx7 {x:Bed z} {p:Firing x} {g:Guard (abc z)} {u:Expr (socket a)}:
  (Y2 p v g u).Same m->m.invoice =
   (p.panel v (g ⊔ {see (seeAll a) 0 u})).play.reader - (p.panel v g).play.reader:=by
 let Z:=(GB (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 W1 C3))) p (Q2 (Y1 (Y1 W1 qh3) UF)))
 exact zx9 (z:=z) (v:=v) (a:=a) (x:=x) (p:=p) (g:=g) (u:=u) (m:=m) (C:=Z)  qh4 qh3 C3 L2 UF
lemma Depicts.reads {E:Plan a} (h:Depicts ω m E):
  Reads z ω m.invoice (Lab.length ω v E):=by
 classical
 obtain ⟨x,p,d,t⟩:=h
 let g:=E.g ⊔ {see (seeAll a) 0 E.x}
 have hg:(stock z).Ok g:=E.QG
 have e:m.invoice=(p.panel v g).reader - (p.panel v E.g).reader:=by
  unfold Plan.shoot at t
  rw [Song.reader,Song.reader,sub_sub_sub_cancel_right]
  exact zx7 t
 rw [e,Lab.GO,show E.lockup=g from rfl,
  d.IF hg (by simp [g,Plan.i8]),d.IF E.ok le_sup_left]
 exact((p.n3 _ d.ok.1 hg).reads _).sub ((p.n3 _ d.ok.1 E.ok).reads _)
abbrev Slice(ω:Oracle.Eye) (v:Mode z):=Lab.single ω v
def Shows (m:Scene v a) (U:(Slice ω v).model.Zone a) :=
 ∃ E,Depicts ω m E/\(Slice ω v).zone E=U
lemma Depicts.shows {E} (h:Depicts ω m E):
  Shows m ((Slice ω v).zone E) :=
 ⟨_,h,rfl⟩
namespace Shows
variable{U W:(Slice ω v).model.Zone a}
lemma reads (h:Shows m U):Reads z ω m.invoice U.dim:=by
 obtain⟨_,d,rfl⟩:=h;exact d.reads
lemma dim_eq (h:Shows m U) (k:Shows m W):U.dim=W.dim :=
 h.reads.score_eq.symm.trans k.reads.score_eq
lemma same (h:Shows m U) {n} (s:m.Same n):Shows n U :=
 let ⟨_,d,e⟩:=h;⟨_,d.same s,e⟩
lemma image (h:Shows m U) (f:z.sig.Arr a b):
  Shows (m.map f) (U.image f):=by
 obtain⟨_,d,rfl⟩:=h;exact⟨_,d.map f,Lab.J9 ..⟩
lemma ker (h:Shows m U) (f:z.sig.Arr a b):
  Shows (m.ker f) (U.ker f):=by
 obtain⟨_,d,rfl⟩:=h;exact⟨_,d.ker f,Lab.ER ..⟩
lemma prod {n:Scene v b} {V:(Slice ω v).model.Zone b} (h:Shows m U) (k:Shows n V):
  Shows (m.pair n) (U.prod V):=by
 obtain ⟨_,d,rfl⟩:=h;obtain ⟨_,e,rfl⟩:=k
 exact⟨_,d.pair e,Lab.zone_pair ..⟩
lemma sup {n} (h:Shows m U) (k:Shows n W):
  Shows ((m.pair n).map (add a)) (U⊔W) :=
 (h.prod k).image _
private lemma Mt (h:Shows m U) (k:Shows m W):U<=W:=by
 rw[← HX.Zone.leak_eq_zero,HX.Zone.leak_eq,(h.sup k).dim_eq (k.sup k),sup_idem,sub_self]
lemma eq (h:Shows m U) (k:Shows m W):U=W :=
 UJ (Mt h k) (Mt k h)
end EllipticRank.Forge.Shows
end
end OAI.NumberTheory
end
