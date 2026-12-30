import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P111
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P113
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P114
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.ad-> PB,HX.Hom-> WD,NSA.Pin21.ask-> AB,NSA.fixed-> ND,NSA.Legal-> LD
namespace OAI.NumberTheory
namespace RankCircuits.Square
section
open RankCircuits.NSA Pin21 NSA Growth HX Obj Dense
namespace Params
lemma Live.f5 {z:Params} {s} (hs:z.Live s):z.Extra s:=by
 have u:z.slotCap<z.bar:=z.gaps_d.2.lt_of_mod
  (Scale.le_def.mp ((show z.u.mid (z.u.mid z.basic)<z.u.mid z.basic from z.gaps_slotCap.2.2).trans
   (show z.u.mid z.basic<z.d from z.gaps_floorWide.2.2)).le) z.gaps.2.2.1.le
 have l:z.slotCap<=z.loft:=(z.gaps_slotCap.2.2.scale_le
  (zero_lt_one.trans z.gaps_floorWide.1)).trans
  (((Scale.mid_gap z.gaps_basic.1).2.scale_le z.basic.v_pos).trans
  (z.qTw.2.1.scale_le (zero_lt_one.trans z.qTw.1)))
 exact ⟨hs.2.2.trans l,hs.2.1.trans (u.le.trans (le_self_pow₀
  (z.gaps.2.1.le_one z.gaps.2.2.1) (by decide))),hs.1⟩
lemma Extra.ports {z:Params} {s} (hs:z.Extra s):s.mu+1<=z.ports:=by
 have d:=(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans hs.1
 change s.t*s.ell+1<=_
 nlinarith only[d,z.EB.1,KU (z.loft-1)]
end Params
variable{z:Plates true}{s t:Slot}{x y:(ND ℝ)}{m:Marquee z}{U:(z.V 1).Sub}
namespace Marquee
include m in
lemma g7 (hs:z.Extra s):z.Width s.mu :=
 m.stage.LI s.mu_pos.le ((YZ XZ).trans hs.ports)
include m in
lemma session (hs:z.Extra s):z.Pass s.mu z.ports 1 :=
 (m.g7 hs).pass m.stage (by (apply W5;linarith only[HB.ell_pos s.I,(Settings.on_r z.toSettings).right,(Params.gaps_d z.toParams).right,Params.Extra.ports hs,Slot.ell_lt s]))
end Marquee
namespace Plates
variable(z:Plates true)
def jA(i:z.Ports):=z.vx 1 z.ports (z.yK (hval i))
def voice (s:Slot) (f:(WD (z.V z.ports) (z.X s))) (i:z.Ports) :=
 (z.vx s.mu z.ports 1).comp (f.comp (z.jA i))
lemma pE:LD z.jA:=by
 have v:LD (@hval z.ports):=T4 λI _ h=>M1 _ _ _
  (X1 _ _ (X1 _ _
   (C4 Transfer.Prog.empty I) (C4 z.ports I)) h)
 refine T4 λI _ a => ?_
 have d:=(z.legal_vx.map (C4 1 I)).app (C4 (z.ports:ND ℝ) I)
 exact d.app (z.SF.map
  (G2 (λx y:ℕ=>x^y) (C4 (base z.n) I) (v.map a)))
lemma legal_voice:LD z.voice:=by
 refine T4 λ _ _ a=>A4 λ _ t _ b=>A4 λI r _ c => ?_
 have s:=(a.reindex t).reindex r
 have x:=C4 (z.V 1) I
 have y:=C4 (z.V z.ports) I
 have q:=z.legal_X.map s
 have u:=G2 (λx y:ℝ=>x*y) (U2 Stamp.t s)
  (U2 Band.ell (U2 Stamp.toBand s))
 have v:=((z.legal_vx.map u).app (C4 (z.ports:ND ℝ) I)).app (C4 (1:z.mat) I)
 have d:=((((Hom.legal_comp.map x).app y).app q).app (b.reindex r)).app (z.pE.map c)
 exact((((Hom.legal_comp.map x).app q).app y).app v).app d
end Plates
namespace Marquee
variable[Pages z]
lemma listen (hs:z.Extra s) (f)
  (cue:∀ i,m.Cue U (z.voice s f i)):
  f.image (m.reach U z.ports) <= m.reach U s.mu:=by
 have le:LD (λi:z.Ports=>(z.jA i).image U) :=
  T4 λI _ h=>(((Hom.legal_image.map (C4 (z.V 1) I)).app
   (C4 (z.V z.ports) I)).app (z.pE.map h)).app (C4 U I)
 rw [← m.DV U m.stage]
 change f.image ((Hom.copi z.jA).image (Sub.pi λ _:z.Ports=>U))<=_
 rw [
  Hom.image_copi_pi (U:=λ _:z.Ports=>U) (T4 λ _ _ _=>C4 (z.V 1) _) z.pE
   (T4 λ _ _ _=>C4 U _),Hom.image_join f le]
 refine Sub.join_le (λi => ?_) (T4 λI _ h =>
  (((Hom.legal_image.map (C4 (z.V z.ports) I)).app
   (C4 (z.X s) I)).app (C4 f I)).app (le.map h))
 rw [← J5,G6];intro a ha
 apply (m.qxN U (m.session hs) _).mp
 rw[← Hom.comp_apply];exact(cue i).play (Hom.mem_image_of_mem (z.voice ..) ha)
def y6 (m:Marquee z) (U:(z.V 1).Sub) (s:Slot) :=
 (z.ev s z.ports).image (m.reach U z.ports)<=m.reach U s.mu
lemma qSL (h:m.Full U) (hs:z.Live s) (A)
  (cue:∀ i,m.Cue U (z.voice s ((z.br s A).comp (z.ev s z.ports)) i)):
  (z.br s A).image (m.reach U s.mu) <= m.reach U s.mu:=by
 refine le_trans ?_ (listen hs.f5 _ cue)
 have p:=m.session hs.f5
 apply le_trans _ (Hom.image_mono _ (h.vx p))
 rw [J5,← J5 (f:=z.vx ..),z.ev_vx hs p,z.ev_self hs,
  z.ver_one hs]
 rw[Hom.comp_id,← J5,Hom.comp_id]
variable[PlusPage z]
lemma y6.low (heard:m.y6 U s) (h:m.Full U) (hs:z.Extra s)
  (wx:z.Width x) (e:x<=z.ports):
  (z.ev s x).image (m.reach U x) <= m.reach U s.mu:=by
 have p:=wx.pass m.stage (by (apply W5;linarith only [e,(Settings.on_r z.toSettings).right,(Settings.on_u z.toSettings).right]))
 rw [← z.plus_ev_one hs p,J5]
 exact(Hom.image_mono _ (h.vx p)).trans heard
omit [PlusPage z] in
lemma y6.shift (heard:m.y6 U s) (h:m.Full U) (hs:z.Live s):
  (z.ver s (z.natMat (z.I5 1))).image (m.reach U s.mu) <= m.reach U s.mu:=by
 have p:=z.VG XZ hs.mu m.stage (by (apply W5;linarith only [(Settings.on_r z.toSettings).right,(Params.gaps_d z.toParams).right,Params.Extra.ports (Params.Live.f5 hs)]))
 apply le_trans _ heard
 apply le_trans _ (Hom.image_mono _ (h.vx p))
 rw[← J5,z.ev_vx hs p,z.ev_self hs,Hom.comp_id]
def noise (m:Marquee z) (U:(z.V 1).Sub) (s:Slot) (x:(ND ℝ)) :=
 ((z.ev s x).image (m.reach U x)).leak (m.reach U s.mu)
lemma y6.step (heard:m.y6 U s) (h:m.Full U) (hs:z.Live s) (wx:z.Width x):
   m.noise U s (x+1) <= m.noise U s x:=by
 have w1:=z.toParams.M7
 have ws:=wx.denseAdd w1
 let f:=z.ver s (z.natMat (z.I5 1))
 let W:=m.reach U s.mu
 let S:=(z.ev s x).image (m.reach U x)
 change ((z.ev s _).image _).leak W<=S.leak W
 refine le_trans (Sub.leak_mono_left (V:=f.image S⊔W) ?_ _) ?_
 · rw [← h.splice w1 wx ws (dek (GV _ _)), <- J5,G6]
   intro a ha
   obtain ⟨hl,hr⟩:=Sub.mem_prod.mp ha
   rw [Plates.linkUp,Hom.comp_apply,Hom.copair_apply,Hom.apply_add,
    <- Hom.comp_apply,z.plus_ev_one hs.f5 (w1.pass ws (by (apply W5;linarith only [wx.left,(Settings.on_r z.toSettings).right,z.gaps.right.left]))),
    <- Hom.comp_apply,z.ev_vx hs (z.VG XZ wx ws (by (apply W5;linarith only [(Settings.on_r z.toSettings).right,z.gaps.right.left]))),Hom.comp_apply]
   have L:f.image S<=f.image S⊔W:=le_sup_left
   have R:W<=f.image S⊔W:=le_sup_right
   refine Sub.add_mem _ (R ?_) (L ?_)
   · exact heard.low h hs.f5 w1 ((JU s.mu_pos.le).trans hs.f5.ports) (Hom.mem_image_of_mem _ hl)
   · exact Hom.mem_image_of_mem _ (Hom.mem_image_of_mem _ hr)
 · rw [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero]
   exact(Sub.leak_anti_right _ (heard.shift h hs)).trans (f.leak_image_le S W)
lemma y6.ev (heard:m.y6 U s) (h:m.Full U) (hs:z.Live s) (wx:z.Width x):
  (z.ev s x).image (m.reach U x) <= m.reach U s.mu:=by
 obtain ⟨n,lo,hi⟩:∃ n:(ND ℕ),x<n/\(n:(ND ℝ))<=x+1:=by
  have hx:=wx.1
  revert hx;refine (AB (PB start x) _).use ?_;rintro ⟨_,x⟩ hx
  exact ⟨⌊x⌋₊+1,by push_cast;exact Nat.lt_floor_add_one x,
    by push_cast;exact CZ (Nat.floor_le hx) AY⟩
 have wn:=(wx.denseAdd z.toParams.M7).LI (U5 _) hi
 have p:=wx.pass (y:=n) wn (W5 lo.le)
 rw [← z.plus_ev_one hs.f5 p,J5]
 apply le_trans (Hom.image_mono _ (h.vx p))
 apply Sub.leak_eq_zero.mp
 apply UJ _ (Sub.leak_nonneg _ _)
 change m.noise U s n<=0
 have b:m.noise U s 0=0 :=
  Sub.leak_eq_zero.mpr (heard.low h hs.f5 z.toParams.width_zero (U5 z.ports))
 have l:LD λi:(ND ℕ) => -m.noise U s i:=by
  refine T4 λI _ h => ?_
  have x:=U2 (Nat.cast:ℕ->ℝ) h
  have y:=C4 (z.X s) I
  have p:=(m.legal_reach.map (C4 U I)).app x
  have q:=(z.legal_ev.map (C4 s I)).app x
  have u:=(((Hom.legal_image.map (z.legal_V.map x)).app y).app q).app p
  exact Scale.legal_neg.map (((Sub.legal_leak.map y).app u).app (C4 (m.reach U s.mu) I))
 have np:0<n:=by
  have np:(0:(ND ℝ))<n:=by (linarith only [wx.left,lo])
  exact (hnatCast_lt (α:=ℝ)).mp (by simpa using np)
 obtain ⟨i,g,k⟩:=l.nat_step (n:=n) np wn.S8
 have g':(i:(ND ℝ))<n:=hnatCast_lt.mpr g
 rw [G8,QW,hnatCast_zero,b] at k
 have u:=heard.step h hs (wn.LI (U5 i) g'.le)
 have v:=TZ (Scale.res_pos_or_zero wn.S8 wn.1)
  (sub_nonneg.mpr (neg_le_neg u))
 linarith only[v,k]
lemma y6.ver (heard:m.y6 U s) (h:m.Full U) (hs:z.Live s)
  {A} (ok:z.OK A) (cheap:z.d.Mod (z.ht A)):
  (z.ver s A).image (m.reach U s.mu) <= m.reach U s.mu:=by
 have p:z.Pass s.mu (s.mu+z.ht A) A :=
  ⟨hs.mu,hs.mu.denseAdd ⟨z.ht_nonneg _,cheap⟩,ok,W5 AY⟩
 have e:=z.ev_vx hs p
 rw [z.ev_self hs,Hom.comp_id] at e
 rw [← e,J5]
 exact(Hom.image_mono _ (h.vx p)).trans (heard.ev h hs p.right)
end Marquee
end
section
open RankCircuits.NSA.Pin21 NSA Growth HX Obj Dense
namespace Params
open Classical
variable(z:Params)
def Calm(x:(ND ℝ)) (A:z.mat):=z.OK A/\z.ht A<=x
abbrev Ribbon:=((Arr z.k.Gal (ND ℕ))).El
abbrev Reel:=Arr (ND ℕ) z.mat
namespace Ribbon
variable{z:Params}(f:z.Ribbon){x y:(ND ℝ)}
open FlightRep NSA.Transfer NSA.Tiny
private lemma qsI (A B:z.branch) (σ:z.k.Gal):(A*B) σ=A σ*B σ:=by
 obtain ⟨j,_,_,_,_,h,l,u,v,d⟩:=getB z A B
 obtain ⟨r,_,e⟩:=(NF.rep_Gal h).exists_rep σ
 have k:=h.reidx r
 have p:=l.reidx r
 have g:=NF.rep_Gal k
 have t:=NF.rep_mat k p p
 exact zf (ze (P8 g t (mulB k p (u.reidx r) (v.reidx r) z.finite.out (λi=>d (r i))) e)
  (NF.rep_mmul k p p p (P8 g t (u.reidx r) e) (P8 g t (v.reidx r) e)
   z.finite.out (λi=>d (r i)))) (λ _=>rfl)
private lemma denseAdd (A B:z.branch) (σ:z.k.Gal):(A+B) σ=A σ+B σ:=by
 obtain ⟨j,_,_,_,_,h,l,u,v,_⟩:=getB z A B
 obtain ⟨r,_,e⟩:=(NF.rep_Gal h).exists_rep σ
 have k:=h.reidx r
 have p:=l.reidx r
 have g:=NF.rep_Gal k
 have t:=NF.rep_mat k p p
 exact zf (ze (P8 g t (addB k p (u.reidx r) (v.reidx r)) e)
  (NF.rep_matrixAdd k p p (P8 g t (u.reidx r) e) (P8 g t (v.reidx r) e))) (λ _=>rfl)
def read(a:z.Reel):z.branch:=(by refine(im (PB (PB (PB (PB start z.k) z.L) a) f) _).pick ?_;exact(λρ σ=>ρ.1.2 (ρ.2 σ)))
lemma JK (a:z.Reel) (σ:z.k.Gal):f.read a σ=a (f σ):=by
 refine (AB (PB (PB (PB (PB (PB start z.k) z.L) f) σ) a) _).use ?_
 intro;rfl
lemma legal_read:LD f.read:=by
 let F:Arr z.Reel z.branch:=by
  refine (im (PB (PB (PB start z.k) z.L) f) _).pick ?_
  exact λρ a σ=>a (ρ.2 σ)
 have h:f.read=ieval F:=by
  funext a
  refine (AB (PB (PB (PB (PB start z.k) z.L) f) a) _).use ?_
  intro;rfl
 rw [h]
 exact G4 F
def gate (j:(ND ℕ)):z.branch :=
 (by refine(im (PB (PB (PB (PB start z.k) z.L) f) j) _).pick ?_;exact(λρ σ=>if ρ.1.2 σ % 2^(ρ.2+1)<2^ρ.2 then 0 else 1))
private lemma Jz {r:NSA.ShelfModel.Stage} {K:NSA.ShelfModel.Sample->StationField}
  {L:NSA.ShelfModel.Sample->Type} {F:∀ i,((K i).K ≃ₐ[ℚ] (K i).K)->ℕ}
  {j:ND ℕ} {d:NSA.ShelfModel.Sample->ℕ}
  (h:Rep r z.k K) (l:Rep r z.L L) (hf:Rep r f F) (hj:Rep r j d):
  Rep r (f.gate j) (λi σ =>
   if F i σ % 2^(d i+1)<2^d i then (0:Matrix (L i) (L i) (K i).K) else 1):=by
 exact zr (zm (zm (zm (zm zk h) l) hf) hj)
lemma qEK (j) (A:z.branch):f.gate j*A=A*f.gate j:=by
 let c:=bA (PB (PB (PB (PB (PB start z.L) z.k) f) j) A) z.L z.finite.out
 obtain ⟨r,u,g⟩:=c.ok
 let L:NSA.ShelfModel.Sample->Type:=λi=>(u i).1.1.1.1.1.2
 let K:NSA.ShelfModel.Sample->StationField:=λi=>(u i).1.1.1.1.2
 let F:∀ i,((K i).K ≃ₐ[ℚ] (K i).K)->ℕ:=λi=>(u i).1.1.1.2
 let d:NSA.ShelfModel.Sample->ℕ:=λi=>(u i).1.1.2
 let X:∀ i,Row (K i) (L i):=λi=>(u i).1.2
 have h:Rep r z.k K:=g.1.1.1.2
 have l:Rep r z.L L:=g.1.1.1.1.2
 have hf:Rep r f F:=g.1.1.2
 have hj:Rep r j d:=g.1.2
 have v:Rep r A X:=g.2
 have w:Rep r (f.gate j) (λi σ =>
   if F i σ % 2^(d i+1)<2^d i then (0:Matrix (L i) (L i) (K i).K) else 1):=by
  exact f.Jz h l hf hj
 have m:∀ i,Finite (L i):=λi=>(u i).2
 refine zf (ze (mulB h l w v z.finite.out m) (mulB h l v w z.finite.out m)) ?_
 intro i
 letI := @Fintype.ofFinite _ (m i)
 funext σ
 dsimp only [Pi.mul_apply]
 split <;> simp
def Fit(k:(ND ℕ)):=Function.Injective f /\ ∀ σ,f σ<2^k
end Ribbon
def m6(x) (a:z.Reel):=∀ i,z.Calm x (a i)
def Beat(j:(ND ℕ)) (a:z.Reel):=∀ i,a (i % (2^j))=a i
def half₀ (j:(ND ℕ)) (a:z.Reel):z.Reel :=
 (by refine(im (PB (PB (PB (PB start z.L) z.k) a) j) _).pick ?_;exact(λρ i=>ρ.1.2 (i % 2^ρ.2)))
def half₁ (j:(ND ℕ)) (a:z.Reel):z.Reel :=
 (by refine(im (PB (PB (PB (PB start z.L) z.k) a) j) _).pick ?_;exact(λρ i=>ρ.1.2 (i % 2^ρ.2+2^ρ.2) + -ρ.1.2 (i % 2^ρ.2)))
private def Cr (B D:z.Reel) (C:z.mat):z.Reel :=
 (by refine (im (PB (PB (PB (PB (PB start z.L) z.k) B) D) C) _).pick ?_
     exact λρ r=>ρ.1.1.2 r+(if h:Finite ρ.1.1.1.1.2 then
      letI := @Fintype.ofFinite _ h
      ρ.2*ρ.1.2 r else 0))
open NSA.Tiny NSA.Transfer
private lemma qta {I K:Type} [Field K] (f:Finite I) (a b c:Matrix I I K):
 (b+(if h:Finite I then letI := @Fintype.ofFinite _ h;a*c else 0)) =
  (letI := @Fintype.ofFinite _ f;b+a*c):=by rw[dif_pos f]
private lemma qtb {j:NSA.ShelfModel.Stage} {L:NSA.ShelfModel.Sample->Type}
  {K:NSA.ShelfModel.Sample->StationField} {B D:z.Reel} {C:z.mat}
  {b d:∀ i,ℕ->Matrix (L i) (L i) (K i).K}
  {a:∀ i,Matrix (L i) (L i) (K i).K}
  (hl:Rep j z.L L) (hk:Rep j z.k K) (hb:Rep j B b) (hd:Rep j D d) (ha:Rep j C a):
  Rep j (z.Cr B D C) (λi x =>
   b i x+(if h:Finite (L i) then letI := @Fintype.ofFinite _ h;a i*d i x else 0)):=by
 exact zr (zm (zm (zm (zm (zm zk hl) hk) hb) hd) ha)
private lemma zN5 (B D C r):z.Cr B D C r=B r+C*D r:=by
 let c:=bA (PB (PB (PB (PB (PB (PB start z.L) z.k) B) D) C) r) z.L z.finite.out
 obtain ⟨j,u,g⟩:=c.ok
 let L:NSA.ShelfModel.Sample->Type:=λi=>(u i).1.1.1.1.1.1.2
 let K:NSA.ShelfModel.Sample->StationField:=λi=>(u i).1.1.1.1.1.2
 let M:=λi=>Matrix (L i) (L i) (K i).K
 let b:∀ i,ℕ->M i:=λi=>(u i).1.1.1.1.2
 let d:∀ i,ℕ->M i:=λi=>(u i).1.1.1.2
 let a:∀ i,M i:=λi=>(u i).1.1.2
 let p:NSA.ShelfModel.Sample->ℕ:=λi=>(u i).1.2
 have hl:Rep j z.L L:=g.1.1.1.1.1.2
 have hk:Rep j z.k K:=g.1.1.1.1.2
 have hb:Rep j B b:=g.1.1.1.2
 have hd:Rep j D d:=g.1.1.2
 have ha:Rep j C a:=g.1.2
 have hp:Rep j r p:=g.2
 have hw:=z.qtb hl hk hb hd ha
 have hn:=rep_std j ℕ
 have hm:=NF.rep_mat hk hl hl
 refine zf (ze (P8 hn hm hw hp)
  (NF.rep_matrixAdd hk hl hl (P8 hn hm hb hp)
   (NF.rep_mmul hk hl hl hl ha (P8 hn hm hd hp) z.finite.out (λi=>(u i).2)))) ?_
 intro i
 exact qta (I:=L i) (K:=(K i).K) (u i).2 (a i) (b i (p i)) (d i (p i))
def wind (j:ND ℕ) (a:z.Reel) (i:ND ℕ):z.Reel :=
 z.Cr (z.half₀ j a) (z.half₁ j a) (z.natMat i)
lemma BY (j a i r):z.wind j a i r=z.half₀ j a r+z.natMat i*z.half₁ j a r :=
 z.zN5 ..
namespace Ribbon
variable{z:Params}(f:z.Ribbon){x y:(ND ℝ)}
lemma wind (j a i):
  f.read (z.wind j a i) =
   f.read (z.half₀ j a)+z.vert (z.natMat i)*f.read (z.half₁ j a):=by
 refine arr_ext (A:=z.k.Gal) (B:=z.mat) ?_;intro σ
 rw[denseAdd,qsI,z.vert_apply,JK,JK,JK,z.BY]
lemma qhR (j a i):z.Beat j (z.wind j a i):=by
 intro r
 rw [z.BY,z.BY]
 have u:z.half₀ j a (r % 2^j)=z.half₀ j a r/\z.half₁ j a (r % 2^j)=z.half₁ j a r:=by
  refine (AB (PB (PB (PB (PB (PB start z.L) z.k) j) a) r) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,L⟩,fld⟩,j⟩,a⟩,r⟩
  simp
 rw[u.1,u.2]
private lemma Ub {r:NSA.ShelfModel.Stage} {K:NSA.ShelfModel.Sample->StationField}
  {L:NSA.ShelfModel.Sample->Type} {F:∀ i,((K i).K ≃ₐ[ℚ] (K i).K)->ℕ}
  {a:z.Reel} {m:∀ i,ℕ->Matrix (L i) (L i) (K i).K}
  (h:Rep r z.k K) (l:Rep r z.L L) (hf:Rep r f F) (ha:Rep r a m):
  Rep r (f.read a) (λi σ=>m i (F i σ)):=by
 exact zr (zm (zm (zm (zm zk h) l) ha) hf)
set_option maxHeartbeats 36000 in
private lemma qsC {r:NSA.ShelfModel.Stage} {L:NSA.ShelfModel.Sample->Type}
  {K:NSA.ShelfModel.Sample->StationField} {j:ND ℕ} {a:z.Reel}
  {m:∀ i,ℕ->Matrix (L i) (L i) (K i).K} {d:NSA.ShelfModel.Sample->ℕ}
  (hl:Rep r z.L L) (hk:Rep r z.k K) (ha:Rep r a m) (hj:Rep r j d):
  Rep r (z.half₀ j a) (λi x=>m i (x % 2^d i)) ∧
  Rep r (z.half₁ j a) (λi x=>m i (x % 2^d i+2^d i) + -m i (x % 2^d i)):=by
 constructor <;> exact zr (zm (zm (zm (zm zk hl) hk) ha) hj)
private lemma qs3 {L K:Type} [Field K] [Fintype L] [DecidableEq L]
   (j i:ℕ) (a:ℕ->Matrix L L K) (h:a (i % 2^(j+1))=a i):
   a i=a (i % 2^j)+(if i % 2^(j+1)<2^j then 0 else (1:Matrix L L K)) *
    (a (i % 2^j+2^j) + -a (i % 2^j)):=by
 rw [← h]
 set p:=i % 2^(j+1)
 rw [← Nat.mod_mod_of_dvd i (show 2^j ∣ 2^(j+1) by simp [pow_succ])]
 have hp:p<2^j*2:=by rw [← pow_succ];exact Nat.mod_lt _ (by positivity)
 split
 · next t=>rw [zero_mul,add_zero,Nat.mod_eq_of_lt t]
 · next t =>
   have e:=Nat.mod_eq_sub_mod (le_of_not_gt t)
   rw [Nat.mod_eq_of_lt (show p - 2^j<2^j by omega)] at e
   rw[e,Nat.sub_add_cancel (by omega),FU];abel
set_option maxHeartbeats 49000 in
private lemma qs4 {r:NSA.ShelfModel.Stage} {K:NSA.ShelfModel.Sample->StationField}
  {L:NSA.ShelfModel.Sample->Type} {F:∀ i,((K i).K ≃ₐ[ℚ] (K i).K)->ℕ}
  {a:z.Reel} {m:∀ i,ℕ->Matrix (L i) (L i) (K i).K}
  {j:ND ℕ} {σ:z.k.Gal} {d:NSA.ShelfModel.Sample->ℕ} {e:∀ i,(K i).K ≃ₐ[ℚ] (K i).K}
  (h:z.Beat (j+1) a) (hk:Rep r z.k K) (hl:Rep r z.L L) (hf:Rep r f F) (ha:Rep r a m)
  (hj:Rep r j d) (he:Rep r σ e) (v:∀ i,Finite (L i)):
  f.read a σ=(f.read (z.half₀ j a)+f.gate j*f.read (z.half₁ j a)) σ:=by
 have hn:=rep_std r ℕ
 have hm:=NF.rep_mat hk hl hl
 have hg:=NF.rep_Gal hk
 have hi:=P8 hg hn hf he
 obtain ⟨p₀,p₁⟩:=qsC (z:=z) hl hk ha hj
 have s:=f.Ub hk hl hf ha
 have s₀:=f.Ub hk hl hf p₀
 have s₁:=f.Ub hk hl hf p₁
 have n:=f.Jz hk hl hf hj
 have t:=FlightRep.addB hk hl s₀ (FlightRep.mulB hk hl n s₁ z.finite.out v)
 have p:Rep r ((f σ) % 2^(j+1)) (λi=>F i (e i) % 2^(d i+1)) :=
  pmod hi (ppow (rep_std r (2:ℕ)) (pa hj (po r)))
 have q:=P8 hn hm ha p
 have eq:=(q.eq_iff (P8 hn hm ha hi)).mp (h (f σ))
 refine ((P8 hg hm s he).eq_iff (P8 hg hm t he)).mpr ?_
 exact eq.mono λi e' =>
  @qs3 (L i) (K i).K _ (@Fintype.ofFinite _ (v i))
   (Classical.typeDecidableEq _) (d i) (F i (e i)) (m i) e'
lemma split (j a) (h:z.Beat (j+1) a):
  f.read a=f.read (z.half₀ j a)+f.gate j*f.read (z.half₁ j a):=by
 refine arr_ext (A:=z.k.Gal) (B:=z.mat) ?_
 intro σ
 let c:=bA (PB (PB (PB (PB (PB (PB start z.L) z.k) f) j) a) σ) z.L z.finite.out
 obtain ⟨r,u,g⟩:=c.ok
 let L:NSA.ShelfModel.Sample->Type:=λi=>(u i).1.1.1.1.1.1.2
 let K:NSA.ShelfModel.Sample->StationField:=λi=>(u i).1.1.1.1.1.2
 let F:∀ i,((K i).K ≃ₐ[ℚ] (K i).K)->ℕ:=λi=>(u i).1.1.1.1.2
 let d:NSA.ShelfModel.Sample->ℕ:=λi=>(u i).1.1.1.2
 let m:∀ i,ℕ->Matrix (L i) (L i) (K i).K:=λi=>(u i).1.1.2
 let e:∀ i,(K i).K ≃ₐ[ℚ] (K i).K:=λi=>(u i).1.2
 have hk:Rep r z.k K:=g.1.1.1.1.2
 have hl:Rep r z.L L:=g.1.1.1.1.1.2
 have hf:Rep r f F:=g.1.1.1.2
 have hj:Rep r j d:=g.1.1.2
 have ha:Rep r a m:=g.1.2
 have he:Rep r σ e:=g.2
 exact f.qs4 (a:=a) (j:=j) (σ:=σ) (m:=m) (r:=r) (L:=L) (K:=K) (F:=F) (d:=d) (e:=e) h hk hl hf ha hj he (λi=>(u i).2)
lemma flat (a) (h:z.Beat 0 a):f.read a=z.vert (a 0):=by
 refine arr_ext (A:=z.k.Gal) (B:=z.mat) ?_
 intro σ
 have mod0 (i:ND ℕ):i % (2^(0:ND ℕ))=0:=by
  refine (AB (PB start i) _).use ?_
  rintro ⟨_,i⟩
  exact Nat.mod_one _
 rw [JK,z.vert_apply]
 simpa only[mod0] using(h (f σ)).symm
end Ribbon
variable{z:Params}{x y:(ND ℝ)}
open NSA.Transfer NSA.Lift in
private lemma qsD (a:z.branch) (y:ND ℝ):
  (∀ σ,NF.ht (a σ)<=y)↔NF.heightAll a<=y:=by
 obtain ⟨j,ak,aI,hk,hI⟩:=pair_rep_hy z.k z.L
 have hg:=NF.rep_Gal hk
 have hm:=NF.rep_mat hk hI hI
 obtain ⟨r,aA,hA⟩:=(TQ hg hm).exists_rep a
 obtain ⟨s,b,hb⟩:=(rep_std r.stage ℝ).exists_rep y
 have k:=(hk.reidx r).reidx s
 have l:=(hI.reidx r).reidx s
 have g:=(hg.reidx r).reidx s
 have w:=(hm.reidx r).reidx s
 have u:=hA.reidx s
 have v:=tr_all z.k.Gal _ (λσ=>NF.ht (a σ)<=y) (λi σ=>rowHt (aA (s i) σ)<=b i) g (by
  intro σ t d hd
  exact ple (NF.rep_ht (k.reidx t) (l.reidx t) (l.reidx t)
   (P8 (g.reidx t) (w.reidx t) (u.reidx t) hd)) (hb.reidx t))
 refine v.trans ((Filter.eventually_congr (Filter.Eventually.of_forall λi => ?_)).trans
  (ple (NF.rep_heightAll k l u) hb).symm)
 exact(ciSup_le_iff (Set.finite_range (λσ=>rowHt (aA (s i) σ))).bddAbove).symm
lemma Fa (a:z.branch):
  (∀ σ,z.Calm x (a σ))↔z.OkB a/\z.htB a<=x:=by
 have n:0<(z.n:ND ℝ):=z.on_n.1
 simp only [Calm,forall_and,OkB,ht,htB,UK n]
 exact and_congr Iff.rfl (qsD _ _)
lemma Ribbon.qEI (f:z.Ribbon) (j):
   z.OkB (f.gate j)/\z.htB (f.gate j)<=0:=by
 rw [← Fa]
 intro σ
 rcases (show f.gate j σ=0\/f.gate j σ=1 by (refine (AB (PB (PB (PB (PB (PB start z.L) z.k) f) j) σ) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,f⟩,j⟩,σ⟩);dsimp only;split <;> first | exact Or.inl rfl | exact Or.inr rfl) with h|h
 · rw [h];exact ⟨z.ok_zero,by simp⟩
 ·rw[h];exact⟨z.ok_one,by simp⟩
lemma Ribbon.dO (f:z.Ribbon) (j):z.CheapB (f.gate j):=by
 obtain ⟨o,h⟩:=f.qEI j
 exact z.d.mod_zero.of_between (z.priceB_nonneg _) ((z.priceB_le o).trans h)
lemma Ribbon.unpack {f:z.Ribbon} {k} (h:f.Fit k) (A) (o:z.OkB A):
   ∃ a,z.m6 (z.htB A) a/\z.Beat k a/\f.read a=A:=by
 have c:=(Fa A).mpr ⟨o,le_refl (z.htB A)⟩
 rcases h with ⟨inj,r⟩
 change ∀ ⦃i j⦄, f i=f j->i=j at inj
 let b:Arr (ND ℕ) z.k.Gal:=by
   refine (im (PB (PB start z.k) f) _).pick ?_
   exact λρ=>Function.invFun ρ.2
 have inv (σ:z.k.Gal):b (f σ)=σ:=by
   apply inj
   refine (AB (PB (PB (PB start z.k) f) σ) _).use ?_
   rintro ⟨⟨⟨_,K⟩,f⟩,σ⟩
   exact Function.invFun_eq ⟨σ,rfl⟩
 let p:Arr (ND ℕ) (ND ℕ):=by
   refine (im (PB start k) _).pick ?_
   exact λρ (i:ℕ)=>i % 2^ρ.2
 have ep (i:ND ℕ):p i=i % 2^k:=by
   refine (AB (PB (PB start k) i) _).use ?_
   intro;rfl
 refine ⟨icomp A (icomp b p),?_,?_,?_⟩
 · intro i;rw [icomp_apply];exact c _
 · intro i
   have l:(i % 2^k) % 2^k=i % 2^k:=by
    refine (AB (PB (PB start k) i) _).use ?_
    intro;exact Nat.mod_mod ..
   simp only [icomp_apply,ep,l]
 · refine arr_ext (A:=z.k.Gal) (B:=z.mat) ?_
   intro σ
   have m:f σ % 2^k=f σ:=by
    have h:=r σ
    generalize f σ=i at h ⊢
    revert h
    refine (AB (PB (PB start k) i) _).use ?_
    intro;exact Nat.mod_eq_of_lt
   rw[JK,icomp_apply,icomp_apply,ep,m,inv]
lemma m6.cheap (f:z.Ribbon) {a} (h:z.m6 x a) (m:z.d.Mod x):
  z.CheapB (f.read a):=by
 obtain ⟨o,r⟩:=(Fa (f.read a) (x:=x)).mp (by intro σ;rw [Ribbon.JK];exact h _)
 exact m.of_between (z.priceB_nonneg _) ((z.priceB_le o).trans r)
lemma m6.fst {a} (h:z.m6 x a) (j):z.m6 x (z.half₀ j a):=by
 intro i
 have e:z.half₀ j a i=a (i % 2^j):=by
  refine (AB (PB (PB (PB (PB (PB start z.L) z.k) a) j) i) _).use ?_
  intro;rfl
 rw[e];exact h _
lemma m6.diff {a} (h:z.m6 x a) (j):
  z.m6 (x+1/z.n) (z.half₁ j a):=by
 intro i
 let r:=i % 2^j
 let l:=r+2^j
 have e:z.half₁ j a i=a l + -(a r):=by
  refine (AB (PB (PB (PB (PB (PB start z.L) z.k) j) i) a) _).use ?_
  intro;rfl
 rw [e]
 refine ⟨(h l).1.add (h r).1.neg,(z.ht_add ..).trans ?_⟩
 rw [z.ht_neg]
 exact CZ (deG (h l).2 (h r).2) AY
lemma m6.wind {a} (h:z.m6 x a) (j i)
  (l:x+z.logSize i+1/z.n+1/z.n<=y):
  z.m6 y (z.wind j a i):=by
 intro r
 rw [z.BY]
 refine ⟨(h.fst j r).1.add ((z.ok_natMat i).mul (h.diff j r).1), ?_⟩
 apply (z.ht_add ..).trans
 have g:=(z.ht_mul ..).trans (CZ (z.ht_natMat i) (h.diff j r).2)
 have u:0<=z.logSize i:=(z.ht_nonneg _).trans (z.ht_natMat i)
 have v:(0:ND ℝ)<=1/z.n:=one_div_nonneg.mpr (U5 _)
 rw [← max_add_add_right]
 exact deG (by linarith only[(h.fst j r).2,l,u,v]) (by linarith only[g,l])
end Params
end
section
open RankCircuits.NSA Pin21 NSA Growth HX Obj Dense
namespace Marquee
variable{z:Plates true}{s t:Slot}{x y:(ND ℝ)}{m:Marquee z}{U:(z.V 1).Sub}[Pages z]
include m in
lemma zuh (hs:z.Live s) (n:(ND ℕ)) (mn:z.G.Mod n):
  z.br s (z.vert (z.natMat n))=Hom.scalar _ (Runner.num n mn):=by
 have p:=z.BK hs.mu hs.mu (i:=n) (by (apply AlmostLE.balance (AlmostEq.le (Params.VU z.toParams mn));linarith only []))
 have e:=z.ev_vx hs p
 rw [z.ev_self hs,Hom.comp_id,Hom.id_comp] at e
 change z.ver .. = _
 rw [← e]
 apply Hom.ext;intro a
 apply m.qxL
 rw [m.XF p, <- smul_el,Dense.map_smul,← wheel_nat]
 rw[show(n:(ND ℤ))=(Runner.num n mn:(ND ℤ)) from rfl,m.paddle.wheel.small,smul_el]
include m in
lemma ze9 {k} (mk:z.G.Mod (Polar.samples k)) (f:z.Ribbon)
   (hs:z.Live s) (j a) (beat:z.Beat (j+1) a)
   (gate:(z.br s (f.gate j)).image (m.reach U s.mu) <= m.reach U s.mu)
   (calm:z.m6 x a) (mx:z.d.Mod x):
   Polar.Fork mk (m.reach U s.mu) (z.br s (f.read a))
    (λi=>z.br s (f.read (z.wind j a (hval i)))):=by
 have g:=f.dO j
 have l:=(calm.fst j).cheap f mx
 have r:=(calm.diff j).cheap f (mx.add
   ((z.NI.shrink (Scale.le_def.mp (z.US.trans z.sharp_ge))).divTiny z.d.mod_one).grow)
 refine ⟨z.br s (f.read (z.half₀ j a)),z.br s (f.read (z.half₁ j a)),_,gate,?_,?_⟩
 · rw [f.split j a beat,z.br_add hs l (g.mul r),z.br_mul hs g r]
 intro i
 dsimp only;rw [f.wind]
 have n:=Runner.mod_val i mk
 have v:z.CheapB (z.vert (z.natMat (hval i))) :=
   (z.cheapB_vert _).mpr (by
    have t:=z.VU n
    unfold AlmostEq at t
    rw [sub_zero] at t
    exact (t.shrink (Scale.le_def.mp (z.US.trans z.sharp_ge))).grow.boundedBy
     (z.price_nonneg _) (z.price_natMat _))
 constructor
 · rw [z.br_add hs l (v.mul r),z.br_mul hs v r,m.zuh hs _ n]
   rfl
 ·rw[← z.br_mul hs g (l.add (v.mul r)),← z.br_mul hs (l.add (v.mul r)) g,f.qEK]
def toll(x:(ND ℝ)) (k j:(ND ℕ)):=x+((k:(ND ℝ)) - j)*((k:(ND ℝ))+1)⁻¹
omit [Pages z] in
lemma zI0 (mx:z.d.Mod x) {k j:(ND ℕ)} (e:j<=k):z.d.Mod (toll x k j):=by
 have:(j:(ND ℝ))<=k:=hnatCast_le.mpr e
 have p:0<=(k:ND ℝ) - j:=sub_nonneg.mpr this
 have q:0<(k:ND ℝ)+1:=add_pos_of_nonneg_of_pos (U5 _) one_pos
 exact mx.add (z.d.mod_one.of_between (TZ p (inv_pos.mpr q).le)
  ((mul_inv_le_iff₀ q).mpr (by linarith only[U5 j])))
omit [Pages z] in
lemma zI4 {i k:(ND ℕ)} (mi:z.G.Mod i) (mk:z.G.Mod k) (x j):
  toll x k (j+1)+z.logSize i+1/z.n+1/z.n<=toll x k j:=by
 have b:z.logSize i+1/z.n+1/z.n<=((k:(ND ℝ))+1)⁻¹:=by
  have t:=z.VU mi
  unfold AlmostEq at t
  rw [sub_zero] at t
  have e:=z.NI.divTiny z.sharp.mod_one
  have p:=add_pos_of_nonneg_of_pos (U5 k) (show (0:ND ℝ)<1 from one_pos)
  rw [← mul_le_mul_iff_left₀ p,inv_mul_cancel₀ p.ne']
  exact (((t.add e).add e).mul_bounded ((mk.add z.G.mod_one).mono z.sharp_ge)).tinyLE
 unfold toll;rw [G8,QW]
 linarith only[b]
open Classical in
private def qsM (L:Type) (K:StationField) (j:ℕ)
  (b:ℕ->Matrix L L K.K) (i r:ℕ):Matrix L L K.K :=
 b (r % 2^j)+(if h:Finite L then
  letI := @Fintype.ofFinite _ h
  ((i:K.K)•(1:Matrix L L K.K))*(b (r % 2^j+2^j) + -b (r % 2^j))
  else 0)
open Classical in
set_option maxHeartbeats 130000 in
private lemma qsL (z:Params) (k:ND ℕ):
  ∃ next:((Arr (ND ℕ) ((Arr z.Reel ((Arr (HFin k) z.Reel)))))),
   ∀ j b i,next j b i=z.wind j b (hval i):=by
 let N:Arr (ND ℕ) (Arr z.Reel (Arr (HFin k) z.Reel)):=by
  refine (im (PB (PB (PB start z.L) z.k) k) _).pick ?_
  exact λρ j b i=>qsM ρ.1.1.2 ρ.1.2 j b i.val
 refine ⟨N,λj b i => ?_⟩
 refine (AB (PB (PB (PB (PB (PB (PB start z.L) z.k) k) j) b) i) _).use ?_
 intro;rfl
set_option maxHeartbeats 190000 in
private lemma qsN (z:Params) (k:ND ℕ) (A:z.branch):
  LD (λj b=>z.Beat j b/\z.m6 (toll (z.htB A) k j) b):=by
 let P:Arr (ND ℕ) (Arr z.Reel (IPred (ND ℕ))):=by
  refine (im (PB (PB (PB (PB (PB start z.L) z.k) z.n) k) (z.htB A)) _).pick ?_
  exact λρ (j:ℕ) b (i:ℕ) =>
   b (i % 2^j)=b i/\Integral (b i)/\rowHt (b i)/ρ.1.1.2 ≤
    ρ.2+((ρ.1.2:ℝ) - j)*((ρ.1.2:ℝ)+1)⁻¹
 have h (j) (b:z.Reel) (i:ND ℕ):
   b (i % 2^j)=b i/\z.Calm (toll (z.htB A) k j) (b i)↔i∈P j b:=by
  refine (AB (PB (PB (PB (PB (PB (PB (PB (PB start z.L) z.k) z.n) k) (z.htB A)) j) i) b) _).use ?_
  intro;rfl
 have e:(λj b=>z.Beat j b/\z.m6 (toll (z.htB A) k j) b) =
   (λj b=>iAll (P j b)):=by
  funext j b
  exact propext (forall_and.symm.trans ((forall_congr' (h j b)).trans (iAll_iff _).symm))
 rw [e]
 refine T4 λ _ _ h=>A4 λI t _ u => ?_
 have v:=(((legal_ieval.map (C4 z.Reel I)).app (C4 (IPred (ND ℕ)) I)).app
  ((G4 P).map (h.reindex t))).app u
 exact Transfer.Prog.plot_readProp _ _
  (X1 _ _ (X1 _ _
   (C4 Transfer.Prog.empty I) (C4 (ND ℕ) I)) v)
variable[PlusPage z]
variable {f:z.Ribbon} {k:(ND ℕ)} (r:Polar.Ready z.G k) (fit:f.Fit k)
 (hs:z.Live s) (h:m.Full U) (heard:m.y6 U s)
 (preserve:∀ j<k,(z.br s (f.gate j)).image (m.reach U s.mu)<=m.reach U s.mu)
include r fit hs h heard preserve
set_option maxHeartbeats 280000 in
lemma zDn {A} (o:z.OkB A) (c:z.d.Mod (z.htB A)):
   (z.br s A).image (m.reach U s.mu) <= m.reach U s.mu:=by
 obtain ⟨a,calm,beat,eq⟩:=Params.Ribbon.unpack fit A o
 let ok j b:=z.Beat j b/\z.m6 (toll (z.htB A) k j) b
 obtain ⟨next,en⟩:=qsL z.toParams (Polar.samples k)
 have lok:LD ok:=qsN z.toParams k A
 have lop:LD (λb=>z.br s (f.read b)):=T4 λI _ h =>
   (z.legal_br.map (C4 s I)).app (f.legal_read.map h)
 have:Flat (z.X s):=m.flat hs.mu
 rw [← eq]
 refine Polar.stable r _ ok (λb=>z.br s (f.read b)) next ?_ ?_ a
   ⟨beat,by simpa [toll]⟩ lok lop
 · intro b p
   rw [f.flat b p.1]
   exact heard.ver h hs (p.2 0).1
    ((zI0 c (show (0:ND ℕ)<=k by
     refine (AB (PB start k) _).use ?_;rintro ⟨_,k⟩;exact Nat.zero_le _)).of_between
      (z.ht_nonneg _) (p.2 0).2)
 · intro j b e p
   simp only [en]
   refine ⟨λi=>⟨Params.Ribbon.qhR _ _ _,p.2.wind _ _
    (zI4 (Runner.mod_val i r.eX) r.mod _ _)⟩,
    ze9 r.eX f hs j b p.1 (preserve j e) p.2 (zI0 c (hnat_lt.mp e))⟩
lemma zDf {A} (cheap:z.CheapB A):
  (z.br s A).image (m.reach U s.mu) <= m.reach U s.mu:=by
 obtain ⟨b,b0,w,o,g,p⟩:=z.clearB A
 have bb:=z.ok_scalar w
 have mprice:z.d.Mod (z.priceB A+1/z.n) :=
  Scale.Mod.add cheap ((z.NI.shrink
   (Scale.le_def.mp (z.US.trans z.sharp_ge))).divTiny z.d.mod_one).grow
 have t:z.d.Mod (z.ht (z.scalar b)) :=
  mprice.of_between (z.ht_nonneg _) ((z.ht_scalar b).trans g)
 have c:z.Cheap (z.scalar b):=t.of_between (z.price_nonneg _) (z.price_le bb)
 have inj:=(z.ver_scalar_bijective hs c b0).1
 have carry:(z.ver s (z.scalar b)).image (m.reach U s.mu)=m.reach U s.mu:=by
  apply Sub.eq_of_le_of_dim_ge (heard.ver h hs bb t)
  rw [inj.dim_image]
 rw [← Sub.leak_eq_zero,← inj.leak_image,carry,← J5,
  <- z.br_smul hs c cheap,Sub.leak_eq_zero]
 exact zDn r fit hs h heard preserve o (mprice.of_between (z.htB_nonneg _) p)
end Marquee
end
open RankCircuits.NSA.Pin21 NSA Growth HX Obj Dense
namespace Bench
open Classical
abbrev Axis(n:(ND ℕ)):=HFin (n^2+1)
abbrev Row(n:(ND ℕ)):=(ProdObj (Axis n) ((ProdObj (Axis n) (Axis n))))
variable{n:(ND ℕ)}
def step(i:Axis n):=(hval i:(ND ℝ))/n
lemma round (hp:(0:(ND ℝ))<n) (x:(ND ℝ)) (hx:0<=x) (h:x<=n):
   (∃ i:Axis n,step i<=x/\x <= step i+(n:(ND ℝ))⁻¹) ∧
   ∃ i:Axis n,x <= step i/\step i<=x+(n:(ND ℝ))⁻¹:=by
 (revert hp hx h;refine (AB (PB (PB start n) x) _).use ?_;rintro ⟨⟨_,n⟩,x⟩ hp hx h)
 have hi:x*n<=(n:ℝ)^2:=by rw [sq];gcongr
 have lo:0<=x*n:=TZ hx hp.le
 constructor
 · have a:=Nat.floor_le lo
   refine ⟨⟨_,Nat.lt_succ_of_le ?_⟩,(UK hp).mpr a,?_⟩
   · exact_mod_cast a.trans hi
   rw [← one_div, <- add_div]
   exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le
 · refine ⟨⟨_,Nat.lt_succ_of_le (Nat.ceil_le.mpr ?_)⟩,
    (le_div_iff₀ hp).mpr (Nat.le_ceil _),(UK hp).mpr ?_⟩
   · push_cast;exact hi
   rw [AV,inv_mul_cancel₀ hp.ne']
   exact(Nat.ceil_lt_add_one lo).le
def shape (a b t:(ND ℝ)):Slot :=
 (by refine (im (PB (PB (PB start a) b) t) _).pick ?_
     exact λρ =>
      if h:0<ρ.1.1.2/\ρ.1.1.2<ρ.1.2/\ρ.1.2<=2*ρ.1.1.2/\0<ρ.2 then
       {a:=ρ.1.1.2,b:=ρ.1.2,pos:=h.1,lt:=h.2.1,t:=ρ.2,t_pos:=h.2.2.2,b_le:=h.2.2.1}
      else default)
def R8 (r:Row n) :=
 shape (step (ifst r)) (step (ifst (isnd r))) (step (isnd (isnd r)))
lemma qOp:LD (@R8 n):=by
 let F:Arr (Row n) (ND Stamp):=by
  refine (im (PB start n) _).pick ?_
  exact λρ r =>
   let a:ℝ:=r.1.val/(ρ.2:ℝ)
   let b:ℝ:=r.2.1.val/(ρ.2:ℝ)
   let t:ℝ:=r.2.2.val/(ρ.2:ℝ)
   if h:0<a/\a<b/\b<=2*a/\0<t then
    {a:=a,b:=b,pos:=h.1,lt:=h.2.1,t:=t,t_pos:=h.2.2.2,b_le:=h.2.2.1}
   else default
 have h: @R8 n=ieval F:=by
  funext i
  refine (AB (PB (PB start n) i) _).use ?_
  intro;rfl
 rw[h];exact G4 F
lemma zxu {a b t} (h:0<a/\a<b/\b<=2*a/\0<t):
  (shape a b t).a=a/\(shape a b t).b=b/\(shape a b t).t=t:=by
 (revert h;refine(AB (PB (PB (PB start a) b) t) _).use ?_;rintro⟨⟨⟨_,a⟩,b⟩,t⟩ h);push_cast at h;rw[dite_eq_left h];exact⟨rfl,rfl,rfl⟩
lemma log (s:Slot):s.ell=hlog s.b - hlog s.a:=by
 (refine(AB (PB start s) _).use ?_;rintro⟨_,s⟩);exact Real.log_div s.pos'.ne' s.pos.ne'
lemma inside (G:Scale) (g:(Much G.v 1 ((n:(ND ℝ))))) {s:Slot} (hs:s.Mod G)
  (w:G.res s.mu≠0):
  ∃ r:Row n,R8 r <= s/\G.res (R8 r).mu=G.res s.mu:=by
 have hp:(0:ND ℝ)<n:=lt_of_le_of_ne (U5 _) g.nonzero.symm
 have mb:G.Mod s.b:=((show G.Mod 2 from Z5 _).mul hs.1).of_between
  s.b_pos.le s.b_le
 obtain ⟨i,ia,ib⟩:=(round hp s.a s.a_pos.le (by (exact (Much.lt_of_mod g hs.1 hp.le).le))).2
 obtain ⟨j,ja,jb⟩:=(round hp s.b s.b_pos.le (g.lt_of_mod mb hp.le).le).1
 obtain ⟨k,ka,kb⟩:=(round hp s.t s.t_pos.le (by (exact (Much.lt_of_mod g hs.2.2 hp.le).le))).1
 refine ⟨ipair i (ipair j k),?_⟩
 simp only [R8,ifst_ipair,isnd_ipair]
 let t:=shape (step i) (step j) (step k)
 change t <= s/\G.res t.mu=_
 have q:s.ell*s.a <= s.b - s.a:=by
  (refine (AB (PB start s) _).use ?_;rintro ⟨_,s⟩)
  change s.ell*s.a <= s.b - s.a
  rw [← le_div_iff₀ s.pos,sub_div,div_self s.pos.ne']
  exact Real.log_le_sub_one_of_pos (ddK s.pos' s.pos)
 have bm:G.Mod s.ell:=G.mod_one.of_between s.ell_pos.le s.ell_lt.le
 have mm:G.Mod s.mu:=hs.2.2.mul bm
 have nt (e:G.Tiny s.mu):False:=by
  apply w
  rw [← G.res_zero,Scale.res_eq_iff mm G.mod_zero]
  unfold AlmostEq;rw [sub_zero];exact e
 have mid:step i<step j:=by
  by_contra! h
  have c:G.Tiny (s.ell*s.a):=(g.invTiny.add g.invTiny).of_bound
   (TZ s.ell_pos.le s.a_pos.le) (by linarith only [q,ib,jb,h])
  have t:=c.mul_mod hs.2.1
  rw [AK,mul_inv_cancel₀ s.a_pos.ne',XU] at t
  exact nt (t.tiny_by hs.2.2)
 have tk:0<step k:=by
  by_contra! h
  exact nt ((g.invTiny.of_bound s.t_pos.le (by linarith only [h,kb])).mul_bounded bm)
 obtain ⟨ta,tb,tt⟩:t.a=step i/\t.b=step j/\t.t=step k:=zxu
  ⟨s.a_pos.trans_le ia,mid,ja.trans (s.b_le.trans (MX ia zero_le_two)),tk⟩
 have near {x y:ND ℝ} (l:x<=y) (u:y<=x+(n:ND ℝ)⁻¹):AlmostEq G.v y x :=
  g.invTiny.of_bound (sub_nonneg.mpr l) (by linarith only [u])
 have tsi:AlmostEq G.v s.t t.t:=by rw [tt];exact near ka kb
 have ell:(AlmostEq G.v s.ell t.ell):=by
  rw [log,log]
  have a:=qTA s.a_pos t.a_pos hs.2.1 (by rw [ta];exact (near ia ib).symm)
  have b:=qTA s.b_pos t.b_pos
   (hs.2.1.of_between (inv_pos.mpr s.b_pos).le (inv_anti₀ s.a_pos s.lt.le))
   (by rw [tb];exact near ja jb)
  exact b.congrSub a
 have me:AlmostEq G.v s.mu t.mu:=tsi.mul ell hs.2.2 bm
 rw [Slot.le_def,HB.subset]
 exact ⟨⟨⟨ia.trans ta.symm.le,tb.le.trans ja⟩,tt.le.trans ka⟩,
  ((Scale.res_eq_iff mm (me.grow mm)).mpr me).symm⟩
end Bench
lemma Params.Extra.inner {z:Params} {s t} (hs:z.Extra s) (e:t <= s):z.Extra t:=by
 rw [Slot.le_def,HB.subset] at e
 exact⟨e.2.trans hs.1,(inv_anti₀ s.a_pos e.1.1).trans hs.2.1,e.1.2.trans hs.2.2⟩
namespace Marquee
variable{z:Plates true}{s t:Slot}{x y:(ND ℝ)}{m:Marquee z}{U:(z.V 1).Sub}[Pages z][PlusPage z]
lemma qJR (h:m.Full U) (hs:z.Extra s)
   (e:t <= s) (eq:z.G.res t.mu=z.G.res s.mu) (ht:m.y6 U t):
   (z.res s t).Injective/\(z.res s t).image (m.reach U s.mu)=m.reach U t.mu:=by
 have g:=hs.inner e
 have surj:(z.res s t).Surjective:=by
   have id:=z.plus_res hs e (m.g7 g)
   rw [z.plus_ev_self g] at id
   intro _ y
   refine ⟨z.ev s t.mu y,?_⟩
   rw [← Hom.comp_apply,id,ddH]
 have inj:(z.res s t).Injective:=by
   rw [Hom.injective_iff_dim_le_rank,z.dim_V_mass (m.g7 hs), <- eq,
    <- z.dim_V_mass (m.g7 g)]
   exact Hom.surjective_iff_dim_le_rank.mp surj
 refine ⟨inj,Sub.eq_of_le_of_dim_ge ?_ ?_⟩
 · have a:=z.plus_res hs e (m.g7 hs)
   rw [z.plus_ev_self hs,Hom.comp_id] at a
   rw [a];exact ht.low h g (m.g7 hs) (by (linarith only [Params.Extra.ports hs]))
 ·rw[inj.dim_image,h.length (m.g7 g),h.length (m.g7 hs),eq]
def Tuned (m:Marquee z) (U:(z.V 1).Sub) (s:Slot) :=
 m.y6 U s/\(z.Live s -> ∀ A,z.CheapB A →
  (z.br s A).image (m.reach U s.mu)<=m.reach U s.mu)
lemma tune (h:m.Full U) (hs:z.Extra s)
   {n:(ND ℕ)} (g:(Much z.G.v 1 ((n:(ND ℝ)))))
   (tune:∀ r:Bench.Row n,z.Extra (Bench.R8 r)->m.Tuned U (Bench.R8 r)):
   m.Tuned U s:=by
 by_cases w:z.G.res s.mu=0
 · have e:m.reach U s.mu = ⊤ := by
    apply Sub.eq_of_le_of_dim_ge le_top
    rw [Sub.dim_top,z.dim_V_mass (m.g7 hs),w,mul_zero]
    exact Sub.dim_nonneg _
   constructor
   · unfold y6;rw [e];exact le_top
   · intro _ _ _;rw [e];exact le_top
 have mb:=z.gaps.2.2.2.1.mono z.toSettings.rG.le
 have tv:z.G.Mod s.t:=z.toParams.Nz.of_between s.t_pos.le
   (hs.1.trans (by nlinarith only [z.toParams.EB.1,KU (z.loft-1)]))
 have am:z.G.Mod s.a:=mb.of_between s.a_pos.le
   (s.lt.le.trans (hs.2.2.trans (z.gaps_d.2.lt_of_mod
    ((show z.d.Mod z.slotCap from Scale.le_def.mp
     ((show z.u.mid (z.u.mid z.basic)<z.u.mid z.basic from z.gaps_slotCap.2.2).trans
      (show z.u.mid z.basic<z.d from z.gaps_floorWide.2.2)).le)) z.gaps.2.2.1.le).le))
 obtain ⟨r,e,eq⟩:=Bench.inside z.G g
   ⟨am,(mb.pow 2).of_between (inv_pos.mpr s.a_pos).le hs.2.1,tv⟩ w
 have k:=tune r (hs.inner e)
 obtain ⟨inj,im⟩:=qJR h hs e eq k.1
 constructor
 · unfold y6
   rw [← Sub.leak_eq_zero,← inj.leak_image,im,← J5,z.plus_res hs e m.stage,
    Sub.leak_eq_zero]
   exact k.1
 · intro l A c
   rw [← Sub.leak_eq_zero,← inj.leak_image,← J5,z.res_br l e c,
    J5,im,Sub.leak_eq_zero]
   exact k.2 (l.mono e) A c
end RankCircuits.Square.Marquee
open RankCircuits.NSA Pin21
namespace RankCircuits.Square
open NSA Growth HX Obj Dense Classical
namespace Params
variable(z:Params)
abbrev dZ (k n:(ND ℕ)) :=
 (ProdObj ((ND (Fin 4))) ((ProdObj z.K6 ((ProdObj (HFin k) ((ProdObj (Bench.Row n) z.Ports)))))))
abbrev Guards(k n):=(ProdObj (z.dZ k n) z.Ports)
instance:Nonempty z.Ports:=by (refine(AB (PB start (loft z)) _).use ?_;rintro⟨_,cap0⟩);exact⟨⟨0,Nat.zero_lt_succ _⟩⟩
instance:Nonempty z.K6:=by (refine(AB (PB (PB start z.L) z.k) _).use ?_;rintro⟨⟨_,cap0⟩,cap1⟩);exact⟨(⟨0,Nat.zero_lt_succ _⟩,default)⟩
end OAI.NumberTheory.RankCircuits.Square.Params
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.ad-> PB,HX.Hom-> WD,NSA.Pin21.ask-> AB,NSA.fixed-> ND,NSA.Legal-> LD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RankCircuits.Square
open NSA Growth HX Obj Dense Classical
namespace Params
variable(z:Params)
instance bench_nonempty (n):Nonempty (Bench.Row n):=by
 (refine(AB (PB start n) _).use ?_;rintro⟨_,n⟩);exact⟨(⟨0,Nat.zero_lt_succ _⟩,⟨0,Nat.zero_lt_succ _⟩,⟨0,Nat.zero_lt_succ _⟩)⟩
end Params
namespace Marquee
variable{z:Plates true}{s t:Slot}{x y:(ND ℝ)}{m:Marquee z}{U:(z.V 1).Sub}
variable(m)(f:z.Ribbon)(k n:(ND ℕ))
structure Rig:Prop where
 pos:0<k
 dial:m.Dial k
 fit:f.Fit k
 big:(Much z.G.v 1 ((n:(ND ℝ))))
def Q8 (s:Slot) (tag:Hy (Fin 4)) (j:(ND ℕ)) :=
 if tag=std 3/\z.Live s then (z.br s (f.gate j)).comp (z.ev s z.ports)
 else z.ev s z.ports
private lemma qsz:LD f.gate:=by
 let F:Arr (ND ℕ) z.branch:=by
  refine (im (PB (PB (PB start z.k) z.L) f) _).pick ?_
  exact λρ (j:ℕ) σ=>if ρ.2 σ % 2^(j+1)<2^j then 0 else 1
 have h:f.gate=ieval F:=by
  funext j
  refine (AB (PB (PB (PB (PB start z.k) z.L) f) j) _).use ?_
  intro;rfl
 rw[h];exact G4 F
private lemma qsE (z:Params):LD z.Live:=by
 refine T4 λI _ h => ?_
 have p:=C4 z.slotCap I
 have b:=U2 Stamp.toBand h
 have a:=U2 (λy:ℝ=>y⁻¹) (U2 Band.a b)
 exact (legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y) (U2 Band.b b) p))).app
  ((legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y) a p))).app
   (legal_truth.map (G2 (λx y:ℝ=>x<=y) (U2 Stamp.t h) p)))
private lemma qsv (z:Params):LD z.Extra:=by
 refine T4 λI _ h => ?_
 have b:=U2 Stamp.toBand h
 have a:=U2 (λy:ℝ=>y⁻¹) (U2 Band.a b)
 exact (legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y)
   (U2 Stamp.t h) (C4 z.loft I)))).app
  ((legal_and.map (legal_truth.map (G2 (λx y:ℝ=>x<=y) a (C4 (z.bar^2) I)))).app
   (legal_truth.map (G2 (λx y:ℝ=>x<=y) (U2 Band.b b) (C4 z.slotCap I))))
private lemma Vb (j:Fin 4):LD (λx:Hy (Fin 4)=>x=std j) :=
 T4 λI _ h=>((legal_internal_eq.map (C4 (ND (Fin 4)) I)).app h).app (C4 (std j) I)
lemma qOf:LD (Q8 f):=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>A4 λI t _ c => ?_
 have s:=(a.reindex r).reindex t
 have y:=z.legal_X.map s
 have w:=C4 (z.V z.ports) I
 have v:=(z.legal_ev.map s).app (C4 (z.ports:ND ℝ) I)
 have l:=(z.legal_br.map s).app ((qsz f).map c)
 exact plot_ite ((legal_and.map ((Vb 3).map (b.reindex t))).app ((qsE z.toParams).map s))
  (((((Hom.legal_comp.map w).app y).app y).app l).app v) v
def pick (tag:Hy (Fin 4)) (pad:z.K6) (j:(ND ℕ)) (s:Slot) (i:z.Ports) :=
 if tag=std 0 then m.ad pad
 else if tag≠std 1/\z.Extra s then z.voice s (Q8 f s tag j) i
 else z.vx 1 z.ports (z.natMat (z.aF j))
def select (a:z.dZ k n) :=
 let b:=isnd a
 let c:=isnd b
 let d:=isnd c
 m.pick f (ifst a) (ifst b) (hval (ifst c)) (Bench.R8 (ifst d)) (isnd d)
lemma legal_pick:LD (m.pick f):=by
 refine T4 λ _ _ a=>A4 λ _ r _ b=>A4 λ _ t _ c =>
  A4 λ _ u _ d=>A4 λI v _ e => ?_
 have tag:=(((a.reindex r).reindex t).reindex u).reindex v
 have pad:=((b.reindex t).reindex u).reindex v
 have slot:=d.reindex v
 have j:=(c.reindex u).reindex v
 have src:=((qOf f).map slot).app tag
 have mid:=((z.legal_voice.map slot).app (src.app j)).app e
 have w:=(z.legal_vx.map (C4 (1:ND ℝ) I)).app (C4 (z.ports:ND ℝ) I)
 have p:=C4 (2:ND ℕ) I
 have q:=G2 (λx y:ℕ=>x^y) p j
 have t:=G2 (λx y:ℕ=>x % y) q (C4 (logUnit z.n) I)
 have tiny:=G2 (λx y:ℕ=>x^y) p t
 exact plot_ite ((Vb 0).map tag) (m.qNX.map pad)
  (plot_ite ((legal_and.map (legal_not.map ((Vb 1).map tag))).app ((qsv z.toParams).map slot))
   mid (w.app (z.SF.map tiny)))
lemma qQd:LD (m.select f k n):=by
 have v:LD (@hval k):=T4 λI _ h=>M1 _ _ _
  (X1 _ _ (X1 _ _
   (C4 Transfer.Prog.empty I) (C4 k I)) h)
 refine T4 λI _ h => ?_
 have b:=legal_isnd.map h
 have c:=legal_isnd.map b
 have d:=legal_isnd.map c
 exact (((((m.legal_pick f).map (legal_ifst.map h)).app (legal_ifst.map b)).app
  (v.map (legal_ifst.map c))).app (Bench.qOp.map (legal_ifst.map d))).app (legal_isnd.map d)
variable[Pages z]
def alarm(a:z.Guards k n):=m.peel (m.select f k n (ifst a)) (isnd a)
lemma legal_alarm:LD (m.alarm f k n):=by
 refine T4 λI _ h => ?_
 exact(m.qPI.map ((m.qQd f k n).map (legal_ifst.map h))).app (legal_isnd.map h)
structure Attuned (m:Marquee z) (U:(z.V 1).Sub):Prop where
 full:m.Full U
 level:z.height U.zone=0
 hear:∀ s,z.Extra s->m.Tuned U s
variable{m f k n}[PlusPage z]
lemma play (rig:m.Rig f k n) (level:z.height U.zone=0)
   (preserve:∀ a,(m.alarm f k n a).image U<=U):m.Attuned U:=by
 have cue (tag pad) (j:HFin k) (r:Bench.Row n) (i):
     m.Cue U (m.pick f tag pad (hval j) (Bench.R8 r) i):=by
   intro out
   simpa only [alarm,select,ifst_ipair,isnd_ipair] using preserve
     (ipair (ipair tag (ipair pad (ipair j (ipair r i)))) out)
 obtain ⟨j₀⟩:Nonempty (HFin k):=by
   have p:=rig.pos;(revert p;refine (AB (PB start k) _).use ?_;rintro ⟨_,k⟩ p);exact ⟨⟨0,p⟩⟩
 let p:z.K6:=Classical.ofNonempty
 let r₀:Bench.Row n:=Classical.ofNonempty
 let i₀:z.Ports:=Classical.ofNonempty
 have inj {i j:Fin 4} (h:i≠j):std i≠std j:=by
   exact (std_injective (α:=Fin 4)).ne h
 have h:m.Full U:=by
   apply m.full U rig.dial
   · intro j
     have c:=cue (std 1) p j r₀ i₀
     rwa [pick,BJ (inj (by decide)),BJ (λh=>h.1 rfl)] at c
   · intro pad
     have c:=cue (std 0) pad j₀ r₀ i₀
     rwa [pick,SJ rfl] at c
 refine ⟨h,level,λ _ hs=>tune h hs rig.big ?_⟩
 intro r hr
 have listenR:m.y6 U (Bench.R8 r):=by
   apply listen hr
   intro i
   have c:=cue (std 2) p j₀ r i
   rwa [pick,BJ (inj (by decide)),SJ ⟨inj (by decide),hr⟩,Q8,
     BJ (λh=>inj (by decide) h.1)] at c
 refine ⟨listenR,?_⟩
 intro l A cheap
 refine zDf rig.dial.test rig.fit l h listenR ?_ cheap
 intro j hj
 obtain ⟨i,rfl⟩:∃ i:HFin k,hval i=j:=by (revert hj;refine (AB (PB (PB start j) k) _).use ?_;rintro ⟨⟨_,j⟩,k⟩ hj);exact ⟨⟨j,hj⟩,rfl⟩
 apply qSL h l
 intro out
 have c:=cue (std 3) p i r out
 rwa [pick,BJ (inj (by decide)),SJ ⟨inj (by decide),hr⟩,Q8,
   SJ ⟨rfl,l⟩] at c
omit [PlusPage z] in
lemma Ap:z.mass (m.spread U).zone=U.dim :=
 HY Sub.dim (m.reach_one U)
omit [Pages z] [PlusPage z] in
lemma Full.strut (h:m.Full U) (A):
  (m.spread U).zone.image (m.grid.strut A)<=(m.spread U).zone:=by
 refine (m.hub.zone_byMap_image m.hub (m.grid.strut A) (m.spread U)).symm.trans_le ?_
 exact Sub.zone_le.mpr (h A)
lemma Attuned.radix (a:m.Attuned U):RadixSync m.grid m.W (m.spread U).zone where
 ht:=m.qHo U a.level
 track A:=by rw [← m.table];exact a.full.strut _
 dim_restrict wx:=by rw [Ap,WU];exact a.full.length wx
 ev hs:=(a.hear _ hs.f5).1.ev a.full hs
 ev_extra hs x0 x1:=by
  have w:=m.stage
  have e:=x1.trans ((YZ zero_le_two).trans z.toParams.EB.1)
  exact (a.hear _ hs).1.low a.full hs (w.LI x0 e) e
 br hs:=(a.hear _ hs.f5).2 hs _
 dim:=(Sub.dim_zone (m.spread U)).symm.trans ((m.quM U).trans
  (HY (z.G.res (m.W:ND ℝ) * ·) (Ap (m:=m) (U:=U)).symm))
 strut:=a.full.strut
end RankCircuits.Square.Marquee
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.ad-> PB,HX.Hom-> WD,NSA.Pin21.ask-> AB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
namespace RankCircuits.Square
section
open RankCircuits.NSA Pin21 NSA Growth HX Obj Dense
namespace Params
variable(z:Params)
def Y9(c:Quote):=(z.ports:(ND ℝ)) - c.s.mu
end Params
namespace Plates
variable(z:Plates true)[z.G.Small Quota]
abbrev Load (c:Quote) :=
 (HX.Obj.prod (((HX.Obj.prod ((z.V c.x).pow Quota) (z.V c.y)))) (z.V (z.Y9 c)))
abbrev PM(c:Quote):=z.linkUp c.s.mu (z.Y9 c) z.ports
abbrev vG(c:Quote) (f:z.Cart):=z.emitCols c.s c.x c.y f
lemma YD:LD Quote.s :=
 T4 λI _ h=>M1 _ _ _ (X1 _ _
  (C4 Transfer.Prog.empty I) h)
lemma OI:LD Quote.x :=
 T4 λI _ h=>M1 _ _ _ (X1 _ _
  (C4 Transfer.Prog.empty I) h)
lemma PI:LD Quote.y :=
 T4 λI _ h=>M1 _ _ _ (X1 _ _
  (C4 Transfer.Prog.empty I) h)
lemma cN (z:Params):LD z.Y9:=by
 refine T4 λI _ a => ?_
 have s:=Plates.YD.map a
 have u:=G2 (λx y:ℝ=>x*y) (U2 Stamp.t s)
  (U2 Band.ell (U2 Stamp.toBand s))
 exact G2 (λx y:ℝ=>x - y) (C4 (z.ports:ND ℝ) I) u
lemma legal_load:LD z.Load:=by
 refine T4 λI _ a => ?_
 have p:=z.legal_V.map (Plates.OI.map a)
 have u:=((HX.Obj.legal_pow.map p).app (C4 Quota I)).app (E5 λ _ => ‹z.G.Small Quota›)
 have b:=z.legal_V.map (Plates.PI.map a)
 have c:=z.legal_V.map ((cN z.toParams).map a)
 exact(HX.Obj.legal_prod.map ((HX.Obj.legal_prod.map u).app b)).app c
end Plates
namespace Marquee
variable{z:Plates true}{s t:Slot}{x y:(ND ℝ)}{m:Marquee z}{U:(z.V 1).Sub}[Pages z][z.G.Small Quota]
variable(m)
def tube (c:Quote) (f:z.Cart):(WD (z.Load c) ((z.V 1).pow z.Ports)) :=
 m.T6.comp ((z.PM c).comp ((z.vG c f).prod (Hom.id _)))
lemma legal_tube:LD m.tube:=by
 refine T4 λ _ _ a=>A4 λI t f₀ u => ?_
 have q:=a.reindex t
 have s:=Plates.YD.map q
 have x:=Plates.OI.map q
 have y:=Plates.PI.map q
 have d:=(Plates.cN z.toParams).map q
 have v:=z.legal_V.map d
 have p:=G2 (λx y:ℝ=>x*y) (U2 Stamp.t s)
  (U2 Band.ell (U2 Stamp.toBand s))
 have l:=z.legal_X.map s
 have c:=C4 (z.V z.ports) I
 have r:=C4 ((z.V 1).pow z.Ports) I
 have b:=((HX.Obj.legal_pow.map (z.legal_V.map x)).app (C4 Quota I)).app
  (E5 λ _ => ‹z.G.Small Quota›)
 have w:=(HX.Obj.legal_prod.map b).app (z.legal_V.map y)
 have g:=(HX.Obj.legal_prod.map l).app v
 have h:=z.legal_load.map q
 have cols:Plot (λi (j:Quota)=>f₀ i j):=A4 λJ r _ h=>(((legal_ieval.map (C4 Quota J)).app
  (C4 z.branch J)).app (u.reindex r)).app h
 have f:=(((((z.legal_emitCols.map (C4 Quota I)).app (E5 λ _ => ‹z.G.Small Quota›)).app s).app x).app y).app cols
 have e:=(((((Hom.legal_prod.map w).app l).app v).app v).app f).app (Hom.legal_id.map v)
 have k:=((z.qPr.map p).app d).app (C4 (z.ports:ND ℝ) I)
 have j:=((((Hom.legal_comp.map h).app g).app c).app k).app e
 exact((((Hom.legal_comp.map h).app c).app r).app (C4 m.T6 I)).app j
variable{c:Quote}
omit [Pages z] [z.G.Small Quota] in
include m in
lemma YA (h:z.Client c):z.Width (z.Y9 c):=by
 exact ⟨sub_nonneg.mpr ((YZ XZ).trans h.live.f5.ports),
  m.stage.2.sub h.live.mu.2⟩
omit [z.G.Small Quota] in
include m in
lemma Gx (h:z.Client c):(z.PM c).Bijective :=
 z.sM h.live.mu (m.YA h) m.stage (dek (add_sub_cancel _ _))
lemma zKg (h:z.Client c) (f):(m.tube c f).Surjective:=by
 intro σ v
 have w:=(h.wide m.roomy).2
 have p:=h.live.mu.pass w.width (W5 (h.live.lt.le.trans w.2))
 obtain ⟨a,e⟩:=(m.Gx h).2 (z.parcel _ v)
 refine ⟨El.pair (El.pair 0 (z.vx _ _ 1 a.fst)) a.snd,?_⟩
 rw [tube,Hom.comp_apply,Hom.comp_apply]
 simp only [Hom.prod_apply,Plates.vG,Plates.emitCols,Hom.copair_apply,El.fst_pair,
  El.snd_pair,dc8,zero_add,ddH]
 rw [← Hom.comp_apply (g:=z.ev ..),z.ev_vx h.live p,z.ev_self h.live,z.ver_one h.live,
  Hom.comp_id,ddH,El.eta,e,T6,Hom.inv_apply]
omit [z.G.Small Quota] in
lemma packed:m.T6.preimage (U.pow z.Ports)=m.reach U z.ports:=by
 rw [← m.DV U m.stage]
 apply Sub.ext;intro a;rw [G5,W6];constructor
 · intro h;exact ⟨_,h,Hom.apply_inv ..⟩
 ·rintro⟨b,h,rfl⟩;rwa[T6,Hom.inv_apply]
omit [z.G.Small Quota] in
lemma zmZ (level:z.height U.zone=0) (x):
  z.height (m.reach U x).zone=0 :=
 z.Q.ht_isWeight.sup_zero
  (z.Q.ht_isWeight.inf_zero (m.qHo U level) (z.ht_v x)) z.ht_den
variable{m}
lemma pocket (h:z.Client c) (full:m.Full U) (f):
  (m.tube c f).preimage (U.pow z.Ports) =
   (z.maskCols c.s c.x c.y f (m.reach U c.s.mu)).prod (m.reach U (z.Y9 c)):=by
 have e:=full.splice h.live.mu (m.YA h) m.stage (dek (add_sub_cancel _ _))
 rw [tube,L9,m.packed,L9,← e,
  (m.Gx h).1.preimage_image]
 apply Sub.ext;intro a;simp[Plates.maskCols,Plates.vG]
lemma probe_eq (h:z.Client c) (full:m.Full U) (level:z.height U.zone=0) (f):
  z.height ((m.tube c f).preimage (U.pow z.Ports)).zone =
   z.costCart c f (m.spread U).zone:=by
 rw [pocket h full]
 exact (z.Q.ht_isWeight.prod ..).trans
  ((HY (_ + ·) (m.zmZ level _)).trans (add_zero _))
omit [Pages z] [z.G.Small Quota] in
lemma zCV (m:Marquee z):m.spread ⊥ = ⊥ := by
 rw[spread,Sub.pow,Sub.pi_bot,Hom.image_bot]
lemma zjz (m:Marquee z) (h:z.Client c) (f):
  z.height (m.tube c f).ker.zone=z.costCart c f ⊥ := by
 have full:m.Full ⊥ := by
  intro A;unfold Paddle.Z7;rw [zCV,Hom.image_bot]
 have q:=probe_eq h full z.ht_den f
 rw [zCV,Sub.pow,Sub.pi_bot] at q
 exact q
end Marquee
end
open RankCircuits.NSA.Pin21 NSA Growth HX Obj Dense
variable{g G:TD}{k:(ND ℕ)}
namespace Rigging
lemma qTB (h:g.Mod k):g.Mod (hlog k):=by
 have:0<=hlog k/\hlog k<=k:=by
  (refine (AB (PB start k) _).use ?_;rintro ⟨_,k⟩)
  cases k
  · simp
  exact ⟨Real.log_nonneg (by push_cast;linarith [db5 (α:=ℝ) ‹ℕ›]),
    Real.log_le_self (by positivity)⟩
 (exact dcL h this.1 this.2)
open Runner
lemma polar [g.Pocket] (s:g<=G) (m:g.Mod k):Polar.Ready G k where
 mod:=by (exact ddY m s)
 cost:=by
  have:=W3 m
  apply g.pocket_fun;rw [ZW];apply qTB
  unfold Polar.samples;simp only [G8,UQ,QW,hnatCast_ofNat]
  have four:g.Mod 4:=g.mod_std 4
  exact(four.mul m).add four
lemma runner [g.Pocket] (s:g<=G) (m:g.Mod k):Runner.Ready G k where
 mod:=by (exact ddY m s)
 cost:=by
  have m0:g.Mod (steps k)/\g.Mod (width k)/\g.Mod (TB k):=by
   unfold steps budget TB width Runner.base;simp only [G8,UQ,QW,hnatCast_ofNat]
   have hundred:g.Mod 100:=g.mod_std 100
   have mb:=hundred.mul (m.add g.mod_one)
   have mw:=mb.mul (Z5 _)
   exact ⟨(m.mul mw).add mb,mw,mw.mul mw⟩
  have:=W3 m0.1
  apply g.pocket_fun
  rw [log_card_fun,ZW]
  have:=W3 m0.2.1
  have:=W3 m0.2.2
  have q:g.Mod (hlog (hcard ((ProdObj (HFin (TB k)) (HFin (width k)))))) :=
   qTB Scale.Small.mod
  (exact dc6 m0.right.left q)
end Rigging
namespace Params
variable(z:Params)
lemma qtq:
  (z.depth:(ND ℝ))*hlog 2<=hlog (hcard z.L)+hlog z.k.dg:=by
 have f:=z.finite
 have ne:=z.nonempty
 revert f ne
 refine (AB (PB (PB start z.L) z.k) _).use ?_
 rintro ⟨⟨_,L⟩,fld⟩ f ne
 rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Arch _),
  show Fintype.card (Arch _)=_ from NumberField.Embeddings.card _ _]
 have cp:0<Nat.card L:=Nat.card_pos
 have fp:0<Module.finrank ℚ fld.K:=Module.finrank_pos
 rw [← Real.log_pow, <- Real.log_mul (by positivity) (by positivity)]
 apply Real.log_le_log (by positivity)
 exact_mod_cast Nat.pow_log_le_self 2 (by positivity)
lemma zOk (l:hlog z.k.dg<=(k:(ND ℝ))*hlog 2):
   ∃ f:z.Ribbon,f.Fit k:=by
 let f:z.Ribbon:=(by
   refine (im (PB start z.k) _).pick ?_
   exact λρ σ=>(Fintype.equivFin (ρ.2.K ≃ₐ[ℚ] ρ.2.K) σ).val)
 refine ⟨f,?_,?_⟩
 · intro i j e
   revert e
   refine (AB (PB (PB (PB start z.k) i) j) _).use ?_
   rintro ⟨⟨⟨_,fld⟩,i⟩,j⟩ e
   exact (Fintype.equivFin (fld.K ≃ₐ[ℚ] fld.K)).injective (Fin.ext e)
 intro σ
 revert l
 refine (AB (PB (PB (PB start z.k) k) σ) _).use ?_
 rintro ⟨⟨⟨_,fld⟩,k⟩,σ⟩ l
 push_cast at *
 have fp:0<Module.finrank ℚ fld.K:=Module.finrank_pos
 rw [← Real.log_pow] at l
 have g:=(Real.log_le_log_iff (by positivity) (by positivity)).mp l
 let e:=Fintype.equivFin (fld.K ≃ₐ[ℚ] fld.K)
 refine (e σ).isLt.trans_le ?_
 rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
 exact_mod_cast g
lemma qZw {W:(ND ℕ)} (p:0<(W:(ND ℝ)))
   (h:hlog z.n+hlog 2+hlog W<=(k:(ND ℝ))*hlog 2):
   logUnit z.n*W<=2^k:=by
 have np:(0:(ND ℝ))<z.n:=by (exact (ddZ z.toSettings).left)
 have l:=ScaleSeq.hlog_two
 (revert p h np l;refine (AB (PB (PB (PB start W) z.n) k) _).use ?_;rintro ⟨⟨⟨_,W⟩,cap2⟩,k⟩ p h np l);push_cast at *
 rw [← Real.log_pow,← Real.log_mul np.ne' (by norm_num),← Real.log_mul (by positivity) p.ne',
   Real.log_le_log_iff (by positivity) (by positivity)] at h
 have lp:0<Real.log 2:=by linarith [l.1]
 have f:=Nat.floor_le (HK np.le lp.le)
 rw [← deB (α:=ℝ)]
 rw [Nat.cast_mul,Nat.cast_pow]
 push_cast
 refine le_trans (GX (f.trans ?_) p.le) h
 rw [UK lp,AK]
 exact le_mul_of_one_le_right np.le (by linarith[l.1])
lemma qGc {n:(ND ℕ)} (p:g.Mod k) (m:g.Mod n) (d:g.Mod z.depth) (w:g.Mod z.ports):
  g.Small (z.Guards k n):=by
 have:=W3 p
 have:=W3 w
 have:=W3 (show g.Mod (n^2+1:ND ℕ) by
  rw [G8,QW,hnatCast_pow];exact (m.pow 2).add g.mod_one)
 have:g.Small z.K6 :=
  ⟨inferInstance,by
   rw [qlI,UQ,G8,QW,hnatCast_ofNat]
   exact (d.add g.mod_one).mul (g.mod_std 8)⟩
 infer_instance
end RankCircuits.Square.Params
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> WD,NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Legal-> LD
namespace OAI.NumberTheory.EllipticRank
namespace Desk
open RankCircuits.NSA Pin21 RankCircuits NSA Growth ScaleSeq HX Casting Square
structure Roost extends Playhouse where
 piece:Showpiece toPlayhouse
 ready:piece.Ready
 t:Souvenirs toPlayhouse
 signed:piece.Signed t
abbrev M5:=SlackN 630000000
abbrev o9:=EjN 18
namespace Roost
variable(z:Roost)
abbrev H:=z.piece.plates .high .solo
abbrev M:=z.piece.plates .mid .big
abbrev Kh (v r):Marquee (z.piece.plates v r) where
 roomy:=rfl
 grid:=z.piece.grid v r
 W:=StageSize.rolls
 canopy:=z.ready.canopy v r
 hall:=z.PK v r
 top:=Obj.Whole.le (z.home v r)
 table _:=rfl
abbrev upper:=z.Kh .high .solo
abbrev lit:=z.Kh .mid .big
private lemma qtL {x y:ND ℝ} (p:0<x) (h:x<=y):
  hlog x<=hlog y:=by
 (revert h p;refine (ask (ad (ad MB x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ p h)
 exact Real.log_le_log p h
lemma qTD:hlog (hcard z.M.L)<=Slack 640000000:=by
 have p:(0:(ND ℝ))<hcard z.M.L:=by (linarith only [Settings.lge z.M.toSettings])
 rw [← hlog_Cloud]
 have h:(hcard z.M.L:(ND ℝ))<=Cloud 640000000:=z.size.lanes
 exact qtL p h
private lemma notch_le (j:ℕ):SlackS 630000000<=EjS j :=
 le_trans (b:=StageSize.floorG)
  (Scale.of_le.mpr ((X5 (Slack_gap (by decide:600000000<630000000))).change
    (KW 600000000).2)) (StageSize.floor_le j)
private lemma qZu {u:ND ℝ} (m:StageSize.U.Mod u):
  u<=(M5:ND ℝ)*hlog 2:=by
 change u<=Slack 630000000*hlog 2
 have p:=(C8 630000000).le
 have a:=(StageSize.U_Slack _).lt_of_mod (m.add m) p
 linarith only[a,MX hlog_two.1 p]
private lemma log_mod (i:ℕ):StageSize.U.Mod (hlog (Q i)) :=
 C1 ((show (QS 0).Mod (Q 0) from (QS_cmp _).2).mono
  (QS_strictMono.monotone (Nat.zero_le 200000000))) (logQ_large _).1.le
  ((logQ_large _).2.2.scale_le (UW 0))
lemma degree:hlog z.M.k.dg<=(M5:(ND ℝ))*hlog 2:=by
 have h:StageSize.U.Mod (hlog z.M.k.dg):=z.size.log_dg
 exact qZu h
lemma Sz:(SlackS 630000000).Mod z.M.depth:=by
 have c:(SlackS 630000000).Mod (Slack 630000000):=(KW _).2
 have b:(SlackS 630000000).Mod (Slack 640000000) :=
  (X5 (Slack_gap (by decide:630000000<640000000))).change c
 have p:=U5 z.M.depth
 have r:=z.degree
 change _<=Slack 630000000*_ at r
 refine C1 ((b.add c).add (b.add c)) p ?_
 linarith only [z.M.toParams.qtq,z.qTD,r,
  MX hlog_two.1 p,
  MX hlog_two.2 (C8 630000000).le]
lemma qk:(EjS 14).Mod z.M.ports:=by
 have b:z.M.bar=StageSize.R.v:=z.size.bar
 have h:=z.M.toParams.gaps_bigger.2
 rw [b] at h
 exact z.M.toParams.Tb.mono (le_trans (b:=StageSize.R) (X5 h)
  ((daV (by decide:300000000<400000000)).le.trans
    (StageSize.H_floor.le.trans (StageSize.floor_le 14))))
private lemma pocket:(SlackS 630000000).Pocket:=by
 have m:logHorizonCore<=hlog horizonH:=by
   have p:0<horizonH:=by (exact horizon_inf.left)
   have h:=horizonH_bounds.1
   (revert h p;refine (ask (ad (ad start logHorizonCore) horizonH) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩ p h)
   simpa using Real.log_le_log (Real.exp_pos _) h
 constructor
 exact ((Slack_horizon_gap (by decide:0<630000000)).shrink (KW _).1).trans_grow
   (M4 logHorizonCore_pos.le m)
def ribbon:(Arr z.sound.k.Gal (ND ℕ)).El:=(z.M.zOk z.degree).choose
lemma rig:z.lit.Rig z.ribbon M5 o9:=by
 have:=pocket
 have g:(SlackS 630000000)<=z.M.G:=notch_le 17
 refine ⟨?_,⟨?_,Rigging.polar g (by (exact (KW 630000000).right)),Rigging.runner g z.Sz⟩,
   (z.M.zOk z.degree).choose_spec,?_⟩
 · have:(0:(ND ℝ))< M5:=by (exact (Slack_growth 630000000).left)
   rwa [← hnatCast_zero,hnatCast_lt] at this
 · have p:(0:(ND ℝ))<StageSize.rolls:=by (exact (Q_large 500000000).left)
   apply z.M.qZw p
   have e:z.M.n=QN 1000000000:=z.size.n
   rw [e]
   change hlog (Q 1000000000)+hlog 2+hlog (Q 500000000)<=_
   exact qZu (((log_mod 1000000000).add
    (C1 StageSize.U.mod_one (by linarith only [hlog_two.1]) hlog_two.2)).add
      (log_mod 500000000))
 · change Much ((EjS 17).v) 1 (Ej 18)
   exact Much.shrink (Ej_gap (by decide:17<18)) ((HQ 17).1)
private def qtH:ND ℕ:=by
 refine (im (ad (ad MB z.sound.L) z.sound.k) _).pick ?_
 exact λρ=>Nat.log 2 (Nat.card (ρ.1.2×Arch ρ.2.K))
private def qtK:ND ℝ :=
 have h:BelowHorizon z.sound.bar:=by rw [z.sound.size.bar];exact StageSize.R.below
 let S:=Scale.of z.sound.bar h
 let B:=StageSize.U.mid S
 (B.mid (B.mid S)).v
def qtO:ND ℕ:=by
 refine (im (ad MB z.qtK) _).pick ?_
 exact λρ => ⌈ρ.2^2⌉₊ + 2
abbrev Yb:=HFin z.qtO
abbrev Zb:=ProdObj (HFin (z.qtH+1)) (ND (Bool×Bool×Bool))
abbrev Xz:=ProdObj (ND (Fin 4)) (ProdObj z.Zb
 (ProdObj (HFin M5) (ProdObj (Bench.Row o9) z.Yb)))
abbrev Guards:=ProdObj z.Xz z.Yb
lemma guards_small:(EjS 18).Small z.Guards :=
 z.M.toParams.qGc (g:=EjS 18) (k:=M5) (n:=o9)
  ((show (SlackS 630000000).Mod M5 from (KW _).2).mono (notch_le 18))
  (HQ 18).2 (z.Sz.mono (notch_le 18))
  (z.qk.mono (CX (by decide:14<18)).le)
def guard:z.Guards->((WD (z.H.V 1) (z.H.V 1))) :=
 z.upper.alarm z.ribbon M5 o9
def shadow:z.Guards->((WD (z.M.V 1) (z.M.V 1))) :=
 z.lit.alarm z.ribbon M5 o9
lemma legal_guard:LD z.guard:=z.upper.legal_alarm z.ribbon M5 o9
lemma play (U:(z.M.V 1).Sub) (level:z.M.height U.zone=0)
  (cue:∀ a,(z.shadow a).image U<=U):z.lit.Attuned U :=
 z.lit.play z.rig level cue
end Desk.Roost
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.Legal-> LD
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace FQ
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth HX
variable{z:Input}{r:Zoom z}{m:Mill z}{M:Mill r.high}
namespace Relay
variable{c:Chute r m M}{X Y Z T:M.C.Obj}{x y v t:m.C.Obj}{I J:SB.{0}}[z.G.Small I][z.G.Small J]{N:SB.{0}}[z.G.Small N](p:Relay c N X x)(q:Relay c N Y y)(k:Relay c N Z v)
namespace Runs
variable{p q k}{f:(WD X Y)}{g:(WD x y)}
lemma copair {f':(WD Z Y)} {g':(WD v y)}
  (h:p.Runs q f g) (h':k.Runs q f' g'):
  (p.prod k).Runs q (f.copair f') (g.copair g'):=by
 unfold Runs at *; unfold Hom.copair
 rw[run_add,(p.prod k).run_comp p,(p.prod k).run_comp k,run_fst,run_snd,h,h']
lemma copi {a:I->(WD X Y)} {b:I->(WD x y)}
  (h:∀ i,p.Runs q (a i) (b i)) (ha:LD a:=by assumption) (hb:LD b:=by assumption):
  (p.pow I).Runs q (Hom.copi a) (Hom.copi b):=by
 unfold Runs
 refine Hom.pi_left_ext (λi => ?_) (PW x)
 rw [Hom.copi_comp_single (PW x) hb, <-p.zsN, <-run_comp,Hom.copi_comp_single (PW X) ha]
 exact h i
lemma inverse {f':(WD Y X)} {g':(WD y x)}
   (h:p.Runs q f g) (f_inv:f.comp f'=Hom.id Y) (g_inv:g'.comp g=Hom.id x):
   q.Runs p f' g':=by
 unfold Runs at *
 have eq:g.comp (q.run p f')=Hom.id y:=by rw [←h, <-run_comp,f_inv,run_id]
 calc
   _=(g'.comp g).comp (q.run p f'):=by rw [g_inv];exact Hom.ext λ _=>by simp
   _=g'.comp (g.comp (q.run p f')):=Hom.ext λ _=>by simp
   _=_:=by rw[eq];exact Hom.ext λ _=>by simp
end EllipticRank.FQ.Relay.Runs
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Pin21.ask-> AB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
open ShelfModel
def Browsable (α:Type*) {S:Space} [Law α S]:Prop :=
 ∃ f:ℕ->(ND ℕ)->α,(∀ n,LD (f n)) ∧
  ∀ x:α,LD x -> ∃ N, ∀ n≥N, ∃ i,f n i=x
namespace Browsable
variable{α β:Type*}{S T:Space}[Law α S][Law β T]
lemma via (h:Browsable α) (g:α->β)
   (onto:∀ y,LD y -> ∃ x,LD x/\g x=y)
   (hg:LD g:=by exact J1 _):Browsable β:=by
 obtain ⟨f,hf,u⟩:=h
 refine ⟨λn i=>g (f n i),λn => ?_,λy hy => ?_⟩
 · have hn:LD (f n):=hf n
   exact T4 λ _ _ hi=>hg.map (hn.map hi)
 obtain ⟨x,hx,rfl⟩:=onto y hy
 obtain ⟨N,hN⟩:=u x hx
 exact ⟨N,λn hn =>
   let ⟨i,e⟩:=hN n hn
   ⟨i,HY g e⟩⟩
lemma prod (h:Browsable α) (k:Browsable β):Browsable (α×β):=by
 obtain ⟨f,hf,u⟩:=h
 obtain ⟨g,hg,v⟩:=k
 obtain ⟨a,b,e⟩:∃ a b:(Arr (ND ℕ) (ND ℕ)), ∀ i j, ∃ t,a t=i/\b t=j:=by
   refine ⟨(by refine (im start _).pick ?_;exact λ _ (n:ℕ)=>n.unpair.1),
     (by refine (im start _).pick ?_;exact λ _ (n:ℕ)=>n.unpair.2),?_⟩
   intro i j
   refine ⟨Lift.map₂ Nat.pair i j,?_⟩
   refine (AB (ad (ad start i) j) _).use ?_
   rintro ⟨⟨_,i⟩,j⟩;simp
 refine ⟨λn t=>(f n (a t),g n (b t)),λn => ?_,λx hx => ?_⟩
 · have f':LD (f n):=hf n
   have g':LD (g n):=hg n
   exact T4 λ _ _ ht=>plot_pair (f'.map ((G4 a).map ht))
     (g'.map ((G4 b).map ht))
 obtain ⟨M,hM⟩:=u x.1 (λT=>plot_fst (hx T))
 obtain ⟨N,hN⟩:=v x.2 (λT=>plot_snd (hx T))
 refine ⟨max M N,λn hn => ?_⟩
 obtain ⟨i,hi⟩:=hM n ((KJ ..).trans hn)
 obtain ⟨j,hj⟩:=hN n ((AU ..).trans hn)
 obtain ⟨t,rfl,rfl⟩:=e i j
 exact⟨t,Prod.ext hi hj⟩
lemma chart (h:Browsable α):
   ∃ c:(ℕ->ℕ)->ShelfGrid->α,(∀ k,LD (c k)) ∧
    ∀ x,LD x -> ∃ k i,c k i=x:=by
 obtain ⟨b,cov⟩:=shelf_cover
 obtain ⟨f,hf,u⟩:=h
 obtain ⟨g,hg⟩:∃ g:(Arr (ND Letter) (ND ℕ)), ∀ n, ∃ t,g t=n:=by
   let r (n:ℕ):Letter:=⟨0,n⟩
   have ri:Function.Injective r:=λ _ _ h=>eq_of_heq (Sigma.mk.inj h).2
   refine ⟨(by refine (im start _).pick ?_;exact λ _=>Function.invFun r),?_⟩
   intro n
   refine ⟨Lift.map r n,?_⟩
   refine (AB (ad start n) _).use ?_
   rintro ⟨_,n⟩;exact Function.leftInverse_invFun ri n
 refine ⟨λk i=>f (k 0) (g (b (λn=>k (n+1)) i)),λk => ?_,λx hx => ?_⟩
 · have hf':LD (f (k 0)):=hf _
   exact T4 λ _ _ hi=>hf'.map ((G4 g).map
    ((G4 (b (λn=>k (n+1)))).map hi))
 obtain ⟨n,hn⟩:=u x hx
 obtain ⟨j,rfl⟩:=hn n AY
 obtain ⟨t,rfl⟩:=hg j
 obtain ⟨k,i,rfl⟩:=cov t
 exact⟨(Nat.casesOn (motive:=λ _=>ℕ) · n k),i,rfl⟩
set_option maxHeartbeats 600000 in
lemma choose {G:TD} (h:Browsable α) {I:SB}
   (hi:HFinite I) (hs:hcard I<=tinyHorizon)
   (loss:I->α->G.R) (achieve:∀ i, ∃ x,LD x/\loss i x<=0)
   {ε:G.R} (pos:0<ε) (hl:LD loss:=by exact J1 _):
   ∃ f:I->α,LD f /\ ∀ i,loss i (f i)<=ε:=by
 classical
 have:=testable_of_tiny hi hs
 have:Nonempty ShelfGrid:=by
   have g:=horizonN_gt 0
   (revert g;refine (AB (ad start horizonN) _).use ?_;rintro ⟨_,cap0⟩ g)
   exact ⟨⟨0,g⟩,⟨0,g⟩⟩
 obtain ⟨c,hc,cov⟩:=h.chart
 have one (k):∃ (f:I->α) (p:IPred I),LD f ∧
     (∀ i,i∉p->loss i (f i)<=ε) ∧
     ∀ i j,loss i (c k j)<=0->i∉p:=by
   have hk:LD (c k):=hc k
   obtain ⟨x,hx,h⟩:=Legal.choose_min
     (show LD λi j=>loss i (c k j) from T4 λ _ _ hi =>
       A4 λ _ r _ hj=>(hl.map (hi.reindex r)).app (hk.map hj))
     (T4 λT _ _=>C4 ShelfGrid T)
   obtain ⟨g,hg⟩:=Legal.approxRes
     (show LD λi=>loss i (c k (x i)) from T4 λ _ _ hi =>
       (hl.map hi).app (hk.map (hx.map hi)))
   have lit:LD (λi=>ε.val/2<g i):=by
     simp only [← not_le, <- min_eq_left_iff]
     exact T4 λT _ hi=>(legal_truth_unary Not).map
       (((legal_internal_eq.map (daf (fixed ℝ) T)).app
         (dbu (λa b:ℝ=>min a b) ((dal g).map hi) (daf (ε.val/2) T))).app
         ((G4 g).map hi))
   have hm (i:I):G.Mod (g i):=(hg i).bounded (Scale.R.mod _)
   have eq (i:I):G.res (g i)=loss i (c k (x i)):=Scale.res_eq (hg i)
   refine ⟨λi=>c k (x i),ppred (λi=>ε.val/2<g i),T4 λ _ _ hi=>hk.map (hx.map hi),?_,?_⟩
   · intro i hi
     rw [mem_ppred lit] at hi
     rw [← eq, <- deh ε]
     apply (J3 (hm i) ε.mod).mpr
     exact W5 ((le_of_not_gt hi).trans (half_le_self (show 0<=ε.val from (daJ (x:=0) (y:=ε)).mpr pos.le)))
   intro i j le
   rw [mem_ppred lit]
   intro bad
   have a:(ε/2:G.R)<=loss i (c k (x i)):=by
     rw [← eq, <- deh (ε/2)]
     exact (J3 (Scale.R.mod _) (hm i)).mpr (W5 bad.le)
   exact (half_pos pos).not_ge (a.trans ((h i j).trans le))
 choose f p hf hit keep using one
 have patch (a:Finset (ℕ->ℕ)):
     ∃ g:I->α,LD g /\ ∀ i k,k∈a->i∉p k->loss i (g i)<=ε:=by
   induction a using Finset.induction_on with
   | empty=>exact ⟨f id,hf id,by simp⟩
   | insert k _ _ ih =>
     obtain ⟨g,hg,h⟩:=ih
     have hk:LD (f k):=hf k
     refine ⟨λi=>if i∈p k then g i else f k i,T4 λ _ _ hi =>
       plot_ite (legal_truth.map ((G4 (p k)).map hi)) (hg.map hi) (hk.map hi),?_⟩
     intro i j hj hij
     dsimp only
     split
     · rcases Finset.mem_insert.mp hj with rfl|hj
       · contradiction
       exact h i j hj hij
     · exact hit k i ‹_›
 by_contra! bad
 obtain ⟨i,fail⟩:=strong_sat hi hs p (λa=>by
   obtain ⟨g,hg,h⟩:=patch a
   obtain ⟨i,hi⟩:=bad g hg
   exact ⟨i,λk hk=>by_contradiction λz=>hi.not_ge (h i k hk z)⟩)
 obtain ⟨x,hx,w⟩:=achieve i
 obtain ⟨k,j,rfl⟩:=cov x hx
 exact keep k i j w (fail k)
end Browsable
variable{m:Mill z}
def nS(n:ℕ) (X:m.C.Obj) (j:(ND ℕ)):=X.hull (m.browse n X.wire j)
lemma qOg (n:ℕ):LD (@nS z m n):=by
 refine T4 λ _ _ h=>A4 λ _ r _ hj => ?_
 exact (HX.Obj.legal_hull.map (h.reindex r)).app
  (((m.legal_browse n).map (HX.Obj.legal_wire.map (h.reindex r))).app hj)
lemma qku {P:Probe} {A:P->m.C.Obj} (ha:LD A)
  {U:∀ i,(A i).Sub} (hu:LD U):
  ∃ N, ∀ n≥N, ∃ j:(Arr P (ND ℕ)), ∀ i,nS n (A i) (j i)=U i:=by
 obtain ⟨N,hN⟩:=m.enum_all (P:=P) (a:=λi=>(A i).wire)
  (T4 λ _ _ h=>HX.Obj.legal_wire.map (ha.map h))
  (U:=λi=>(U i).zone)
  (T4 λ _ _ h=>(HX.Obj.Sub.legal_zone.map (ha.map h)).app (hu.map h))
 refine ⟨N,λn hn => ?_⟩
 obtain ⟨j,hj⟩:=hN n hn
 refine ⟨j,λi => ?_⟩
 rw [nS,hj]
 apply HX.Obj.Sub.zone_injective
 change _⊓_⊔_=_
 rw[inf_eq_left.mpr (U i).hi,sup_eq_left.mpr (U i).lo]
namespace Browsable
variable(X:m.C.Obj)
lemma cuts (I:SB.{0}) [Testable I]:Browsable (I->X.Sub):=by
 obtain ⟨P,r,s,w⟩:=Testable.exists_retract (A:=I)
 obtain ⟨a,e⟩:∃ a:(Arr (ND ℕ) ((Arr I (ND ℕ)))), ∀ y, ∃ x,a x=y:=by
  have h:=(Testable.finite:HFinite I).out
  revert h
  refine (askSt (adB1 start I) _).use ?_
  rintro ⟨_,I⟩ h
  letI:=h
  exact exists_surjective_nat (I->ℕ)
 refine ⟨λn j i=>nS n X (a j i),λn =>
  T4 λ _ _ hj=>A4 λT t _ hi =>
   ((qOg n).map (C4 X T)).app
    ((((legal_ieval.map (C4 I T)).app (C4 (ND ℕ) T)).app
     ((G4 a).map (hj.reindex t))).app hi),λy hy => ?_⟩
 obtain ⟨N,hN⟩:=qku (P:=P) (A:=λ _=>X)
  (T4 λT _ _=>C4 X T)
  (U:=λi=>y (r i)) (T4 λ _ _ hi=>hy.map ((G4 r).map hi))
 refine ⟨N,λn hn => ?_⟩
 obtain ⟨j,hj⟩:=hN n hn
 obtain ⟨j',ej⟩:=Legal.internal (show LD (λi=>j (s i)) from
  T4 λ _ _ hi=>(G4 j).map ((G4 s).map hi))
 obtain ⟨x,rfl⟩:=e j'
 refine ⟨x,?_⟩
 funext i
 dsimp only
 rw[← congrFun ej i,hj,w]
lemma cut:Browsable X.Sub :=
 let i:ND Unit:=std ()
 (cuts X (ND Unit)).via (λf=>f i)
  (λy hy=>⟨λ _=>y,T4 λT _ _=>hy T,rfl⟩)
  (T4 λT _ hf=>hf.app (C4 i T))
lemma sector:Browsable X.Sector :=
 ((cut X).prod (cut X)).via
  (λz=>⟨z.1⊓z.2,z.2,inf_le_right⟩)
  (λx _=>⟨(x.lo,x.hi),λT=>plot_pair (C4 x.lo T) (C4 x.hi T),
   HX.Obj.Sector.ext (inf_eq_left.mpr x.le) rfl⟩)
  (T4 λT _ h=>plot_pair
   (((HX.Obj.Sub.legal_inf.map (C4 X T)).app (plot_fst h)).app (plot_snd h)) (plot_snd h))
end EllipticRank.Flux.Browsable
end
open RankCircuits.NSA.Pin21
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
lemma vP {u:ND ℝ} (r:Scope z.toParams) (h:z.d.Mod u):r.L.Mod u:=by
 have dr:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2 (X3 z.on_r.2 l)
 exact h.mono (dr.trans (z.on_h.2.trans r.bigger)).le
include F
variable[Pages z]
lemma qFo:LensPage o.out where
 lo_surj:=by
  intro s t p k h1
  refine HH F.tune (@LensPage.lo_surj false z _ s t p k h1) (Rules.epi (F.lo s t p))
 hi_surj:=by
  intro s t p k h1
  refine HH F.tune (@LensPage.hi_surj false z _ s t p k h1) (Rules.epi (F.hi s t p))
 dim_Lens_mass:=by
  intro s t p k h1
  refine HH F.tune (@LensPage.dim_Lens_mass false z _ s t p k h1) (dds (Portal.dim (F.Lens s t p)) (F.S6 (F.tune.fix_res ?_)))
  exact vP (z:=z) ρ ((h1.low.mod.2.2.mul (z.nu29 h1.high)).mul ((z.log_mod p h1.has).mono z.gaps_d.1.le))
 lo_ey:=by
  intro s t p k x h1 h2
  refine HH F.tune (@LensPage.lo_ey false z _ s t p k x h1 h2) (EH (Portal.Maps.comp (F.lo s t p) (F.ey s p x)) (Portal.Maps.comp (F.hi s t p) (F.ey t p x)))
 ey_joint:=by
  intro s t p k x h1 h2 h3
  refine HH F.tune (@LensPage.ey_joint false z _ s t p k x h1 h2 h3) (Rules.sub_eq (Portal.Maps.image (Portal.Maps.pair (F.ey s p x) (F.ey t p x)) (dcA (F.arc p x (s.a) (s.b)))) (dcv (Portal.Maps.copair (F.lo s t p) (Portal.Maps.neg (F.hi s t p)))))
 le_lo_ker:=by
  intro s t p k h1
  refine HH F.tune (@LensPage.le_lo_ker false z _ s t p k h1) (dcY (Portal.Gentle.roll (F.gentle_Y s p .canon) (JB _) (F.tune.fix_res ?_)) (dcv (F.lo s t p)))
  rw [JJ]
  exact vP (z:=z) ρ (((h1.high.mod.2.2.add h1.low.mod.2.2).mul ((z.log_mod p h1.has).mono z.gaps_d.1.le)).mul h1.high.mod.2.1)
 lo_ker_le:=by
  intro s t p k h1
  refine HH F.tune (@LensPage.lo_ker_le false z _ s t p k h1) (dcY (dcv (F.lo s t p)) (Portal.Gentle.roll (F.gentle_Y s p .canon) (JB _) (F.tune.fix_res ?_)))
  rw [JJ]
  exact vP (z:=z) ρ (((h1.high.mod.2.2.sub h1.low.mod.2.2).mul ((z.log_mod p h1.has).mono z.gaps_d.1.le)).mul (h1.high.mod.2.1.of_between (inv_nonneg.mpr t.b_pos.le) (by simpa only [one_div] using one_div_le_one_div_of_le t.a_pos t.lt.le)))
 le_hi_ker:=by
  intro s t p k e h1 h2
  refine HH F.tune (@LensPage.le_hi_ker false z _ s t p k e h1 h2) (dcY (dcA (F.fly t p .canon .canon (z.vertical p (z.powMat p e)))) (dcv (F.hi s t p)))
 hi_ker_le:=by
  intro s t p k e h1 h2
  refine HH F.tune (@LensPage.hi_ker_le false z _ s t p k e h1 h2) (dcY (dcv (F.hi s t p)) (dcA (F.fly t p .canon .canon (z.vertical p (z.powMat p e)))))
 lo_ker_layer:=by
  intro s t p k w h1 h2 h3
  refine HH F.tune (@LensPage.lo_ker_layer false z _ s t p k w h1 h2 h3) (dcY (Portal.Matches.inf (dcv (F.lo s t p)) (dcv (F.resY s w p .canon))) (Portal.Gentle.roll (F.gentle_Y s p .canon) (JB _) (F.tune.fix_res ?_)))
  rw [JJ]
  exact vP (z:=z) ρ (((h1.high.mod.2.2.sub (h1.low.mod.2.2.sub (h1.low.mono h2).mod.2.2)).mul ((z.log_mod p h1.has).mono z.gaps_d.1.le)).mul (h1.high.mod.2.1.of_between (inv_nonneg.mpr t.b_pos.le) (by simpa only [one_div] using one_div_le_one_div_of_le t.a_pos t.lt.le)))
 focus_comm:=by
  intro s t p k r u h1 h2 h3 h4
  refine HH F.tune (@LensPage.focus_comm false z _ s t p k r u h1 h2 h3 h4) (Rules.and (EH (Portal.Maps.comp (F.focus s t r u p) (F.lo s t p)) (Portal.Maps.comp (F.lo r u p) (F.resY s r p .canon))) (EH (Portal.Maps.comp (F.focus s t r u p) (F.hi s t p)) (Portal.Maps.comp (F.hi r u p) (F.resY t u p .canon))))
 beam_comm:=by
  intro s t p k A B h1 h2 h3 h4 h5 h6
  refine HH F.tune (@LensPage.beam_comm false z _ s t p k A B h1 h2 h3 h4 h5 h6) (Rules.and (EH (Portal.Maps.comp (F.beam s t p A B) (F.lo s t p)) (Portal.Maps.comp (F.lo s t p) (F.fly s p .canon .canon A))) (EH (Portal.Maps.comp (F.beam s t p A B) (F.hi s t p)) (Portal.Maps.comp (F.hi s t p) (F.fly t p .canon .canon B))))
end OAI.NumberTheory.EllipticRank.Low.Render
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Pin21.start-> MB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
include F
variable[Pages z]
lemma qFk:DigitPage o.out where
 cut_vy:=by
  intro p x y h1 h2 h3 h4
  refine HH F.tune (@DigitPage.cut_vy false z _ p x y h1 h2 h3 h4) (EH (Portal.Maps.comp (F.cut p y x) (F.vy p x y _)) (Portal.id _))
 cut_comp:=by
  intro p x y w h1 h2 h3 h4 h5 h6
  refine HH F.tune (@DigitPage.cut_comp false z _ p x y w h1 h2 h3 h4 h5 h6) (EH (Portal.Maps.comp (F.cut p y x) (F.cut p w y)) (F.cut p w x))
 arc_on:=by
  intro p x a h1 h2 h3
  refine HH F.tune (@DigitPage.arc_on false z _ p x a h1 h2 h3) (so (F.Vy x p) (F.arc p x a) (λI=>B1 (B1 (B1 (o.out.legal_arc I) (C4 p I)) (C4 x I)) (C4 a I)))
 arc_step:=by
  intro p x a b c h1 h2 h3 h4 h5 h6
  refine HH F.tune (@DigitPage.arc_step false z _ p x a b c h1 h2 h3 h4 h5 h6) (EH (Portal.Maps.sub (F.arc p x a c) (F.arc p x a b)) (F.arc p x b c))
 arc_shift:=by
  intro p x a h1 h2 h3 b  k
  refine HH F.tune (@DigitPage.arc_shift false z _ p x a h1 h2 h3 b  k) (EH (F.arc p x _ _) (F.arc p x a b))
 arc_free_mass:=by
  intro p x a b h1 h2 h3 h4 h5
  refine HH F.tune (@DigitPage.arc_free_mass false z _ p x a b h1 h2 h3 h4 h5) (Rules.free (F.gentle_Vy x p) (dcA (F.arc p x a b)) F.fix_B (F.S6 (F.tune.fix_res ?_)))
  have lim:0<=hlog (b/a)/\hlog (b/a)<=p.log:=by
   revert h3 h4 h5
   refine (ask (ad (ad (ad start p) a) b) _).use ?_
   rintro ⟨⟨⟨_,p⟩,a⟩,b⟩ h3 h4 h5
   change 0<a at h3
   change a<=b at h4
   change b<=a*(p.val:ℝ) at h5
   change 0<=Real.log (b/a)/\Real.log (b/a)<=Real.log (p.val:ℝ)
   have g:=(one_le_div h3).mpr h4
   exact ⟨Real.log_nonneg g,Real.log_le_log (daS.trans_le g)
    ((UK h3).mpr (by rwa [WU]))⟩
  have pl:0<p.log:=lt_of_lt_of_le (by norm_num) p.log_bounds.1
  exact vP (z:=z) ρ (h2.2.mul (z.d.mod_one.of_between (HK lim.1 pl.le)
   ((UK pl).mpr (by simpa using lim.2))))
 cut_arc:=by
  intro p x y a h1 h2 h3 h4 h5 b
  refine HH F.tune (@DigitPage.cut_arc false z _ p x y a h1 h2 h3 h4 h5 b) (EH (Portal.Maps.comp (F.cut p y x) (F.arc p y a b)) (Portal.Maps.comp (F.arc p x a b) (F.cut p y x)))
 arc_vy:=by
  intro p x A a h1 h2 h3 b
  refine HH F.tune (@DigitPage.arc_vy false z _ p x A a h1 (F.pass h2) h3 b) (EH (Portal.Maps.comp (F.arc p x a b) (F.vy p x x A)) (Portal.Maps.comp (F.vy p x x A) (F.arc p x a b)))
 arc_shift_vy:=by
  intro p x y e a h1 h2 h3 h4 h5 b
  refine HH F.tune (@DigitPage.arc_shift_vy false z _ p x y e a h1 h2 h3 h4 h5 b) (EH (Portal.Maps.comp (F.arc p y a b) (F.vy p x y (z.powMat p e))) (Portal.Maps.comp (F.vy p x y (z.powMat p e)) (F.arc p x a b)))
 cut_shift_zero:=by
  intro p x y e b h1 h2 h3 h4 h5 h6
  refine HH F.tune (@DigitPage.cut_shift_zero false z _ p x y e b h1 h2 h3 h4 h5 h6) (EH (Portal.Maps.comp (F.cut p y b) (F.vy p x y (z.powMat p e))) (Portal.zero (F.Vy x p) (F.Vy b p)))
 ey_arc_surj:=by
  intro s p x h1 h2 h3 h4
  refine HH F.tune (@DigitPage.ey_arc_surj false z _ s p x h1 h2 h3 h4) (Rules.epi (Portal.Maps.comp (F.ey s p x) (F.arc p x _ _)))
 ey_prefix_eq:=by
  intro s p x b e h h1 h2 h3 h4 h5 h6 h7 h8
  refine HH F.tune (@DigitPage.ey_prefix_eq false z _ s p x b e h h1 h2 h3 h4 h5 h6 (F.mod h7) h8) (Rules.sub_eq (dcI (F.ey s p x) (Portal.Matches.sup (dcA (F.fly s p .canon .canon (z.vertical p (z.powMat p e)))) (Portal.Gentle.roll (F.gentle_Y s p .canon) (JB _) (F.tune.fix_res (a:=h) ?_)))) (dcI (Portal.Maps.comp (F.arc p b (s.a) (s.b)) (F.cut p x b)) (Portal.Gentle.roll (F.gentle_Vy b p) (JB _) (F.tune.fix_res (a:=h) ?_))))
  all_goals assumption
 prefix_le_ey:=by
  intro s p x b h h1 h2 h3 h4 h5 h6 h7
  refine HH F.tune (@DigitPage.prefix_le_ey false z _ s p x b h h1 h2 h3 h4 h5 (F.mod h6) h7) (dcY (dcI (Portal.Maps.comp (F.arc p b (s.a) (s.b)) (F.cut p x b)) (Portal.Gentle.roll (F.gentle_Vy b p) (JB _) (F.tune.fix_res (a:=h) ?_))) (dcI (F.ey s p x) (Portal.Gentle.roll (F.gentle_Y s p .canon) (JB _) (F.tune.fix_res (a:=h) ?_))))
  all_goals assumption
end EllipticRank.Low.Render
end
namespace EllipticRank.Desk
open RankCircuits NSA Growth ScaleSeq HX Casting Square NSA.Pin21 Gate Gems Arrow NSA.Transfer NSA.Transfer.Prog
namespace Roost
open FQ
variable(z:Roost){x y:(ND ℝ)}{s:Slot}
abbrev S:=z.piece.plates .mid .solo
private def qaH:TD:=by
 refine Scale.of z.sound.bar ?_
 rw[z.sound.size.bar]
 exact StageSize.R.below
private def qaI:=StageSize.U.mid z.qaH
private def qbo:=z.qaI.mid z.qaH
private def qaO:=(StageSize.U.mid (StageSize.U.mid z.qaI)).v
abbrev W(x:ND ℝ):=0<=x/\z.qbo.Mod x
abbrev qaS (s:Slot):=s.t<=(z.qaI.mid z.qbo).v ∧
 s.a⁻¹<=z.sound.bar^2/\s.b<=z.qaO
abbrev qaY(s:Slot):=s.b<=z.qaO/\s.a⁻¹<=z.qaO/\s.t<=z.qaO
abbrev qa4:=z.sound.k.mat z.sound.L z.sound.L
abbrev qaN:=Arr z.sound.k.Gal z.qa4
abbrev qaW:=Params.gridAt ℤ (ProdObj z.sound.L z.sound.k.arch)
abbrev qaP(A:z.qaN):=z.qbo.Mod (NF.total A/z.sound.n)
private abbrev qbC:SB.{0}:=Pin21.obj (Pin21.adB1 MB z.p)
 (λ (ρ:(_:Unit)×Production)=>ρ.2.U)
private abbrev qa0:SB.{0}:=Pin21.obj (adB1 MB z.p)
 (λ (ρ:(_:Unit)×Production)=>Script.Mark (Program.script ρ.2.toProgram))
private def qa3 (a:z.qbC):z.qa0:=by
 refine (imB1 (adB1 (adB1 MB z.p) a) _).pick ?_
 exact λ ρ=>Script.Mark.mask (some ρ.2)
private lemma qaq (v:View) (a:z.qbC):
 (z.I0 v).mask a=z.qa3 a:=rfl
private def qbq:SB.{1}:=
 (readType ((_:PUnit.{1})×FQ.Frame) (λ ρ=>Shape ρ.2.g) (push _ (λ ρ=>FQ.Frame) _ Prog.empty (qCW z.p)))
private def qbw:z.qbq:=by
 refine (imB1 (adB1 MB z.p) _).pick ?_
 exact λ ρ=>Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2)
private def qbF:z.qbq:=by
 refine (imB1 (adB1 (adB1 (adB1 MB (qCW z.p)) z.qbw) z.qbw) _).pick ?_
 exact λ ρ=>ρ.1.2.prod ρ.2
private def qa6:SB.{1}:=
 (readType ((ρ:(_:PUnit.{1})×FQ.Frame)×Shape ρ.2.g) (λ ρ=>Bundle ρ.1.2.C ρ.2) (push _ (λ ρ=>Shape ρ.2.g) _ (push _ (λ ρ=>FQ.Frame) _ Prog.empty (qCW z.p)) z.qbF))
private def qa5 (k:z.qa0):z.qa6:=by
 refine (imB1 (adB1 (adB1 MB z.p) k) _).pick ?_
 exact λ ρ=>Script.note (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2) ρ.2
private lemma qar (v:View) (k:z.qa0):
 (z.I0 v).note k=z.qa5 k:=rfl
private abbrev qbm (v:View):(z.input v).Reg:=
 ⟨z.qbF,(z.I0 v).zcm.property⟩
private lemma qaD (v:View) (a:z.qbC):
  z.NA v a =
  (z.fuel v).ingot (a:=z.qbm v) (z.qa5 (z.qa3 a)):=by
 unfold Playhouse.NA Performance.MC Mill.useOre
 rw[z.qaq v,z.qar v]
 rfl
private lemma qaB (a:z.qbC):(z.input .mid).Fine
  (a:=z.qbm .mid) (z.qa5 (z.qa3 a)):=by
 rw[← z.qar .mid]
 exact(z.I0 .mid).qAL _
private lemma qaA (a:z.qbC):
  z.chute.drop (a:=z.qbm .mid)
   ((z.fuel .high).ingot (a:=z.qbm .high) (z.qa5 (z.qa3 a))) =
   (z.fuel .mid).ingot (a:=z.qbm .mid) (z.qa5 (z.qa3 a)):=
 z.chute.drop_ingot (z.qaB a)
lemma qv8 (a:z.qbC):
  z.chute.drop (a:=z.qbm .mid) (z.NA .high a)=z.NA .mid a:=
 by
  exact (HY (z.chute.drop (a:=z.qbm .mid)) (z.qaD .high a)).trans
   ((z.qaA a).trans (z.qaD .mid a).symm)
private def qbf:z.qbq:=by
 refine (imB1 (adB1 MB z.p) _).pick ?_
 exact λ ρ=>Scenery.Raw ρ.2.toScenery (Production.shard ρ.2)
private def qbj:z.qbq:=by
 refine (imB1 (adB1 (adB1 (adB1 MB (qCW z.p)) z.qbf) z.qbf) _).pick ?_
 exact λ ρ=>ρ.1.2.prod ρ.2
private abbrev qbk (v:View):(z.input v).Reg:=
 ⟨z.qbf,(z.rawWire v).property⟩
private abbrev qbh (v:View):(z.input v).Reg:=
 ⟨z.qbj,((z.input v).pair (z.rawWire v) (z.rawWire v)).property⟩
private def qa8:SB.{0}:=Pin21.obj (adB1 MB z.p)
 (λ (ρ:(_:Unit)×Production)=>Scenery.Pad ρ.2.toScenery)
private def qcC:z.qa8:=(by refine(imB1 (adB1 MB z.p) _).pick ?_;exact(λ ρ=> @OfNat.ofNat (Scenery.Pad ρ.2.toScenery) (nat_lit 0) (@Fin.instOfNat ρ.2.pad (((λ hpb0=>Scenery.pad_pos hpb0.snd.toScenery):∀ (ρ:(_:PUnit.{1})×Production),NeZero ρ.2.pad) ρ) (nat_lit 0))))
private def qaZ:SB.{0}:=
 (readType ((ρ:(ρ:(_:PUnit.{1})×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λ ρ=>ρ.1.2.Hom ρ.2) (push _ (λ ρ=>Shape ρ.1.2.g) _ (push _ (λ ρ=>Shape ρ.2.g) _ (push _ (λ ρ=>FQ.Frame) _ Prog.empty (qCW z.p)) (z.qbw)) (z.qbf)))
private def qbd:z.qaZ:=by
 refine (imB1 (adB1 (adB1 MB z.p) z.qcC) _).pick ?_
 exact λ ρ=>Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2
private lemma qat(v:View):(z.I0 v).pick 0=z.qbd:=rfl
private abbrev qa9 (v:View):(z.input v).Reg:=
 ⟨z.qbw,(z.I0 v).padWire.property⟩
private def qaG (a b:z.qbq):SB.{0}:=
 (readType ((ρ:(ρ:(_:PUnit.{1})×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λ ρ=>ρ.1.2.Hom ρ.2) (push _ (λ ρ=>Shape ρ.1.2.g) _ (push _ (λ ρ=>Shape ρ.2.g) _ (push _ (λ ρ=>FQ.Frame) _ Prog.empty (qCW z.p)) (a)) (b)))
private def qbu (a:z.qbq):z.qbq:=by
 refine (imB1 (adB1 (adB1 (adB1 MB (qCW z.p)) a) a) _).pick ?_
 exact λ ρ=>ρ.1.2.prod ρ.2
private def qbE (a b:z.qbq):z.qbq:=by
 refine (imB1 (adB1 (adB1 (adB1 MB (qCW z.p)) a) b) _).pick ?_
 exact λ ρ=>ρ.1.2.prod ρ.2
private def qaU (a b:z.qbq):z.qaG (z.qbE a b) a:=by
 refine (imB1 (adB1 (adB1 (adB1 MB (qCW z.p)) a) b) _).pick ?_
 exact λ ρ=>LinearMap.fst ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig
private def qaT(a:z.qbq):=z.qaU a a
private def qbr (a:z.qbq):z.qaG (z.qbu a) a:=by
 refine (imB1 (adB1 (adB1 (adB1 MB (qCW z.p)) a) a) _).pick ?_
 exact λ ρ=>LinearMap.snd ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig
private def qaQ (a b d:z.qbq) (g:z.qaG b d) (f:z.qaG a b):z.qaG a d:=by
 refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 MB (qCW z.p)) a) b) d) g) f) _).pick ?_
 exact λ ρ=>LinearMap.comp ρ.1.2 ρ.2
private def qbc (a b d:z.qbq) (f:z.qaG a b) (g:z.qaG a d):z.qaG a (z.qbE b d):=by
 refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 MB (qCW z.p)) a) b) d) f) g) _).pick ?_
 exact λ ρ=>LinearMap.prod ρ.1.2 ρ.2
private def qaL:z.qaG z.qbF z.qbj:=
 z.qbc z.qbF z.qbf z.qbf
  (z.qaQ z.qbF z.qbw z.qbf z.qbd (z.qaT z.qbw))
  (z.qaQ z.qbF z.qbw z.qbf z.qbd (z.qbr z.qbw))
private lemma qao (v:View):
 @Knobs.fst (z.input v).knobs (z.rawWire v) (z.rawWire v)=z.qaT z.qbf:=rfl
private lemma qan (v:View):
  ((z.I0 v).pick 0).prod ((z.I0 v).pick 0)=z.qaL:=by
 rw[z.qat v]
 rfl
lemma qv6 (a:z.qbC):
  z.chute.drop (a:=z.qbh .mid) (z.pins .high a) =
   z.pins .mid a:=by
 unfold Playhouse.pins
 rw[z.qan .high,z.qan .mid, <- z.qv8]
 exact z.chute.drop_image (a:=z.qbm .mid) (b:=z.qbh .mid)
  (z.NA .high a) z.qaL
lemma qv5 (a:z.qbC):
  z.chute.drop (a:=z.qbk .mid) (z.pin .high a)=z.pin .mid a:=by
 unfold Playhouse.pin
 rw[z.qao .high,z.qao .mid, <- z.qv6]
 exact z.chute.drop_image (a:=z.qbh .mid) (b:=z.qbk .mid)
  (z.pins .high a) (z.qaT z.qbf)
private def spot (v:View) (x:ND ℝ):(z.fuel v).C.Zone (z.qbk v):=
 (z.piece.plates v .solo).v x
private def cue(x:ND ℝ):z.qbC:=z.t.cube x
private lemma qc8 (v:View) (wx:z.W x):
  z.spot v x=z.pin v (z.cue x):=
 z.signed.solo v wx
private lemma qc5 (wx:z.W x):
  z.chute.drop (a:=z.qbk .mid) (z.spot .high x)=z.spot .mid x:=by
 exact (HY (z.chute.drop (a:=z.qbk .mid)) (z.qc8 .high wx)).trans
  ((z.qv5 (z.cue x)).trans (z.qc8 .mid wx).symm)
private lemma qc9 (wx:z.W x):
  (Cable.plain z.chute (z.qbk .mid)).zip (z.spot .high x)=z.spot .mid x:=
 (Cable.zOY (c:=z.chute) (a:=z.qbk .mid) (z.spot .high x)).trans (z.qc5 wx)
def solo (wx:z.W x):Shuttle z.chute (z.H.V x) (z.S.V x) where
 toCable:=Cable.plain z.chute (z.qbk .mid)
 num:=z.qc9 wx
 den:=Cable.zOW _
local instance localH:(z.H.V x).Lucid:=⟨rfl⟩
local instance localS:(z.S.V x).Lucid:=⟨rfl⟩
local instance localM:(z.M.V x).Lucid:=⟨rfl⟩
def choir (wx:z.W x):Shuttle z.chute ((z.H.V x).pow T0) (z.M.V x) where
 toCable:=((z.solo wx).pow T0).toCable
 num:=((z.solo wx).pow T0).num.trans (by
  rw[Obj.pi_num]
  · exact (z.signed.chorus .mid wx).symm
  · exact T4 λ J _ _=>C4 (z.S.V x) J)
 den:=by
  let:=Obj.Lucid.pow (z.H.V x) T0
  rw[Obj.Lucid.den,Cable.zOW]
def link (wx:z.W x):Relay z.chute T0 (z.H.V x) (z.M.V x):=
 Relay.lift (z.choir wx)
private lemma qcD {G:TD} {K:HX.Sig G} {C:HX G K}
  (w:K.Wire) (U:C.Zone (Knobs.prod w w)):
  U.image ((Knobs.id w).prod (Knobs.id w))=U:=by
 apply Zone.ext;intro t;simp[db6,act_prod]
private def qaV:z.qaG z.qbf z.qbf:=by
 refine (imB1 (adB1 (adB1 MB (qCW z.p)) z.qbf) _).pick ?_
 exact λ ρ=>LinearMap.id
private def qdh:z.qaG z.qbj z.qbj:=
 z.qbc z.qbj z.qbf z.qbf
  (z.qaQ z.qbj z.qbf z.qbf z.qaV (z.qaT z.qbf))
  (z.qaQ z.qbj z.qbf z.qbf z.qaV (z.qbr z.qbf))
private def qcY (U:(z.fuel .high).C.Zone (z.zoom.up (z.qbh .mid))):
  (z.fuel .high).C.Zone (z.zoom.up (z.qbh .mid)):=
 Zone.image (C:=(z.fuel .high).C) (A:=z.zoom.up (z.qbh .mid)) (B:=z.zoom.up (z.qbh .mid)) U
  z.qdh
private lemma qcZ (U:(z.fuel .high).C.Zone (z.zoom.up (z.qbh .mid))):
  z.qcY U=U:=
 qcD (C:=(z.fuel .high).C) (z.zoom.up (z.qbk .mid)) U
private lemma qdb:
 ((Cable.plain z.chute (z.qbk .mid)).prod
  (Cable.plain z.chute (z.qbk .mid))).out=z.qdh:=rfl
private lemma qc1 (U:(z.fuel .high).C.Zone (z.zoom.up (z.qbh .mid))):
  ((Cable.plain z.chute (z.qbk .mid)).prod
   (Cable.plain z.chute (z.qbk .mid))).zip U =
  z.chute.drop (a:=z.qbh .mid) U:=
 by
  unfold Cable.zip
  rw[z.qdb]
  exact HY (z.chute.drop (a:=z.qbh .mid)) (z.qcZ U)
lemma send_anchor (wx:z.W x) (wy:z.W y) (R:((HX.Obj.prod (z.H.V x) (z.H.V y))).Sub):
  (((z.solo wx).prod (z.solo wy)).send R).zone =
  z.chute.drop (a:=z.qbh .mid) R.zone:=by
 exact z.qc1 R.zone
lemma qwx (wx:z.W x) (i:T0):
   Descends (z.M.V x) (z.S.V x) (z.ear .mid i):=by
 constructor
 · change (z.M.v x).image _<=(z.S.V x).num
   rw[z.signed.chorus .mid wx,dcP]
   intro p hp
   have:z.M.G.Small T0:=inferInstance
   rw[Zone.mem_pi] at hp
   · exact hp i
   · exact T4 λ J _ _=>C4 _ J
   · exact T4 λ J _ _=>C4 _ J
 ·rw[Obj.Lucid.den,Zone.image_bot]
def listen(wx:z.W x) (i:T0):=(z.qwx wx i).hom
lemma SU (wx:z.W x) (i:T0) (u:(z.M.V x).El ⊤):
  ((z.listen wx i) u).raw=u.raw.eval i:=
 Obj.El.raw_hom _ _
lemma qSN (wx:z.W x) (i:T0):
  (z.choir wx).run (z.solo wx) (Hom.eval (λ _=>z.H.V x) i)=z.listen wx i:=by
 apply Shuttle.Knot.run
 exact⟨Spell.eval _ i,Spell.ofDesc (z.qwx wx i),(z.solo wx).qyI i⟩
lemma heard (wx:z.W x) (wy:z.W y)
  {f:(WD (z.H.V x) (z.H.V y))} {g:(WD (z.S.V x) (z.S.V y))} {b:(WD (z.M.V x) (z.M.V y))}
  (fg:(z.solo wx).run (z.solo wy) f=g)
  (ears:∀ i,(z.listen wy i).comp b=g.comp (z.listen wx i)):
  (z.link wx).Runs (z.link wy) f b:=by
 have:z.M.G.Small T0:=inferInstance
 unfold Relay.Runs link;rw[Relay.qRK]
 apply Hom.ext;intro u
 apply Obj.El.raw_inj.mp
 refine Pin.pi_ext (C:=z.M.C) (s:=⊤) (W:=λ _:T0=>z.S.w)
  (λ i=> ?_) (T4 λ J _ _=>C4 _ J)
 rw[←z.SU wy, <-z.SU wy, <-Hom.comp_apply,←Hom.comp_apply,ears,
  <-fg,←z.qSN wy, <-z.qSN wx,
  <-Shuttle.run_comp,←Shuttle.run_comp]
 rw[show (Hom.eval (λ _=>z.H.V y) i).comp (f.pow T0) =
  f.comp (Hom.eval _ i) from Hom.ext λ _=>by simp]
lemma qSn (wx:z.W x) (wy:z.W y)
   {f:(WD (z.H.V x) (z.H.V y))} {g:(WD (z.S.V x) (z.S.V y))} {b:(WD (z.M.V x) (z.M.V y))}
   (a:z.qbC)
   (hf:f.graph.zone=z.pins .high a)
   (hg:g.graph.zone=z.pins .mid a)
   (ears:∀ i,b.graph.zone.image ((z.ear .mid i).prod (z.ear .mid i))<=g.graph.zone):
   (z.link wx).Runs (z.link wy) f b:=by
 apply z.heard (g:=g)
 · apply Hom.graph_injective
   apply db1
   rw[←Shuttle.zwh,z.send_anchor,hf,hg]
   exact z.qv6 _
 · intro i;apply Hom.ext;intro u
   rw[Hom.comp_apply,Hom.comp_apply,eq_comm,←Hom.pair_mem_graph,←Obj.El.raw_sub_mem]
   apply ears i
   apply db6.mpr
   refine ⟨(u.pair (b u)).raw,by rw[Obj.El.raw_sub_mem];simp, ?_⟩
   simp[act_prod,listen]
private def qav(s:Slot) (x:ND ℝ) (A:z.qaN):z.qbC:=z.t.card s x A
private lemma qbP (v:View) (hs:z.qaS s) (wx:z.W x):
  Showpiece.Imprint z.toPlayhouse v (z.qav s x 1)
   (λ r=>((z.piece.plates v r).ev s x).graph.zone):=
 z.signed.ev v (Or.inr hs) wx
private lemma qak (v:View) (hs:z.qaY s) {A:z.qaN} (ha:z.qaP A):
  Showpiece.Imprint z.toPlayhouse v (z.qav s s.mu A)
   (λ r=>((z.piece.plates v r).br s A).graph.zone):=
 z.signed.br v hs ha
private lemma qcz(hs:z.qaY s):z.W s.mu:=Params.Live.mu (z:=z.M.toParams) hs
lemma Vg (hs:z.qaS s) (wx:z.W x):
  (z.link wx).Runs (z.link (z.lit.g7 hs)) (z.H.ev s x) (z.M.ev s x):=by
 have p:=z.qbP .high hs wx
 have q:=z.qbP .mid hs wx
 exact z.qSn (g:=z.S.ev s x) _ _ (z.qav s x 1) p.solo q.solo q.ear
lemma qSd (hs:z.qaY s) {A:z.qaN} (ha:z.qaP A):
  (z.link (z.qcz hs)).Runs (z.link (z.qcz hs)) (z.H.br s A) (z.M.br s A):=by
 have p:=z.qak .high hs ha
 have q:=z.qak .mid hs ha
 exact z.qSn (g:=z.S.br s A) _ _ (z.qav s s.mu A) p.solo q.solo q.ear
private def qai:SB.{0}:=
 Pin21.obj (adB1 MB z.p) (λ (ρ:(_:Unit)×Production)=>Scenery.Beam ρ.2.toScenery)
private def qaJ (A:z.qaW):z.qai:=by
 refine (imB1 (adB1 (adB1 MB z.p) A) _).pick ?_
 exact λ ρ=>ρ.2
private def qbx (A:z.qaW):z.qaG z.qbf z.qbf:=by
 refine (imB1 (adB1 (adB1 MB z.p) (z.qaJ A)) _).pick ?_
 exact λ ρ=>Scenery.strut ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2
section
open NSA.ShelfModel NSA.Tiny NumberField
open scoped Classical
private abbrev qaa:=
 (ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K)×Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K
private def qbz (ρ:{ ρ:qaa // Finite ρ.1.1.2 }):=
 letI:=ρ.2
 letI:=Fintype.ofFinite ρ.1.1.1.2
 ρ.1.1.2.table ρ.1.2
set_option maxHeartbeats 950000 in
private def qbB (A:z.qa4):z.qaW:=
 Prog.read { ρ:qaa // Finite ρ.1.1.2 }
  (λ ρ=>Matrix (ρ.1.1.1.2×Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.2×Arch ρ.1.1.1.1.2.K) ℤ)
  qbz
  (assumeProof qaa (λ ρ=>Finite ρ.1.1.2) (IsHFinite z.sound.L)
    (push _ _ z.qa4 (push _ _ z.sound.k.kits (push _ _ (ND Type) (push _ _ (ND StationField)
     Prog.empty z.sound.k) z.sound.L) z.sound.kit) A) z.finish.finite.out) z.qaW (by
  refine zc λ j=>zx z.sound.k (zs StationField) λ ak hk=>zx z.sound.L (zs Type) λ al hl=>
    zd z.sound.kit (NF.rep_kits hk) λ r u hu=>
    zd A (NF.rep_mat (hk.reidx r) (hl.reidx r) (hl.reidx r)) λ s v hv=>
    zp z.finish.finite.out (rep_finite ((hl.reidx r).reidx s)) λ t ht=>zb ?_
  have hk':=((hk.reidx r).reidx s).reidx t
  have hl':=((hl.reidx r).reidx s).reidx t
  refine zg (j:=t.stage)
    (s:=λ i=>⟨⟨⟨⟨⟨(),ak (r (s (t i)))⟩,al (r (s (t i)))⟩,u (s (t i))⟩,v (t i)⟩,ht i⟩) ?_ ?_
  · refine models_assumeProof qaa (λ ρ=>Finite ρ.1.1.2) _ _ _
     (λ i=>⟨⟨⟨⟨(),ak (r (s (t i)))⟩,al (r (s (t i)))⟩,u (s (t i))⟩,v (t i)⟩) ht ?_
    exact zm (zm (zm (zm zk hk') hl') ((hu.reidx s).reidx t)) (hv.reidx t)
  ·exact Params.rep_gridAt (α:=ℤ) (rep_prod hl' (NF.rep_arch hk')))
end
section
open Dense
private def qaX:SB:=by
 refine Pin21.obj (ad (ad MB z.sound.L) z.sound.k) ?_
 exact λ ρ=>Layout (ρ.1.2×Arch ρ.2.K) (Nat.log 2 (Nat.card (ρ.1.2×Arch ρ.2.K)))
private def qbp:z.qaX:= @Classical.ofNonempty z.qaX
 (show Nonempty z.finish.layouts from inferInstance)
open scoped Matrix in
private def qbb (i:z.Zb):z.qaW:=
 (by refine(im (ad (ad (ad (ad MB z.sound.L) z.sound.k) i) z.qbp) _).pick ?_;exact(λ ρ=>let m:=if ρ.1.2.1.val=Nat.log 2 (Nat.card (ρ.1.1.1.2×Arch ρ.1.1.2.K)) then Layout.qxv ρ.2 ρ.1.2.2.1 else Layout.qBW ρ.2 ρ.1.2.1.val ρ.1.2.2.1 ρ.1.2.2.2.1;if ρ.1.2.2.2.2=true then (Mic.mat m)ᵀ else Mic.mat m))
end
private lemma qaE {G:TD} {K:HX.Sig G} {C:HX G K} (w:K.Wire)
 (f:K.Arr w w) (u:C.Pin ⊤ w):
 C.act (Knobs.id w) (C.act f u)=C.act f (C.act (Knobs.id w) u):=by simp
private lemma qcw (A:z.qaW) (u:(z.fuel .high).C.Pin ⊤ (z.zoom.up (z.qbk .mid))):
  (z.fuel .high).C.act (A:=z.zoom.up (z.qbk .mid)) (B:=z.zoom.up (z.qbk .mid)) z.qaV
   ((z.fuel .high).C.act (A:=z.zoom.up (z.qbk .mid)) (B:=z.zoom.up (z.qbk .mid)) (z.qbx A) u) =
  (z.fuel .high).C.act (A:=z.zoom.up (z.qbk .mid)) (B:=z.zoom.up (z.qbk .mid)) (z.qbx A)
   ((z.fuel .high).C.act (A:=z.zoom.up (z.qbk .mid)) (B:=z.zoom.up (z.qbk .mid)) z.qaV u):=
 qaE (C:=(z.fuel .high).C) (z.zoom.up (z.qbk .mid)) (z.qbx A) u
private lemma qcq (wx:z.W x) (wy:z.W y) (A:z.qaW)
  (hf:Descends (z.H.V x) (z.H.V y) (z.strut .high A))
  (hg:Descends (z.S.V x) (z.S.V y) (z.strut .mid A)):
  (z.solo wx).Knot (z.solo wy) hf.hom hg.hom:=by
 refine ⟨Spell.ofDesc hf,Spell.ofDesc hg,λ u=> ?_⟩
 exact z.qcw A u
lemma link_strut (wx:z.W x) (wy:z.W y)
   (A:z.qaW)
   (hf:Descends (z.H.V x) (z.H.V y) (z.strut .high A))
   (hg:Descends (z.S.V x) (z.S.V y) (z.strut .mid A))
   (hb:Descends (z.M.V x) (z.M.V y) (z.bank .mid .big A)):
   (z.link wx).Runs (z.link wy) hf.hom hb.hom:=by
 apply z.heard (g:=hg.hom)
 · exact (z.qcq wx wy A hf hg).run
 · intro i
   apply Hom.ext;intro u
   apply Obj.El.raw_inj.mp
   rw[Hom.comp_apply,Hom.comp_apply,z.SU,Obj.El.raw_hom,Obj.El.raw_hom,z.SU]
   exact Pin.eval_act_block (C:=z.M.C) (W:=λ _:T0=>z.S.w)
    (Z:=λ _=>z.S.w) (f:=λ _=>z.strut .mid A) (x:=u.raw) (i:=i)
    (T4 λ J _ _=>C4 _ J) (T4 λ J _ _=>C4 _ J)
    (T4 λ J _ _=>C4 _ J)
lemma zdG {A:z.qa4} (h:z.H.Pass x y A):z.M.Pass x y A:=
 by
  have lx:z.W x:=h.left
  have ly:z.W y:=h.right
  have ok:NF.OK A:=h.ok
  have cov:AlmostLE (EjS 50).v (x+NF.ht A/z.sound.n) y:=h.covers
  refine ⟨lx,ly,ok,?_⟩
  have e:EjS 17<=EjS 50:=(CX (by decide:17<50)).le
  exact AlmostLE.shrink cov (dcc.mp e)
lemma KO {A:z.qa4} (p:z.H.Pass x y A):
  (z.link p.left).Runs (z.link p.right) (z.H.vx x y A) (z.M.vx x y A):=by
 obtain ⟨hf,ef⟩:=z.H.vx_desc p
 obtain ⟨hg,_⟩:=z.S.vx_desc (z.zdG p)
 obtain ⟨hb,eb⟩:=z.M.vx_desc (z.zdG p)
 rw[ef,eb]
 exact z.link_strut _ _ (z.qbB A) hf hg hb
lemma one:z.W 1:=⟨XZ,z.M.d.mod_one⟩
abbrev line:=z.link z.one
abbrev qcK:ND ℕ:=by
 refine (im (ad MB (z.qaI.mid z.qbo).v) _).pick ?_
 exact λ ρ=> ⌈ρ.2^2⌉₊ + 2
private lemma qcL:z.W z.qcK:=z.lit.stage
abbrev box:=z.link z.qcL
private lemma qcW(v:View):(z.raw v).ports=z.qcK:=rfl
private lemma qcX (v:View) (i:z.Zb):
 (z.raw v).paddle i=z.qbb i:=rfl
private lemma qct (v:View) (r:Rack) (i:z.Zb):
  Descends ((z.piece.plates v r).V 1) ((z.piece.plates v r).V z.qcK)
   (z.bank v r (z.qbb i)):=by
 rw[← z.qcW v, <- z.qcX v]
 exact(z.Kh v r).TG i
private lemma qae (v:View) (r:Rack) (i:z.Zb):
 (z.Kh v r).ad i=(z.qct v r i).hom:=rfl
private lemma qaf (i:z.Zb):
  z.line.Runs z.box (z.qct .high .solo i).hom (z.qct .mid .big i).hom:=
 z.link_strut z.one z.qcL (z.qbb i)
  (z.qct .high .solo i) (z.qct .mid .solo i) (z.qct .mid .big i)
lemma qSb (i:z.Zb):
  z.line.Runs z.box (z.upper.ad i) (z.lit.ad i):=
 by
  erw [z.qae .high .solo i,z.qae .mid .big i]
  exact z.qaf i
end EllipticRank.Desk.Roost
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
namespace EllipticRank.Desk
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable(z:Roost){x y:(ND ℝ)}{s:Slot}
abbrev K:=z.Yb
instance midK:View.mid.level.Small z.K:=
 W3 (z.qk.mono (CX (by decide:14<17)).le)
instance highK:View.high.level.Small z.K:=midK z |>.mono (CX (by decide:17<50)).le
abbrev sockets:=z.line.pow z.K
private def qdE(n:ND ℕ):z.qa4:=z.sound.k.nn n•1
private def qdA (j:ND ℕ):z.qaN:=by
 classical
 refine (im (ad (ad (ad (ad MB z.sound.k) z.sound.L) z.ribbon) j) _).pick ?_
 exact λ ρ σ=>if ρ.1.2 σ % 2^(ρ.2+1)<2^ρ.2 then 0 else 1
private def qdz (x:ND ℝ):ND ℕ:=by
 refine (im (ad (ad MB x) z.sound.n) _).pick ?_
 exact λ ρ=>2 ^ ⌊ρ.1.2*(ρ.2:ℝ)/Real.log 2⌋₊
lemma zsV (i:z.K):
  z.line.Runs z.box (z.H.jA i) (z.M.jA i):=
 z.KO (y:=z.qcK) (A:=z.qdE (Square.base z.sound.n^hval i))
  (z.H.zK z.upper.stage i)
lemma zsW:
  z.sockets.Runs z.box (z.H.parcel z.H.ports) (z.M.parcel z.M.ports):=by
 unfold Plates.parcel
 exact Relay.Runs.copi (I:=z.K) (p:=z.line) (q:=z.box)
  (a:=λ i=>z.H.jA i) (b:=λ i=>z.M.jA i) z.zsV
  z.H.pE z.M.pE
private lemma qdB {G:TD} {K:HX.Sig G} {C:HX G K} {X Y:C.Obj}
  (f:WD X Y) (r:f.Bijective):
  (f.comp (f.inv r)=Hom.id Y)/\((f.inv r).comp f=Hom.id X):=
 ⟨Hom.ext λ x=>by simp,Hom.ext λ x=>by simp⟩
lemma zs0:z.box.Runs z.sockets z.upper.T6 z.lit.T6:=
 z.zsW.inverse (qdB (z.H.parcel _) (z.upper.CV z.upper.stage)).1
  (qdB (z.M.parcel _) (z.lit.CV z.lit.stage)).2
lemma zsR (hs:z.qaS s) (tag:Hy (Fin 4)) (j:(ND ℕ)):
   z.box.Runs (z.link (z.lit.g7 hs))
    (Marquee.Q8 (z:=z.H) z.ribbon s tag j)
    (Marquee.Q8 (z:=z.M) z.ribbon s tag j):=by
 unfold Marquee.Q8
 have h:=z.Vg (x:=z.qcK) hs z.lit.stage
 by_cases e:tag=std 3/\z.qaY s
 · rw[SJ (show tag=std 3/\z.H.Live s from e),SJ (show tag=std 3/\z.M.Live s from e)]
   exact (z.qSd (A:=z.qdA j) e.2 (Params.Ribbon.dO (z:=z.M.toParams) z.ribbon j)).comp h
 · rw[BJ (show ¬(tag=std 3/\z.H.Live s) from e),BJ (show ¬(tag=std 3/\z.M.Live s) from e)]
   exact h
private lemma qdu {x:ND ℝ} (wx:z.W x) {A:z.qa4} (p:z.H.Pass x z.qcK A):
  (z.link wx).Runs z.box (z.H.vx x z.H.ports A) (z.M.vx x z.M.ports A):=
 z.KO p
lemma zsX (tag:Hy (Fin 4)) (pad:z.Zb) (j:(ND ℕ)) (s:Slot) (i:z.K):
   z.line.Runs z.box (z.upper.pick z.ribbon tag pad j s i) (z.lit.pick z.ribbon tag pad j s i):=by
 unfold Marquee.pick
 by_cases h0:tag=std 0
 · rw[SJ h0,SJ h0]
   exact z.qSb pad
 rw[BJ h0,BJ h0]
 by_cases h:tag≠std 1/\z.qaS s
 · rw[SJ (show tag≠std 1/\z.H.Extra s from h),SJ (show tag≠std 1/\z.M.Extra s from h)]
   exact (z.qdu (x:=s.mu) (A:=(1:z.qa4)) (z.lit.g7 h.2) (z.upper.session h.2)).comp
    ((z.zsR h.2 tag j).comp (z.zsV i))
 · rw[BJ (show ¬(tag≠std 1/\z.H.Extra s) from h),BJ (show ¬(tag≠std 1/\z.M.Extra s) from h)]
   exact z.KO (y:=z.qcK) (A:=z.qdE (2^((2^j:ND ℕ) % Square.logUnit z.sound.n)))
    (z.H.iP z.upper.stage ((JU (KU _)).trans z.H.EB.left) j)
lemma zsY (a:z.Xz):
  z.line.Runs z.box
   (z.upper.select z.ribbon M5 o9 a)
   (z.lit.select z.ribbon M5 o9 a):=
 z.zsX (ifst a) (ifst (isnd a)) (hval (ifst (isnd (isnd a))))
  (Bench.R8 (ifst (isnd (isnd (isnd a))))) (isnd (isnd (isnd (isnd a))))
lemma zsT (a:z.Guards):z.line.Runs z.line (z.guard a) (z.shadow a):=
 (Relay.Runs.eval z.line (I:=z.K) (isnd a)).comp (z.zs0.comp (z.zsY (ifst a)))
variable{c:Quote}(h:z.M.Client c)
private def qdx (c:Quote):=
 let S:=Scale.of z.sound.bar (by rw[z.sound.size.bar];exact StageSize.R.below)
 let B:=StageSize.U.mid S
 let a:=(StageSize.U.mid B).v
 let b:=(B.mid (B.mid (B.mid S))).v
 z.qaY c.s/\quoteMesh⁻¹<=c.s.mu/\a<=c.x/\c.x<=b/\a<=c.y/\c.y<=b
lemma OA:z.M.Client c->z.H.Client c:=λ h=>(show z.qdx c from h)
abbrev Vx:=
 ((z.link (h.wide rfl).1.width).pow Quota).prod (z.link (h.wide rfl).2.width)
abbrev center:=z.link h.live.mu
abbrev extra:=z.link (x:=(z.qcK:ND ℝ)-c.s.mu) (z.lit.YA h)
abbrev oh:Relay z.chute T0 (z.H.Load c) (z.M.Load c):=
 (z.Vx h).prod (z.extra h)
include h in
private lemma qdw:
  z.H.Pass ((z.qcK:ND ℝ)-c.s.mu) z.qcK (z.qdE (z.qdz c.s.mu)):=
 z.H.VG (x:=c.s.mu) (TZ (Slot.t_pos c.s).le (HB.ell_pos c.s.I).le)
  (z.upper.YA (z.OA h)) z.upper.stage
  (show (AlmostLE _ (c.s.mu+z.H.Y9 c) z.H.ports) from by
   unfold Params.Y9;apply W5;linarith only[])
lemma zsS:((z.center h).prod (z.extra h)).Runs z.box (z.H.PM c) (z.M.PM c):=
 (z.qdu (x:=c.s.mu) (A:=(1:z.qa4)) h.live.mu ((z.OA h).live.mu.pass z.upper.stage
  (by apply W5;change c.s.mu<=z.H.ports;linarith only [HB.ell_pos c.s.I,Params.Extra.ports (Params.Live.f5 (Params.Client.live (OA z h))),Slot.ell_lt c.s]))).copair
  (z.qdu (x:=(z.qcK:ND ℝ)-c.s.mu) (A:=z.qdE (z.qdz c.s.mu))
   (z.lit.YA h) (z.qdw h))
lemma cX (z:Plates true) (c:Quote) (f:z.Cart):
  LD (λ i:Quota=>(z.br c.s (f i)).comp (z.ev c.s c.x)):=by
 refine T4 λ I _ h=> ?_
 have b:=(z.legal_br.map (C4 c.s I)).app ((G4 f).map h)
 have x:=C4 (z.X c.s) I
 exact ((((Hom.legal_comp.map (C4 (z.V c.x) I)).app x).app x).app b).app
  (C4 (z.ev c.s c.x) I)
lemma zsU {f:Arr Quota z.qaN} (hf:z.M.Filled c f):
  (z.Vx h).Runs (z.center h) (z.H.vG c f) (z.M.vG c f):=by
 have nx:=z.Vg h.live.f5 (h.wide rfl).1.width
 have ny:=z.Vg h.live.f5 (h.wide rfl).2.width
 unfold Plates.vG Plates.emitCols
 refine (Relay.Runs.neg (Relay.Runs.copi (λ i=> ?_) (cX z.H c f) (cX z.M c f))).copair ny
 exact(z.qSd h.live ((hf i).cheap h (h.wide rfl).2)).comp nx
lemma zsZ {f:Arr Quota z.qaN} (hf:z.M.Filled c f):
  (z.oh h).Runs z.sockets (z.upper.tube c f) (z.lit.tube c f):=by
 unfold Marquee.tube
 exact z.zs0.comp ((z.zsS h).comp ((z.zsU h hf).prod
  (Relay.Runs.id (z.extra h))))
end EllipticRank.Desk.Roost
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Low
open RankCircuits.NSA.Pin21 RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
include F
variable[Pages z]
lemma qFq (crew:Crew o.out):SectionPage o.out where
 unit_nonneg:=by rw[F.one];exact XZ
 dim_V_mass:=by
  intro x h1
  refine HH F.tune (@SectionPage.dim_V_mass false z _ x h1) (dds (Portal.dim (F.V x)) (F.S6 (F.tune.fix_res ?_)))
  exact EV (z:=z) ρ h1.2
 dim_V_bound_mass:=by
  intro x
  refine HH F.tune (@SectionPage.dim_V_bound_mass false z _ x) (Rules.span_le (Portal.dim (F.V x)) (F.S6 F.fix_B))
 ht_v:=crew.ht_v
 ht_den:=by have:=o.out.g_small;exact o.out.Q.ht_isWeight.bot
 vx_desc:=crew.vx_desc
 vy₂_desc:=crew.vy₂_desc
 slice_vy:=by
  intro p x y A h k
  change Mounts (o.out.vy₂ p x y A) (o.out.vy p x y A) (o.out.slice x p) (o.out.slice y p)
  have m:Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p):=
   z.slice_vy h (F.pass k)
  refine HH F.tune (m) (Rules.kK (F.film x p) (F.film y p) (F.vy₂ p x y A) (F.vy p x y A) (F.slice x p) (F.slice y p))
 vx_radix:=by
  intro x y w m h1 h2 h3 h4 h5 h6
  refine HH F.tune (@SectionPage.vx_radix false z _ x y w m h1 h2 h3 h4 h5 h6) (Rules.bij (Portal.Maps.copair (F.vx x w 1) (F.vx y w (Params.natMat z.toParams m))))
lemma qFj:ColdPage o.out where
 ev_self:=by
  intro s h1
  refine HH F.tune (@ColdPage.ev_self false z _ s h1) (EH (F.ev s _) (Portal.id _))
 ev_pi_dim_mass:=by
  intro x I _ s hx ls hs apart
  have:z.G.Small I:=F.tune.obs.small I
  have hu:LD (λ i=>(s i).mu):=λ _=>A4 λ J _ _ h=>
   G2 (λ x y:ℝ=>x*y) (U2 Stamp.t (B1 (ls J) h))
    (U2 Band.ell (U2 Stamp.toBand (B1 (ls J) h)))
  exact (Portal.Qj (λ i=>F.ev (s i) x)
   (λ _=>A4 λ J _ _ h=>B1 (z.legal_V J) (B1 (hu J) h))
   (λ _=>A4 λ J _ _ h=>B1 (o.out.legal_V J) (B1 (hu J) h))
   (λ _=>A4 λ J _ _ h=>B1 (B1 (z.legal_ev J) (B1 (ls J) h)) (C4 x J))
   (λ _=>A4 λ J _ _ h=>B1 (B1 (o.out.legal_ev J) (B1 (ls J) h)) (C4 x J))).eq
   (F.S6 ((F.tune.fix_res (a:=x) (EV (z:=z) ρ hx.2)).min
    (F.tune.qBe (g:=λ i=>(s i).mu) hu
     (λ i=>EV (z:=z) ρ (hs i).mu.2))))
   (z.ev_pi_dim_mass hx ls hs apart)
 br_one:=by
  intro s h1
  refine HH F.tune (@ColdPage.br_one false z _ s h1) (EH (F.br s _) (Portal.id _))
 br_add:=by
  intro s A B h1 h2 h3
  refine HH F.tune (@ColdPage.br_add false z _ s A B h1 h2 h3) (EH (F.br s _) (Portal.Maps.add (F.br s A) (F.br s B)))
 br_mul:=by
  intro s A B h1 h2 h3
  refine HH F.tune (@ColdPage.br_mul false z _ s A B h1 h2 h3) (EH (F.br s _) (Portal.Maps.comp (F.br s A) (F.br s B)))
 br_full:=by
  intro s A h1 h2 h3
  refine HH F.tune (@ColdPage.br_full false z _ s A h1 h2 h3) (Rules.bij (F.br s A))
 ev_vx:=by
  intro s x y A h1 h2
  refine HH F.tune (@ColdPage.ev_vx false z _ s x y A h1 (F.pass h2)) (EH (Portal.Maps.comp (F.ev s y) (F.vx x y A)) (Portal.Maps.comp (F.br s (Params.vert z.toParams A)) (F.ev s x)))
 res_ev:=by
  intro s t x h1 h2 h3
  refine HH F.tune (@ColdPage.res_ev false z _ s t x h1 h2 h3) (EH (Portal.Maps.comp (F.res s t) (F.ev s x)) (F.ev t x))
 res_br:=by
  intro s t A h1 h2 h3
  refine HH F.tune (@ColdPage.res_br false z _ s t A h1 h2 h3) (EH (Portal.Maps.comp (F.res s t) (F.br s A)) (Portal.Maps.comp (F.br t A) (F.res s t)))
 rad_on:=by
  intro s h1
  refine HH F.tune (@ColdPage.rad_on false z _ s h1) (so (F.V s.mu) (F.rad s) (λ I=>B1 (o.out.legal_rad I) (C4 s I)))
 rad_rank_mass:=by
  intro s l r h1 h2
  refine HH F.tune (@ColdPage.rad_rank_mass false z _ s l r h1 h2) (dds (dc2 (dcA (Portal.Maps.sub (F.rad s r) (F.rad s l)))) (F.S6 (F.tune.fix_res ?_)))
  exact EV (z:=z) ρ (Grow.trans (ddf ((s.abs_muOn l r).trans (le_abs_self _))) h1.mu.2)
 res_rad:=by
  intro s t h1 h2 a
  refine HH F.tune (@ColdPage.res_rad false z _ s t h1 h2 a) (EH (Portal.Maps.comp (F.res s t) (F.rad s a)) (Portal.Maps.comp (F.rad t a) (F.res s t)))
 rad_br:=by
  intro s A h1 h2 a
  refine HH F.tune (@ColdPage.rad_br false z _ s A h1 h2 a) (EH (Portal.Maps.comp (F.rad s a) (F.br s A)) (Portal.Maps.comp (F.br s A) (F.rad s a)))
end Low.Render
namespace Desk
open RankCircuits NSA Growth ScaleSeq HX Casting Square FQ Flux
private lemma zjx {z:Input} {m:Mill z} {V Z:m.C.Obj}
  {I K:SB.{0}} [z.G.Small I] [z.G.Small K] (t:(WD Z (V.pow K))):
  probe (I:=I) t ⊥ = t.ker.pow I:=by
 rw[probe,Obj.Sub.pow,Obj.Sub.pi_bot,zKe,L9,Obj.Iso.preimage_eq,
  Hom.image_bot,Hom.preimage_bot,Hom.pow_ker]
namespace Roost
variable(z:Roost){c:Quote}{f:Arr Quota z.qaN}
abbrev high:=(z.fuel .high).toMill
abbrev mid:=(z.fuel .mid).toMill
abbrev total:=(z.H.V 1).pow T0
abbrev qT (c) (f:Arr Quota z.qaN):(WD (z.H.Load c) ((z.H.V 1).pow z.K)):=
 z.upper.tube c f
abbrev toll (c) (f:Arr Quota z.qaN) (Y:z.total.Sub):=
 charge z.high (probe (z.qT c f) Y)
@[simp] theorem Zv:(hcard T0:(ND ℝ))=Ej 12:=by
 unfold Ej T0;simp
lemma zIV (h:z.M.Client c) (f):
  z.toll c f ⊥ = z.H.G.res (Ej 12)*z.H.costCart c f ⊥ := by
 rw[toll,zjx,Pw,Zv]
 exact HY (_ * ·) (z.upper.zjz (z.OA h) f)
abbrev enter(Y:z.total.Sub):(z.M.V 1).Sub:=z.line.send Y
lemma zIU (h:z.M.Client c) (hf:z.M.Filled c f) (Y):
  (AlmostEq z.M.G.v ((z.toll c f Y).val) ((charge z.mid ((z.lit.tube c f).preimage ((z.enter Y).pow z.K))).val)):=by
 have e:=(z.oh h).zwo z.line (z.qT c f) Y
 have t:=z.zsZ h hf
 unfold Relay.Runs at t
 rw[t] at e
 erw [enter, <-e]
 exact(z.oh h).ht_send _
lemma zIT (h:z.M.Client c) (hf:z.M.Filled c f):
  (AlmostEq z.M.G.v ((z.toll c f ⊥).val) ((z.M.costCart c f ⊥).val)):=by
 have a:=z.zIU h hf ⊥
 erw [enter,Relay.send_bot,Obj.Sub.pow,Obj.Sub.pi_bot,Hom.preimage_bot] at a
 erw [← z.lit.zjz h f]
 exact a
lemma zJE (h:z.M.Client c) (hf:z.M.Filled c f):
  (AlmostEq z.M.G.v (Ej 12*(z.H.costCart c f ⊥).val) ((z.M.costCart c f ⊥).val)):=by
 have a:=z.zIT h hf
 rw[z.zIV h f,T2] at a
 have b:(AlmostEq z.M.G.v (Ej 12*(z.H.costCart c f ⊥).val) ((z.H.G.res (Ej 12)).val*(z.H.costCart c f ⊥).val)):=by
  change (Much _ (_ - _) 1)
  rw[←sub_mul]
  have p:z.H.G.Mod (Ej 12):=
   (show (EjS 12).Mod (Ej 12) from (HQ _).2).mono (CX (by decide:12<50)).le
  exact Scale.Tiny.mono (Scale.Tiny.mul_mod (A1 p) (z.H.costCart c f ⊥).mod)
   (CX (by decide:17<50)).le
 exact AlmostEq.trans b a
end EllipticRank.Desk.Roost
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.Legal-> LD,NSA.Testable-> ZF
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth ScaleSeq HX Lab HX.Obj Tally Dither
def qf5{X:SB.{0}}(Y:SB.{0})(p:HPerm X):HPerm (ProdObj X Y):=by
 refine(im (ad (ad (ad MB X) Y) p) _).pick ?_
 exact λt=>Equiv.prodCongr t.2 (Equiv.refl t.1.2)
lemma qgb{X Y:SB.{0}}(p:HPerm X)(w:ProdObj X Y):
  ifst (qf5 Y p w)=p (ifst w):=by
 refine(ask (ad (ad (ad (ad MB X) Y) p) w) _).use ?_
 intro;rfl
lemma qgd{X Y:SB.{0}}(p:HPerm X)(w:ProdObj X Y):
  isnd (qf5 Y p w)=isnd w:=by
 refine(ask (ad (ad (ad (ad MB X) Y) p) w) _).use ?_
 intro;rfl
namespace Stock
variable{G:Scale}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}{V:C.Obj}
variable{T:SB.{0}}[HFinite T][ZF T][Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
omit [Deep G] in
lemma zbn(U W:E.Ray):(U.overR W)^2<=U.d2 W:=by
 rw[<-XU (U.d2 W)]
 apply cs_of_quad
 intro t
 refine Stat.le (ddN (Ray.stat_over U W) (2*t)) (Stat.add
  (ddN (Ray.stat_d2 U W) (t*t)) (stat_one E)) ?_
 intro w
 have x:= @S7 G κ C (E.V w) (U w) (W w) (stageOf (U w) (W w))
 have y:= @Stage.Eval.y G κ C (E.V w) (U w) (W w) (stageOf (U w) (W w))
 have g:=C6 t
 refine C7 _ (Stage.le (KX (Stage.Eval.over x y)
  (Stage.Scalar.mul (C6 2) g))
  (W9 (KX (dem x y) (Stage.Scalar.mul g g)) Stage.dim)) ?_
 intro x y _ _
 rcases le_total (x-y) 0 with e|e
 · rw[max_eq_right e];nlinarith only [KU (t.val*(x-y))]
 rw[max_eq_left e,Scale.R.val_ofNat]
 linarith only[KU (t.val*(x-y)-1)]
def repeatOn(p:HPerm T):HPerm (Samples T):=
 qf5 aZ p
omit [HFinite T] [ZF T] [Nonempty T] in
lemma zpu(p:HPerm T)(w):
 ifst (repeatOn p w)=p (ifst w):=qgb p w
omit [HFinite T] [ZF T] [Nonempty T] in
lemma zpv(p:HPerm T)(w):
 isnd (repeatOn p w)=isnd w:=qgd p w
variable(hi:Bool)(U W:(room T pos).Ray)
def BT(t:T)(i:Throw)(j:Level):V.Sub:=
 if hi then ((bins G).part i (U t) j).hi else ((bins G).part i (U t) j).lo
lemma qfm:LD (BT (pos:=pos) (T:=T) hi):=by
 refine T4 λ _ _ hu=>A4 λ _ r _ ht=>A4 λ _ u _ hi'=>
  A4 λQ v _ hj=> ?_
 have x:=((Ray.legal_val.map (hu.reindex r)).app ht).reindex u
 have p:=((((bins G).legal_part.map (C4 V Q)).app
  (hi'.reindex v)).app (x.reindex v)).app hj
 cases hi
 · exact(Sector.legal_lo.map (C4 V Q)).app p
 ·exact(Sector.legal_hi.map (C4 V Q)).app p
def corner:(room (Samples T) pos).Cut:=
 ⟨λw=>BT hi U (ifst w) (ifst (isnd w)) (level w),T4 λQ _ hw=>
  have v:=legal_isnd.map hw
  ((((qfm hi).map (C4 U Q)).app (legal_ifst.map hw)).app (legal_ifst.map v)).app
   (legal_ifst.map (legal_isnd.map v))⟩
lemma Cy(e:(RankCircuits.XTR.Lab.Ray.Near (Q3 G) U W)):
  (Much (peak G) ((corner hi U).leak (corner hi W)) ((B3 G)⁻¹)):=by
 suffices h:(bins G).ht*(B3 G*(corner hi U).leak (corner hi W)) ≤
   U.overR W+2*((bins G).err*1) by
  have e₁:Much (ruby G) (U.overR W) 1:=by
   intro k
   have a:=k.pow 2
   rw[one_pow] at a
   exact(e.mono (KE G (by decide:509300000<=509999900)))
     (a.trans (M4 (KU _) (zbn U W)))
  have e₂:Much (ruby G) (bins G).err 1:=by
   rw[err]
   change Much (ruby G) (G.res (F9/Q 509600000)) 1
   rw[Scale.res_div eC (qDeep G (by decide:509600000<=510000000))
     (λh=>h (H9 (qOne _)))]
   exact(l9 G (by decide:509300000<509600000)).divTiny (liftGrow eC)
  have e₃:Grow (ruby G) (bins G).ht⁻¹ 1:=by
   rw[ht,m9 G (by decide:509200000<=510000000),inv_inv]
   exact N4 G (by decide:509200000<=509300000)
  have e₄:=(e₁.add ((e₂.mul_bounded (Q6 _)).tiny_by (.twoBound _))).of_bound
   (TZ (GJ G).le (TZ (WA G).le (Cut.nonneg _ _))) h
  have l:=((e₄.tiny_by e₃).shrink ((KV G).expand (XW G))).mul_cancel_right
   (inv_ne_zero (WA G).ne')
  rwa [inv_mul_cancel_left₀ (GJ G).ne',mul_right_comm,mul_inv_cancel₀ (WA G).ne',dbr,dbr] at l
 have la:LD (λt i j (_:Jog)=>(BT hi U t i j).leak (BT hi W t i j)):=by
  refine T4 λ _ _ ht=>A4 λ _ u _ hi'=>A4 λQ v _ hj=> ?_
  have w:=(ht.reindex u).reindex v
  have lf (X:(room T pos).Ray):=
   ((((qfm hi).map (C4 X Q)).app w).app (hi'.reindex v)).app hj
  have e:=((Sub.legal_leak.map (C4 V Q)).app (lf U)).app (lf W)
  exact A4 λ _ r _ _=>e.reindex r
 have a:=Kj pos (λt i j _=>(BT hi U t i j).leak (BT hi W t i j)) la
 change B3 G*(corner hi U).leak (corner hi W)=_ at a
 rw[a]
 refine Stat.le (ddN (CH (E:=room T pos) (qfD (T4 λ _ _ ht=>A4 λ _ u _ hi'=>
   A4 λQ v _ hj=>(((((legal_ravg Q).app (C4 Jog Q)).app
     (E5 λ _=>(inferInstance:ZF Jog))).app (E5 _)).app (E5 _)).app
     (((la.map ((ht.reindex u).reindex v)).app (hi'.reindex v)).app hj)))) (bins G).ht)
  (Stat.add (Ray.stat_over U W) (ddN (ddN (stat_one _) (bins G).err) 2)) ?_
 intro t
 simp only[ravg_const,<-AK]
 cases hi
 · exact Bins.lo_leak ..
 ·exact Bins.hi_leak ..
lemma zkd(p):
  (corner hi U).pull (repeatOn p)=corner hi (U.pull p):=by
 apply Cut.injective;funext w
 change BT hi U (ifst (repeatOn p w)) (ifst (isnd (repeatOn p w))) (level _)=_
 rw[zpu];unfold level;rw[zpv];rfl
lemma edges(p)(fix:(RankCircuits.XTR.Lab.Ray.Near (Q3 G) ((z.X full).pull p) (z.X full))):
  (Much (peak G) ((z.tray.lo.pull (repeatOn p)).gap z.tray.lo) z.tray.share) ∧
  (Much (peak G) ((z.tray.hi.pull (repeatOn p)).gap z.tray.hi) z.tray.share):=by
 have b hi:(Much (peak G) (((corner hi (z.X full)).pull (repeatOn p)).gap (corner hi (z.X full))) z.tray.share):=by
  rw[zkd,Cut.gap,z.share]
  exact(Cy hi _ _ fix).add (Cy hi _ _ fix.symm)
 exact⟨b false,b true⟩
omit [Deep G] in
private lemma shift(X:V.Flag)(a)(m:G.Mod a):
 X+V.const a m=X.shift a m:=by (suffices q0:∀(x y:UB (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->x+a=x+a from (by have q1:=dd5 (@S7 G κ C V X X (stageOf X X)) (@dbQ _ κ C V X X (stageOf X X) _ m);have q2:=Stage.Eval.shift (@S7 G κ C V X X (stageOf X X)) _ m;exact C7 _ (Stage.Two.goal (Stage.Eval.eq_iff q1 q2)) q0));intros;rfl
lemma qv0(P:V.Sector)(f s j k)(X:V.Flag):
  P.see (dress f s j k X)=dress f s j k (P.see X):=by
 unfold dress Sector.see
 rw[shift,shift,CutMap.map_rescore,CutMap.map_shift]
open Notch
def raw(s:Bit):(room (Samples T) pos).Ray:=
 ⟨λw=>dress (Notch.dial G s) s (level w) (notch w) (U (ifst w)),T4 λQ _ hw=>
  have v:=legal_isnd.map (legal_isnd.map hw)
  (((((qOy.map (C4 V Q)).app (C4 (Notch.dial G s) Q)).app
   (C4 s Q)).app (legal_ifst.map v)).app
   (legal_hval.map (legal_isnd.map v))).app (U.legal.map (legal_ifst.map hw))⟩
lemma wrap(s):z.tune U s=z.tray.see (raw U s):=by
 apply Ray.injective
 funext w
 exact(qv0 ..).symm
lemma zmj(s p):(raw U s).pull (repeatOn p)=raw (U.pull p) s:=by
 unfold raw level notch
 apply Ray.injective
 funext w
 change dress (Notch.dial G s) s (ifst (isnd (isnd (repeatOn p w)))) (hval (isnd (isnd (isnd (repeatOn p w)))))
  (U (ifst (repeatOn p w)))=_
 rw[zpv,zpu];rfl
omit [Deep G] in
private lemma slide(A B C D F:E.Cut):
  (A⊓B⊔C).gap (A⊓D⊔F)<=B.gap D+C.gap F:=by
 have e:A.gap A=0:=by rw[Cut.gap,Cut.leak_zero AY,zero_add]
 (linarith only[Cut.gap_sup (A⊓B) C (A⊓D) F,e,Cut.gap_inf A B A D])
lemma qCw(s p)(fix:(RankCircuits.XTR.Lab.Ray.Near (Q3 G) ((z.X full).pull p) (z.X full))):
  z.tray.Follows (peak G) (repeatOn p) (z.tune U s) (z.tune (U.pull p) s):=by
 intro i
 let A:=((raw U s).cut i).pull (repeatOn p)
 rw[wrap,wrap,Tray.see_cut,Tray.see_cut,Tray.up_down,Tray.up_down,<-zmj]
 change Much _ ((A⊓(z.tray.hi.pull (repeatOn p))⊔z.tray.lo.pull (repeatOn p)).gap
  (A⊓z.tray.hi⊔z.tray.lo)) z.tray.share
 exact((z.edges p fix).2.add (z.edges p fix).1).of_bound (Cut.gap_nonneg _ _)
  (slide A (z.tray.hi.pull (repeatOn p)) (z.tray.lo.pull (repeatOn p)) z.tray.hi z.tray.lo)
end Stock
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,HX.Knobs.prod-> vq
namespace OAI.NumberTheory
namespace EllipticRank
section
open RankCircuits.NSA Pin21
namespace Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:wh}
open Pool Paint Knobs Stamp
variable{r:Pool z}{a:z.Reg}[wc z.G z.Ω]
abbrev wirePowΩ(a:z.Reg):=Knobs.pi (K:=z.knobs) λ _:z.Ω=>a
set_option synthInstance.maxSize 2048 in
def Ji(m:Mill z)(d:r.Paint (wirePowΩ a)):z.G.R:=z.G.res' (ink d.batch (opack λi=>(eval (K:=z.knobs) (λ _=>a) i).comp d.out)<|opack λ _=>d.lock) (JZ d.batch _ _ m r d.fine d.allowed).1
open Transfer.Prog
set_option maxHeartbeats 210000 in
lemma ck{P:Probe}{a b c:P->z.Reg}{y:∀i,z.Ore<|b i}{f:∀i,NSA.Arr z.Ω<|z.Map (z.pair (a i)<|b i)<|c i}(A:Plot a)(B:Plot b)(C:Plot c)(Y:Plot y)(F:Plot f):Plot (λi=>Quote.KA (a:=a i) (y i)<|f i):=by dsimp only[Quote.KA,NSA.Pin21.Image.pick,imB1,aB,pT];refine plot_read _ (λ _=>ℝ) _ (A:=λ _=>qt) ?_;refine plot_push _ _ ?_ F;refine plot_push _ _ ?_ Y;refine plot_push _ _ ?_ (plot_val C);refine plot_push _ _ ?_ (plot_val B);exact plot_push _ _ (v2 _ P)<|plot_val A
lemma lT{P:Probe}{a b c:P->z.Reg}{g:∀i,NSA.Arr z.Ω<|z.Map (b i)<|c i}(A:Plot a)(B:Plot b)(C:Plot c)(G:Plot g):Plot (λi=>blank (a i)<|g i):=by
 have:=E2 z.G z.Ω
 have p:=z.legal_pair.map A;refine plot_opack (v2 z.Ω P) ((z.legal_map.map<|p.app B).app<|p.app C) ?_;refine vB λJ u _ e=> ?_;have x:=A.reindex u;have y:=B.reindex u;have t:=C.reindex u;have l:=((wb (legal_ieval J) z.Ω).app<|(z.legal_map.map y).app t).app<|G.reindex u
 exact((((((legal_Arr_prod (K:=z.knobs) J).app x).app x).app y).app t).app<|(Coherent.legal_id (K:=z.knobs)).map x).app (l.app e)
set_option maxHeartbeats 585000 in
lemma qla{P:Probe}{a b c:P->z.Reg}{y:∀i,z.Ore<|b i}{f:∀i,NSA.Arr z.Ω<|z.Map (b i)<|a i}{g:∀i,NSA.Arr z.Ω<|z.Map (b i)<|c i}(A:Plot a)(B:Plot b)(C:Plot c)(Y:Plot y)(F:Plot f)(G:Plot g):Plot (λi=>ink (y i) (f i)<|g i):=by
 have:=E2 z.G z.Ω
 have D:=(z.legal_pair.map A).app C;have H:=(z.legal_pair.map A).app B;have L:=wb (legal_ieval P) z.Ω;have l:=(L.app<|(z.legal_map.map B).app A).app F;have r:=(L.app<|(z.legal_map.map B).app C).app G
 have J:Plot (λi=>joint (f i)<|g i):=by
  refine plot_opack (v2 z.Ω P) ((z.legal_map.map B).app D) ?_;have h:=(((Coherent.legal_pair (K:=z.knobs) P).app A).app C).app B;exact vB λ _ u _ t=>((h.reindex u).app<|(l.reindex u).app t).app<|(r.reindex u).app t
 have T:Plot (λi=>test (f i)<|g i):=by
  refine plot_opack (v2 z.Ω P) ((z.legal_map.map H).app D) ?_;have q:=((Coherent.legal_snd (K:=z.knobs) P).app A).app B;have w:=((Coherent.legal_fst (K:=z.knobs) P).app A).app B;have m:=((Coherent.legal_comp (K:=z.knobs) P).app H).app B;have n:=(((Coherent.legal_hadd (K:=z.knobs) P).app H).app A).app w;have h:=(((Coherent.legal_pair (K:=z.knobs) P).app A).app C).app H;refine vB λ _ u _ t=> ?_;have x:=(((m.app A).reindex u).app<|(l.reindex u).app t).app<|q.reindex u;have v:=(((m.app C).reindex u).app<|(r.reindex u).app t).app<|q.reindex u;exact((h.reindex u).app<|(n.reindex u).app x).app v
 have t:=ck A B D Y<|lT A B C G;have u:=ck A B ((z.legal_pair.map A).app D) Y<|lT A B D J
 exact G2 (λx y:ℝ=>x-y) (G2 (λx y:ℝ=>x/y) (G2 (λx y:ℝ=>x+y) t u)<|v2 (2:qt) P)<|ck A B D Y T
set_option maxHeartbeats 498000 in
lemma qln(m:Mill z):lL (λa=>Ji (r:=r) (a:=a) m):=by
 have:=E2 z.G z.Ω
 refine vD λ _ a x=>vB λP u d h=> ?_;have A:=x.reindex u
 have W:=(wb (Coherent.legal_pi (K:=z.knobs) P) z.Ω).app
   (vd λ _=>(inferInstance:z.knobs.Ar z.Ω))
 have k:Plot (λj (_:z.Ω)=>a<|u j):=vB λ _ v _ _=>A.reindex v;have U:=W.app k
 have B:=(Paint.legal_src (r:=r)).map U |>.app h
 have C:=(Paint.qQG (r:=r)).map U |>.app h
 unfold Ji;refine((Scale.legal_res' (G:=z.G)).map (qla A B C h.2.1 ?_ ?_)).app (vd _)
 · refine plot_opack (v2 z.Ω P) ((z.legal_map.map B).app A) ?_
   have L:=((wb (Coherent.legal_eval (K:=z.knobs) P) z.Ω).app (vd λ _=>(inferInstance:z.knobs.Ar z.Ω))).app k;have H:=(((Coherent.legal_comp (K:=z.knobs) P).app B).app U).app A
   exact vB λ _ v _ e=>((H.reindex v).app ((L.reindex v).app e)).app (((Paint.legal_out (r:=r)).map U |>.app h).reindex v)
 · exact plot_opack (v2 z.Ω P) ((z.legal_map.map B).app C)
    (vB λ _ v _ _=>((Paint.qPs (r:=r)).map U |>.app h).reindex v)
set_option maxHeartbeats 540000 in
lemma qZb(m:Mill z)(d:r.Paint (wirePowΩ a)):Aware m (λi=>(d.read m).image<|eval (K:=z.knobs) (λ _=>a) i) (Ji m d):=by
 unfold Ji Scale.res'
 convert (JZ d.batch (opack λi=>(eval (K:=z.knobs) (λ _=>a) i).comp d.out) (opack λ _=>d.lock) m r d.fine d.allowed).2 using 1;funext i
 have:=E2 z.G z.Ω
 unfold mist;rw[opack_apply (h:= by exact vD λJ _ _=>v2 _ J),opack_apply,dbv]
 ·rfl
 · refine vD λJ _ h=> ?_
   have c:Plot (λ(_:J) (_:z.Ω)=>a):=vB λK _ _ _=>v2 a K
   have e:=((wb (Coherent.legal_eval (K:=z.knobs) J) z.Ω).app (vd λ _=>(inferInstance:z.knobs.Ar z.Ω))).app c
   exact((((wb (Coherent.legal_comp (K:=z.knobs) J) d.src).app<|v2 (wirePowΩ a) J).app<|wR a).app<|e.app h).app (wR d.out)
lemma qyz(m:Mill z)(N:z.Ω->m.C.Zone a)(hN:lL N)(i):(Zone.pi N).image (eval (K:=z.knobs) (λ _=>a) i)=N i:=by
 apply vt (Zone.image_eval_pi_le ..);rw[dd7];intro x hx
 refine db6.mpr ⟨m.C.act (single (K:=z.knobs) (λ _=>a) i) x,(Zone.mem_pi (by exact λI=>vB λJ r x a_1=>v2 a J) hN).mpr ?_,Pin.eval_act_single_self (hW:=by exact λI=>vB λJ r x a_1=>v2 a J)⟩
 intro j
 by_cases h:j=i
 · subst j
   exact Eq.mpr
    ((vW (Zone.contains<|N i)<|Pin.eval_act_single_self ( λI=>vB λJ r x a_1=>v2 a J)))
    hx
 rw[Pin.eval_act_single_of_ne (hW:=by exact λI=>vB λJ r x a_1=>v2 a J) h]
 exact Zone.zero_mem _
def noise(m:Mill z) (d:z.Ω->r.Paint a) (hd:lL d:=by exact vA _):=Ji m<|Paint.pi d
set_option maxHeartbeats 495000 in
lemma qlm(m:Mill z):lL (λa d hd=>noise (r:=r) (a:=a) m d hd):=by
 refine vD λ _ X x=>vB λ _ u _ h=>vB λJ v d p=> ?_;have a:=(x.reindex u).reindex v;have b:Plot (λi (_:z.Ω)=>X<|u<|v i):=vB λ _ w _ _=>a.reindex w;have W:=(Paint.legal_pi (z:=z) (r:=r) (I:=z.Ω) J).app b
 exact((qln (r:=r) m J).app a).app (((W.app<|h.reindex v).app (vd λi=>b.legal i)).app p)
lemma qZc(m:Mill z)(d:z.Ω->r.Paint a)(hd:lL d):Aware m (λi=>(d i).read m) (noise m d hd):=by
 unfold noise;convert qZb m (Paint.pi (_hW:=by exact λI=>vB λJ r x a_1=>v2 a J) (hd:=by exact λI=>hd I) d) using 1
 funext i;rw[Paint.znw (W:=λ _=>a) d (vD λ _ _ _=>v2 _ _) hd m,qyz m _ (by exact λI=>vB λJ r_1 x a_1=>wa (legal_read m J) (v2 a J)<|v1 (hd J) a_1)]
end Flux
end
section
open RankCircuits.NSA.Pin21
namespace Casting
open RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance
variable[PrismAPI]
namespace Playhouse
variable(z:Playhouse)[z.OffBook]
abbrev Ob:=(z.m3 .high .solo).wheel.comp (z.Jm .high)
structure xs (t:Souvenirs z):Prop where
 cube (x):t.cube x=z.N3 x
 card (s:Slot) (x A):t.card s x A=z.Z6 s x s.mu A
 cart (c f):t.cart c f=z.xI c f
 out:t.out=z.Ob
set_option maxHeartbeats 550000 in
lemma qia:∃g:Arr (fixed Stamp) (Arr qt<|Arr z.Col z.Tickets),∀(s:Slot) x A,g s x A=z.Z6 s x s.mu A:=by
 let i:=Classical.choice<|Advert.DH z.f6;let c:=aB (aB (aB (aB (aB pS z.p) i) z.tab) z.coeff) (z.k.rd/2)
 let g:Arr (fixed Stamp) (Arr qt<|Arr z.Col z.Tickets):=by
  refine(imB1 c _).pick ?_
  exact λt s x A=>
   let P:=t.1.1.1.1.2;let f:=Flyer.single P.toScenery s x (s.t*s.ell) A;let h:=s.t*(s.a⁻¹-s.b⁻¹)
   let d:=t.1.1.2*h+t.1.2*(s.t*h*Real.log (2/s.ell)) + s.t*h*(Sharp.discFactor (Stamp.m s P.n)*t.2)
   @Program.index P.toProgram ⟨t.1.1.1.2⟩ f x d
 refine⟨g,λs x A=> ?_⟩;unfold Z6;rw[dcd];refine(w7 (aB (aB (aB c s) x) A) _) ?_;intro;rfl
lemma qib:∃g:Arr Quotes (Arr z.high.Cart z.Tickets),∀c f,g c f=z.xI c f:=by
 let i:=Classical.choice<|Advert.DH z.f6;let Q:=aB (aB (aB (aB (aB pS z.p) i)<|EjN 14) z.H5) (z.high.K0/100000000)
 let g:Arr Quotes (Arr z.high.Cart z.Tickets):=by
  refine(imB1 Q _).pick ?_
  exact λt c a=>
   let P:=t.1.1.1.1.2;let f:Flyer P.toScenery:=⟨λ _=>c.x,c.y,c.s,λj=>a<|t.1.2 j⟩;let h:=c.s.t*(c.s.a⁻¹-c.s.b⁻¹);let d:=c.y*h+t.2*(c.s.t*h*Real.log (2/c.s.ell))
   @Program.index P.toProgram ⟨t.1.1.1.2⟩ f ((∑ j,f.x j)+c.y-c.s.t*c.s.ell) d
 refine⟨g,λc a=> ?_⟩;refine(w7 (aB (aB Q c) a) _) ?_;intro;rfl
lemma a6:∃t,z.xs t:=by
 obtain⟨h,j⟩:∃g:(Arr qt (z.I0 .high).U), ∀x,g x=z.N3 x:=by
  exact z.qgP
 obtain⟨k,l⟩:∃g:(Arr (fixed Stamp) (Arr qt (Arr z.Col (z.I0 .high).U))),∀(s:Slot) x A,g s x A=z.Z6 s x s.mu A:=by
  exact z.qia
 obtain⟨r,u⟩:∃g:(Arr Quotes (Arr z.high.Cart (z.I0 .high).U)), ∀c f,g c f=z.xI c f:=by
  exact z.qib
 exact⟨⟨h,r,z.Ob,k⟩,j,l,u,rfl⟩
variable[Spectrum.WAPI]
lemma bf(v:View){s x A}(hs:z.Spot s)(hx:z.Size x)(ha:z.K2 A){graph:∀r,(z.gauge v).C.Zone<|vq (z.wire v r)<|z.wire v r}(h:∀r,graph r=(z.m3 v r).l7 s x s.mu A):
  Showpiece.Imprint z v (z.Z6 s x s.mu A) graph where
 sharp:=z.qlL v hs hx ha
 solo:=(h _).trans<|z.zA6 v _
 ear j:=by
  rw[h .big,(h .solo).trans<|z.zA6 v _];exact(z.qiF v (z.Z6 s x s.mu A) j).le
end Playhouse
namespace CurtainCall
variable[Spectrum.WAPI]{z:Playhouse}[z.OffBook](d:CurtainCall z)
lemma qgk{t}(p:z.xs t):d.piece.Signed t where
 sharp v {_} hx:=by rw[p.cube];exact z.qqT v<|z.fC v hx
 solo v {_} hx:=by rw[p.cube];exact d.solo v hx
 chorus:=d.chorus
 ev v {_ _} hs hx:=by
  rw[p.card];refine z.bf v (hs.elim (z.TU v)<|z.qzB v) (z.fC v hx) z.CJ ?_;exact λr=>(d.date v r).colored.ev_card hs hx
 br v {_ _} hs ha:=by
  rw[p.card];have hs':=z.TU v hs;refine z.bf v hs' (z.VB hs') (z.B6 v ha) ?_;exact λr=>(d.date v r).colored.br_card hs ha
 mask hc hf:=by
  rw[p.cart,p.out,Playhouse.Ob,dbv]
  erw [Playhouse.zqc]
  exact(d.date .high .solo).colored.cart hc hf
lemma signed:∃t,d.piece.Signed t:=let ⟨t,p⟩:=z.a6;⟨t,d.qgk p⟩
end Casting.CurtainCall
end
section
open RankCircuits.NSA Pin21
namespace Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:wh}{m:Mill z}{X:m.C.Obj}
lemma qas.qm6(h:qas X)(W:m.C.Zone X.wire):charge m (X.hull W)<=m.ht W:=by
 change m.ht (W⊓X.num⊔X.den)<=_;apply(m.ht_isWeight.sup_le ..).trans;rw[h.2,add_zero];exact(m.ht_isWeight.inf_le ..).trans_eq (by rw[h.1,add_zero])
lemma zJQ(U:X.Sub)(W:m.C.Zone X.wire):(X.hull W).travel U<=W.travel U.zone:=by
 have s:=Zone.travel_sort W X.num U.zone X.num;have k:=Zone.travel_sort (W⊓X.num) X.den U.zone X.den;rw[inf_eq_left.mpr U.hi,Zone.travel_self,add_zero] at s;rw[sup_eq_left.mpr U.lo,Zone.travel_self,add_zero] at k;rw[<-HX.Obj.Sub.travel_zone]
 exact((JU (Zone.travel_nonneg ..)).trans k).trans
  ((YZ (Zone.travel_nonneg ..)).trans s)
variable[wc z.G z.Ω]
def cost(N:z.Ω->X.Sub)(U:X.Sub):=charge m U+m.lip*z.meanRoll (λi=>U.travel<|N i)
lemma ql8:lL z.meanRoll:=by
 refine vD λP _ h=> ?_
 exact(Scale.legal_div_const<|z.G.res<|hcard z.Ω).map
  (((wb (Scale.legal_sum (G:=z.G) P) z.Ω).app (vd λ _=>(inferInstance:wc z.G z.Ω))).app h)
lemma legal_cost:lL (λX=>cost (z:=z) (m:=m) (X:=X)):=by unfold cost;exact λI=>vB λJ r x a=>vB λJ_1 r x_1 a_1=>vB λJ_2 r_1 x_2 a_2=>wa (Scale.legal_add J_2) (wa (legal_charge J_2) (v1 (T3 a J_2)<|v1 (vf r J_2)<|v1 (vf r_1 J_2)<|XX J_2) a_2)<|wa (Scale.legal_mul J_2) (v2 m.lip J_2)<|v1 (ql8 (z:=z) J_2) (vB λJ_3 r_2 x_3 a_3=>v1 (wa (Obj.Sub.legal_travel J_3) (v1 (T3 a J_3)<|v1 (vf r J_3)<|v1 (vf r_1 J_3)<|v1 (vf r_2 J_3)<|XX J_3)<|v1 (T3 a_2 J_3)<|v1 (vf r_2 J_3)<|XX J_3)<|wa (T3 a_1 J_3) (v1 (vf r_1 J_3)<|v1 (vf r_2 J_3)<|XX J_3) a_3)
structure xu (N:z.Ω->X.Sub) (v:z.G.R):Prop where
 upper (U:X.Sub):v<=cost N U+m.δ*charge m U
 lower:∃W:X.Sub,cost N W<=v
variable{r:Pool z}
def DZ{N:z.Ω->X.Sub}(d:∀i,Shade r<|N i)(hd:lL d):z.G.R:=noise (hd:=λI=>vB λJ r_1 x a=>plot_val<|v1 (hd J) a) m λi=>(d i).val
lemma It{N:z.Ω->X.Sub}(d:∀i,Shade r<|N i)(k:qas X)(hN:lL N)(hd:lL d):xu N (DZ d hd):=by
 have h:=qZc (hd:=by exact λI=>vB λJ r_1 x a=>plot_val<|v1 (hd J) a) m λi=>(d i).val
 rw[show(λi=>(d i).val.read m)=λi=>(N i).zone from funext λi=>(d i).prop] at h;obtain⟨W,j⟩:=h.lower;refine⟨λU=>(h.upper U.zone).trans_eq ?_,X.hull W,le_trans ?_ j⟩
 ·simp only[cost,HX.Obj.Sub.travel_zone,charge];ring
 · unfold cost
   exact qa (k.qm6 _)<|MX (qVy (by exact λI=>vB λJ r x a=>v1 (wb (wb (Obj.Sub.legal_travel J) X)<|Obj.hull X W)<|v1 (hN J) a) (by exact λI=>vB λJ r x a=>v1 (wb (wb (Zone.legal_travel J) X.wire) W)<|wa (Obj.Sub.legal_zone J) (v2 X J)<|v1 (hN J) a) λi=>zJQ ..) m.lip_nonneg
end Flux
end
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ DeskTheory
private abbrev spoolComp{g:Grid}{A B C:Shape g}(f:B.Hom C)(u:A.Hom B):=f.comp u
namespace Production.Panel
variable{P:Production}{S:P.Shape}(F:P.Panel S)
 {B:P.Shape} (x:P.Ore B)
variable[PrismAPI]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 345000 in
lemma qF8{k g s u v A}(m:Projects x (F.lot k) g)(stamp:(Flyer.single P.toScenery s u v A).Print (P.item k).sku P.tix)(cover:P.Curtained){d}(ready:P.YL x d):(F.dye x (spoolComp (F.spool (.inr 0)) g) - F.belt A (F.dye x<|spoolComp (F.spool (.inl 0)) g):Swab x F)∈F.wash d s:=by intro j;obtain⟨i,r,h,y,b⟩:=F.active m stamp cover j;let l:=Flyer.single P.toScenery s u v A;convert (P.shade s).carry y.flicker ((ready i).comp (λa=>l.flicker<|r a)) using 1;funext t;simp only[dye,belt,Pi.sub_apply,b];exact(y.linear 0 (λ _ n=>da3 n) _).symm
end Production.Panel
end
end OAI.NumberTheory.EllipticRank.Casting
end
