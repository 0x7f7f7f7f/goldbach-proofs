import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D034
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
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
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj} {n:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
def bill (A:(Swatch (Dice n) X)) (x):=
 (flat _ (A.val x)).loss A+A.loss (flat _ (A.val x))
variable [Testable (Dice n)]
set_option synthInstance.maxSize 2048 in
theorem legal_bill:Legal (bill (n:=n) (X:=X)):=by
 refine legal_fun fun _ A h=>plot_fun fun I j _ t=> ?_
 have l:Plot (fun i=>(A (j i)).val):=h.reindex j
 have r:=(legal_flat (I:=Dice n) (X:=X)).map (l.app t)
 exact (Scale.legal_add.map ((legal_loss.map r).app (h.reindex j))).app
  ((legal_loss.map (h.reindex j)).app r)
open NSA.Transfer.Prog
private theorem shuffle {f:Dice n→Dice n→G.R} (lf:Legal f):
  ravg (fun x=>ravg (f x))=
   ravg (fun z=>ravg (fun x=>f x (turn z x))):=by
 let τ (p:(ProdObj (Dice n) (Dice n))):=ipair (isnd p) (turn (ifst p) (isnd p))
 let σ (p:ProdObj (Dice n) (Dice n)):=ipair (turn (ifst p) (isnd p)) (ifst p)
 have e:Function.Bijective τ:=by
  have l:Function.LeftInverse σ τ:=by
   intro p
   simp only [σ,τ,ifst_ipair,isnd_ipair]
   rw [turn_comm (ifst p),turn_twice,ipair_eta]
  have r:Function.RightInverse σ τ:=by
   intro p
   simp only [σ,τ,ifst_ipair,isnd_ipair]
   rw [turn_comm _ (ifst p),turn_twice,ipair_eta]
  exact ⟨l.injective,r.surjective⟩
 have lp:Legal (fun p:ProdObj (Dice n) (Dice n)=>ifst p):=by
  refine legal_fun fun I _ h=> ?_
  unfold ifst
  apply plot_read
  repeat' first | exact h | exact legal_all _ I | apply plot_push
 have lq:Legal (fun p:ProdObj (Dice n) (Dice n)=>isnd p):=by
  refine legal_fun fun I _ h=> ?_
  unfold isnd
  apply plot_read
  repeat' first | exact h | exact legal_all _ I | apply plot_push
 have lt:Legal τ:=by
  refine legal_fun fun I _ h=> ?_
  have v:=(((legal_ieval.map (legal_all (Dice n) I)).app (legal_all (Dice n) I)).app
   (legal_turn.map (lp.map h))).app (lq.map h)
  unfold τ ipair
  apply plot_read
  repeat' first | exact v | exact lq.map h | exact legal_all _ I | apply plot_push
 let pne:Nonempty ((ProdObj (Dice n) (Dice n))):=⟨ipair blank blank⟩
 have lf' :Legal (fun p:ProdObj (Dice n) (Dice n)=>f (ifst p) (isnd p)):=
  legal_fun fun _ _ v=>(lf.map (lp.map v)).app (lq.map v)
 have g:=ravg_reindex τ lt e lf'
 rw [ravg_prod (I:=Dice n) (J:=Dice n) (legal_fun fun _ _ h=>lf'.map (lt.map h)),ravg_prod lf'] at g
 simpa [τ] using g.symm
set_option synthInstance.maxSize 2048 in
theorem medoid (A:(Swatch (Dice n) X)) (same: ∀z,A.loss (A.roll (turn z))=0)
  {x} (best: ∀y,bill A x≤bill A y):
  A.Like (flat _ (A.val x)):=by
 have rev (z):(A.roll (turn z)).loss A=0:=by
  have v:=volume_balance A (A.roll (turn z))
  rw [same,roll_vol _ (turn_inv z).bijective] at v
  exact (add_right_cancel v).symm
 have zero:ravg (bill A)=0:=by
  unfold bill
  have v:Legal (fun x=>flat (Dice n) (A.val x)):=
    legal_fun fun _ _ h=>(legal_flat (I:=Dice n) (X:=X)).map (A.property.map h)
  rw [ravg_add (I:=Dice n) (f:=fun x=>(flat _ (A.val x)).loss A) (h:=fun x=>A.loss (flat _ (A.val x))) (legal_fun fun I _ h=>
    (legal_loss.map (v.map h)).app (legal_all A I))
    (legal_fun fun I _ h=>(legal_loss.map (legal_all A I)).app (v.map h))]
  simp only [loss,flat_val]
  have d:=Sub.legal_leak.app (legal_all X)
  rw [shuffle (f:=fun x y=>(A.val x).leak (A.val y))
      (legal_fun fun _ _ x=>plot_fun fun _ j _ y=>
       (d.map (A.property.map (x.reindex j))).app (A.property.map y)),
     shuffle (f:=fun x y=>(A.val y).leak (A.val x))
      (legal_fun fun _ _ x=>plot_fun fun _ j _ y=>
       (d.map (A.property.map y)).app (A.property.map (x.reindex j)))]
  simp only [loss,roll_val] at same rev
  simp [same,rev]
 have b:bill A x≤0:=by
  rw [←zero]
  exact (ravg_const (I:=Dice n) (bill A x)).symm.trans_le (lift_avg_le best (legalK _) (legal_bill.app (legal_all A)))
 unfold bill at b
 constructor<;>linarith [A.loss_nonneg (flat _ (A.val x)),(flat _ (A.val x)).loss_nonneg A]
variable {r:Rig n X}
set_option synthInstance.maxSize 2048 in
structure Impression (r:Rig n X) (A:(Swatch (Dice n) X)) (U:X.Sub):Prop where
 shade:r.Shaded A
 path: ∃a,r.Walks a∧a 0=A∧(r.fixup (a n)).Like (flat _ U)
structure Ink (r:Rig n X) (A:(Swatch (Dice n) X)):Prop where
 shade:r.Shaded A
 lit (x):A.Soft (r.xorLane x)
set_option synthInstance.maxSize 2048 in
theorem develop {I:NSA.Obj} [Testable I] {w:I→(fixed ℕ)→(Swatch (Dice n) X)}
  (l:Legal w) (m: ∀i,r.Walks (w i)) (ink: ∀i,r.Ink (w i 0)):
  ∃u:I→X.Sub,Legal u∧ ∀i,r.Impression (w i 0) (u i):=by
 have t:Legal (fun i=>r.fixup (w i n)):=
  legal_fun fun J _ h=>r.legal_fixup.map ((l.map h).app (legal_all n J))
 obtain ⟨x,j,best⟩:=Legal.choose_min (J:=fun _:I=>Dice n)
  (f:=fun i=>bill (r.fixup (w i n))) (legal_fun fun _ _ v=>legal_bill.map (t.map v)) (legalK _)
 refine ⟨fun i=>(r.fixup (w i n)).val (x i),?_,fun i=>
  ⟨(ink i).shade,w i,m i,rfl,medoid _ (fun z=>
    (m i).coherent (ink i).shade z ((ink i).lit z)) (best i)⟩⟩
 refine legal_fun fun _ u v=> ?_
 have q:Plot (fun i=>(r.fixup (w (u i) n)).val):=t.map v
 exact q.app (j.map v)
namespace Impression
variable {A B:Swatch (Dice n) X} {U V:X.Sub}
theorem dim (h:r.Impression A U):U.dim=A.vol:=by
 obtain ⟨a,w,rfl,l⟩:=h.path
 rw [←flat_vol (I:=Dice n),←l.vol,fixup_vol,w.volume]
set_option synthInstance.maxSize 2048 in
theorem leak (h:r.Impression A U) (g:r.Impression B V):U.leak V=A.loss B:=by
 obtain ⟨a,p,rfl,l⟩:=h.path
 obtain ⟨b,q,rfl,m⟩:=g.path
 rw [←flat_loss (I:=Dice n),←l.loss m,fixup_loss,p.loss_eq q h.shade g.shade]
theorem unique (h:r.Impression A U) (g:r.Impression A V):U=V:=by
 rw [le_antisymm_iff,←Sub.leak_eq_zero,←Sub.leak_eq_zero,h.leak g,g.leak h]
 simp
omit [Testable (Dice n)] in
private theorem const_roll (f:X.End) (U:X.Sub) (x:Dice n):
 ((flat _ U).act f).roll (turn x)=flat _ (f.image U):=rfl
private theorem like_roll {A:(Swatch (Dice n) X)}
  (l:(r.fixup A).Like (flat _ U)) (x):
  (r.fixup (A.roll (turn x))).Like (flat _ ((r.xorLane x).image U)):=by
 have s:=(l.act (r.xorLane x).hom).roll (turn_inv x).bijective
 rw [const_roll,←fixup_roll] at s
 exact s
theorem turn_roll (h:r.Impression A U) (x):
  r.Impression (A.roll (turn x)) ((r.xorLane x).image U):=by
 obtain ⟨a,p,rfl,l⟩:=h.path
 exact ⟨h.shade.roll x,_,p.roll x,rfl,like_roll l x⟩
theorem of_flat (split: ∀j,(r.mask j).image U≤U)
  (lit: ∀x,(r.xorLane x).image U=U):
  r.Impression (flat _ U) U:=by
 refine ⟨fun j=>soft_of_all (fun _=>split j),fun _=>flat _ U,
  ⟨legalK _,fun j _=>Swatch.ext fun _=>((r.proj j).gate_self (split j)).symm⟩,rfl,?_⟩
 rw [show r.fixup (flat _ U)=flat _ U by exact Swatch.ext lit]
 exact like_refl _
theorem route (h:r.Impression A U) (g:r.Impression B V)
  (f:X.End) (m:(fixed ℕ)→Lane (Dice n) X X)
  (l:Legal m)
  (comm: ∀k x,((m k).val x).comp (r.mask k)=(r.mask k).comp ((m k).val x))
  (lo: ∀k x,((m (k+1)).val x).comp (r.mask k)=((m k).val x).comp (r.mask k))
  (hi: ∀k x,((m (k+1)).val x).comp (Hom.id X-r.mask k)=
   ((m k).val (switch k x)).comp (Hom.id X-r.mask k))
  (last: ∀x,f.comp (r.xorLane x)=(r.xorLane x).hom.comp ((m n).val x))
  (first: ∀x,((m 0).val x).image (A.val x)≤B.val x):
  f.image U≤V:=by
 obtain ⟨a,p,rfl,w⟩:=h.path
 obtain ⟨b,q,rfl,v⟩:=g.path
 have e:(r.fixup (a n)).act f=r.fixup ((a n).map (m n)):=by
  refine Swatch.ext fun i=> ?_
  simp only [act_val,fixup_val,map_val]
  rw [←Hom.image_comp,last,Hom.image_comp]
 rw [←Sub.leak_eq_zero,←flat_loss (I:=Dice n),
  show flat (Dice n) (f.image U)=(flat _ U).act f by rfl,
  ←(w.act f).loss v,e,fixup_loss]
 have z:((a 0).map (m 0)).loss (b 0)=0:=by
  simp [loss,fun i=>Sub.leak_eq_zero.mpr (first i)]
 apply le_antisymm (le_trans ?_ z.le) (loss_nonneg ..)
 have i:Legal a:=p.nice
 have j:Legal b:=q.nice
 refine Legal.descend (f:=fun k=>((a k).map (m k)).loss (b k))
  (legal_fun fun _ _ v=>(legal_loss.map ((Swatch.legal_map.map (i.map v)).app (l.map v))).app (j.map v)) r.short fun k s=> ?_
 rw [p.step k s,q.step k s]
 exact map_flap _ _ (r.proj _) (turn_inv _).bijective _ _ (comm k) (lo k) (hi k)
end Impression
end OAI.NumberTheory.RankCircuits.Butterfly.Rig
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW
open Filter Set Window DirSeries
open scoped Topology
private lemma same_integral {f F G:ℂ→ℂ} {U:Set ℂ}
  (ho:IsOpen U) (hc:IsPreconnected U)
  (hF: ∀z∈U,HasDerivAt F (f z) z)
  (hG: ∀z∈U,HasDerivAt G (f z) z)
  (h₁:(1:ℂ)∈U) (he:F 1=G 1) {z} (hz:z∈U):F z=G z:=by
 have hd (w) (hw:w∈U):HasDerivAt (fun z=>F z-G z) 0 w:=by
  rw [←sub_self (f w)]
  exact (hF w hw).sub (hG w hw)
 have h:=ho.is_const_of_deriv_eq_zero hc
  (fun w hw=>(hd w hw).differentiableAt.differentiableWithinAt)
  (fun w hw=>(hd w hw).deriv) hz h₁
 exact sub_eq_zero.mp (h.trans (sub_eq_zero.mpr he))
private theorem primitive {f:ℂ→ℂ} (hf: ∀s,0<s.re→DifferentiableAt ℂ f s) (c:ℂ):
  ∃F:ℂ→ℂ,F 1=c∧ ∀s,0<s.re→HasDerivAt F (f s) s:=by
 have hex (z:ℂ) (hz:0<z.re):
   ∃F:ℂ→ℂ,∃U:Set ℂ,
    IsOpen U∧Convex ℝ U∧1∈U∧z∈U∧F 1=c∧ ∀s∈U,HasDerivAt F (f s) s:=by
  obtain ⟨R,hR⟩:=exists_gt (max 1 ((z.re*z.re+z.im*z.im)/(2*z.re)))
  rw [max_lt_iff,div_lt_iff₀ (by positivity)] at hR
  let U:=Metric.ball (R:ℂ) R
  have hdiff:DifferentiableOn ℂ f U:=by
   intro s hs
   have h:=lt_of_le_of_lt (Complex.abs_re_le_norm (s-R))
    (by simpa [U,dist_eq_norm] using hs: ‖s-(R:ℂ)‖ <R)
   rw [Complex.sub_re,Complex.ofReal_re] at h
   exact (hf s (by linarith [(abs_lt.mp h).1])).differentiableWithinAt
  obtain ⟨F,e,d⟩:=hdiff.isExactOn_ball.with_val_at 1 c
  refine ⟨F,U,Metric.isOpen_ball,convex_ball _ _,?_,?_,e,d⟩<;>
   rw [Metric.mem_ball,dist_eq_norm,←sq_lt_sq₀ (norm_nonneg _) (by linarith [hR.1]),Complex.sq_norm,
    Complex.normSq_apply]<;> simp<;>nlinarith [hR.1,hR.2]
 choose! F U ho hc h₁ hz he hd using hex
 refine ⟨fun z=>F z z,he 1 (by simp),fun z h=>(hd z h z (hz z h)).congr_of_eventuallyEq ?_⟩
 filter_upwards [(ho z h).eventually_mem (hz z h),(halfOpen 0).eventually_mem h] with w hw h'
 exact same_integral ((ho w h').inter (ho z h)) ((hc w h').inter (hc z h)).isPreconnected
  (fun _ hs=>hd w h' _ hs.1) (fun _ hs=>hd z h _ hs.2) ⟨h₁ w h',h₁ z h⟩
  ((he w h').trans (he z h).symm) ⟨hz w h',hw⟩
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ} {r:ℕ} {E:WeierstrassCurve ℚ}
def pitch (S:Set Nat.Primes) (θ:Nat.Primes→ℝ) (s:ℂ):ℂ:=
 xlap (K S θ) s/moment s+((angles S θ).hi S).tone s
lemma pitch_eq {s:ℂ} (hs:1/2<s.re):
  pitch S θ s=(angles S θ).tone s:=by
 have h:=(angles S θ).ker_lap S (fun i=>2*Real.cos (ppAngle θ i))
  (fun i hi=>Set.indicator_of_mem hi (fun p=>2*Real.cos (ppow i* θ p))) hs
 rw [pitch,K,h,mul_div_cancel_right₀ _ (moment_regular (by linarith)).1,
  Table.tone_split _ _ hs]
set_option maxHeartbeats 800000 in
lemma continued_pitch (hS:Sᶜ.Finite) (hky:RadialScores S θ r)
   (hn: ∀p∈S,Nice E p (θ p)):
   ∃L:ℂ→ℂ,Continued E L∧(∀s:ℂ,1<s.re→L s≠0)∧
    ∀s:ℂ,0<s.re→
     logDeriv L (1+s)=logDeriv (badPart E hS) (1+s)-pitch S θ s:=by
 let T:=angles S θ
 let D:=fun s=>total T.coeff (s+1/2)
 obtain ⟨F,heq,hd⟩:=primitive (f:=fun s=> -pitch S θ s)
   (fun s hs=>((((xlap_diff (continuous_K _ _) hky.poly_K hs).div
    (moment_regular hs).2 (moment_regular hs).1).add (T.hi_tone_diff S hS hs.le)).neg)) (D 1)
 have he (z:ℂ) (hz:1/2<z.re):F z=D z:=by
   refine same_integral (halfOpen (1/2)) (half_conn _)
    (fun s (hs:1/2<s.re)=>hd s (by linarith)) ?_ (by norm_num) heq hz
   intro s (hs:1/2<s.re)
   obtain ⟨u,hu,h⟩:=exists_between (show 1<(s+1/2).re by simp;linarith)
   rw [pitch_eq hs]
   exact (((T.coeff_abs hu).hasDerivAt h).comp s ((hasDerivAt_id' s).add_const _)).congr_deriv
    (mul_one _)
 let G (z):=Complex.exp (F (z-1))
 have hg (z:ℂ) (hz:1<z.re):HasDerivAt G (G z* -pitch S θ (z-1)) z:=by
   have hf:=hd (z-1) (by simpa using hz)
   exact ((hf.comp z ((hasDerivAt_id' z).sub_const _)).congr_deriv (mul_one _)).cexp
 refine ⟨fun z=>badPart E hS z*G z,⟨?_,fun {z} hz=>
   (badPart_reg hS hz.le).1.differentiableAt.mul (hg z hz).differentiableAt⟩,
   fun z hz=>mul_ne_zero (badPart_reg hS hz.le).2 (Complex.exp_ne_zero _),?_⟩
 · intro z hz
   have hs:1/2<(z-1).re:=by simp;linarith
   unfold G
   dsimp only
   rw [he (z-1) hs]
   simpa only [show 1+(z-1)=z by ring] using angles_prod hS hn hs
 · intro z hz
   have hz':1<(1+z).re:=by simpa
   have hb:=badPart_reg (E:=E) hS hz'.le
   have hne:G (1+z)≠0:=Complex.exp_ne_zero _
   erw [logDeriv_mul _ hb.2 hne hb.1.differentiableAt (hg _ hz').differentiableAt,sub_eq_add_neg]
   congr 1
   rw [logDeriv_apply,(hg _ hz').deriv,mul_div_cancel_left₀ _ hne,add_sub_cancel_left]
theorem continued_scores (hS:Sᶜ.Finite) (hky:RadialScores S θ r)
  (hn: ∀p∈S,Nice E p (θ p)):
  ∃L:ℂ→ℂ,Continued E L∧(∀s:ℂ,1<s.re→L s≠0)∧Estimate L r:=by
 obtain ⟨L,hl,hn,he⟩:=continued_pitch hS hky hn
 refine ⟨L,hl,hn,?_⟩
 let Z (x:ℂ):=logDeriv (badPart E hS) (1+x)-((angles S θ).hi S).tone x
 have hz:ContinuousAt Z 0:=by
  obtain ⟨hb,hb'⟩:=badPart_reg (E:=E) hS (show 1≤((1:ℂ)+0).re by simp)
  have hu:AnalyticAt ℂ (logDeriv (badPart E hS)) (1+0):=by
   simp only [logDeriv]
   exact hb.deriv.div hb hb'
  exact (hu.continuousAt.comp (continuousAt_const.add continuousAt_id)).sub
   ((angles S θ).hi_tone_diff S hS (by simp)).continuousAt
 intro c hc
 obtain ⟨d,hcd,hdr⟩:=exists_between hc
 have hc':ContinuousAt (fun x:ℝ=>(c-x*(Z x).re)*momentR x) 0:=by
  refine (continuousAt_const.sub (continuousAt_id.mul ?_)).mul momentR_cont.continuousAt
  exact Complex.continuous_re.continuousAt.comp
   ((show ContinuousAt Z ((0:ℝ):ℂ) by simpa).comp Complex.continuous_ofReal.continuousAt)
 have hw:0<width^2:=pow_pos width_pos _
 have hlim: ∀ᶠ x:ℝ in 𝓝[>] 0,(c-x*(Z x).re)*momentR x<d*width^2:=
  hc'.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by
   simpa [momentR_zero] using mul_lt_mul_of_pos_right hcd hw))
 have hpos: ∀ᶠ x:ℝ in 𝓝[>] 0,0< momentR x:=
  (momentR_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
   (lt_mem_nhds (momentR_zero.symm ▸ hw))
 filter_upwards [hlim,hpos,hky.lap_K d hdr,self_mem_nhdsWithin] with x hx hp hk hx0
 have e:logDeriv L (1+x)=Z x-((lap (K S θ) x/momentR x:ℝ):ℂ):=by
  rw [he x hx0,pitch,xlap_real,moment_real,Complex.ofReal_div]
  unfold Z
  ring
 rw [e,Complex.sub_re,Complex.ofReal_re,mul_sub,←mul_div_assoc,
  lt_sub_comm,div_lt_iff₀ hp]
 linarith only [hk,hx]
end OAI.NumberTheory.RankCircuits.HW
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth
open scoped Foggy
abbrev FlareUp:=fixed Burst
def Ore (b:FlareUp):Obj:=(Prog.readType _ (fun ρ=>Crystal.Deck.Burst.Order ρ.2) (Prog.push Unit (fun ρ=>Crystal.Deck.Burst) _ Prog.empty b))
open NSA.Pin35
private abbrev oi49 {T:Type} {C:Context T} {b:FlareUp} {v:T→Burst}
   (h:Val C b (a:=fun _=>Burst) v):Image C (Ore b):=
 ⟨fun t=>(v t).Order,typeV (pushV emptyV h)⟩
def primePower (b:FlareUp):Hy ℝ:=(im (ad start b ⟨fun _=>Burst,constV⟩) _ ⟨_,constV⟩).pick (fun r=>(r.2.q:ℝ))
def normRoot (b:FlareUp):(fixed ℝ):=hsqrt (primePower b)
def gen (b:FlareUp):Ore b:=(im (ad start b ⟨fun _=>Burst,constV⟩) _ (oi49 here)).pick (fun r=>r.2.gen)
variable {b:FlareUp}
instance:Zero (Ore b):=⟨(im (ad start b ⟨fun _=>Burst,constV⟩) _ (oi49 here)).pick (fun _=>0)⟩
instance:One (Ore b):=⟨(im (ad start b ⟨fun _=>Burst,constV⟩) _ (oi49 here)).pick (fun _=>1)⟩
instance:Neg (Ore b):=⟨fun x=>(im (ad (ad start b ⟨fun _=>Burst,constV⟩) x (oi49 here)) _ (oi49 here1)).pick (fun r=>-r.2)⟩
instance:Add (Ore b):=⟨fun x y=>(im (ad (ad (ad start b ⟨fun _=>Burst,constV⟩) x (oi49 here)) y (oi49 here1)) _ (oi49 here2)).pick (fun r=>r.1.2+r.2)⟩
instance:Mul (Ore b):=⟨fun x y=>(im (ad (ad (ad start b ⟨fun _=>Burst,constV⟩) x (oi49 here)) y (oi49 here1)) _ (oi49 here2)).pick (fun r=>r.1.2*r.2)⟩
instance:Sub (Ore b):=⟨fun x y=>(im (ad (ad (ad start b ⟨fun _=>Burst,constV⟩) x (oi49 here)) y (oi49 here1)) _ (oi49 here2)).pick (fun r=>r.1.2-r.2)⟩
instance:Star (Ore b):=⟨fun x=>(im (ad (ad start b ⟨fun _=>Burst,constV⟩) x (oi49 here)) _ (oi49 here1)).pick (fun r=>star r.2)⟩
instance:SMul (fixed ℤ) (Ore b):=⟨fun k x=>(im (ad (ad (ad start b ⟨fun _=>Burst,constV⟩) k ⟨fun _=>ℤ,constV⟩) x (oi49 here1)) _ (oi49 here2)).pick (fun r=>r.1.2•r.2)⟩
def coin (x:Ore b):Hy ℂ:=(im (ad (ad start b ⟨fun _=>Burst,constV⟩) x (oi49 here)) _ ⟨_,constV⟩).pick (fun r=>r.1.2.cast r.2)
def bulk (x:Ore b):Hy ℕ:=(im (ad (ad start b ⟨fun _=>Burst,constV⟩) x (oi49 here)) _ ⟨_,constV⟩).pick (fun r=>r.1.2.size r.2)
lemma bulk_eq (x:Ore b):(bulk x:(fixed ℝ))=hnorm (coin x)^2:=by
 refine (ask (ad (ad start b) x) _).use ?_
 rintro ⟨⟨_,b⟩,x⟩
 exact Burst.size_real ..
lemma gen_norm (b):hnorm (coin (gen b))=normRoot b:=by
 refine (ask (ad start b) _).use ?_
 rintro ⟨_,b⟩
 change ‖b.cast b.gen‖=Real.sqrt b.q
 rw [Burst.cast_gen,Burst.root_norm]
lemma coin_sub (x y:Ore b):coin (x-y)=coin x-coin y:=by
 refine (ask (ad (ad (ad start b) x) y) _).use ?_
 rintro ⟨⟨⟨_,b⟩,x⟩,y⟩
 exact map_sub b.cast x y
lemma coin_neg (x:Ore b):coin (-x)= -coin x:=by
 refine (ask (ad (ad start b) x) _).use ?_
 rintro ⟨⟨_,b⟩,x⟩
 exact map_neg b.cast x
lemma coin_smul (k:(fixed ℤ)) (x:Ore b):coin (k•x)=k*coin x:=by
 refine (ask (ad (ad (ad start b) k) x) _).use ?_
 rintro ⟨⟨⟨_,b⟩,k⟩,x⟩
 change b.cast (k•x)=k*b.cast x
 simp
lemma coin_one (b):coin (1:Ore b)=1:=by
 refine (ask (ad start b) _).use ?_
 rintro ⟨_,b⟩
 exact map_one b.cast
lemma primePower_pos (b):1≤primePower b:=by
 refine (ask (ad start b) _).use ?_
 rintro ⟨_,b⟩
 change (1:ℝ)≤b.q
 exact_mod_cast Nat.succ_le_of_lt b.q_pos
private lemma root49 {x:Hy ℝ} (p:0<x):0<hsqrt x∧hsqrt x^2=x:=by
 have t:=(trop_hsqrt x).2.trans (max_eq_left p.le)
 refine ⟨lt_of_le_of_ne (trop_hsqrt x).1 ?_,t⟩
 intro e
 rw [←e,zero_pow (by decide)] at t
 exact p.ne t
lemma normRoot_pos (b):
 0<normRoot b∧normRoot b^2=primePower b:=root49 (zero_lt_one.trans_le (primePower_pos b))
abbrev chink:=Q 1000000
def Flashes (b:FlareUp) (u:(fixed ℝ)):Prop:=
 0<u∧OAI.NumberTheory.RankCircuits.Growth.Grow (shoeScale) (primePower b) (1)∧
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (chink) (primePower b*u/anchorFreq) (1)
def freq (u:(fixed ℝ)) (r:Hy Bool):(fixed ℝ):=
 if r=std true then u else anchorFreq
def rayOre (b:FlareUp) (r:Hy Bool):Ore b:=
 if r=std true then gen b else 1
def slantOre (b:FlareUp) (u:(fixed ℝ)) (r:Hy Bool) (z:(fixed ℝ)):Ore b:=
 shearAmount (freq u r) z•rayOre b r
lemma slantOre_zero (b u r):slantOre b u r 0=0:=by
 rw [slantOre,shearAmount_zero]
 generalize rayOre b r=x
 refine (ask (ad (ad start b) x) _).use ?_
 rintro ⟨⟨_,b⟩,x⟩
 exact zero_smul ℤ x
def strandRatio (b:FlareUp) (u:(fixed ℝ)) (r:Hy Bool):(fixed ℂ):=
 ((hsqrt (freq u r)/hsqrt anchorFreq:(fixed ℝ)):(fixed ℂ))*coin (rayOre b r)
variable {u:(fixed ℝ)} {r:Hy Bool}
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → ap49, Much → tiny49
lemma strandRatio_main (b u r) (h:r≠std true):strandRatio b u r=1:=by
 rw [strandRatio,freq,rayOre,if_neg h,if_neg h,coin_one,div_self (root49 (Q_pos _)).1.ne',mul_one]
 refine (ask start _).use ?_;intro;rfl
lemma Flashes.ray_size (h:Flashes b u) (r):
   Grow shoeScale (hnorm (coin (rayOre b r))) 1:=by
 unfold rayOre;split
 · rw [gen_norm]
   have d:=normRoot_pos b
   refine Grow.trans (Grow.of_abs_le ?_) h.2.1
   rw [abs_of_pos d.1,abs_of_pos (zero_lt_one.trans_le (primePower_pos b))]
   nlinarith only [d.2,primePower_pos b,sq_nonneg (normRoot b-1)]
 · rw [coin_one,Foggy.one];exact Grow.refl _
def Tinsel (x:(fixed ℂ)):Prop:=ap49 chink (hnorm x) 1
private lemma pair49 {r x y:Hy ℝ} (p:0≤x) (e:x≤2*y):Grow r x y:=by
 refine ⟨1,?_⟩
 rw [pow_one,abs_of_nonneg p]
 exact e.trans (mul_le_mul (two_le_scale _) (le_abs_self _) (by linarith only [p,e])
  (zero_le_two.trans (two_le_scale _)))
private lemma tin49 {x} (h:Tinsel x):1≤2*hnorm x∧hnorm x≤2:=by
 have w:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt
  (Much.mul_bounded (x:=hnorm x-1) h (pair49 (r:=chink) zero_le_two (by norm_num:(2:Hy ℝ)≤2*1)))
 rw [abs_one,abs_lt] at w
 constructor<;>linarith only [w.1,w.2]
lemma Tinsel.of_sq {x} (h:Tinsel (x*x)):Tinsel x:=by
 rw [Tinsel,Foggy.mul] at h
 exact Grow.trans_much (Grow.of_abs_le (by
  rw [show hnorm x*hnorm x-1=(hnorm x-1)*(hnorm x+1) by ring,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left (Foggy.nn x)).trans (le_abs_self _)))) h
lemma Tinsel.inv {x} (h:Tinsel x):Tinsel x⁻¹:=by
 have a:0<hnorm x:=by linarith only [(tin49 h).1]
 have b:Grow chink (hnorm x)⁻¹ 1:=pair49 (inv_pos.mpr a).le (by
  rw [mul_one,inv_le_iff_one_le_mul₀ a];exact (tin49 h).1)
 rw [Tinsel,Foggy.inv]
 refine Grow.trans_much (Grow.of_abs_le ?_) (Much.mul_bounded (x:=hnorm x-1) h b)
 rw [sub_mul,mul_inv_cancel₀ a.ne',one_mul,abs_sub_comm]
lemma Tinsel.mul {x y} (h:Tinsel x) (k:Tinsel y):Tinsel (x*y):=by
 rw [Tinsel,Foggy.mul]
 have g {z} (u:Tinsel z):Grow chink (hnorm z) 1:=pair49 (Foggy.nn z) (by simpa using (tin49 u).2)
 have q:=AlmostEq.mul h k (g h) (g k)
 rw [one_mul] at q
 exact q
lemma Flashes.ratio (h:Flashes b u) (r):Tinsel (strandRatio b u r):=by
 by_cases e:r=std true
 · refine Tinsel.of_sq ?_
   rw [Tinsel,Foggy.mul,←sq,strandRatio,Foggy.mul,Foggy.real,
    mul_pow,sq_abs,div_pow,freq,rayOre,ite_eq_left e,ite_eq_left e,gen_norm,
    (normRoot_pos b).2,(root49 h.1).2,
    (root49 (Q_pos 2000000)).2,
    show u/anchorFreq*primePower b=primePower b*u/anchorFreq by ring]
   exact h.2.2
 · rw [strandRatio_main _ _ _ e,Tinsel,Foggy.one];exact AlmostEq.refl _
def tulle (x:(fixed ℂ)):PlaneV:=
 (Prog.read _ (fun ρ=>(Fin (1+1))→ℂ) (fun ρ=>Matrix.vecCons ((Complex.sqrt ρ.2)⁻¹) (Matrix.vecCons (Complex.sqrt ρ.2) Matrix.vecEmpty)) (Prog.push Unit (fun ρ=>ℂ) _ Prog.empty x) Crystal.Deck.PlaneV (doneClose _ _ (fun j1=>dischargeFixed _ _ _ x _ (rep_std _ ℂ) (fun y2 h3=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (zp zm h3) (zt (zp (zp zm (rep_std _ (Fin 2))) (rep_std _ ℂ))))))))
lemma tulle_v (x):tulle x 1*tulle x 1=x:=by
 refine (ask (ad start x) _).use ?_
 rintro ⟨_,x⟩
 change x^(2:ℂ)⁻¹*x^(2:ℂ)⁻¹=x
 by_cases e:x=0
 · rw [e,Complex.zero_cpow (by norm_num),mul_zero]
 · rw [←Complex.cpow_add _ _ e]
   norm_num
lemma tulle_h (x):tulle x 0=(tulle x 1)⁻¹:=by
 refine (ask (ad start x) _).use ?_
 rintro ⟨_,x⟩
 rfl
lemma tulle_ratio (x):tulle x 1/tulle x 0=x:=by
 rw [tulle_h,div_inv_eq_mul,tulle_v]
lemma Tinsel.tulle_arg {x} (h:Tinsel x) (i):Tinsel (tulle x i):=by
 have v:Tinsel (tulle x 1):= .of_sq (by rwa [tulle_v])
 rcases legs_cases i with rfl|rfl
 · rw [tulle_h];exact v.inv
 · exact v
def lace (b:FlareUp) (u:(fixed ℝ)) (r:Hy Bool):=
 tulle (strandRatio b u r)
lemma lace_main (b u i):lace b u (std false) i=1:=by
 rw [lace,strandRatio_main _ _ _ (by simp)]
 refine (ask (ad start i) _).use ?_
 rintro ⟨_,i⟩
 change (![ (Complex.sqrt 1)⁻¹,Complex.sqrt 1 ]:Fin 2→ℂ) i=1
 fin_cases i<;> simp [Complex.sqrt]
lemma Flashes.tinsel (h:Flashes b u) (r i):Tinsel (lace b u r i):=
 (h.ratio _).tulle_arg _
lemma Flashes.strand (h:Flashes b u) (r s):Strand s (lace b u r):=by
 intro i
 have a:=tin49 (h.tinsel r i)
 exact ⟨pair49 (Foggy.nn _) (by simpa using a.2),pair49 zero_le_one a.1⟩
lemma Flashes.lace_pair (h:Flashes b u) (r):
  lace b u r 0*lace b u r 1=1:=by
 rw [lace,tulle_h]
 exact inv_mul_cancel₀ ((h.strand r 1).ne 1)
lemma round_slant (x z):
  |(1/reach)*shearAmount x z-(hsqrt x/hsqrt anchorFreq)*z|
   ≤1/reach:=by
 have e:(hsqrt x/hsqrt anchorFreq)*z=
   (1/reach)*(z*(shearBase*hsqrt x)):=by
  unfold reach
  have:0<shearBase:=(expU_large _).1
  field_simp
 rw [e,←mul_sub,abs_mul,abs_of_pos (one_div_pos.mpr reach_pos.1)]
 refine mul_le_of_le_one_right (one_div_pos.mpr reach_pos.1).le ?_
 unfold shearAmount
 generalize z*(shearBase*hsqrt x)=w
 refine (ask (ad start w) _).use ?_
 rintro ⟨_,w⟩
 change |(⌊w⌋:ℝ)-w|≤1
 rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _)),neg_sub]
 exact (Int.fract_lt_one _).le
lemma Flashes.slant_near (h:Flashes b u) {z:(fixed ℝ)} (hz: |z| ≤ shoeScale) (r):
   NearSide shoeScale (lasting 1/lasting 0*coin (slantOre b u r z))
    (lace b u r 1/lace b u r 0*z):=by
 rw [lasting_apply,lasting_apply,span_h,span_v,lace,tulle_ratio,
   slantOre,coin_smul]
 constructor
 · rw [Foggy.mul,Foggy.real]
   have a:Grow shoeScale (hnorm (strandRatio b u r)) 1:=pair49 (Foggy.nn _) (by simpa using (tin49 (h.ratio r)).2)
   have q:Grow shoeScale |z| 1:=Grow.base_of_le ((abs_abs _).le.trans (hz.trans (le_abs_self _)))
   simpa only [one_mul] using a.mul q
 have val:=round_slant (freq u r) z
 rw [←mul_assoc,strandRatio,mul_right_comm _ _ (z:(fixed ℂ)),←sub_mul,
   ←hcOfReal_div,←hcOfReal_hintCast,←hcOfReal_mul,←hcOfReal_mul,←hcOfReal_sub]
 rw [Foggy.mul,Foggy.real]
 have a:tiny49 shoeScale (1/reach) 1:=by
   intro t
   apply reach_pos.2.2
   simpa only [one_mul,div_mul_cancel₀ _ reach_pos.1.ne'] using t.mul (Grow.refl reach)
 exact Much.mul_bounded (Grow.trans_much (Grow.of_abs_le
   ((abs_abs _).le.trans (val.trans (le_abs_self _)))) a) (h.ray_size r)
lemma Flashes.slant_mesh (h:Flashes b u) {z:(fixed ℝ)} (hz: |z| ≤ shoeScale) (r):
  Mesh shoeScale
   (wrap lasting lasting (slant (coin (slantOre b u r z))))
   (wrap (lace b u r) (lace b u r) (slant z)):=by
 rw [wrap_slant lasting_strand.ne,wrap_slant (h.strand r 1).ne]
 exact .slant (h.slant_near hz r)
lemma Flashes.slant_inv_mesh (h:Flashes b u) {z:(fixed ℝ)} (hz: |z| ≤ shoeScale) (r):
  Mesh shoeScale
   (wrap lasting lasting (slant (-coin (slantOre b u r z))))
   (wrap (lace b u r) (lace b u r) (slant (-(z:(fixed ℂ))))):=by
 rw [wrap_slant lasting_strand.ne,wrap_slant (h.strand r 1).ne,mul_neg,mul_neg]
 exact .slant (h.slant_near hz r).neg
def silken (b:FlareUp) (u:(fixed ℝ)) (f:Foot):PlaneM:=
 wrap (lace b u (src f)) (lace b u (dst f)) (silver f)
def satin (b:FlareUp) (u:(fixed ℝ)) (f:Foot):PlaneM:=
 wrap (recipV lasting) (recipV lasting) (silken b u f)
lemma wrap_satin (b u f):
  wrap lasting lasting (satin b u f)=silken b u f:=
 wrap_cancel lasting_strand.ne lasting_strand.ne
structure Tour (f:Foot) (c:Clocks) (z:(fixed ℝ)) (d:Clocks) (w:(fixed ℝ)):Prop where
 fits:Fits f c z d w
 room:Room c z
 room':Room d w
variable {f:Foot} {c d:Clocks} {z w:(fixed ℝ)}
lemma Tour.silken_mesh (t:Tour f c z d w) (h:Flashes b u):
  Mesh shoeScale (silken b u f) (silken b u f):=
 (t.fits.silver t.room t.room').wrap (h.strand _ _) (h.strand _ _)
lemma Tour.satin_mesh (t:Tour f c z d w) (h:Flashes b u):
  Mesh shearBase (satin b u f) (satin b u f):=
 ((t.silken_mesh h).grow (Grow.base_of_le (le_of_not_ge fun a=>expU_gap 4095 5119 (by decide) (Grow.base_of_le a)))).wrap lasting_strand.recip lasting_strand.recip
lemma Fits.satin_det (t:Fits f c z d w) (h:Flashes b u):
  hdet (satin b u f)=1:=by
 rw [satin,wrap_det,div_self
  (mul_ne_zero (lasting_strand.recip.ne _) (lasting_strand.recip.ne _)),
  silken,wrap_det,h.lace_pair,h.lace_pair,
  Deck.silver,det_incM,t.1]
 simp
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Base
def inflate (E:Base) (D:ℕ) (h:E.C≤D):Base:=
 { E with
   C:=D
   C_large:=E.C_large.trans h
   C_dom:=E.C_dom.trans h
   bad_le:=fun p hp=>(E.bad_le p hp).trans h
   dense:=fun v=>
    let ⟨P,hp,d⟩:=E.dense v
    ⟨P,hp,d.trans (by exact_mod_cast h)⟩
   sep:=fun p hp g P ne ht=>
    (one_div_le_one_div_of_le (by exact_mod_cast E.C_pos)
      (by exact_mod_cast h)).trans (E.sep p hp g P ne ht) }
namespace Tune
variable {E:Base} {ι:Type} [Finite ι] (T:Tune E ι)
include T
lemma adequate_exists:
   ∃D,∃h:E.C≤D,∀k,∃S,Adequate (E.inflate D h) k S:=by
 let n:=32*E.ℓ
 let r:=256+E.ℓ
 let a:=(E.Fix n).index
 let D:=a*(E.C+r*rate ι)
 have hD:E.C+r*rate ι≤D:=
   Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (T.finite_index n))
 refine ⟨D,(Nat.le_add_right ..).trans hD,?_⟩
 intro k
 let N:=n*E.ℓ^(k*r)
 have lev:E.level (fullLevel E k)≤E.level N:=E.level_mono
   (mul_dvd_mul (dvd_mul_right ..) (by rw [pow_mul];gcongr;dsimp [r];omega))
 obtain ⟨nf,gal,deg⟩:=T.arithmetic N
 refine ⟨E.field N,{
   nf:=nf
   gal:=gal
   unr:= ?_
   degree:= ?_
   roots:= ?_
   root:=E.in_field .root
   x:=fun _ hp=>E.in_field (.x _ (lev hp))
   y:=fun _ hp=>E.in_field (.y _ (lev hp))
   sigma:= ?_
   phase:=fun _ _ h h'=>T.phase_field (lev h) (lev h') }⟩
 · intro p hp
   have two:=p.prop.coprime_iff_not_dvd.mpr
     (Nat.not_dvd_of_pos_of_lt (by decide:0<2)
      (lt_of_lt_of_le (by decide) (E.clean_large _ hp)))
   have cop:=E.clean_coprime hp
   exact T.unr hp (((two.pow_right 5).mul_right cop).mul_right (cop.pow_right _))
 · rw [deg]
   change _∣D*E.ℓ^(k*D)
   refine (T.growth (dvd_mul_left ..) _).trans (mul_dvd_mul (dvd_mul_right ..)
     (pow_dvd_pow _ ?_))
   rw [mul_assoc]
   exact Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans hD)
 · intro z hz
   rw [←pow_mul,←orderOf_dvd_iff_pow_eq_one] at hz
   have h:orderOf z∣N:=hz.trans (dvd_mul_left ..)
   exact E.in_field (.unity _ (orderOf_dvd_iff_pow_eq_one.mp
     (dvd_mul_of_dvd_left (dvd_pow h (by decide)) _)))
 · intro z hz
   change E.T.sigma z∈_
   rcases eq_or_ne (pr z) 0 with zero|ne
   · rw [(E.T.sigma_eq_zero _).mpr zero];exact zero_mem _
   · rw [←E.T.lead_of_ne ne];exact E.in_field (.lead _ (lev hz))
lemma exists_env:
  ∃F:Env,F.a=E.a∧F.b=E.b∧F.r=E.r∧F.rad=E.rad:=by
 obtain ⟨D,h,fields⟩:=T.adequate_exists
 choose sub adequate using fields
 exact ⟨⟨E.inflate D h,sub,fun k _=>adequate k⟩,rfl,rfl,rfl,rfl⟩
end Tune
end OAI.NumberTheory.RankCircuits.EC.Base
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot} {x y:(fixed ℝ)} {p:HPrime} {M N:Swatch}
section
variable {l r:Slot} {c:(fixed ℝ)}
theorem slot_vol_up (hs:z.Live s) (hx:z.u.Mod x):
  (plg z.u.v ((z.slot s x .canon).vol) (z.K0*s.self+x*s.nu)):=by
 have m:=(B35.unif z.bound_K0.2 z.G).mul ((Slot.self35 hs.mod).mono z.dg35)
 refine B35.seq (B35.left le_rfl (z.slot_vol_canon hs hx)) ?_
 refine B35.move (B35.right z.ug35 (Scale.res_approx m)) ?_
 linarith only [Scale.R.val_le.mpr (z.intercept_upper hs)]
set_option synthInstance.maxSize 2048 in
private theorem halves_volume (hs:z.Live s) (hx:z.u.Mod s.mu) (h:s.Halves c l r):
  (plg z.u.v (((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (z.slot l s.mu .canon) (z.slot r s.mu .canon))).vol) (5*z.tax s)):=by
 have e:s.mu*l.nu+s.mu*r.nu=s.mu*s.nu:=by rw [←mul_add,h.nu]
 have f:z.K0*l.self+z.K0*r.self≤5*(z.K0*s.self):=by
  rw [←mul_add,mul_left_comm (5:(fixed ℝ))]
  exact mul_le_mul_of_nonneg_left h.self_bound (by linarith only [z.bound_K0.1])
 refine B35.seq (B35.left (z.ur35.trans z.on_h.2.le) ((z.slot l s.mu .canon).vol_prod (z.slot r s.mu .canon))) ?_
 refine B35.seq (B35.plus (z.slot_vol_up (hs.mono h.left) hx) (z.slot_vol_up (hs.mono h.right) hx)) (B35.le ?_)
 linarith only [e,f,z.tax_covers s,mul_nonneg s.mu_pos.le s.nu_pos.le]
set_option synthInstance.maxSize 2048 in
private theorem critical_res (hs:z.Live s) (ht:t≤ s) (hx:z.u.Mod s.mu):
  (z.sec s.mu).Budget z.u (z.slot t s.mu .canon) (z.res s t) 0:=by
 have e:=z.res_ev hs ht hs.mu
 rw [z.ev_self hs,Hom.comp_id] at e
 rw [e]
 exact (z.slot_arrow_ev (hs.mono ht) hs.mu hx (B35.le le_rfl)).bill
private theorem project {X Y Z:z.C.Obj} {X' Y' Z':HPrime→z.H.Obj}
  {a:z.curve.Bundle X X'} {b:z.curve.Bundle Y Y'} {d:z.curve.Bundle Z Z'}
  {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {g:(OAI.NumberTheory.RankCircuits.HX.Hom X Z)} {D:(OAI.NumberTheory.RankCircuits.HX.Hom X X)}
  (h:Fork.Shows (f.pair g) D)
  (u:a.Budget z.u b f 0) (v:a.Budget z.u d g 0) (e:a.vol=0):
  a.Budget z.u a D ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod b d)).vol:=by
 have k:=u.pair v
 rw [zero_add] at k
 have eq:((f.pair g).inv h.bij).comp (f.pair g)=Hom.id _:=by
  apply Hom.ext;intro x;rw [Hom.comp_apply,Hom.inv_apply,Hom.id_apply]
 have back:=k.inverse _ (by apply Hom.ext;intro x;rw [Hom.comp_apply,Hom.apply_inv,Hom.id_apply]) eq
 have l:=back.comp (((b.arrow_id.prod (d.arrow_zero d)).bill).comp k)
 rw [←h.left,←Hom.comp_assoc,eq,Hom.id_comp,zero_add,zero_add,zero_add,e] at l
 exact l.relax (B35.le (by simp))
end
set_option synthInstance.maxSize 2048 in
theorem critical_rad (hs:z.Live s) (hx:z.u.Mod s.mu) (c:(fixed ℝ)):
   (z.sec s.mu).Budget z.u (z.sec s.mu) (z.rad s c) (5*z.tax s):=by
 have p:0≤5*z.tax s:=mul_nonneg (by norm_num) ((add_nonneg
   (mul_nonneg (by linarith only [z.bound_K0.1]) s.self_pos.le)
   (mul_nonneg s.mu_pos.le s.nu_pos.le)).trans (z.tax_covers s))
 rcases le_or_gt c s.a with h|a
 · rw [(z.rad_sized hs).of_le h]
   exact (arrow_zero _ _).bill.relax (B35.le p)
 rcases le_or_gt s.b c with h|b
 · rw [(z.rad_sized hs).of_ge h]
   exact (arrow_id _).bill.relax (B35.le p)
 obtain ⟨l,r,h⟩:=Slot.exists_halves a b
 exact (z.project (z.fork hs h)
   (z.critical_res hs h.left hx) (z.critical_res hs h.right hx) (by rw [z.sec_vol])).relax
    (z.halves_volume hs hx h)
set_option synthInstance.maxSize 2048 in
theorem slot_rad (hs:s.Mod z.u) (hx:z.u.Mod x) (hm:z.Worn M) (c:(fixed ℝ)):
  (z.slot s x M).Budget z.u (z.slot s x M) (z.rad s c) (6*z.tax s):=by
 have ls:z.Live s:=z.live hs
 have hy:z.u.Mod s.mu:=Slot.mu35 hs
 refine z.slot_shift_to (x':=s.mu) (y':=s.mu) hs hs hx hx hy (B36.anti (B35.le le_rfl) (B35.le le_rfl)) hm hm
  (fun e he=>z.rad_ver ls he c) ?_
 intro e he _
 have m:z.r.Mod (z.tax s):=(B35.unif (B35.plusTwo z.bound_K0.2) _).mul ((Slot.self35 hs).mono z.ur35)
 apply z.slot_transfer ls ls _ ((B35.unif (show Grow (2:Hy ℝ) 6 1 from ⟨3,by norm_num⟩) _).mul m) z.worn_canon z.worn_canon he he
  (fun p hp=>⟨_,z.slot_spec_rad ls hp _ _ (he p hp) c⟩)
 have f:=(z.slot_ev hs ls.mu hy (B35.le le_rfl)).comp
  ((z.critical_rad ls hy c).comp (z.slot_critical hs))
 rw [z.ev_self ls,Hom.id_comp,Hom.comp_id] at f
 exact f.relax (B35.le (by linarith only))
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace ACT
variable {G:Grouping A} {s:Spec ι} {B:Block G}
namespace Grid
lemma sizes {q P t:ℝ} (hq:0<q) (hq':q≤1/10^6)
   (hP:1/q≤P) (ht:0<t) (ht':t≤P):
   ∃U V H:ℕ,P≤V∧(1+t)*V≤U∧(0:ℝ)<H∧
    H*(V:ℝ)≤P^8∧
    (1-3*q)*((H+(U:ℝ))*U)≤(1+t)*(H*(V:ℝ)):=by
 let V:= ⌈P⌉₊
 let U:= ⌈(1+t)*V⌉₊
 have hv:P≤V∧(V:ℝ)≤P+1:=⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by exact (ht.trans_le ht').le)).le⟩
 have hu:(1+t)*V≤U∧(U:ℝ)≤(1+t)*V+1:=⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le⟩
 have pbig:10≤P:=(le_div_iff₀ hq |>.mpr (by linarith:10*q≤1)).trans hP
 have vp:=(ht.trans_le ht').trans_le hv.1
 have vu:(V:ℝ)≤U:=(le_mul_of_one_le_left vp.le (le_add_of_nonneg_right ht.le)).trans hu.1
 have up:=vp.trans_le vu
 have mv:1≤q*V:=by rw [mul_comm];exact (div_le_iff₀ hq).mp (hP.trans hv.1)
 have mu:=mv.trans (mul_le_mul_of_nonneg_left vu hq.le)
 refine ⟨U,V,U*V,hv.1,hu.1,?_,?_,?_⟩
 · rw [Nat.cast_mul];exact mul_pos up vp
 · have p:1≤P:=by linarith only [pbig]
   rw [Nat.cast_mul]
   rw [show P^8=P^4*P^2*P^2 by ring]
   have vv:V≤P^2:=by nlinarith only [hv.2,pbig]
   have uu:U≤P^4:=by
    rw [show P^4=(P^2)^2 by ring]
    have w:1+t≤P^2-1:=by nlinarith only [pbig,ht']
    linarith only [hu.2,mul_le_mul w vv vp.le (by nlinarith only [pbig]:(0:ℝ)≤P^2-1),show 1≤P^2 from one_le_pow₀ p]
   gcongr
 · have u:(1-q)*U≤(1+t)*V:=by linarith only [hu.2,mu]
   have w:(1-q)*(U*V+(U:ℝ))≤U*V:=by linarith only [mul_le_mul_of_nonneg_left mv up.le,mul_nonneg hq.le up.le]
   rw [Nat.cast_mul,mul_left_comm (1+t)]
   have q1:0≤1-q:=by linarith
   refine le_trans ?_ (mul_le_mul w u (by positivity) (by positivity))
   rw [mul_mul_mul_comm (1-q)]
   exact mul_le_mul_of_nonneg_right (by nlinarith only [hq,sq_nonneg q]) (by positivity)
open Filter Topology
lemma trim {q:ℝ} (hq:0<q) (n:ℕ):
  ∃r:ℝ,0<r∧r<1∧1-q≤r^n:=by
 refine Eventually.exists (f:=𝓝[<] 1) ?_
 have e: ∀ᶠ r in 𝓝 (1:ℝ),1-q<r^n:=
  (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp [hq])
 filter_upwards [Ioo_mem_nhdsLT zero_lt_one,eventually_nhdsWithin_of_eventually_nhds e]
  with r hr w using ⟨hr.1,hr.2,w.le⟩
omit [Fintype ι] in
lemma assign {m n k:ℕ} {T:Type} [Finite T]
  (h:(m*(n:ℝ))^s.axes.card*k≤Nat.card T):
  Nonempty (Square s m n×Fin k ↪ T):=by
 let:=Fintype.ofFinite T
 refine Function.Embedding.nonempty_of_card_le ?_
 rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
  Nat.card_prod,Nat.card_fin,card_square]
 exact_mod_cast h
lemma exists_good (g:s.Valid) (e:B.Valid s 1):
  ∃L:Grid s B,L.Good:=by
 obtain ⟨U,V,H,v,u,h,d,p⟩:=
  sizes g.q_pos g.q_le g.P_ge e.t_pos e.t_le
 have v':=g.P_pos.trans_le v
 have u':(0:ℝ)<U:=lt_of_lt_of_le (by have:=e.t_pos;positivity) u
 let D:=(H*(V:ℝ))^s.axes.card
 let F:=((H+(U:ℝ))*U)^s.axes.card
 have hD:0<D:=by unfold D;positivity
 have hF:0<F:=by unfold F;positivity
 have hb:0≤B.load:=by
  have:=e.Rx_pos
  have:=e.Ry_pos
  have:=e.t_pos
  unfold Block.load
  positivity
 have p1:1≤ s.P:=le_trans (by norm_num) g.P_big
 have dx:D≤ s.P^100:=by
  refine (pow_le_pow_left₀ (by positivity) d _).trans ?_
  rw [←pow_mul]
  exact pow_le_pow_right₀ p1 (by have:=g.axes_card;omega)
 have hx:=columns g.q_pos p1 g.P_ge dx (by positivity) e.cols
 have fr:=fraction g.q_pos g.q_le (by positivity) g.axes_card p
 obtain ⟨l,m,vx,vy,earn,sz,rr⟩:=
  round g.q_pos g.q_le hD hF (by positivity) (by positivity) hb hx
   fun n=>rows hD hF (by positivity) hb fr (e.rows (Nat.card_pos_iff.mp n).1)
 obtain ⟨r,r0,r1,rt⟩:=trim g.q_pos (dim ι)
 obtain ⟨col⟩:=assign vx
 unfold F at vy
 rw [←Nat.cast_add] at vy
 obtain ⟨row⟩:=assign vy
 exact ⟨⟨U,V,H,l,m,r,col,row⟩,g,e,v,u,r0,r1,rt,earn,sz,rr⟩
end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
variable {G:Scale} {kx ky kz:Sig G} {C:HX G kx} {D:HX G ky} {E:HX G kz}
 {X:C.Obj} {Y:D.Obj} {Z:E.Obj} {n:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
structure Crossing (r:Rig n X) (s:Rig n Y) (f:CutMap X Z) (g:CutMap Y Z):Prop where
 left:f.Gentle
 right:g.Gentle
 mask i: ∃q,f.Sync (r.mask i) q∧g.Sync (s.mask i) q
 lane x: ∃q:Z.End,(∀U,f ((r.xorLane x).image U)=q.image (f U))∧
  (∀V,g ((s.xorLane x).image V)=q.image (g V))
namespace Crossing
variable {r:Rig n X} {s:Rig n Y} {f:CutMap X Z} {g:CutMap Y Z}
 (c:Crossing r s f g)
include c
theorem swap:Crossing s r g f:=
 ⟨c.right,c.left,fun i=>(c.mask i).imp fun _=>And.symm,
   fun i=>(c.lane i).imp fun _=>And.symm⟩
variable [Testable (Dice n)] {A:Swatch (Dice n) X} {B:Swatch (Dice n) Y} {U V}
 (h:r.Impression A U) (k:s.Impression B V)
include h k
theorem leak_le:
  (f U).leak (g V)≤(f.forward A).loss (g.forward B):=by
 obtain ⟨a,wa,rfl,la⟩:=h.path
 obtain ⟨b,wb,rfl,lb⟩:=k.path
 have ja:Legal a:=wa.nice
 have jb:Legal b:=wb.nice
 have leak (A B:Swatch (Dice n) Z):Legal (fun i=>(A.val i).leak (B.val i)):=
  legal_fun fun W _ a=>((Sub.legal_leak.map (legal_auto Z W)).app (A.2.map a)).app (B.2.map a)
 calc
  _=(f.forward (r.fixup (a n))).loss (g.forward (s.fixup (b n))):=by
    rw [(c.left.like la).loss (c.right.like lb)]
    exact (flat_loss (I:=Dice n) (f U) (g V)).symm
  _≤(f.forward (a n)).loss (g.forward (b n)):=by
    unfold loss
    refine lift_avg_le (fun i=> ?_) (leak (f.forward (r.fixup (a n))) (g.forward (s.fixup (b n))))
     (leak (f.forward (a n)) (g.forward (b n)))
    simp only [CutMap.forward,fixup_val]
    obtain ⟨_,t,u⟩:=c.lane i
    rw [t,u]
    exact Hom.leak_image_le ..
  _≤_:=Legal.descend (f:=fun i=>(f.forward (a i)).loss (g.forward (b i)))
   (legal_fun fun _ _ i=>(Swatch.legal_loss.map (f.legal_forward.map (ja.map i))).app
    (g.legal_forward.map (jb.map i))) r.short fun i w=>by
    obtain ⟨_,p,q⟩:=c.mask i
    rw [wa.step i w,wb.step i w]
    have inv:Function.Involutive (switch i:(Arr (Dice n) (Dice n))):=turn_inv _
    rw [(p.flap c.left (wa.shaded h.shade w.le i) inv).loss
      (q.flap c.right (wb.shaded k.shade w.le i) inv)]
    exact flap_loss_le _ _ p.hot inv.bijective
theorem agree (e: ∀i,f (A.val i)=g (B.val i)):f U=g V:=by
 have l:f.forward A=g.forward B:=Swatch.ext e
 have a:=c.leak_le h k
 have b:=c.swap.leak_le k h
 rw [l,loss_self] at a b
 exact le_antisymm (Sub.leak_eq_zero.mp (le_antisymm a (Sub.leak_nonneg ..)))
  (Sub.leak_eq_zero.mp (le_antisymm b (Sub.leak_nonneg ..)))
end Crossing
end OAI.NumberTheory.RankCircuits.Butterfly.Rig
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj} {n:(fixed ℕ)}
variable [C.FullStock] [Testable (Dice n)]
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA.Transfer NSA.Transfer.Prog in
private theorem hv49 {b:Hy ℕ}:Legal (@hval b):=
 legal_fun fun J x t=>plot_read ((ρ:(_:PUnit.{1})× ℕ)×Fin ρ.2) (fun _=>ℕ) (fun ρ=>ρ.2.val)
  (plot_push ((_:PUnit.{1})× ℕ) (fun ρ=>Fin ρ.2)
   (legal_auto (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty b) J) t)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 1000000 in
private theorem rd49 {j:Stage} {N:Sample→ℕ} (h:Rep j n N):
  Rep j (Dice n) (fun i=>Fin (N i)→Bool):=
 by
  have m:=models_push _ (fun _=>ℕ) _ _ n _ N models_empty h
  exact rep_readType _ (fun η=>Fin η.2→Bool) _ _ m
set_option maxHeartbeats 1000000 in
private theorem sw49 {j:Stage} {N K:Sample→ℕ} (hn:Rep j n N)
  {k:Hy ℕ} (h:Rep j k K) {x:Dice n} {Y:∀i,Fin (N i)→Bool} (e:Rep j x Y):
  Rep j (switch k x) (fun i b=>decide (b.val=K i) ^^ Y i b):=by
 have g:=models_push _ (fun _=>ℕ) _ _ n _ N models_empty hn
 have v:Rep j (single (n:=n) k) (fun i (b:Fin (N i))=>decide (b.val=K i)):=
  rep_read _ _ _ _ _ _ _ (models_push _ (fun _=>ℕ) _ _ k _ K g h)
 have w0:=models_push ((_:Unit)× ℕ) (fun η=>Fin η.2→Bool) (Dice n) _ (single (n:=n) k) _
  (fun i (b:Fin (N i))=>decide (b.val=K i)) g v
 have w:Rep j (turn (single (n:=n) k))
    (fun i (y:Fin (N i)→Bool) b=>decide (b.val=K i) ^^ y b):=
  rep_read ((η:(_:Unit)× ℕ)×(Fin η.2→Bool))
    (fun η=>(Fin η.1.2→Bool)→Fin η.1.2→Bool) (fun η y i=>η.2 i ^^ y i) _ _ _ _ w0
 exact rep_ieval (rd49 hn) (rd49 hn) w e
private def seq49 {n:ℕ} {I T:Type 3} (s:I×(Fin n→Bool)→T) (u:Fin n×T×T→T)
  (i:I) (k:ℕ):(Fin n→Bool)→T:=
 Nat.rec (motive:=fun _=>(Fin n→Bool)→T) (fun x=>s (i,x)) (fun k f x=>
  if h:k<n then u (⟨k,h⟩,f x,f (fun b=>decide (b.val=k) ^^ x b)) else f x) k
private theorem step49 {n:ℕ} {I T:Type 3} (s:I×(Fin n→Bool)→T) (u:Fin n×T×T→T)
  (i:I) {k:ℕ} (h:k<n) (x:Fin n→Bool):
  seq49 s u i (k+1) x=u (⟨k,h⟩,seq49 s u i k x,seq49 s u i k (fun b=>decide (b.val=k) ^^ x b)):=by
 change (if e:k<n then u (⟨k,e⟩,seq49 s u i k x,seq49 s u i k (fun b=>decide (b.val=k) ^^ x b)) else seq49 s u i k x)=_
 rw [dif_pos h]
set_option maxHeartbeats 1700000 in
private theorem rec49 {I T:NSA.Obj.{3}} (s:Arr (ProdObj I (Dice n)) T)
   (u:Arr (ProdObj (HFin n) (ProdObj T T)) T):
   ∃v:Arr I (Arr (fixed ℕ) (Arr (Dice n) T)),
    (∀i x,v i 0 x=s (ipair i x))∧
    (∀i k,k<n→ ∃j,hval j=k∧ ∀x,
     v i (k+1) x=u (ipair j (ipair (v i k x) (v i k (switch k x))))):=by
 obtain ⟨j,N,J,a,b⟩:=pair_rep_hy n I
 obtain ⟨r,V,c⟩:=(rep_std j (Type 3)).exists_rep T
 obtain ⟨l,S,d⟩:=(rep_arr (rep_prod (b.reidx r) (rd49 (a.reidx r))) c).exists_rep s
 have t:=c.reidx l
 have m:=(a.reidx r).reidx l
 obtain ⟨w,U,f⟩:=(rep_arr (rep_prod (rep_hfin m) (rep_prod t t)) t).exists_rep u
 have hn:=m.reidx w
 have hi:=((b.reidx r).reidx l).reidx w
 have ht:=t.reidx w
 have hd:=rd49 hn
 have hv:=rep_arr (rep_std w.stage ℕ) (rep_arr hd ht)
 obtain ⟨v,hv⟩:=(rep_arr hi hv).exists_represented (fun i=>seq49 (S (w i)) (U i))
 refine ⟨v,?_,?_⟩
 · intro i x
   obtain ⟨q,W,y⟩:=hi.exists_rep i
   obtain ⟨p,D,z⟩:=(hd.reidx q).exists_rep x
   have g:=(ht.reidx q).reidx p
   have o:=(hd.reidx q).reidx p
   have e:=(hi.reidx q).reidx p
   have vi:=rep_ieval e (rep_arr (rep_std _ ℕ) (rep_arr o g)) ((hv.reidx q).reidx p) (y.reidx p)
   exact (rep_ieval o g (rep_ieval (rep_std _ ℕ) (rep_arr o g) vi (pz _)) z).unique
    (rep_ieval (rep_prod e o) g (((d.reidx w).reidx q).reidx p) (rep_ipair e o (y.reidx p) z))
 intro i k hk
 obtain ⟨q,W,y⟩:=hi.exists_rep i
 obtain ⟨p,K,z⟩:=(rep_std q.stage ℕ).exists_rep k
 have h:=(hn.reidx q).reidx p
 obtain ⟨b,_,hb⟩:=reindex_of_eventually ((plt z h).mp hk)
 have m:=h.reidx b
 have k':=z.reidx b
 have a:=rep_hfin m
 obtain ⟨j,hj⟩:=a.exists_represented (fun i=>⟨K (b i),hb i⟩)
 refine ⟨j,(rep_hval m hj).unique k',fun x=>?_⟩
 obtain ⟨r,Y,hx⟩:=(rd49 m).exists_rep x
 have g:=(((ht.reidx q).reidx p).reidx b).reidx r
 have o:=rd49 (m.reidx r)
 have e:=(((hi.reidx q).reidx p).reidx b).reidx r
 have vi:=rep_ieval e (rep_arr (rep_std _ ℕ) (rep_arr o g))
   ((((hv.reidx q).reidx p).reidx b).reidx r) (((y.reidx p).reidx b).reidx r)
 have vk:=rep_ieval (rep_std _ ℕ) (rep_arr o g) vi (k'.reidx r)
 have va:=rep_ieval (rep_std _ ℕ) (rep_arr o g) vi (pa (k'.reidx r) (po _))
 have l:=rep_ipair g g (rep_ieval o g vk hx)
   (rep_ieval o g vk (sw49 (m.reidx r) (k'.reidx r) hx))
 have p':=rep_ipair (a.reidx r) (rep_prod g g) (hj.reidx r) l
 have u':=rep_ieval (rep_prod (a.reidx r) (rep_prod g g)) g
   ((((f.reidx q).reidx p).reidx b).reidx r) p'
 apply ((rep_ieval o g va hx).eq_iff u').mpr
 apply Filter.Eventually.of_forall
 intro j
 exact step49 _ _ _ (hb (r j)) _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2800000 in
theorem issue (r:Rig n X) {I:NSA.Obj.{3}} [Testable I]
   {A:I→Swatch (Dice n) X} (l:Legal A):
   ∃w:I→(fixed ℕ)→Swatch (Dice n) X,Legal w∧
     (∀i,r.Walks (w i))∧ ∀i,w i 0=A i:=by
 have small:=Scale.small_hFin r.short
 letI:=Scale.Small.testable G (HFin n)
 obtain ⟨mint⟩:=minted_sub (fun _:Dice n=>X) (legal_fun fun P _ _=>legal_auto X P)
 let get (t):=mint.get blank t
 have rich_get:Richly get:=
   mint.rich (fun _=>blank) (fun t=>t) (isInternal_const _ _) IsInternal.id
 have lg:=rich_get.legal
 have lx (D:NSA.Obj.{3}):Petit (fun _:D=>X):=
   ⟨legal_fun fun P _ _=>legal_auto X P,Knotted.const X⟩
 obtain ⟨st,⟨s,rfl⟩,hs⟩:=mint.lift (fun _=>blank)
   (fun j:(ProdObj I (Dice n))=>(A (ifst j)).val (isnd j)) (isInternal_const _ _)
   (Sub.rich_petit (lx _) ((show Legal (fun j:ProdObj I (Dice n)=>(A (ifst j)).val (isnd j)) from
     legal_fun fun _ _ u=>(plot_val (l.map (legal_ifst.map u))).app (legal_isnd.map u)).petit))
 have graph:Legal (fun i:HFin n=>(r.mask (hval i)).graph):=
   legal_fun fun P _ t=>((Hom.legal_graph.map (legal_auto X P)).app (legal_auto X P)).app
     (r.legal_mask.map (hv49.map t))
 obtain ⟨advance,⟨u,rfl⟩,hu⟩:=mint.lift (fun _=>blank)
   (fun j:(ProdObj (HFin n) ((ProdObj mint.T mint.T)))=>
     (r.mask (hval (ifst j))).gate (get (ifst (isnd j))) (get (isnd (isnd j))))
   (isInternal_const _ _) (by
     let D:=ProdObj (HFin n) (ProdObj mint.T mint.T)
     have op:Richly (fun j:D=>(r.mask (hval (ifst j))).graph):=
      Sub.rich_petit (Sub.petitProdObj (lx D) (lx D))
       (graph.petit.pull (fun j:D=>ifst j) first_internal)
     have y:=rich_get.pull (fun j:D=>ifst (isnd j)) (first_internal.comp second_internal)
     have z:=rich_get.pull (fun j:D=>isnd (isnd j)) (second_internal.comp second_internal)
     exact Sub.rich_sup (Hom.rich_image (lx D) (lx D) (hu:=y) op)
      (Sub.rich_inf z (Hom.rich_ker (lx D) (lx D) op)))
 obtain ⟨v,z,p⟩:=rec49 s u
 let w (i:I) (k:Hy ℕ):Swatch (Dice n) X:=
   ⟨fun x=>get (v i k x),legal_fun fun _ _ t=>lg.map ((legal_ieval_const (v i k)).map t)⟩
 have lw:Legal w:=by
   refine legal_fun fun _ _ t=>plot_fun fun _ r _ a=>plot_fun fun W q _ b=>?_
   have j:=(legal_ieval_const v).map (t.reindex r)
   have k:=(((legal_ieval.map (legal_auto _ _)).app (legal_auto _ _)).app j).app a
   exact lg.map ((((legal_ieval.map (legal_auto _ W)).app (legal_auto _ W)).app (k.reindex q)).app b)
 refine ⟨w,lw,fun i=>⟨lw.app (legal_auto i),fun k h=> ?_⟩,fun i=> ?_⟩
 · obtain ⟨j,rfl,hj⟩:=p i k h
   refine Swatch.ext fun x=> ?_
   simp only [w,flap_val,hj]
   symm
   simpa using congrFun hu (ipair j (ipair (v i (hval j) x) (v i (hval j) _)))
 · refine Swatch.ext fun x=> ?_
   simp only [w,z]
   simpa using congrFun hs.symm (ipair i x)
theorem print_family (r:Rig n X) {I:NSA.Obj.{3}} [Testable I]
  {A:I→Swatch (Dice n) X} (l:Legal A)
  (h: ∀i,r.Ink (A i)):
  ∃u:I→X.Sub,Legal u∧ ∀i,r.Impression (A i) (u i):=by
 obtain ⟨w,m,q,z⟩:=r.issue l
 simpa only [z] using develop m q (by simpa only [z])
theorem print_one {r:Rig n X} {A} (h:r.Ink A):
  ∃U,r.Impression A U:=by
 obtain ⟨P,_,f,_⟩:=Testable.exists_retract (A:=Dice n)
 obtain ⟨u,_,m⟩:=r.print_family (A:=fun _:P=>A) (legal_fun fun W _ _=>legal_auto A W) (fun _=>h)
 exact ⟨_,m (f blank)⟩
end OAI.NumberTheory.RankCircuits.Butterfly.Rig
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj} {n:(fixed ℕ)}
structure Tariff (r:Rig n X) (c:X.Sub→G.R):Prop where
 legal:Legal c
 lip: ∃d,∀u v,c u≤c v+d*(u.leak v+v.leak u)
 sup u v:c (u⊔v)≤c u+c v
 split i u:c ((r.mask i).image u)+c ((r.mask i).dusk u)≤c u
 perm x u:c ((r.xorLane x).image u)≤c u
namespace Tariff
variable [Testable (Dice n)] {r:Rig n X} {c}
 (t:Tariff r c)
include t
set_option maxHeartbeats 1350000 in
theorem flap (A:Swatch (Dice n) X) (i):
  ravg (fun x=>c ((A.flap (r.mask i) (switch i)).val x))≤
   ravg (fun x=>c (A.val x)):=by
 let f x:=c ((r.mask i).image (A.val x))
 let g x:=c ((r.mask i).dusk (A.val x))
 have la (A:Swatch (Dice n) X):Legal (fun x=>c (A.val x)):=
  legal_fun fun _ _ h=>t.legal.map (A.2.map h)
 have lf:Legal f:=la (A.act (r.mask i))
 have lg:Legal g:=legal_fun fun W _ h=>t.legal.map
  (((Hom.legal_dusk.map (legal_auto X W)).app (legal_auto (r.mask i) W)).app (A.2.map h))
 have l (u:Dice n→G.R) (b:Legal u):Legal (fun x=>f x+u x):=
  legal_fun fun W _ h=>((Scale.legal_add W).app (lf.map h)).app (b.map h)
 calc
  _≤ravg (fun x=>f x+g (switch i x)):=lift_avg_le (fun _=>t.sup ..)
   (la (A.flap (r.mask i) (switch i)))
   (l _ (legal_fun fun _ _ h=>lg.map ((legal_ieval_const (switch i)).map h)))
  _=ravg (fun x=>f x+g x):=spin (turn_inv (single (n:=n) i)).bijective f g lf lg
  _≤_:=lift_avg_le (fun _=>t.split ..) (l _ lg) (la A)
set_option maxHeartbeats 1800000 in
theorem bound {A:Swatch (Dice n) X} {U}
  (h:r.Impression A U):c U≤ravg (fun x=>c (A.val x)):=by
 obtain ⟨a,w,rfl,g⟩:=h.path
 have nice:Legal a:=w.nice
 let B:=r.fixup (a n)
 obtain ⟨d,j⟩:=t.lip
 have la (A:Swatch (Dice n) X):Legal (fun x=>c (A.val x)):=
  legal_fun fun _ _ h=>t.legal.map (A.2.map h)
 have l (A D:Swatch (Dice n) X):Legal (fun x=>(A.val x).leak (D.val x)):=
  legal_fun fun W _ h=>((Sub.legal_leak.map (legal_auto X W)).app (A.2.map h)).app (D.2.map h)
 have lf:=l (flat _ U) B
 have lh:=l B (flat _ U)
 let leak x:=((flat (Dice n) U).val x).leak (B.val x)+(B.val x).leak ((flat (Dice n) U).val x)
 have lg:Legal leak:=legal_fun fun W _ h=>
  ((Scale.legal_add W).app (lf.map h)).app (lh.map h)
 have ld:Legal (fun x=>d*leak x):=legal_fun fun W _ h=>
  ((Scale.legal_mul W).app (legal_auto d W)).app (lg.map h)
 calc
  _≤ravg (fun x=>c (B.val x))+d*((flat _ U).loss B+B.loss (flat _ U)):=by
    unfold loss
    rw [←ravg_add lf lh,←ravg_mul d lg,←ravg_add (la B) ld,
     ←ravg_const (I:=Dice n) (c U)]
    exact lift_avg_le (fun _=>j ..) (legal_fun fun W _ _=>legal_auto _ W)
     (legal_fun fun W _ h=>((Scale.legal_add W).app ((la B).map h)).app (ld.map h))
  _=ravg (fun x=>c (B.val x)):=by rw [g.1,g.2,add_zero,mul_zero,add_zero]
  _≤ravg (fun x=>c ((a n).val x)):=lift_avg_le (fun x=>t.perm x _) (la B) (la _)
  _≤_:=Legal.descend (f:=fun i=>ravg (fun x=>c ((a i).val x)))
   (by
    have avg:Legal (@ravg G (Dice n) _ _):=
     (((legal_ravg.app (legal_auto (Dice n))).app (fun _=>plot_proof fun _=>(inferInstance:Testable (Dice n)))).app
      (fun _=>plot_proof fun _=>(inferInstance:HFinite (Dice n)))).app
      (fun _=>plot_proof fun _=>(inferInstance:Nonempty (Dice n)))
    exact legal_fun fun _ _ i=>avg.map (plot_fun fun _ v _ q=>
     t.legal.map ((plot_val ((nice.map i).reindex v)).app q))) r.short fun i l=>by
      rw [w.step i l];exact t.flap ..
end Tariff
end OAI.NumberTheory.RankCircuits.Butterfly.Rig
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Model
def cutoff (E:Model) (rad:ℤ):=
 11+rad.natAbs+(4*E.a^3+27*E.b^2).natAbs
variable {E:Model} {rad:ℤ} {p:Nat.Primes}
lemma clean_cutoff (hne:rad≠0) (hp:E.cutoff rad≤p.val):
   E.Good p∧11≤p.val∧ ¬(p.val:ℤ)∣rad:=by
 unfold cutoff at hp
 refine ⟨⟨by omega,fun d=> ?_⟩,by omega,fun d=> ?_⟩
 · have:=Int.natAbs_le_of_dvd_ne_zero d E.disc;omega
 · have:=Int.natAbs_le_of_dvd_ne_zero d hne;omega
def through (n:ℕ):Finset Nat.Primes:=
 (Finset.range (n+1)).subtype Nat.Prime
lemma mem_through {n}:p∈through n↔p.val≤n:=by
 exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
end Model
open Model
variable {r:ℕ} {rad:ℤ}
namespace Geo
variable {E:Geo} {S:Shoots r} {ell:Nat.Primes}
lemma tors_sep (E:Geo) (p:Nat.Primes) (e:ℂ ≃+* Cp p) (P)
   (ne:P≠0) (ht:IsOfFinAddOrder P) {C:ℕ}
   (hc:E.Cgeo≤C) (hp:p.val≤C):
   1/(C:ℝ)≤E.delta (.fin e) P:=by
 have large:=p.prop.two_le
 have big:2≤C:=large.trans hp
 have cpos:(0:ℝ)<C:=by exact_mod_cast (show 0<C by omega)
 have ppos:(0:ℝ)<p.val:=by exact_mod_cast p.prop.pos
 have hc':(E.Cgeo:ℝ)≤C:=by exact_mod_cast hc
 have hp':(p.val:ℝ)≤C:=by exact_mod_cast hp
 have two:(2:ℝ)≤C:=by exact_mod_cast big
 rcases (E.rho_le_one (.fin e) P).eq_or_lt with eq|lt
 · have sl:E.slack (.fin e)≤C:=(E.slack_max (.fin e)).trans (max_le two hc')
   have h:=(E.delta_compare (.fin e) P).2
   rw [eq] at h
   have hh:1≤(C:ℝ)*E.delta (.fin e) P:=
    h.trans (mul_le_mul_of_nonneg_right sl (E.delta_nonneg (.fin e) P))
   exact (div_le_iff₀ cpos).mpr (by simpa only [mul_comm] using hh)
 · have rnon:=E.rho_nonneg (.fin e) P
   have hpow:E.rho (.fin e) P^4≤E.rho (.fin e) P:=by
    calc
     _=E.rho (.fin e) P^3*E.rho (.fin e) P:=by ring
     _≤1*E.rho (.fin e) P:=
      mul_le_mul_of_nonneg_right (pow_le_one₀ rnon lt.le) rnon
     _=_:=one_mul _
   rw [E.delta_small _ lt,one_div]
   exact (inv_anti₀ ppos hp').trans ((E.rho_tors e ne ht).trans hpow)
lemma build_env (hr:0<r) (hne:rad≠0)
  (hell:E.cutoff rad≤ell.val)
  (h:E.Primed S (through ell.val)):
  ∃F:Env,F.a=E.a∧F.b=E.b∧F.r=r∧F.rad=rad:=by
 let bad:=through ell.val
 have ell_bad:ell∈bad:=mem_through.mpr le_rfl
 obtain ⟨eg,el,er⟩:=clean_cutoff hne hell
 have clean p (hp:p∉bad):=
  clean_cutoff hne (hell.trans (not_le.mp (mt mem_through.mpr hp)).le)
 have H:E.Planted S bad:=⟨h,fun p hp=>(clean p hp).1⟩
 obtain ⟨v,D,hv,hd⟩:=H.vector
 obtain ⟨d,dD⟩:=exists_nat_gt D
 let C:=100+r+E.Cgeo+bad.card+rad.natAbs+ell.val+d
 have bound (p) (hp:p∈bad):p.val≤C:=
  (mem_through.mp hp).trans (by dsimp [C];omega)
 obtain ⟨root,root_sq⟩:=IsAlgClosed.exists_pow_nat_eq (rad:ℂ) (by decide:0<2)
 let B:Base:={
  toGeo:=E
  r:=r
  r_pos:=hr
  seed:=S.point.range
  seed_torsion:=by
    rintro _ ⟨x,rfl⟩ ht
    have hzero:addOrderOf (S.point x)•x=0:=by
     apply H.inj
     rw [map_nsmul,map_zero,addOrderOf_nsmul_eq_zero]
    have hx:=nsmul_right_injective ht.addOrderOf_pos.ne'
     (hzero.trans (smul_zero _).symm)
    rw [hx,map_zero]
  seed_fixed:=by rintro g _ ⟨x,rfl⟩;exact H.rat x g
  vec:=v
  arch_seed:=by rintro g _ ⟨x,rfl⟩;exact hv g x
  fin_seed:=by rintro p e _ ⟨x,rfl⟩;exact H.log_fin p e x
  ell:=ell
  ell_large:=el
  ell_good:=eg
  ell_seed:=by
    rintro e _ ⟨x,rfl⟩;rw [H.delta_fin];exact H.small ell ell_bad e x
  rad:=rad
  rad_ne:=hne
  ell_rad:=er
  root:=root
  root_sq:=root_sq
  bad:=bad
  ell_bad:=ell_bad
  clean_good:=H.good
  clean_large:=fun p hp=>(clean p hp).2.1
  clean_rad:=fun p hp=>(clean p hp).2.2
  C:=C
  C_large:=by dsimp [C];omega
  C_dom:=by dsimp [C];omega
  bad_le:=bound
  dense:=by
    intro t
    obtain ⟨x,hx⟩:=hd t
    have le:d≤C:=Nat.le_add_left ..
    exact ⟨_,⟨x,rfl⟩,(hx.trans dD.le).trans (by exact_mod_cast le)⟩
  sep:=fun p hp e P ne ht=>
    E.tors_sep p e P ne ht (by dsimp [C];omega) (bound p hp) }
 let T:B.Tune (Fin r⊕Bool):=
  ⟨S.gen,S.generates,h.bar_ok,h.all_fixed⟩
 exact T.exists_env
end Geo
lemma Model.env {E:Model} (hr:0<r) (hne:rad≠0)
  {a:Steps r →+Pt} (ha:Function.Injective a)
  (rat: ∀x,E.Rational (a x)):
  ∃F:Env,F.a=E.a∧F.b=E.b∧F.r=r∧F.rad=rad:=by
 obtain ⟨ell,hell⟩: ∃p:Nat.Primes,E.cutoff rad≤p.val:=by
  obtain ⟨p,hp,prime⟩:=Nat.exists_infinite_primes (E.cutoff rad)
  exact ⟨⟨p,prime⟩,hp⟩
 obtain ⟨S,hS⟩:=prepare ha rat (through ell.val)
 obtain ⟨M,a,b,h⟩:=hS.prime
 obtain ⟨G,rfl⟩:=M.exists_geo
 have hcut:G.cutoff rad≤ell.val:=by rw [cutoff,a,b];exact hell
 rw [←a,←b]
 exact Geo.build_env hr hne hcut h
end OAI.NumberTheory.RankCircuits.EC
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmg
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
variable {G:Scale} {P Q A B:Obj.{0}}
def Pairing (K L:HChannel P) (r:(fixed ℝ)):Prop:=
 (Prog.readProp _ (fun ρ=>Ramp.TVPair ρ.1.1.2 ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>Leaf.Channel ρ.1.2) _ (Prog.push _ (fun ρ=>Leaf.Channel ρ.2) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty P) K) L) r))
def Relates (G:Scale) (K L:HChannel P):Prop:=
 ∃r,G.Tiny r∧Pairing K L r
open HChannel
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
theorem Relates.refl (K:HChannel P):Relates G K K:=
 ⟨0,G.tiny_zero,by
   refine (ask (ad (ad sx P) K) _).use ?_
   rintro ⟨⟨_,P⟩,K⟩
   exact TVPair.refl K⟩
theorem Relates.pull {K L:HChannel P} (h:Relates G K L) (f:(Arr Q P)):
  Relates G (pull K f) (pull L f):=by
 obtain ⟨r,tr,h⟩:=h
 refine ⟨r,tr,?_⟩
 revert h
 refine (ask (ad (ad (ad (ad (ad (ad sx P) Q) K) L) r) f) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,P⟩,Q⟩,K⟩,L⟩,r⟩,f⟩ h
 exact TVPair.pull h f
set_option maxHeartbeats 1400000 in
theorem Relates.prod {K L K' L':HChannel P} (h:Relates G K L) (h':Relates G K' L'):
  Relates G (prod K K') (prod L L'):=by
 obtain ⟨r,tr,h⟩:=h
 obtain ⟨s,ts,h'⟩:=h'
 refine ⟨r+s,tr.add ts,?_⟩
 revert h h'
 refine (ask (ad (ad (ad (ad (ad (ad (ad sx P) K) L) K') L') r) s) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,P⟩,K⟩,L⟩,K'⟩,L'⟩,r⟩,s⟩ h g
 exact TVPair.prod h g
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {j:Stage} {X Y Z:Sample→Type}
private abbrev za49 {W:Type 1} {q:W→Prop} {p:Prop} {e:Env W}
 {x:p} {u:Sample→W} (h:Models j e u) (v:∀i,q (u i)):=models_assumeProof W q p e x u v h
set_option maxHeartbeats 700000 in
private lemma rh49 [f:HFinite A] [n:Nonempty A]
  (p:Rep j P X) (a:Rep j A Y)
  {D:Arr P (Arr A (fixed ℝ))} {d:∀i,X i→Y i→ℝ} (g:Rep j D d)
  (u:∀i,Finite (Y i)) (v:∀i,Nonempty (Y i)):
  Rep j (hot D) (fun i=>@heat _ _ (u i) (v i) (d i)):=by
 exact zr (za49 (x:=n) (za49 (x:=f) (zp (zp (zp zm p) a) g) u) v)
set_option maxHeartbeats 700000 in
private lemma rt49 [f:HFinite B] (p:Rep j P X) (b:Rep j B Z)
  {t:Arr P B} {T:∀i,X i→Z i} (g:Rep j t T) (u:∀i,Finite (Z i)):
  Rep j (delta t) (fun i=>@Channel.delta _ _ (u i) (T i)):=by
 exact zr (za49 (x:=f) (zp (zp (zp zm p) b) g) u)
private lemma rp49 (p:Rep j P X) {K L:HChannel P} {k l:∀i,Channel (X i)}
  (a:Rep j K k) (b:Rep j L l):Rep j (prod K L) (fun i=>(k i).prod (l i)):=
 zr (zp (zp (zp zm p) a) b)
private lemma rl49 (p:Rep j P X) {K:HChannel P} {k:∀i,Channel (X i)}
  (a:Rep j K k) {s:Arr P P} {S:∀i,X i→X i} (e:Rep j s S):
  Rep j (pull K s) (fun i=>(k i).pull (S i)):=
 zr (zp (zp (zp (zp zm p) p) a) e)
private lemma pair49 (p:Rep j P X) {K L:HChannel P} {k l:∀i,Channel (X i)}
  (a:Rep j K k) (b:Rep j L l) {r:Hy ℝ} {u:Sample→ℝ} (h:Rep j r u):
  Tr j (Pairing K L r) (fun i=>TVPair (k i) (l i) (u i)):=
 tr_readProp _ _ _ _ (zp (zp (zp (zp zm p) a) b) h)
end
section
variable {j:Stage} {X Y Z:Sample→Type}
private lemma ev49 (p:Rep j P X) (a:Rep j A Y)
  {D:Arr P (Arr A (fixed ℝ))} {d:∀i,X i→Y i→ℝ} (g:Rep j D d)
  {x:P} {w:∀i,X i} (u:Rep j x w) {y:A} {z:∀i,Y i} (v:Rep j y z):
  Rep j (D x y) (fun i=>d i (w i) (z i)):=
 rep_ieval a (rep_std _ ℝ) (rep_ieval p (rep_arr a (rep_std _ ℝ)) g u) v
private lemma lo49 (p:Rep j P X) (a:Rep j A Y)
  {D:Arr P (Arr A (fixed ℝ))} {d:∀i,X i→Y i→ℝ} (g:Rep j D d):
  Tr j (∀x,∃y,D x y≤0) (fun i=>∀x,∃y,d i x y≤0):=by
 refine tr_all _ _ _ _ p ?_
 intro x r y e
 refine tr_ex _ _ _ _ (a.reidx r) ?_
 intro z l t f
 exact ple (ev49 ((p.reidx r).reidx l) ((a.reidx r).reidx l) ((g.reidx r).reidx l) (e.reidx l) f) (pz _)
end
private theorem fee49 [fa:HFinite A] [na:Nonempty A] (G:Scale):
 hcard A*hexp (-(G.v+info A))=(hexp G.v)⁻¹:=by
  have i:=fa.out
  have j:Nonempty A:=na
  revert i j
  refine (ask (ad (ad sx A) G.v) _).use ?_
  rintro ⟨⟨_,A⟩,v⟩ i j
  letI:=i
  letI:=j
  rw [neg_add_rev,Real.exp_add,Real.exp_neg,Real.exp_neg,
   Real.exp_log (Nat.cast_pos.mpr Nat.card_pos),←mul_assoc,
   mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),one_mul]
set_option maxHeartbeats 1800000 in
private lemma aux49 [fp:HFinite P] [np:Nonempty P] [fa:HFinite A] [na:Nonempty A] [fb:HFinite B]
   {C D:Arr P (Arr A (fixed ℝ))} {t:Arr P B} {move:Arr B (HPerm A)} {M:Hy ℝ}
   (c:∀p,∃y,C p y≤0) (d:∀p,∃y,D p y≤0)
   (h:∀p y,min (C p y) (D p (move (t p) y))≤M→G.Tiny (D p (move (t p) y)-C p y))
   {j:Stage} {X Y Z:Sample→Type} {E F:∀i,X i→Y i→ℝ} {T:∀i,X i→Z i}
   {L:∀i,Z i→Equiv.Perm (Y i)} {W:Sample→ℝ}
   (p:Rep j P X) (a:Rep j A Y) (b:Rep j B Z) (u:Rep j C E) (v:Rep j D F)
   (w:Rep j t T) (m:Rep j move L) (g:Rep j M W):
   ∃r:Hy ℝ,G.Tiny r∧Pairing (prod (hot C) (delta t)) (prod (hot D) (delta t)) (r+hcard A*hexp (-M)):=by
 obtain ⟨l,_,q⟩:=reindex_of_eventually (((rep_finite p).mp fp.out).and
   (((tr_nonempty _ _ p).mp np).and (((rep_finite a).mp fa.out).and
   (((tr_nonempty _ _ a).mp na).and (((rep_finite b).mp fb.out).and
   (((lo49 p a u).mp c).and ((lo49 p a v).mp d)))))))
 letI fi (i:Sample):Finite (X (l i)):=(q i).1
 letI ni (i:Sample):Nonempty (X (l i)):=(q i).2.1
 letI fy (i:Sample):Finite (Y (l i)):=(q i).2.2.1
 letI ny (i:Sample):Nonempty (Y (l i)):=(q i).2.2.2.1
 letI fz (i:Sample):Finite (Z (l i)):=(q i).2.2.2.2.1
 let R i (z:X (l i)×Y (l i)):=
   let k:=l i
   let e:=E k z.1 z.2
   let f:=F k z.1 (L k (T k z.1) z.2)
   if min e f≤W k then |f-e| else 0
 choose z hz using fun i=>Finite.exists_max (R i)
 have p:=p.reidx l
 have a:=a.reidx l
 have b:=b.reidx l
 obtain ⟨x,hx⟩:=p.exists_represented (fun i=>(z i).1)
 obtain ⟨y,hy⟩:=a.exists_represented (fun i=>(z i).2)
 obtain ⟨r,hr⟩:=(rep_std l.stage ℝ).exists_represented (fun i=>R i (z i))
 refine ⟨r,?_,?_⟩
 · have e:=ev49 p a (u.reidx l) hx hy
   have k:=rep_ieval p b (w.reidx l) hx
   have tt:=rep_hevalEq a a (rep_ieval b (rep_equiv a a) (m.reidx l) k) hy
   have f:=ev49 p a (v.reidx l) hx tt
   have i:=ple (pmin e f) (g.reidx l)
   by_cases s:min (C x y) (D x (move (t x) y))≤M
   · have r':r=|D x (move (t x) y)-C x y|:=by
      rw [internal_abs]
      exact (hr.eq_iff (Lift.rep_map (fun a:ℝ=>|a|) (ps f e))).mpr
       ((i.mp s).mono fun j hj=>if_pos hj)
     rw [r']
     exact (h x y s).abs
   · have r':r=0:=(hr.eq_iff (pz _)).mpr (((tr_not _ _ i).mp s).mono fun j hj=>if_neg hj)
     rw [r'];exact G.tiny_zero
 · have o:=rt49 p b (w.reidx l) fz
   have k:=rp49 p (rh49 p a (u.reidx l) fy ny) o
   have r:=rp49 p (rh49 p a (v.reidx l) fy ny) o
   have e:=pa hr (pm (phnat (α:=ℝ) (rep_hcard a)) (Lift.rep_map Real.exp (pn (g.reidx l))))
   apply (pair49 p k r e).mpr
   apply Filter.Eventually.of_forall
   intro i
   have dc:=(q i).2.2.2.2.2
   refine heat_match (E (l i)) (F (l i)) (T (l i)) (L (l i)) (M:=W (l i)) (r:=R i (z i)) ?_ dc.1 dc.2 ?_
   · dsimp only [R];split;exact abs_nonneg _;exact le_rfl
   · intro p y zt49 h
     have e:=hz i (p,y)
     dsimp only [R] at e
     rw [if_pos h] at e
     exact e
theorem relates_tagged
  [fp:HFinite P] [np:Nonempty P] [fa:HFinite A] [na:Nonempty A] [fb:HFinite B]
  (big:(pmg 2 1 G.v)) (size:G.Mod (info A))
  (C D:(Arr P (Arr A (fixed ℝ)))) (t:(Arr P B)) (move:(Arr B (HPerm A)))
  (c: ∀p,∃y,C p y≤0)
  (d: ∀p,∃y,D p y≤0)
  (h: ∀p y,
   let z:=move (t p) y
   ∀M,G.Mod M→min (C p y) (D p z)≤M→G.Tiny (D p z-C p y)):
  Relates G (prod (hot C) (delta t)) (prod (hot D) (delta t)):=by
 let M:=G.v+info A
 have bm:G.Mod M:=(B35.selfMod G).add size
 let o:=ad (ad (ad (ad (ad (ad (ad (ad sx P) A) B) C) D) t) move) M
 obtain ⟨j,F,e⟩:=o.ok
 obtain ⟨r,k,w⟩:=aux49 (move:=move) (M:=M) c d (fun p y=>h p y M bm)
  e.1.1.1.1.1.1.1.2 e.1.1.1.1.1.1.2 e.1.1.1.1.1.2 e.1.1.1.1.2 e.1.1.1.2 e.1.1.2 e.1.2 e.2
 refine ⟨_,?_,w⟩
 rw [show hcard A*hexp (-M)=(hexp G.v)⁻¹ from fee49 (A:=A) G]
 exact k.add (B35.bigInv (bigExp G.v_pos big).2)
def tagged [HFinite A] [Nonempty A] [HFinite B]
  (C:P→A→(fixed ℝ)) (t:P→B):HChannel P:=
 prod (hot (opack fun x=>opack (C x))) (delta (opack t))
private theorem getArray [Testable P] [Testable A] {C:P→A→(fixed ℝ)} (leg:Legal C):
  ∃f:(Arr P (Arr A (fixed ℝ))),C=fun p y=>f p y:=by
 have h:Legal (fun p=>opack (C p)):=legal_fun fun J _ t=>
  plot_opack (legal_auto A J) (legal_auto (fixed ℝ) J) (leg.map t)
 exact ⟨opack (fun p=>opack (C p)),funext fun p=>funext fun y=>by
  rw [opack_apply h,opack_apply (leg.app (legal_auto p))]⟩
set_option maxHeartbeats 550000 in
private theorem pull_rep49 [fa:HFinite A] [na:Nonempty A] [fb:HFinite B]
  {D:Arr P (Arr A (fixed ℝ))} {t:Arr P B} {s:Arr P P}
  {j:Stage} {X Y Z:Sample→Type} {F:∀i,X i→Y i→ℝ} {T:∀i,X i→Z i} {S:∀i,X i→X i}
  (p:Rep j P X) (a:Rep j A Y) (b:Rep j B Z)
  (u:Rep j D F) (v:Rep j t T) (w:Rep j s S):
  pull (prod (hot D) (delta t)) s=prod (hot (icomp D s)) (delta (icomp t s)):=by
 obtain ⟨l,_,e⟩:=reindex_of_eventually (((rep_finite a).mp fa.out).and
  (((tr_nonempty _ _ a).mp na).and ((rep_finite b).mp fb.out)))
 have i:=p.reidx l
 have a:=a.reidx l
 have b:=b.reidx l
 have U:=u.reidx l
 have V:=v.reidx l
 have W:=w.reidx l
 have left:=rh49 i a U (fun k=>(e k).1) (fun k=>(e k).2.1)
 have right:=rt49 i b V (fun k=>(e k).2.2)
 have hd:=rep_icomp i i (rep_arr a (rep_std _ ℝ)) U W
 have ht:=rep_icomp i i b V W
 have left':=rh49 i a hd (fun k=>(e k).1) (fun k=>(e k).2.1)
 have right':=rt49 i b ht (fun k=>(e k).2.2)
 have h₁:=rl49 i (rp49 i left right) W
 have h₂:=rp49 i left' right'
 exact h₁.unique h₂
set_option maxHeartbeats 500000 in
private theorem pull_hot [fa:HFinite A] [na:Nonempty A] [fb:HFinite B]
  (D:Arr P (Arr A (fixed ℝ))) (t:Arr P B) (s:Arr P P):
  pull (prod (hot D) (delta t)) s=prod (hot (icomp D s)) (delta (icomp t s)):=by
 obtain ⟨j,X,q⟩:=(ad (ad (ad (ad (ad (ad sx P) A) B) D) t) s).ok
 exact pull_rep49 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
set_option maxHeartbeats 1200000 in
theorem relates_reindexed [Testable P] [Testable A]
   [fp:HFinite P] [np:Nonempty P] [fa:HFinite A] [na:Nonempty A] [fb:HFinite B]
   (big:(pmg 2 1 G.v)) (size:G.Mod (info A))
   (C D:P→A→(fixed ℝ)) (t:P→B) (s:P→P)
   (lc:Legal C) (ld:Legal D) (lt:Legal t) (ls:Legal s)
   (tag: ∀p,t (s p)=t p)
   (move:(Arr B (HPerm A)))
   (c: ∀p,∃y,C p y≤0)
   (d: ∀p,∃y,D p y≤0)
   (h: ∀p y,
    let z:=move (t p) y
    ∀M,G.Mod M→min (C p y) (D (s p) z)≤M→G.Tiny (D (s p) z-C p y)):
   Relates G (tagged C t) (pull (tagged D t) (opack s)):=by
 obtain ⟨s,rfl⟩:=ls.internal
 obtain ⟨t,rfl⟩:=lt.internal
 obtain ⟨C,rfl⟩:=getArray lc
 obtain ⟨D,rfl⟩:=getArray ld
 let f:=icomp D s
 have fx (p):f p=D (s p):=icomp_apply D s p
 simp only [tagged,opack_arr]
 have eq:pull (prod (hot D) (delta t)) s=
    prod (hot f) (delta t):=by
   calc
    _=prod (hot f) (delta (icomp t s)):=pull_hot D t s
    _=_:=by rw [show icomp t s=t from arr_ext fun p=>(icomp_apply t s p).trans (tag p)]
 rw [eq]
 refine relates_tagged big size C f t move c ?_ ?_
 · intro p;rw [fx];exact d _
 · intro p y;rw [fx];exact h p y
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- Aggregates earlier dependencies.
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable [PlaceAPI] {z:Station} {s:Slot}
namespace Fixture
theorem flies_base (a:Fixture z) {p:HPrime} (hne:p≠z.q)
   {A} (ha:z.OkLocal (p:=p) A) (s:Slot):
   z.Flies s p (a.base p) (a.base p) A:=by
 by_cases hr:z.k.Ram p
 · apply z.flies_sep ha le_rfl _ le_rfl s
   rw [a.base_at,ite_eq_left (show p≠z.q∧z.k.Ram p from ⟨hne,hr⟩)]
   split
   · exact Mode.shape_max _
   · exact le_rfl
 · exact z.flies_coherent ha (z.coherent_unram hr _) le_rfl le_rfl s
theorem route_base (a:Fixture z) {A} (ha:z.OkB A)
   (h:z.FliesB s z.q .canon .canon A):z.Route s a.base a.base A:=by
 intro p _
 by_cases e:p=z.q
 · rw [e,a.base_q]
   exact h
 · exact a.flies_base e (ha.okLocal _) _
end Fixture
namespace Setup
variable (k:Setup z)
theorem flies_coat {p:HPrime} (hne:p≠z.q)
   {A} (ha:z.OkLocal (p:=p) A) (s:Slot):
   z.Flies s p (k.coat p) (k.coat p) A:=by
 rw [coat,pad,Swatch.twist_at]
 split
 · exact z.twist_flies (k.flies_base hne ha _) _
 · exact k.flies_base hne ha _
theorem route_coat {A} (ha:z.OkB A)
  (h:z.FliesB s z.q .canon .canon A):z.Route s k.coat k.coat A:=
 (k.route_base ha h).twist _ _
set_option synthInstance.maxSize 2048 in
theorem slot_br {x y M N A} (hs:s.Mod z.u) (hx:z.u.Mod x) (hy:z.u.Mod y)
  (hm:k.Ready M) (hn:k.Ready N)
  (ha:z.OkB A) (w:(plg z.u.v (x+z.htB A) y)) (h:z.Route s M N A):
  (k.slot s x M).Budget z.u (k.slot s y N) (z.br s A) (6*z.tax s):=
 k.copy_bill (k.compatible_br (z.live hs) x y hm hn
  (B35.down ((B35.ht hx hy (z.htB_nonneg A) w).mono z.gaps_d.1.le) (z.priceB_nonneg A) (z.priceB_le ha)) (fun p hp=>h p hp.has))
  (z.slot_br hs hx hy hm.worn hn.worn ha w h)
  ((B35.unif (show Grow (2:Hy ℝ) 6 1 from ⟨3,by norm_num⟩) _).mul
   ((B35.unif (B35.plusTwo z.bound_K0.2) _).mul ((Slot.self35 hs).mono z.ur35)))
end Setup
end OAI.NumberTheory.RankCircuits.SQ
end
end
-- Aggregates earlier dependencies.
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
open Igneous Classical
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
def dye (z:Archive) (P:z.main.mat):z.main.branch:=
 by
  refine (im (ad (ad (ad sx (job z.E)) z.main.L) P) z.main.branch).pick ?_
  rintro ⟨⟨⟨_,j⟩,L⟩,P⟩
  letI:=Classical.typeDecidableEq L
  exact fun σ=>if Sign.bit j σ then P else 1
namespace Dye
variable {z:Archive} {P:z.main.mat}
structure Ok (z:Archive) (P:z.main.mat):Prop where
 ok:z.main.OK P
 ht:z.main.ht P=0
set_option synthInstance.maxSize 2048 in
theorem one (z:Archive):dye z 1=1:=by
 rw [←z.main.vert_one]
 refine (ask (ad (ad sx (job z.E)) z.main.L) _).use ?_
 rintro ⟨⟨_,j⟩,L⟩
 funext σ
 simp<;>(intro;rfl)
theorem mul (z:Archive) (P Q):dye z P*dye z Q=dye z (P*Q):=by
 refine (ask ((ask (ad (ad (ad (ad sx (job z.E)) z.main.L) P) Q) _).keep z.main.finite.out) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,j⟩,L⟩,P⟩,Q⟩,f⟩
 letI:=Classical.typeDecidableEq L
 funext σ
 classical
 simp
 split<;> simp
namespace Ok
variable (h:Ok z P)
include h
theorem branch:z.main.OkB (dye z P):=by
 have a:=h.ok
 have b:=z.main.ok_one
 revert a b
 refine (ask (ad (ad (ad sx (job z.E)) z.main.L) P) _).use ?_
 rintro ⟨⟨⟨_,j⟩,L⟩,P⟩ a b
 intro
 dsimp only
 split<;>assumption
theorem branch_ht:z.main.htB (dye z P)=0:=by
 have hn:(z.main.n:(fixed ℝ))≠0:=z.main.on_n.1.ne'
 have a:=h.ht
 have b:=z.main.ht_one
 revert hn a b
 refine (ask (ad (ad (ad (ad sx (job z.E)) z.main.L) P) z.main.n) _).use ?_
 rintro ⟨⟨⟨⟨_,j⟩,L⟩,P⟩,n⟩ hn a b
 rw [div_eq_zero_iff] at a b
 simp [apply_ite rowHt,a.resolve_right hn,b.resolve_right hn]
 all_goals
  left
  apply le_antisymm
  · apply ciSup_le
    intro i
    split
    · exact le_rfl
    · exact le_of_eq (b.resolve_right hn)
  · apply le_ciSup_of_le
    · exact Set.finite_range _ |>.bddAbove
    · exact Classical.arbitrary _
    · split
      · exact le_rfl
      · exact ge_of_eq (b.resolve_right hn)
theorem cheap:z.main.CheapB (dye z P):=by
 apply B35.down z.main.d.mod_zero (z.main.priceB_nonneg _)
 exact (z.main.priceB_le h.branch).trans_eq h.branch_ht
variable [PlaceAPI]
theorem route (k:SQ.Setup z.main) (s):
  z.main.Route s k.coat k.coat (dye z P):=by
 refine k.route_coat h.branch (z.main.flies_coherent (h.branch.okLocal _) ?_ le_rfl le_rfl s)
 refine (ask (ad (ad (ad sx (job z.E)) z.main.L) P) _).use ?_
 rintro ⟨⟨⟨_,j⟩,L⟩,P⟩ v g σ hi
 simp [Sign.mul,Sign.inertia _ v g hi]
theorem flies {p} (hp: ¬z.k.Ram p) (s) (m):
  z.main.FliesB s p m m (dye z P):=
 z.main.flies_coherent (h.branch.okLocal _) (z.main.coherent_unram hp _) le_rfl le_rfl s
theorem bill (k:SQ.Setup z.main) {s} (hs:Slot.Mod z.main.u s):
  (k.body s 0).Budget z.main.u (k.body s 0) (z.main.br s (dye z P)) (6*z.main.tax s):=
 k.slot_br hs z.main.u.mod_zero z.main.u.mod_zero k.ready_coat k.ready_coat h.branch
  (B35.le (by rw [h.branch_ht,zero_add])) (h.route k s)
end Ok
end Dye
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
namespace SQ.Fixture
open scoped Classical
variable {z:Station}(k:Fixture z)
set_option synthInstance.maxSize 2048 in
def portico:Swatch:={ atP:=fun p=>if p=z.q then .sep else k.base p }
lemma portico_q:k.portico z.q= .sep:=ite_eq_left rfl
set_option synthInstance.maxSize 2048 in
lemma portico_else {p} (e:p≠z.q):k.portico p=k.base p:=ite_eq_right e
lemma worn_portico:z.Worn k.portico:=by
 intro p hp
 by_cases e:p=z.q
 · rw [e,k.portico_q]
   exact z.valid_sep
 rw [k.portico_else e]
 exact k.worn_base p hp
variable {s:Slot}
lemma under_portico (s:Slot):z.Under s k.base k.portico:=by
 intro p hp
 by_cases e:p=z.q
 · subst p
   rw [k.portico_q,k.base_q]
   exact z.under_sep s _ hp
 rw [k.portico_else e]
 exact z.sub_refl ..
lemma route_portico [PlaceAPI] {A} (h:z.OkB A):
   z.Route s k.portico k.portico A:=by
 intro p _
 by_cases e:p=z.q
 · rw [e,k.portico_q]
   exact z.flies_sep (h.okLocal _) le_rfl le_rfl le_rfl s
 rw [k.portico_else e]
 exact k.flies_base e (h.okLocal _) s
lemma index_portico (hs:z.Live s):
   z.index s k.portico-z.index s k.base≤z.G.res (s.t*s.nu*z.ash/2):=by
 apply le_trans _ (z.index_sep hs)
 have l (M:Swatch):Legal (fun p=>z.cost s p (M p)):=
   legal_fun fun _ _ h=>((z.legal_cost.map (legal_all s).plot).app h).app (M.legal.map h)
 unfold Station.index
 rw [←Scale.sumOn_sub (G:=z.G) z.primes (l _) (l _)]
 · refine Scale.sumOn_mono (G:=z.G) z.primes (legal_bin Scale.legal_sub (l _) (l _)) (l _) fun p hp=> ?_
   rw [Swatch.sep_at]
   by_cases e:p=z.q
   · subst p
     rw [k.portico_q,k.base_q,z.cost_canon hs hp,sub_zero]
   rw [k.portico_else e,sub_self,←z.cost_canon hs hp]
   exact z.cost_mono hs hp z.valid_canon z.valid_sep (z.under_sep s p hp)
set_option maxHeartbeats 1200000 in
lemma fee_portico (hs:z.Live s):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) ((z.slot s 0 k.portico).fee (z.change s k.base k.portico) ⊤) (s.t*s.nu*z.ash/2):=by
 have b:=z.slot_shrink hs 0 k.worn_base k.worn_portico (k.under_portico s)
 have h0:=z.u.mod_zero
 have p:=mul_nonneg (mul_nonneg s.t_pos.le s.nu_pos.le) z.ash_bounds.1
 have m:=((hs.mod.2.2.mul (Slot.nu35 hs.mod)).mono z.dg35).mul (z.ash_bounds.2.mono z.ug35)
 have j:=B35.resLe z.ug35 (B35.down m (div_nonneg p zero_le_two) (half_le_self p)) (k.index_portico hs)
 rw [Scale.R.val_sub] at j
 have v:=b.volume
 have q:=B35.cancel (z.slot_vol hs h0 k.worn_portico) (z.slot_vol hs h0 k.worn_base)
  (B35.move (y:=s.t*s.nu*z.ash/2) j (by apply le_of_eq;abel))
 exact B35.combine (B35.left z.ur35 v) q (by apply le_of_eq;abel)
set_option synthInstance.maxSize 2048 in
def gateWall (z:Station) (s:Slot):=(z.changeY s z.q .canon .sep).range
set_option synthInstance.maxSize 2048 in
def Shows (F B:(z.X s).Flag) (δ:(fixed ℝ)):=
 ∀x,((z.dyHome s z.q .sep B).cut x).leak (gateWall z s)≤
  ((z.dyHome s z.q .sep F).cut (x-δ)).leak (gateWall z s)
set_option maxHeartbeats 1200000 in
lemma wear_portico (hs:z.Live s)
   {F B:(z.X s).Flag} {δ} (showing:Shows F B δ)
   (p:HPrime) (hp:z.Has p) (x):
   (z.slot s 0 k.portico).wear (z.change s k.base k.portico) (B.cut x) p≤
     (z.slot s 0 k.portico).wear (z.change s k.base k.portico) (F.cut (x-δ)) p:=by
 unfold wear Station.change
 rw [z.slot_red hs hp 0 (k.worn_portico p hp)]
 dsimp only
 by_cases e:p=z.q
 · subst p
   rw [k.portico_q,k.base_q]
   simpa only [gateWall,z.cut_dyHome .sep hp] using showing x
 · rw [k.portico_else e,z.changeY_self hs hp (k.worn_base p hp)]
   rw [show (Hom.id _).range= ⊤ from Iso.image_refl _]
   simp
set_option maxHeartbeats 1600000 in
lemma dg_portico [PlaceAPI] (hs:s.Mod z.u)
  {F:(z.X s).Flag} (hf:F.box 2) (cost:z.u.Mod ((k.bank s).dg F))
  {A} (h:z.OkB A) (t:z.htB A=0)
  (u:(z.X s).Aut) (eu:u.hom=z.br s A)
  {δ:(fixed ℝ)} (showing:Shows F (u.move F) δ)
  (d:0≤δ) (m:z.u.Mod δ) (w:δ*z.ash≤1):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) ((k.bank s).dg F) ((k.bank s).dg (u.move F)+25*k.tax s):=by
 have live:=z.live hs
 have b:=(z.slot_shrink live 0 k.worn_base k.worn_portico (k.under_portico s)).mono z.ur35
 have bud:=z.slot_br hs (x:=0) (y:=0) z.u.mod_zero z.u.mod_zero
  k.worn_portico k.worn_portico h (B35.le (by rw [t,zero_add])) (k.route_portico h)
 rw [←eu] at bud
 have r:=B35.twoMod z.u
 have a:z.r.Mod (z.tax s):=(B35.unif (B35.plusTwo z.bound_K0.2) _).mul ((Slot.self35 hs).mono z.ur35)
 have c:=bud.afford ((B35.unif (show Grow (2:Hy ℝ) 6 1 from ⟨3,by norm_num⟩) _).mul a)
 have dg:=b.dg_transport u hf (by norm_num) r.neg r (cost.mono z.ur35) c δ
  (k.wear_portico live showing) (m.mono z.ug35)
 rw [Scale.res_neg,Scale.res_ofNat] at dg
 have g:=(C38.pass z.ug35).mp dg
 simp only [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_sub,Scale.R.val_neg,Scale.R.val_ofNat] at g
 have q:=AlmostLE.mul_left_nonneg bud.pole (by norm_num:(0:Hy ℝ)≤4)
  (B35.unif (show Grow (2:Hy ℝ) 4 1 from ⟨2,by norm_num⟩) z.u)
 have v:=k.fee_portico live
 have e:=((z.slot s 0 k.portico).fee (z.change s k.base k.portico) ⊤).mod
 have p:=AlmostLE.mul_left_nonneg v d m
 have y:=AlmostEq.mul_right (Scale.res_approx (m.mono z.ug35)) e
 have f:=B35.seq (B35.right z.ug35 y) p
 have j:=mul_le_mul_of_nonneg_left w (mul_nonneg s.t_pos.le s.nu_pos.le)
 have l:=k.bank_covers s
 have o:s.self≤z.tax s:=by
  rw [Station.tax]
  exact le_mul_of_one_le_left s.self_pos.le (by linarith only [z.bound_K0.1])
 refine B35.combine g (B35.plus q f) ?_
 linarith only [j,l,o,s.self_bounds.1]
end SQ.Fixture
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
open Classical
private theorem normalize {ι:Type} {M D:ℝ} (hM:0<M) (s:Finset ι)
   (F:ι→ι→ℝ)
   (h: ∀m:s→ℝ,(∀i,0< m i)→ ∑i,m i=M→
     (∑i,∑j,if i=j then 0 else m i*m j*F i j)≤D*∑ i,(m i)^2)
   {m:ι→ℝ} (hm: ∀i,0< m i):
   off s m F≤D*∑ i∈ s,(m i)^2:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · simp [off]
 have hsum:=Finset.sum_pos (fun i (_:i∈ s)=>hm i) hs
 set k:=M/ ∑i∈ s,m i with hkdef
 have hk:0<k:=div_pos hM hsum
 have hn: ∑i:s,k*m i=M:=by
   rw [←Finset.mul_sum]
   rw [show (∑i:s,m i)= ∑i∈ s,m i from s.sum_attach m]
   rw [hkdef]
   field_simp
 have h₁:(∑i∈ s,∑j∈ s,if i=j then 0 else k*m i*(k*m j)*F i j)≤
     D* ∑i∈ s,(k*m i)^2:=by
   have r:=h (fun i=>k*m i) (fun i=>mul_pos hk (hm _)) hn
   simp_rw [←Finset.sum_attach s]
   simpa using r
 apply le_of_mul_le_mul_left _ (pow_pos hk 2)
 calc
   _= ∑i∈ s,∑j∈ s,if i=j then 0 else k*m i*(k*m j)*F i j:=by
     have he:s.offDiag=(s×ˢ s).filter (fun p=>p.1≠p.2):=by ext;simp [and_assoc]
     rw [off,he,Finset.mul_sum,Finset.sum_filter,←Finset.sum_product']
     refine Finset.sum_congr rfl fun i _=> ?_
     by_cases h:i.1= i.2
     · simp [h]
     · rw [if_pos h,if_neg h];ring
   _≤_:=h₁.trans (by rw [mul_left_comm (k^2)];simp [mul_pow,←Finset.mul_sum])
variable {A:Set Nat.Primes} {θ:Nat.Primes→ℝ} {χ:Color} {R:Tracks A θ}
variable {r K U D c:ℝ} {G:Gear r} {S:Scene} {d:Recipe} {spin:Bool}
private theorem layout (hr:0<r) (hk:1≤K) (b:Budget G R χ K)
  (hs:Scenario G K S d U D c) (e:Return)
  (hp:e.p∈A) (hl:100*(U+1)<logp e.p)
  (ha:e.Accurate d θ S.X U)
  (hrk:d.rank= true→spin= false∧χ=clear∧e.ζ=1):
  LayoutBound A θ χ spin S.P S.X U D c e.ζ e.gap:=by
 refine ⟨R,?_⟩
 intro n s x m σ hx sep hm t a
 refine normalize (lt_of_lt_of_le zero_lt_one (S.target_lb d)) s _ ?_ hm
 intro M hM hn
 let f (i:s):ℝ:=if spin && σ i then-1 else 1
 let cells (i:s):Cell:=
  ⟨x i,a i,M i,hM i,f i,by unfold f;split;exact .inr rfl;exact .inl rfl⟩
 let P:Picture s A:={
  S:=S,t:=t,d:=d,e:=e,U:=U,C:=cells
  jitter_ok:=hs.regime.hj
  inside:=fun i=>hx i i.property
  apart:=fun i j h=>sep.spaced i i.property j j.property
    (fun he=>h (Subtype.ext he))
  avoid:=fun i j k h=>sep.avoid i i.property j j.property k k.property
    (fun he=>h (Subtype.ext he))
  rank:=fun h=>⟨(hrk h).2.2,fun i=>by simp [cells,f,(hrk h).1]⟩
  span:=hl
  prime:=hp }
 refine le_trans (le_of_eq ?_) (P.account hr hs hn ha hk b (fun h=>(hrk h).2.1))
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=> ?_
 have he:mark spin (σ i) (σ j)=(P.C i).σ*(P.C j).σ:=by
  change _= f i*f j
  dsimp [mark,f]
  cases σ i<;>cases σ j<;>by_cases h:spin= true<;> simp [h]
 rw [mul_add,he]
 split<;>rfl
theorem Scenario.deliver {ζ:ℝ} (hs:Scenario G K S d U D c) (hr:0<r)
   (hk:1≤K) (b:Budget G R χ K)
   (hz:ζ=1∨(ζ= -1∧U≤ S.X))
   (hrk:d.rank= true→spin= false∧χ=clear∧ζ=1):
   CellBound A θ χ spin S.P S.X U D c ζ:=by
 let a:=1/exp (U/2+12*S.X)
 have hp:0<a:=by unfold a;positivity
 refine ⟨max (100*(U+1)) (U/2+12*S.X),a^2,by positivity,?_⟩
 intro p hA hl k hK hc
 let e:Return:=⟨p,k,ζ,hK,hz.imp_right And.left⟩
 obtain ⟨h₁,h₂⟩:=max_lt_iff.mp hl
 refine layout hr hk b hs e hA h₁ ?_ hrk
 have h2a:2/exp (U/2+12*S.X)=a+a:=by unfold a;ring
 constructor
 · rw [exp_neg]
   have:U/2+12*S.X≤e.gap:=
    le_trans (by linarith [logp_pos p,show p=e.p from rfl]) e.large
   have hexp:=exp_le_exp.mpr this
   rw [inv_eq_one_div]
   calc 1/exp e.gap≤1/exp (U/2+12*S.X):=one_div_le_one_div_of_le (exp_pos _) hexp
    _≤2/exp (U/2+12*S.X):=div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le
 · change √(1+ζ*cos (2*k*θ p))+(1-ζ)/2*d.η≤_
   have hsqrt: √(1+ζ*cos (2*k*θ p))≤a:=by
    rw [sqrt_le_iff]
    refine ⟨hp.le,?_⟩
    obtain ⟨c1,c2⟩:=abs_lt.mp hc
    rcases hz with h|⟨h,_⟩<;>rw [h] at c1 c2 ⊢ <;>linarith
   have he:(1-ζ)/2*d.η≤a:=by
    rcases hz with h|⟨h,hu⟩
    · rw [h];simp;exact hp.le
    have he:d.η≤a:=by
      rw [hs.regime.hj]
      exact (jitter_high _).trans (one_div_le_one_div_of_le (exp_pos _)
       (exp_le_exp.mpr (by linarith [S.big])))
    rw [h]
    linarith
   rw [h2a]
   linarith
namespace Scene
def recipe (S:Scene) (rank:Bool):Recipe where
 rank:=rank
 N:=if rank then ⌈S.X^12⌉₊ else 1
 η:=jitter S.X
 pos:=by
  split
  · exact Nat.ceil_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one S.big) _)
  · exact le_rfl
 test:=by intro h;simp [h]
 jitter:=jitter_pos _
 small:=(jitter_high S.X).trans (one_div_le_one_div_of_le (by norm_num)
  (by linarith [S.big,add_one_le_exp (100*S.X)]))
 integer:=⟨_,rfl⟩
theorem test_regime (S:Scene):S.Regime (S.recipe false):=
 ⟨rfl,by simpa [recipe] using one_le_pow₀ (n:=13) S.big,by simp [recipe]⟩
end Scene
private def threshold (G:Gear r) (K:ℝ):=max 2 (10^20*(K+G.charge+G.g))
private theorem trial {ζ:ℝ}
  (h:threshold G K≤ S.X) (hr:0<r) (hk:1≤K) (b:Budget G R χ K)
  (hz:ζ=1∨(ζ= -1∧U≤ S.X))
  (hu:U≤ S.X^27) (hd:S.X^10≤D):
  CellBound A θ χ spin S.P S.X U D 0 ζ:=by
 have hs:Scenario G K S (S.recipe false) U D 0:=
  ⟨S.test_regime,hu,by simpa [Scene.recipe],le_refl _,by simp [Scene.recipe],
    fun _=>rfl,(max_le_iff.mp h).2⟩
 exact hs.deliver hr hk b hz (by simp [Scene.recipe])
theorem Budget.short (b:Budget G R χ K) (hr:0<r) (hk:1≤K):
  CellShort A θ χ:=by
 filter_upwards [eventually_ge_atTop (threshold G K)] with X h P hc hn ζ hz
 have hx:1≤X:=le_trans (by norm_num) (le_trans (le_max_left _ _) h)
 exact trial (S:=⟨X,hx,P,hc,hn⟩) h hr hk b
  (hz.imp_right (fun h=>⟨h,le_refl X⟩))
  (by simpa using pow_le_pow_right₀ hx (show 1≤27 by decide)) le_rfl
theorem Budgets.deliver (b:Budgets A θ χ r) (hr:0<r)
   (rt:ℕ) (ht:rt=0∨(rt≤r∧χ=clear)):
   CellTests A θ χ rt:=by
 obtain ⟨G,_⟩:=Gear.choose hr hr
 obtain ⟨R,K,hk,h₀,h₁⟩:=b G
 refine ⟨h₀.short hr hk,h₁.short hr hk,?_⟩
 intro c hc
 have hr':max c 0<r:=by
   refine max_lt ?_ hr
   rcases ht with rfl|⟨he,-⟩
   · push_cast at hc;linarith
   · linarith
 obtain ⟨g,hg⟩:=Gear.choose hr hr'
 obtain ⟨T,k,hk',-,hb⟩:=b g
 refine ⟨max c 0,le_max_left _ _,24,by decide,?_⟩
 filter_upwards [eventually_ge_atTop (threshold g k)] with X h P hp hl hn
 obtain ⟨hx₂,hx⟩:=max_le_iff.mp h
 have hx₁:1≤X:=by linarith
 let S:Scene:=⟨X,hx₁,P,hp,by rw [hn];push_cast;exact one_le_exp (by positivity)⟩
 constructor
 · exact trial (S:=S) h hr hk' hb (.inl rfl) le_rfl le_rfl
 rcases ht with hz|⟨-,hχ⟩
 · rw [show max c 0=0 from max_eq_right (by rw [hz] at hc;push_cast at hc;linarith)]
   exact trial (S:=S) h hr hk' hb (.inl rfl) le_rfl
     (pow_le_pow_right₀ hx₁ (by decide))
 have hn:((S.recipe true).N:ℝ)≤X^13:=by
   change (⌈X^12⌉₊ :ℝ)≤_
   have h12:=one_le_pow₀ (n:=12) hx₁
   have u:=Nat.ceil_lt_add_one (show 0≤X^12 by positivity)
   calc
     _≤X^12+1:=u.le
     _≤X^12+X^12:=add_le_add le_rfl h12
     _=X^12*2:=(mul_two _).symm
     _≤X^12*X:=mul_le_mul_of_nonneg_left hx₂ (zero_le_one.trans h12)
     _=X^13:=(pow_succ X 12).symm
 have hs:Scenario g k S (S.recipe true) (X^27) (X^24) (max c 0):=by
   refine ⟨⟨rfl,hn,fun _=>⟨Nat.le_ceil _,hl⟩⟩,le_rfl,?_,le_max_right _ _,fun _=>hg.le,
     by simp [Scene.recipe],hx⟩
   change ((S.recipe true).N:ℝ)*X^10≤_
   exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
     (by rw [←pow_add];exact pow_le_pow_right₀ hx₁ (by decide))
 exact hs.deliver hr hk' hb (.inl rfl) (fun _=>⟨rfl,hχ,rfl⟩)
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ}
private lemma pick_gaps (hS:Sᶜ.Finite) (ht: ∀p∈ S,TraceAngle p (θ p))
  {A B:ℝ→Prop}
  (ha: ∃T:ℝ,∃δ:ℝ,0< δ∧
    ∀p∈ S,T<logp p→ ∀k:ℕ,0<k→ |cos (2*k* θ p)- -1| < δ→
     A (2*k*logp p))
  (hb: ∃T:ℝ,∃δ:ℝ,0< δ∧
    ∀p∈ S,T<logp p→ ∀k:ℕ,0<k→ |cos (2*k* θ p)- - -1| < δ→
     B (2*k*logp p))
  {G:ℝ→Prop} (hg: ∀ᶠ g in atTop,G g) {ε:ℝ} (he:0< ε):
  ∃g g',G g∧G g'∧ |g-g'| ≤ ε∧A g∧B g':=by
 obtain ⟨T,δ,hδ,ha⟩:=ha
 obtain ⟨T',δ',hδ',hb⟩:=hb
 obtain ⟨U,hU⟩:=eventually_atTop.mp hg
 obtain ⟨p,hp,q,hq,m,n,hm,hn,hpl,hql,hg,hc,hc'⟩:=
  Echo.exists_pair hS ht (max U (max T T')) (show 0< min ε (min δ δ') by positivity)
 rw [max_lt_iff,max_lt_iff] at hpl hql
 rw [lt_min_iff,lt_min_iff] at hg hc hc'
 have aux {p} (hp:U<logp p) {m:ℕ} (hm:0< m):G (2*m*logp p):=by
  have:(1:ℝ)≤ m:=by exact_mod_cast hm
  exact hU _ (hp.le.trans (le_mul_of_one_le_left (logp_pos _).le (by linarith only [this])))
 exact ⟨_,_,aux hpl.1 hm,aux hql.1 hn,hg.1.le,
  ha p hp hpl.2.1 m hm hc.2.1,
  hb q hq hql.2.2 n hn (by rw [neg_neg];exact hc'.2.2)⟩
variable {χ:Color} {spin:Bool} {P:Palette} {X U D c:ℝ} {G:ℝ→Prop}
private lemma CellBound.gaps (h:CellBound S θ χ spin P X U D c 1)
  (h':CellBound S θ χ spin P X U D c (-1))
  (hS:Sᶜ.Finite) (ht: ∀p∈ S,TraceAngle p (θ p))
  (hg: ∀ᶠ g in atTop,G g) {ε:ℝ} (he:0< ε):
  ∃g g',G g∧G g'∧ |g-g'| ≤ ε∧
   LayoutBound S θ χ spin P X U D c 1 g∧
   LayoutBound S θ χ spin P X U D c (-1) g' :=
 pick_gaps hS ht h h' hg he
private lemma CellBound.gap (h:CellBound S θ χ spin P X U D c 1)
  (hS:Sᶜ.Finite) (ht: ∀p∈ S,TraceAngle p (θ p))
  (hg: ∀ᶠ g in atTop,G g):
  ∃g,G g∧LayoutBound S θ χ spin P X U D c 1 g:=by
 obtain ⟨g,g',hg,-,-,hb,-⟩:=pick_gaps (B:=fun _=>True)
  (A:=LayoutBound S θ χ spin P X U D c 1) hS ht h
  ⟨0,1,zero_lt_one,by simp⟩ hg zero_lt_one
 exact ⟨g,hg,hb⟩
private lemma growth_of_poly {f:ℝ→ℝ} (h:polyBound f):PowGrowth f:=by
 obtain ⟨C,n,_,hb⟩:=h
 have hg:PowGrowth (fun x=>C*(1+x)^n):=by exact (PowGrowth.const C).mul (((PowGrowth.const 1).add PowGrowth.self).pow n)
 exact hg.mono ((eventually_ge_atTop 0).mono
  (fun x hx=>(hb x hx).trans (le_abs_self _)))
private lemma PowGrowth.gap {f:ℝ→ℝ} (hf:PowGrowth f) (X:ℝ) {ε:ℝ} (he:0< ε):
  ∀ᶠ g in atTop,∀y,g-X≤y→y≤ g+X→ |exp (-g/2)*f y| ≤ ε:=by
 obtain ⟨n,h⟩:=hf
 obtain ⟨T,hT⟩:=eventually_atTop.mp (h.and (eventually_ge_atTop 0))
 have hp:PowGrowth (fun g=>(g+X)^n):=by exact (PowGrowth.self.add (PowGrowth.const X)).pow n
 filter_upwards [eventually_ge_atTop (T+X),
  (hp.decay_linear (by norm_num:(0:ℝ)<1/2)).eventually (ge_mem_nhds he)]
  with g hg hdec y hlo hhi
 obtain ⟨hb,hy⟩:=hT y (by linarith)
 rw [abs_mul,abs_of_pos (exp_pos _),mul_comm,show-g/2= -(1/2)*g by ring]
 exact (mul_le_mul_of_nonneg_right (hb.trans (pow_le_pow_left₀ hy hhi n))
  (exp_pos _).le).trans hdec
private lemma jitter_le (X:ℝ):jitter X≤exp (-(100*X)):=by
 rw [jitter,exp_neg]
 gcongr
 exact ((Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
private lemma jitWeight_le {X:ℝ} (hx:0≤X):jitWeight X≤exp (-X):=calc
 _≤jitter X^2:=div_le_self (by positivity) (by norm_num)
 _≤exp (-(100*X))^2:=pow_le_pow_left₀ (jitter_pos _).le (jitter_le _) _
 _≤_:=by rw [sq,←exp_add];gcongr;linarith
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
private lemma sep_pair {X D:ℝ} (hX:100<X) {F}
  (h:SepBound X D F) (a b:Bool) (hs:F a b X= F b a X):
  F a b X≤D:=by
 let x (i:Fin 2):=if i=0 then 0 else X
 let s:=(Finset.univ:Finset (Fin 2))
 have hx:0≤X:=by linarith
 have sep:Separated s x:=by
  constructor
  · intro i _ j _ h
    fin_cases i<;> fin_cases j<;> try exact (h rfl).elim
    all_goals simpa [x,abs_of_nonneg hx]
  · intro i _ j _ k _ h u v hu hv _
    have aux {n:ℕ} (hn:0<n):(10:ℝ)<n*X:=
     (by linarith:(10:ℝ)<X).trans_le
      (le_mul_of_one_le_left hx (by exact_mod_cast hn))
    have h₁:=aux hu
    have h₂:=aux hv
    fin_cases i<;> fin_cases j<;> try exact (h rfl).elim
    all_goals
     fin_cases k<;> simp [x,add_mul,abs_of_pos (by linarith:(0:ℝ)<u*X),
      abs_of_pos (by linarith:(0:ℝ)<v*X)]<;>assumption
 specialize h 2 s x (fun _=>1) (fun i=>if i=0 then a else b)
  (fun i _=>by unfold x;split<;> simp [hx]) sep (fun _=>zero_lt_one)
 rw [off,show s.offDiag={(0,1),(1,0)} by unfold s;decide] at h
 simp [x,s,abs_of_nonneg hx] at h
 linarith
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ} {χ:Color} {X:ℝ}
private lemma abs_echo {P:Palette} {ζ g B:ℝ}
  (h:LayoutBound S θ χ true P X X (X^10) 0 ζ g)
  (ht: ∀p∈ S,TraceAngle p (θ p)) (hx:100<X)
  (h₀: |P.scalar X S θ X| ≤B)
  (h₁: |exp (-g/2)*P.scalar X S θ (g+X)| ≤B)
  (h₂: |exp (-g/2)*P.scalar X S θ (g-X)| ≤B):
  |P.angular S θ χ X+
   ζ*exp (-g/2)*(P.angular S θ χ (g+X)+P.angular S θ χ (g-X))| ≤
    X^10+1+3*B:=by
 have hp:=sep_pair hx (h.sep ht) false false rfl
 have hn:=sep_pair hx (h.sep ht) false true rfl
 simp [mark,Palette.echoAvg,Palette.cellAvg] at hp hn
 have hi:X⁻¹≤1:=inv_le_one_of_one_le₀ (by linarith only [hx])
 rw [abs_le] at h₀ h₁ h₂ ⊢
 constructor<;>linarith only [hp,hn,hi,h₀,h₁,h₂]
private lemma scaled_mass {M g d:ℝ} (hM:0<M)
  (hm:mass S d≤M*exp (d/2)) (hd:d≤ g+X):
  exp (-g/2)*mass S d≤M*exp (X/2):=calc
 _≤exp (-g/2)*(M*exp (d/2)):=by gcongr
 _≤_:=by rw [mul_left_comm,←exp_add];gcongr;linarith
private lemma scaled_scalar (P:Palette) (hx:0≤X) {M g d C:ℝ} (hM:0<M)
   (hm:mass S d≤M*exp (d/2)) (hd:d≤ g+X)
   (hz: |exp (-g/2)*Z S d| ≤C):
   |exp (-g/2)*P.scalar X S θ d| ≤(2*(bank X*2))^2*C+M*2:=by
 rw [Palette.scalar,mul_add]
 apply (abs_add_le ..).trans
 apply add_le_add
 · rw [mul_left_comm,abs_mul]
   exact mul_le_mul (P.zCoeff_le X) hz (abs_nonneg _) (sq_nonneg _)
 · rw [mul_left_comm,abs_mul,abs_of_nonneg (jitWeight_nonneg _),
    abs_mul,abs_of_pos (exp_pos _)]
   have hmb:exp (-g/2)* |P.mixedAvg S θ (jitter X) d| ≤M*exp (X/2)*2:=
    (mul_le_mul_of_nonneg_left (P.mixedAvg_le ..) (exp_pos _).le).trans
     (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (scaled_mass hM hm hd) (by norm_num))
   apply (mul_le_mul (jitWeight_le hx) hmb (by positivity) (exp_pos _).le).trans
   rw [←mul_assoc,mul_left_comm,←exp_add]
   gcongr
   exact mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr (by linarith))
private lemma angular_lip (P:Palette) {M g d d' ε:ℝ} (hM:0<M)
  (hm:mass S d≤M*exp (d/2)) (hd:d≤ g+X)
  (he:ε≤1/2) (he':M*exp (X/2)* ε≤1) (hg: |d-d'| ≤ ε):
  |exp (-g/2)*(P.angular S θ χ d-P.angular S θ χ d')| ≤2:=by
 rw [abs_mul,abs_of_pos (exp_pos _),abs_sub_comm]
 rw [abs_sub_comm] at hg
 apply (mul_le_mul_of_nonneg_left (P.mixedAvg_lip _ _ _ (hg.trans he)) (exp_pos _).le).trans
 rw [←mul_assoc,←mul_assoc]
 exact mul_le_of_le_one_left (by norm_num)
  ((mul_le_mul (scaled_mass hM hm hd) hg (abs_nonneg _) (by positivity)).trans he')
private lemma cancel {x a b u v D:ℝ} (hu:0≤u) (hv:0≤v)
   (ha: |x+u*a| ≤D) (hb: |x-v*b| ≤D)
   (hc: |u*(a-b)| ≤4): |x| ≤D+4:=by
 rw [abs_le] at*
 rcases le_total 0 b with h|h
 · constructor<;>linarith [mul_nonneg hu h,mul_nonneg hv h]
 · constructor<;>linarith [mul_nonpos_of_nonneg_of_nonpos hu h,
    mul_nonpos_of_nonneg_of_nonpos hv h]
private lemma angular_poly (hS:Sᶜ.Finite) (ht: ∀p∈ S,TraceAngle p (θ p))
  (hf:KernelFacts S) (hs:CellShort S θ χ):
  ∃n:ℕ,∀ᶠ X in atTop,∀P:Palette,P.cap≤4*X^4→P.n≤exp (2*X)→
    |P.angular S θ χ X| ≤X^n:=by
 obtain ⟨M,hM,hm⟩:=hf.patch_mass
 let C (X:ℝ):=1+ |Z S X|
 let B (X:ℝ):=(2*(bank X*2))^2*C X+M*2
 have hz:=growth_of_poly hf.poly_Z
 have hc:PowGrowth C:=
  (PowGrowth.const 1).add (hz.mono (.of_forall (fun _=>by simp)))
 have hp:PowGrowth (fun X=>X^10+1+3*B X+4):=by
  have bk:PowGrowth bank:=(PowGrowth.const (10^5)).mul (PowGrowth.self.pow 4)
  have hb:PowGrowth B:=((((PowGrowth.const 2).mul (bk.mul (PowGrowth.const 2))).pow 2).mul hc).add (PowGrowth.const (M*2))
  exact (((PowGrowth.self.pow 10).add (PowGrowth.const 1)).add ((PowGrowth.const 3).mul hb)).add (PowGrowth.const 4)
 obtain ⟨n,hp⟩:=hp
 refine ⟨n,?_⟩
 filter_upwards [hs,hp,eventually_gt_atTop 100] with X hs hp hx P hcap hn
 apply le_trans _ ((le_abs_self _).trans hp)
 have hx0:0≤X:=by linarith only [hx]
 have hC:0<C X:=by unfold C;positivity
 let ε:=min (1/2) (1/(M*exp (X/2)))
 have he:ε≤1/2:=min_le_left ..
 have he':M*exp (X/2)* ε≤1:=(le_div_iff₀' (by positivity)).mp (min_le_right ..)
 let a g:=P.angular S θ χ (g+X)+P.angular S θ χ (g-X)
 have goal: ∀ᶠ g in atTop,∀ζ,
    LayoutBound S θ χ true P X X (X^10) 0 ζ g→
    |P.angular S θ χ X+ ζ*exp (-g/2)*a g| ≤X^10+1+3*B X:=by
  filter_upwards [hz.gap X hC] with g hg ζ hb
  have lo:g-X≤ g+X:=by linarith only [hx0]
  apply abs_echo hb ht hx
  · simpa using scaled_scalar (θ:=θ) (g:=0) (C:=C X) P hx0 hM (hm X)
     (by simp) (by simp [C])
  · exact scaled_scalar P hx0 hM (hm _) le_rfl (hg _ lo le_rfl)
  · exact scaled_scalar P hx0 hM (hm _) lo (hg _ le_rfl lo)
 obtain ⟨g,k,hg,hk,hgk,b,b'⟩:=(hs P hcap hn 1 (.inl rfl)).gaps
  (hs P hcap hn (-1) (.inr rfl)) hS ht goal (by unfold ε;positivity:0< ε)
 specialize hg 1 b
 specialize hk (-1) b'
 rw [one_mul] at hg
 rw [neg_one_mul,neg_mul,←sub_eq_add_neg] at hk
 apply cancel (exp_pos _).le (exp_pos _).le hg hk
 unfold a
 rw [add_sub_add_comm,mul_add,show (4:ℝ)=2+2 by norm_num]
 exact (abs_add_le ..).trans (add_le_add
  (angular_lip P hM (hm _) le_rfl he he' (by simpa))
  (angular_lip P hM (hm _) (by linarith only [hx0]) he he' (by simpa)))
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Palette
variable (P:Palette)
private lemma untilt (F:ℝ→ℝ):
  ∫a,P.f a.1*F a.2 ∂P.law= ∫x,F x ∂P.base:=by
 rw [law,integral_prod_mul,P.int_f,one_mul]
private lemma untilt_two {F:ℝ→ℝ→ℝ} (hm:Measurable (Function.uncurry F))
  {B:ℝ} (hb: ∀x y,|F x y| ≤B):
  ∫a,P.ff a*F a.1.2 a.2.2 ∂P.two=
    ∫x,∫y,F x y ∂P.base ∂P.base:=by
 have m:Measurable (fun a:Two=>F a.1.2 a.2.2):=
  hm.fun_comp (f:=fun a:Two=>(a.1.2,a.2.2)) (by fun_prop)
 rw [integral_prod _ (P.intable_weighted m (fun _=>hb ..))]
 unfold ff
 simp_rw [mul_assoc,integral_const_mul]
 simp_rw [show ∀x,(∫a,P.f a.1*F x a.2 ∂P.law)= ∫y,F x y ∂P.base from
  fun _=>P.untilt _]
 exact P.untilt (fun x=> ∫y,F x y ∂P.base)
private lemma mixedAvg_near (S:Set Nat.Primes) (θ:Nat.Primes→ℝ) (d:ℝ):
  |(∫x,∫y,mixed S θ d (P.c x) (P.c y) ∂P.base ∂P.base)-P.mixedAvg S θ 1 d| ≤
   mass S d*(2*(P.period*P.cap+P.period*P.cap)):=by
 rw [←P.untilt_two (by unfold Function.uncurry;have hm:=P.meas;exact (measurable_mixed S θ).fun_comp (f:=fun a:ℝ× ℝ=>(d,P.c a.1,P.c a.2)) (by fun_prop))
  (fun x y=>mixed_bound S θ d (P.c x) (P.c y)),mixedAvg_int]
 simp_rw [div_one]
 rw [←integral_sub
  (P.intable_weighted (by have hm:=P.meas;exact (measurable_mixed S θ).fun_comp (f:=fun a:Two=>(d,P.c a.1.2,P.c a.2.2)) (by fun_prop)) (fun _=>mixed_bound ..))
  (P.intable_weighted (by have hm:=P.meas_C;exact (measurable_mixed S θ).fun_comp (f:=fun a:Two=>(d,P.C a.1,P.C a.2)) (by fun_prop)) (fun _=>mixed_bound ..))]
 simp_rw [←mul_sub]
 apply P.abs_weighted
 intro a
 rw [abs_sub_comm]
 exact (mixed_sub ..).trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (add_le_add (P.C_sub _) (P.C_sub _)) (by norm_num))
  (mass_nonneg S d))
end Palette
private def coin:Measure ℝ:=
 (2:ENNReal)⁻¹•(Measure.dirac 0+Measure.dirac 1)
private lemma coin_prob:IsProbabilityMeasure coin:=by
 constructor
 simp only [coin,smul_apply,add_apply,measure_univ,smul_eq_mul,
  one_add_one_eq_two]
 exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
private lemma int_coin (f:ℝ→ℝ): ∫x,f x ∂coin=(f 0+f 1)/2:=by
 rw [coin,integral_smul_measure,integral_add_measure,integral_dirac,integral_dirac,
   smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
 · ring
 all_goals exact integrable_dirac (by simp)
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ}
private lemma polar {X M B:ℝ} (hx:1≤X) (hM:0<M) (hm:mass S X≤M*exp (X/2))
  (h: ∀P:Palette,P.cap≤4*X^4→P.n≤exp (2*X)→ |P.mixedAvg S θ 1 X| ≤B)
  {a b:ℝ} (ha:a∈ Set.Ioc 0 X) (hb:b∈ Set.Ioc 0 X):
  |mixed S θ X a b| ≤3*(B+4*M*X):=by
 let f:=mixed S θ X
 have hx₀:0≤X:=by linarith
 have step {u v:ℝ} (hu:u∈ Set.Ioc 0 X) (hv:v∈ Set.Ioc 0 X):
    |(f u u+2*f u v+f v v)/4| ≤B+4*M*X:=by
  let P:Palette:={
    n:= ⌈exp X⌉₊
    np:=by positivity
    c:=fun t=>if t=0 then u else v
    meas:=measurable_const.ite (measurableSet_singleton _) measurable_const
    cap:=X
    mem:=by intro;split<;>assumption
    base:=coin
    prob:=coin_prob }
  have hcap:P.cap≤4*X^4:=(le_self_pow₀ hx (by decide:4≠0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hn:P.n≤exp (2*X):=by
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    rw [two_mul,exp_add]
    nlinarith only [hx,add_one_le_exp X]
  have hpe:exp (X/2)*P.period≤1:=by
    rw [Palette.period,←mul_div_assoc,div_le_one (by exact_mod_cast P.np)]
    exact (mul_le_of_le_one_right (exp_pos _).le
     (by norm_num [width])).trans
     ((exp_le_exp.mpr (by linarith only [hx])).trans (Nat.le_ceil _))
  have hnear:=P.mixedAvg_near S θ X
  rw [show P.base=coin from rfl,int_coin,int_coin,int_coin,
    show P.c 0=u by simp [P],show P.c 1=v by simp [P],
    mixed_comm S θ X v u] at hnear
  have hbnd:mass S X*(2*(P.period*P.cap+P.period*P.cap))≤4*M*X:=calc
    _≤(M*exp (X/2))*(2*(P.period*X+P.period*X)):=
     mul_le_mul_of_nonneg_right hm (by have:=P.period_pos;positivity)
    _≤_:=by linarith only [mul_le_mul_of_nonneg_left hpe (mul_nonneg hM.le hx₀)]
  unfold f
  rw [abs_le]
  constructor<;>linarith only [abs_le.mp (h P hcap hn),abs_le.mp hnear,hbnd]
 change |f a b| ≤_
 rw [abs_le]
 constructor<;>linarith only [abs_le.mp (step ha hb),abs_le.mp (step ha ha),
  abs_le.mp (step hb hb)]
private theorem mixed_poly {χ:Color} (hS:Sᶜ.Finite) (ht: ∀p∈ S,TraceAngle p (θ p))
   (hf:KernelFacts S) (hs:CellShort S θ χ):MixedPoly S (colored θ χ):=by
 obtain ⟨n,h⟩:=angular_poly hS ht hf hs
 obtain ⟨M,hM,hm⟩:=hf.patch_mass
 have hg:PowGrowth (fun x=>3*(x^n+4*M*x)):=by exact (PowGrowth.const 3).mul ((PowGrowth.self.pow n).add ((PowGrowth.const (4*M)).mul PowGrowth.self))
 obtain ⟨k,hk⟩:=hg
 apply mixedPoly_of_eventually S _ hf zero_le_one (n:=k)
 filter_upwards [h,hk,eventually_ge_atTop 1] with X h hk hx a ha b hb
 have hx₀:=zero_le_one.trans hx
 rw [one_mul]
 rcases ha.1.eq_or_lt with e|ha'
 · subst a
   have he:=mixed_neg_left S (colored θ χ) X 0 b
   rw [neg_zero] at he
   rw [show mixed S (colored θ χ) X 0 b=0 by linarith only [he],abs_zero]
   positivity
 rcases hb.1.eq_or_lt with e|hb'
 · subst b
   have he:=mixed_neg_right S (colored θ χ) X a 0
   rw [neg_zero] at he
   rw [show mixed S (colored θ χ) X a 0=0 by linarith only [he],abs_zero]
   positivity
 exact (polar hx hM (hm X) h ⟨ha',ha.2⟩ ⟨hb',hb.2⟩).trans
   (((le_abs_self _).trans hk).trans (by gcongr;linarith only))
end OAI.NumberTheory.RankCircuits.Window
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ} {χ:Color}
private lemma Palette.growth (P:Palette) (hp:MixedPoly S θ) (t:ℝ):
  PowGrowth (P.mixedAvg S θ t):=by
 obtain ⟨C,n,hC,h⟩:=hp
 exact growth_of_poly ⟨C,n,hC,fun d hd=>P.mixedAvg_bound _ _ _ (h d hd)⟩
private lemma tiny_jitter (hp:MixedPoly S θ) (k:ℕ):
  ∀ᶠ X in atTop,∀P:Palette,∀d∈ Set.Icc 0 (X^k),
   |jitWeight X*P.mixedAvg S θ (jitter X) d| ≤X⁻¹/4:=by
 obtain ⟨C,n,hC,h⟩:=hp
 have hg:PowGrowth (fun X=>C*(1+X^k)^n*X):=by exact ((PowGrowth.const C).mul (((PowGrowth.const 1).add (PowGrowth.self.pow k)).pow n)).mul PowGrowth.self
 filter_upwards [eventually_gt_atTop 0,
  hg.decay.eventually (ge_mem_nhds (by norm_num:(0:ℝ)<1/4))]
  with X hx hx' P d hd
 rw [abs_mul,abs_of_nonneg (jitWeight_nonneg _)]
 have hm:=P.mixedAvg_bound _ _ (jitter X) (h d hd.1)
 calc
  _≤exp (-X)*(C*(1+X^k)^n):=by
   have:=hd.1
   apply mul_le_mul (jitWeight_le hx.le) (hm.trans _) (abs_nonneg _) (exp_pos _).le
   gcongr
   exact hd.2
  _≤_:=by
   apply le_of_mul_le_mul_right _ hx
   rw [div_mul_eq_mul_div,inv_mul_cancel₀ hx.ne']
   linarith only [hx']
private lemma SepBound.weaken {U D:ℝ} {F G} (h:SepBound U D F)
  (hle: ∀a b d,d∈ Set.Icc 0 U→G a b d≤ F a b d):
  SepBound U D G:=by
 intro n s x m σ hx hs hm
 apply le_trans _ (h n s x m σ hx hs hm)
 apply Finset.sum_le_sum
 intro p hp
 apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
 apply hle
 obtain ⟨hi,hj,-⟩:=Finset.mem_offDiag.mp hp
 have ⟨hi,hi'⟩:=hx _ hi
 have ⟨hj,hj'⟩:=hx _ hj
 exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
private lemma CellBound.wide (hS:Sᶜ.Finite) (ht: ∀p∈ S,TraceAngle p (θ p))
  (hf:KernelFacts S) (hp:MixedPoly S θ) (hp':MixedPoly S (colored θ χ))
  {spin P X U D c} (h:CellBound S θ χ spin P X U D c 1) (hx:0<X)
  (hj: ∀d∈ Set.Icc 0 U,|jitWeight X*P.mixedAvg S θ (jitter X) d| ≤X⁻¹/4):
  SepBound U D (fun a b=>Lap.profile S X (P.zCoeff X) (width^2*c)
    (P.angular S θ χ) (mark spin a b)):=by
 have hg (i):PowGrowth (P.cellAvg X S θ χ i):=
  (((PowGrowth.const _).mul (growth_of_poly hf.poly_Z)).add
    ((PowGrowth.const _).mul (P.growth hp _))).add ((PowGrowth.const _).mul (P.growth hp' _))
 have he:0<X⁻¹/4:=by positivity
 obtain ⟨g,hg,hb⟩:=h.gap hS ht (eventually_all.mpr (fun a=>
  eventually_all.mpr (fun b=>(hg (mark spin a b)).gap U he)))
 apply (hb.sep ht).weaken
 intro a b d hd
 obtain ⟨hd₀,hd₁⟩:=hd
 have hl:=(abs_le.mp (hg a b (g+d) (by linarith) (by linarith))).1
 have hr:=(abs_le.mp (hg a b (g-d) (by linarith) (by linarith))).1
 rw [Lap.profile,Palette.echoAvg,one_mul,Palette.cellAvg,Palette.scalar]
 linarith only [hl,hr,(abs_le.mp (hj d ⟨hd₀,hd₁⟩)).1]
private lemma z_size: ∀ᶠ X in atTop,∀P:Palette,|P.zCoeff X| ≤X^11:=by
 filter_upwards [eventually_ge_atTop (10^12)] with X hx P
 have hx':1≤X:=by linarith
 calc
  _≤(2*(bank X*2))^2:=P.zCoeff_le _
  _=(4*10^5)^2*X^8:=by unfold bank;ring
  _≤X^3*X^8:=by
   gcongr
   exact ((by norm_num:(4*(10:ℝ)^5)^2≤10^12).trans hx).trans
    (le_self_pow₀ hx' (by decide))
  _=_:=by ring
private theorem CellTests.radial {r} (h:CellTests S θ χ r)
   (hS:Sᶜ.Finite) (ht: ∀p∈ S,TraceAngle p (θ p)) (hf:KernelFacts S):
   RadialScores S (colored θ χ) r:=by
 have hp:=mixed_poly hS ht hf h.raw
 rw [show colored θ clear= θ by ext;simp [colored,clear]] at hp
 have hp':=mixed_poly hS ht hf h.twist
 apply radial_of_large S hf hp'
 intro c hc
 obtain ⟨c',hc',k,hk,hl⟩:=h.long c hc
 refine ⟨c',hc',k,hk,?_⟩
 filter_upwards [hl,eventually_gt_atTop 0,z_size,tiny_jitter hp (k+3)]
   with X hl hx hz hj
 let P:=Palette.hot hx
 obtain ⟨htest,hrank⟩:=hl P le_rfl (fun a=>(radius_mem hx.le a).1) rfl
 refine ⟨P.zCoeff X,P.angular S θ χ,Palette.hot_mean S (colored θ χ) hx,hz P,?_,?_⟩
 · apply (htest.wide hS ht hf hp hp' hx (hj P)).weaken
   intro a b d _
   by_cases e:a=b<;> simp [testProf,Lap.profiles,mark,e]
 · apply (hrank.wide hS ht hf hp hp' hx (hj P)).weaken
   intro a b d _
   simp [rankProf,Lap.profiles,mark]
end OAI.NumberTheory.RankCircuits.Window
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW
open Window Filter
def Tests:Prop:=
 ∀e:EC.Env, ∀r:ℕ,(r=0∨r=e.r∧e.Untwisted)→
  ∀T:Set Nat.Primes,Tᶜ.Finite→
   ∃S⊆T,Sᶜ.Finite∧CellTests S e.θ e.flip r
private lemma traceAngle (e:EC.Env) (p:Nat.Primes) (hp:4< p.val)
   (a:ℤ) (ha:2*Real.sqrt p.val*Real.cos (e.angle p)=a):
   TraceAngle p (e.θ p):=by
 refine ⟨hp,⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩, ?_⟩
 unfold EC.Base.angle at ha
 split at ha
 · rw [Real.cos_add_pi,mul_neg] at ha
   exact ⟨-a,by push_cast;rw [←ha,neg_neg]⟩
 · exact ⟨a,ha⟩
theorem arithmetic_of_window (hp:PNT.Effective) (hec:EC.Existence) (hw:Tests):
  Arithmetic:=by
 intro E hE
 suffices h:Radial E from ⟨h.rankBound,h.ellipticRH,h⟩
 rw [radial_iff_separate]
 intro r hr
 obtain ⟨e,he,h⟩:=exists_env hec E r hr
 let T:={p | Nice E p (e.angle p)∧TraceAngle p (e.θ p)}
 have hT:T∈cofinite:=by
  filter_upwards [h,eventually_large 4] with p hp h4
  obtain ⟨hn,a,ha⟩:=hp
  exact ⟨hn,traceAngle e p h4 a ha⟩
 obtain ⟨S,hs,hS,ht⟩:=hw e r he T hT
 have hk:RadialScores S e.angle r:=
  ht.radial hS (fun p hp=>(hs hp).2) (kernelFacts hp hS)
 exact continued_scores hS hk (fun p hp=>(hs hp).1)
end OAI.NumberTheory.RankCircuits.HW
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Representation lemmas adapted from the merged Radio.Basic source in B044
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
variable {z:Archive} (T:Torch z) {p:HPrime}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {u w:Radio z p}
open NSA.ShelfModel Filter NF
private abbrev Sw44 {E:EC.Env} (J:EC.Job E) (S:Type):=
 J.Gal→S→Keys.Board J→J.K
private abbrev Ra44 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→Sw44 J S
private abbrev ctx44 (z:Archive) (p:HPrime):=
 zu (fun _=>Type) (zu (fun _=>Nat.Primes) (zu (fun _=>EC.Job z.E) Prog.empty (job z.E)) p) z.Spect
private abbrev A44 (E:EC.Env):=Σ _:(Σ _:(Σ _:Unit,EC.Job E),Nat.Primes),Type
private abbrev channel44 {E:EC.Env} (r:A44 E):=Ra44 r.1.1.2 r.1.2 r.2
private abbrev withU44 (u:Radio z p):=zu channel44 (ctx44 z p) u
private abbrev withW44 (u w:Radio z p):=zu (fun r=>channel44 r.1) (withU44 u) w
section
variable {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S L:Sample→Type}
 {U W:∀i,Ra44 (J i) (P i) (S i)} {Y:∀i,Sw44 (J i) (S i)} {F:∀i,Keys.Action (J i) (L i)}
private lemma fld44 (a:Rep j (job z.E) J):Rep j z.k (fun i=>Igneous.Job.nf (J i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
private lemma sen44 (a:Rep j (job z.E) J):Rep j (Igneous.Freeze.Sensor z.E) (fun i=>Keys.Board (J i)):=by
 have r:Rep j (masterN z.E) (fun i=>(J i).d):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
 exact rep_arr (rep_std _ (Keys.Button z.E)) (EC.rep_hgrid r)
private lemma sw44 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Swarm z) (fun i=>Sw44 (J i) (S i)):=
 rep_arr (rep_Gal (fld44 a)) (rep_arr c (rep_arr (sen44 a) (rep_K (fld44 a))))
private lemma rad44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (Radio z p) (fun i=>Ra44 (J i) (P i) (S i)):=
 rep_arr (rep_fin (fld44 a) b) (sw44 a c)
private lemma ctxRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Models j (ctx44 z p) (fun i=>⟨⟨⟨(),J i⟩,P i⟩,S i⟩):=
 models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ a b) c
private lemma uRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
  Models j (withU44 u) (fun i=>⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (ctxRep44 a b c) d
private lemma wRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):
  Models j (withW44 u w) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩,W i⟩):=
 models_push _ _ _ _ _ _ _ (uRep44 a b c d) e
private lemma all44 (p:HPrime) (z:Archive):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type),Rep j (job z.E) J∧Rep j p P∧Rep j z.Spect S:=by
 obtain ⟨j,J,P,a,b⟩:=pair_rep_hy (job z.E) p
 obtain ⟨r,S,c⟩:=(rep_std j Type).exists_rep z.Spect
 exact ⟨_,_,_,_,a.reidx r,b.reidx r,c⟩
private lemma both44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧Rep j p P∧Rep j z.Spect S∧Rep j u U∧Rep j w W:=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 have t:=rad44 a b c
 obtain ⟨r,U,d⟩:=t.exists_rep u
 obtain ⟨s,W,e⟩:=(t.reidx r).exists_rep w
 exact ⟨_,_,_,_,_,_,(a.reidx r).reidx s,(b.reidx r).reidx s,(c.reidx r).reidx s,d.reidx s,e⟩
open scoped Radio
private lemma mul44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):Rep j (u*w) (fun i=>U i*W i):=
 rep_read _ _ _ _ _ _ _ (wRep44 a b c d e)
private abbrev airCtx44 (p:HPrime) (b:Swarm z) (j:Hy ℤ):=
 zu (fun _=>ℤ) (zu (fun r=>Sw44 r.1.1.2 r.2) (ctx44 z p) b) j
private lemma airRep44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):
  Models j (airCtx44 p b t) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,Y i⟩,n i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep44 a q c) l) e
set_option maxHeartbeats 850000 in
private lemma air44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):Rep j (broadcast p t b) (fun i (v:FinEmb (J i).K (P i)) σ=>Y i (tag v (n i) σ)):=
 rep_read _ _ _ _ _ _ _ (airRep44 a q c l e)
lemma radioComm68 (x y:Radio z p):x*y=y*x:=by
 obtain ⟨j,J,P,S,X,Y,a,b,c,d,e⟩:=both44 x y
 exact ((mul44 a b c d e).eq_iff (mul44 a b c e d)).mpr
  (.of_forall fun i=>mul_comm ..)
lemma radioAssoc68 (x y t:Radio z p):x*y*t=x*(y*t):=by
 obtain ⟨j,J,P,S,X,Y,a,b,c,d,e⟩:=both44 x y
 obtain ⟨r,Z,f⟩:=(rad44 a b c).exists_rep t
 have u:=a.reidx r
 have v:=b.reidx r
 have s:=c.reidx r
 exact ((mul44 u v s ((mul44 a b c d e).reidx r) f).eq_iff
  (mul44 u v s (d.reidx r) (mul44 u v s (e.reidx r) f))).mpr
   (.of_forall fun _=>mul_assoc ..)
lemma reorder68 (x a y b:Radio z p):x*a*(y*b)=x*y*(a*b):=by
 rw [radioAssoc68 x a,←radioAssoc68 a,radioComm68 a y,radioAssoc68 y,radioAssoc68 x y]
lemma shuffle68 (x a y b t c:Radio z p):x*a*(y*b)*(t*c)=(x*y*t)*(a*b*c):=by
 rw [reorder68 x a,reorder68 (x*y) (a*b)]
private lemma valueMul68 {k:NF} {K:Sample→StationField} (h:Rep j k K)
  {x y:k.K} {X Y:∀i,(K i).K} (a:Rep j x X) (b:Rep j y Y):
  Rep j (x*y) (fun i=>X i*Y i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ models_empty h) a) b)
private lemma rowMul68 {k:NF} {K:Sample→StationField} (h:Rep j k K)
  {R:NSA.Obj} {A:Sample→Type} (l:Rep j R A)
  {x y:Arr R k.K} {X Y:∀i,A i→(K i).K} (a:Rep j x X) (b:Rep j y Y):
  Rep j (x*y) (fun i=>X i*Y i):=by
 refine opack_rep _ _ _ _ _ (fun i=>X i*Y i) l (rep_K h) ?_
 intro t r U e
 have g:=l.reidx r
 have k:=(rep_K h).reidx r
 exact valueMul68 (h.reidx r) (rep_ieval g k (a.reidx r) e) (rep_ieval g k (b.reidx r) e)
private lemma rowsMul68 {k:NF} {K:Sample→StationField} (h:Rep j k K)
  {R D:NSA.Obj} {A B:Sample→Type} (l:Rep j R A) (m:Rep j D B)
  {x y:Arr R (Arr D k.K)} {X Y:∀i,A i→B i→(K i).K} (a:Rep j x X) (b:Rep j y Y):
  Rep j (x*y) (fun i=>X i*Y i):=by
 have e:=rep_arr m (rep_K h)
 refine opack_rep _ _ _ _ _ (fun i=>X i*Y i) l e ?_
 intro t r U f
 have g:=l.reidx r
 have k:=e.reidx r
 exact rowMul68 (h.reidx r) (m.reidx r) (rep_ieval g k (a.reidx r) f) (rep_ieval g k (b.reidx r) f)
private lemma vibe68 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Vibe z) (fun i=>S i→Keys.Board (J i)→(J i).K):=
 rep_arr c (rep_arr (sen44 a) (rep_K (fld44 a)))
set_option maxHeartbeats 540000 in
private lemma swMul68 {x y:Swarm z} {X Y:∀i,Sw44 (J i) (S i)}
  (a:Rep j (job z.E) J) (c:Rep j z.Spect S) (d:Rep j x X) (e:Rep j y Y):
  Rep j (x*y) (fun i=>X i*Y i):=by
 have l:=rep_Gal (fld44 a)
 have m:=vibe68 a c
 refine opack_rep _ _ _ _ _ (fun i=>X i*Y i) l m ?_
 intro t r U f
 have g:=l.reidx r
 have k:=m.reidx r
 exact rowsMul68 ((fld44 a).reidx r) (c.reidx r) ((sen44 a).reidx r)
  (rep_ieval g k (d.reidx r) f) (rep_ieval g k (e.reidx r) f)
set_option maxHeartbeats 750000 in
lemma radioSplit68 (b:Swarm z) (c:Vibe z) (p:HPrime) (t:fixed ℤ):
  broadcast p t (b*uniform c)=emit p c*broadcast p t b:=by
 obtain ⟨j,J,P,S,a,q,m⟩:=all44 p z
 obtain ⟨r,Y,l⟩:=(sw44 a m).exists_rep b
 obtain ⟨s,C,d⟩:=((vibe68 a m).reidx r).exists_rep c
 obtain ⟨v,N,u⟩:=(rep_std s.stage ℤ).exists_rep t
 have f:=((a.reidx r).reidx s).reidx v
 have g:=((m.reidx r).reidx s).reidx v
 have i:=((q.reidx r).reidx s).reidx v
 have e:=(l.reidx s).reidx v
 have w:=rep_iconst (rep_Gal (fld44 f)) (vibe68 f g) (d.reidx v)
 have h:=air44 f i g (swMul68 f g e w) u
 have k:=mul44 f i g (air44 f i g w (rep_std _ (0:ℤ))) (air44 f i g e u)
 exact (h.eq_iff k).mpr (.of_forall fun _=>funext fun _=>funext fun _=>mul_comm ..)
end
end Pas
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Plates
variable (z:Plates true)
open NSA.Transfer NSA.Transfer.Prog
theorem const64 {I:Probe} {A:I→NSA.Obj.{0}} {B:NSA.Obj.{0}}
  {x:I→B} (h:Plot A) (k:Plot x):Plot (fun i=>iconst (A i) (x i)):=
 by
  unfold iconst
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty I) h) (legal_auto B I)) k)
theorem fin64 {I:Probe} {p:I→HPrime} (h:Plot p):
  Plot (fun i=>z.k.fin (p i)):=
 plot_readType ((_:(_:PUnit.{1})×StationField)×Nat.Primes)
  (fun ρ=>FinEmb ρ.1.2.K ρ.2)
  (plot_push _ (fun _=>Nat.Primes) (plot_push _ (fun _=>StationField)
   (legal_auto empty I) (legal_auto z.k I)) h)
lemma legalNat64:Legal z.natMat:=by
 refine legal_fun fun I x h=>?_
 have m:Plot (fun i=>z.natMat (x i)):=by
  unfold Params.natMat Params.scalar NF.nn
  apply Transfer.Prog.plot_read
  apply Transfer.Prog.plot_push
  · apply Transfer.Prog.plot_push
    · exact (legal_all _).plot
    · apply Transfer.Prog.plot_read
      apply Transfer.Prog.plot_push
      · exact (legal_all _).plot
      · exact h
  · exact (legal_all (1:z.mat)).plot
 exact m
private theorem legDiff64:Legal (fun p=>z.k.diff p):=by
 refine legal_fun fun _ _ h=>?_
 unfold NF.diff
 apply Transfer.Prog.plot_read
 apply Transfer.Prog.plot_push
 · exact (legal_all _).plot
 · exact h
private theorem log64:Legal HPrime.log:=by
 refine legal_fun fun _ _ h=>?_
 exact Lift.plot_map Real.log (Lift.plot_map (Nat.cast:ℕ→ℝ)
  (Lift.plot_map (fun p:Nat.Primes=>p.val) h))
set_option maxHeartbeats 750000 in
private theorem bill64:Legal z.sepBill:=by
 refine legal_fun fun _ _ hs=>plot_fun fun I r _ hp=>?_
 have m:=Lift.plot_map₂ Stamp.m (hs.reindex r) (legal_auto z.n I)
 have i:=Lift.plot_map₂ (·/·) (z.legDiff64.map hp) (log64.map hp)
 have n:Legal hnceil:=by
  refine legal_fun fun J _ v=>?_
  unfold hnceil
  apply plot_read
  apply plot_push
  · exact (legal_all _).plot
  · exact v
 exact Lift.plot_map₂ (·*·) (Lift.plot_map₂ (·*·) (legal_auto (2:Hy ℕ) I) m) (n.map i)
set_option maxHeartbeats 950000 in
private theorem mul64 {I:Probe} {p:I→HPrime} (hp:Plot p)
   {x y:∀ i:I,z.localMat (p i)} (a:Plot x) (b:Plot y):
   Plot (fun i=>x i*y i):=by
 change Plot (fun i=>z.k.locMul (z.k.fin (p i)) z.k.Gal z.L (x i) (y i) z.finite.out)
 unfold NF.locMul
 apply plot_read
 apply plot_assumeProof
 apply plot_push
 · apply plot_push
   · apply plot_push
     · apply plot_push
       · apply plot_push
         · exact (legal_all _).plot
         · exact fin64 z hp
       · exact (legal_all _).plot
     · exact (legal_all _).plot
   · exact a
 · exact b
set_option maxHeartbeats 1050000 in
lemma legalClear64 [Rooted z]:Legal (fun (s:Slot) (p:HPrime) (a:z.localMat p)=>
  z.air.fly₂ s p (z.vertical p (z.powMat p (z.sepBill s p))*a)):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun I u p a=>?_
 have s:=(x.reindex r).reindex u
 have h:=y.reindex u
 refine ((z.air.legal_fly₂.map s).app h).app (mul64 z h ?_ a)
 simp_rw [z.powMat_ofNat]
 have n:=Lift.plot_map (fun p:Nat.Primes=>p.val) h
 have e:=(z.bill64.map s).app h
 have m:=z.legalNat64.map (Lift.plot_map₂ (fun a b:ℕ=>a^b) n e)
 exact const64 (fin64 z h) (const64 (legal_auto z.k.Gal I) m)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
def Vineyard (e:I→Entry K) (x:Desk P α) (f:J→α→𝓞 K):=
 ∀i j,x.Tagged (e i) (f j)
def Separates (f:J→α→β):=Function.Injective (fun a j=>f j a)
def hue (σ:Gal(K/ℚ)):𝓞 K →+* 𝓞 K:=RingOfIntegers.mapRingHom σ.toAlgHom.toRingHom
lemma coe_hue (σ:Gal(K/ℚ)) (x:𝓞 K):(hue σ x:K)= σ x:=rfl
lemma hue_inj (σ:Gal(K/ℚ)):Function.Injective (hue σ):=by
 intro a b h
 exact Subtype.ext (σ.injective (congrArg (fun x:𝓞 K=>(x:K)) h))
lemma width_hue {f:α→𝓞 K} {B} (hf:Width f B) (σ:Gal(K/ℚ)):
 Width (hue σ∘f) B:=fun τ=>hf (τ.comp σ.toAlgHom.toRingHom)
def Offer (P:Setup K S) (e:I→Entry K) (b:Band) (σ:Gal(K/ℚ)) (r:ℝ):=
 ∀{α:Type} (x:Desk P α) (f:α→𝓞 K),
  (∀i,x.Tagged (e i) f)→
  ∃(s:Finset (FinPlace K)) (m:FinPlace K→ℝ),
   (∀v∈ s,Reward x b (hue σ∘f) v (m v))∧r≤wt K* ∑v∈ s,m v
variable {x y z:Desk P α} {e:I→Entry K} {f:J→α→𝓞 K}
variable {b:Band} {σ:Gal(K/ℚ)} {B r d g g' h h' :ℝ}
structure Move (x y:Desk P α) (d g h:ℝ):Prop where
 carry:x.Carries id y id
 nonneg:y.e≤x.e
 loss:x.e-y.e≤h
 ht:y.ht-x.ht+d*(x.e-y.e)≤ g
lemma Move.refl (x:Desk P α) (d:ℝ):Move x x d 0 0:=
 ⟨.refl _ _,le_rfl,by simp,by simp⟩
lemma Move.mono (m:Move x y d g h) (gg:g≤ g') (hh:h≤h'):
   Move x y d g' h' :=
 ⟨m.carry,m.nonneg,m.loss.trans hh,m.ht.trans gg⟩
lemma Move.trans (m:Move x y d g h) (n:Move y z d g' h'):
   Move x z d (g+g') (h+h'):=
 ⟨m.carry.trans n.carry,n.nonneg.trans m.nonneg,
   by linarith [m.loss,n.loss],by linarith [m.ht,n.ht]⟩
variable [IsGalois ℚ K] [WAPI]
lemma carry_tagged {y:Desk P β} {f:α→𝓞 K} {g:β→𝓞 K} {p}
  (h:x.Carries f y g) (t:x.Tagged p f):y.Tagged p g:=
 fun v F j hj=>World.TagRules.carries_tag (h v) (F.slab_cell j)
  ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)
lemma Move.tag {f:α→𝓞 K} (m:Move x y d g h) (t:x.Tag b f):y.Tag b f:=
 fun v F j hj=>World.TagRules.carries_tag ((m.carry.comp f) v) (F.slab_cell j)
  ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)
lemma Move.keep (m:Move x y d g h) (t:Vineyard e x f):Vineyard e y f:=
 fun i j=>carry_tagged (m.carry.comp (f j)) (t i j)
variable [DeskTheory.Laws P]
omit [IsGalois ℚ K] [WAPI] in
lemma Offer.move (q:Offer P e b σ r) {f:α→𝓞 K} (tag: ∀i,x.Tagged (e i) f)
  {w} (hB:0≤B) (hw:Width f B) (wg:1≤w) (rate:d≤r-(B+w)/b.a):
  ∃y:Desk P α,y.Tag b (hue σ∘f)∧
    Move x y d (100*Real.exp (-w)/b.a) b.ell:=by
 obtain ⟨s,m,hm,le⟩:=q x f tag
 obtain ⟨y,step⟩:=Sensors.sensor x b (hue σ∘f)
 have nn:y.e≤x.e:=step.dom.le_ent
 refine ⟨y,step.tag,step.carry,nn,step.loss,?_⟩
 have diff:=step.ht B w hB (width_hue hw σ) wg s m hm
 rw [←le_sub_iff_add_le]
 refine diff.trans ?_
 have rat:(B+w)/b.a-wt K* ∑v∈ s,m v≤ -d:=by linarith
 linarith only [mul_le_mul_of_nonneg_left rat (sub_nonneg.mpr nn)]
lemma Offer.collection [Fintype J] (q:Offer P e b σ r)
  (vine:Vineyard e x f) {w} (hB:0≤B)
  (hw: ∀j,Width (f j) B) (wg:1≤w) (rate:d≤r-(B+w)/b.a):
  ∃y:Desk P α,
    Move x y d (Fintype.card J*(100*Real.exp (-w)/b.a)) (Fintype.card J*b.ell)∧
    ∀j,y.Tag b (hue σ∘f j):=by
 classical
 suffices ∀s:Finset J, ∃y,
    Move x y d (s.card*(100*Real.exp (-w)/b.a)) (s.card*b.ell)∧
    ∀j∈ s,y.Tag b (hue σ∘f j) by simpa using this Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty=>exact ⟨x,by simpa using Move.refl x d,by simp⟩
 | @insert j s hj ih=>
  obtain ⟨y,m,t⟩:=ih
  obtain ⟨z,tj,n⟩:=q.move (fun i=>m.keep vine i j) hB (hw j) wg rate
  rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,add_mul,
    one_mul,one_mul]
  refine ⟨z,m.trans n,?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|h
  · exact tj
  · exact n.tag (t i h)
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter Real
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace AdFrame
open Matrix Classical
private lemma round_avoid {ι:Type*} [Nonempty ι] {X:Type*} {f:(ι→ℤ)→X}
   (h:Function.Injective f) (x:X) (y:ι→ℝ):
   ∃v,f v≠x∧ ∀i, |(v i:ℝ)-y i| ≤1:=by
 let v i:= ⌊y i⌋
 by_cases hv:f v=x
 · refine ⟨v+1,fun he=> ?_,fun i=> ?_⟩
   · simpa using h (he.trans hv.symm)
   · simp [v,abs_le]
     constructor<;>linarith [Int.floor_le (y i),Int.lt_floor_add_one (y i)]
 · exact ⟨v,hv,fun i=>by
     simp [v,abs_le]
     constructor<;>linarith [Int.floor_le (y i),Int.lt_floor_add_one (y i)]⟩
lemma round_arch (a:Divisor K) (ha:adelicCost K≤a.deg) (x:K) (y:Arch K→ℝ):
  ∃t:lat a,(t:K)≠x∧ ∀i, |coord a i t-y i| ≤1:=by
 obtain ⟨b,hb,_⟩:=reduced a
 let z:=(gl b)⁻¹.val*ᵥ y
 have hz:mat b*ᵥ z=y:=by
  change (gl b).val*ᵥ (_*ᵥ _)=_
  simp [mulVec_mulVec]
 obtain ⟨v,hne,hv⟩:=round_avoid (Subtype.val_injective.comp b.equivFun.symm.injective) x z
 refine ⟨b.equivFun.symm v,hne,fun i=> ?_⟩
 have e:=mulVec_sub (mat b) (Frames.zv v) z
 rw [hz,mat_vec] at e
 change |((fun i=>coord a i (b.equivFun.symm v))-y) i| ≤1
 rw [←e]
 simp only [mulVec,dotProduct,Pi.sub_apply]
 calc
  _≤ ∑_:Arch K,exp (flatCost K-a.deg):=
   (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _=>by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (hv j)).trans (hb i j))
  _≤1:=by
   rw [Finset.sum_const,Finset.card_univ,card_arch,nsmul_eq_mul,
    ←exp_log (deg_cast_pos K), ←exp_add,exp_le_one_iff]
   unfold flatCost
   unfold adelicCost at ha
   nlinarith [Divisor.log_nat_nonneg (finrank ℚ K)]
lemma approx (a:Divisor K) (ha:adelicCost K≤a.deg)
   (b:Place K→K) (hb: ∀ᶠ v in cofinite,b v=0)
   (hb' : ∀{v w:Place K},v.abs=w.abs→b v=b w):
   ∃x≠0, ∀v:Place K,v.abs (x-b v)≤exp (a v):=by
 obtain ⟨x,hx⟩:=weak_fin (fun v=>b (.fin v)) (fun _ _=>hb')
   (fun v=>exp (a (.fin v))) (fun _=>exp_pos _) (by
    simpa using (cofinite_place _).mp (hb.and a.cofinite))
 obtain ⟨t,hne,ht⟩:=round_arch a ha (-x) (fun σ=>coord a σ (b (.arch σ)-x))
 have he (σ): |coord a σ (t+x-b (.arch σ))| ≤1:=by
   rw [show t+x-b (.arch σ)=(t:K)-(b (.arch σ)-x) by abel,map_sub]
   exact ht σ
 refine ⟨t+x,mt eq_neg_of_add_eq_zero_left hne,?_⟩
 rintro (σ | v)
 · have h' :=he (star σ)
   rw [hb' (arch_abs_star _)] at h'
   have h:=norm_scaled _ _ _ _ (he σ) h'
   rwa [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one] at h
 · rw [add_sub_assoc]
   exact (v.ultra ..).trans (max_le (t.prop v) (hx v))
end AdFrame
theorem placeAPI:PlaceAPI where
 approx:=AdFrame.approx
 unram_iff:=unram_iff_inertia
 unram_norm:=Unram.le_inv_p
 frobeniusAt_spec:=pad_frob_spec
 eq_frobeniusAt:=pad_frob_unique
 frobeniusAt_norm v x:=DFunLike.congr_fun (pad_frob_spec v).av x
 diffLog_le _ _ _ _ _:=PadTrace.diff_bound
 rdLog_le _ _ _ _:=PadTrace.rd_bound
 exists_split:=pad_exists_split
end OAI.NumberTheory.RankCircuits
end
end
end
