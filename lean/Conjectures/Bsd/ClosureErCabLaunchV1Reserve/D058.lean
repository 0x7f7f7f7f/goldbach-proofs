import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D057
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
-- OAI.NumberTheory.RankCircuits.VF.Portrait
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI] {z:Archive} {k:SQ.Setup z.main} {s:Slot} {g:Scale}
set_option synthInstance.maxSize 2048 in
lemma Post.J_gS (r:Post z k):k.J≤gS:=k.gaps_J.2.2.2.1.le.trans (k.gaps_Ω.2.2.2.1.le.trans r.small)
set_option synthInstance.maxSize 2048 in
lemma Post.amp (r:Post z k):k.f.Mod amplitude :=
  (show (QS 4400).Mod amplitude from N36.mq (by decide:1100≤4400)).mono r.f_big
variable {o:Output z}
namespace Dawn
variable (d:Dawn o)
include d
set_option synthInstance.maxSize 2048 in
theorem critical (hs:s.Good gS) (u) :
    (HX.EqAt (NSA.Scale.eye (gS) _) ((o.K s.mu).cut u) ((o.Y s).cut u)):=by
  have rx:=regular_slot hs
  have e:=(d.ev (good_pin hs) rx.sized u).weaken_eye gS_pin.le
  rw [z.main.ev_self (live_pin z (good_pin hs)),
    show (Hom.id _).image ((o.K s.mu).cut u)=_ from (?_)] at e
  · exact e.eq_of_approx_dim
      (AlmostEq.le (AlmostEq.trans (d.densityY (good_pin hs) rx.2.1 u) (AlmostEq.symm (d.densityK rx u))))
  · exact image_id _
set_option synthInstance.maxSize 2048 in
theorem fixed (r:Post z k) (u) :
    k.Fixed ((o.K k.len).cut u) :=
  (((d.stable (good_pin r.B_good) u).weaken gS_pin.le).congr
    (d.critical r.B_good u).symm).scalar.weaken r.J_gS
set_option synthInstance.maxSize 2048 in
theorem fixedFlag (r:Post z k):k.FixedFlag (o.K k.len) :=
  ⟨(d.boxK _).fits r.amp,d.fixed r⟩
set_option synthInstance.maxSize 2048 in
theorem post_portrait [SQ.Soundness] (r:Post z k) (hs:s.Good k.f) :
    k.Portrait s (o.K k.len) (o.Y s):=by
  refine ⟨(d.fixedFlag r).fits,(d.boxY _).fits r.amp,fun u=> ?_⟩
  have gs:=r.good hs
  refine k.depicts_eval hs (d.fixed r u) (d.post_paid r hs u)
    ((d.ev (good_pin gs) r.len.sized u).weaken_eye (r.J_gS.trans gS_pin.le)) ?_
  rw [mul_comm]
  have e:=AlmostEq.trans (d.hl_density gs u)
    (AlmostEq.mul_left (AlmostEq.symm (d.density_wide r.len.wide u)) (Slot.nu35 gs.1))
  change (pinLe (k.f.v) (((z.main.rad s).hl s ((o.Y s).cut u)).val) (s.nu*(((o.K k.B.mu).cut u).dim.val/k.B.mu)))
  exact B35.left r.f_gS e
set_option synthInstance.maxSize 2048 in
theorem portrait [SQ.Soundness] (hs:s.Good z.torque.f) :
    z.torque.Portrait s (o.K z.torque.len) (o.Y s) :=
  d.post_portrait (torquePost z) hs
open Tally
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem sectionCost_bound {x} (wx:Wide x) :
    sectionCost z x (o.K x)≤z.main.G.res (Q 4300):=by
  have ma:z.main.G.Mod amplitude:=(N36.mq (by decide:1100≤1000000)).mono (gS_G z)
  have h: -amplitude≤amplitude:=neg_le_self (Q_pos _).le
  apply le_trans (b:=(z.main.G.res amplitude-z.main.G.res (-amplitude)) *
    z.main.G.res (Q 4200))
  · unfold sectionCost
    rw [← lineInt_const h _ (ma:=ma.neg) (mb:=ma)]
    unfold Square.Curve.Bundle.dg
    have cl:Legal (fun _:NSA.fixed ℝ=>z.main.G.res (Q 4200)):=legal_fun fun _ _ _=>(legal_all _).plot
    rw [Flag.lift_layer _ _ ((z.main.sec x).ld38 _),lineInt_layer _ _ _ _ _ cl,←Piece.integral_neg,←Piece.integral_div]
    apply Piece.integral_le
    intro u
    simp only [Flag.density_val,Piece.window_val,Piece.neg_val,Piece.div_val]
    have top:(z.main.sec x).d ⊤ = 0:=by rw [Curve.Bundle.d_top,z.main.sec_vol]
    have zero:(z.main.sec x).d (Flag.cut 0 u)=0:=by
      rw [Flag.cut_zero]
      split
      · exact top
      · exact Curve.Bundle.d_bot _
    rw [zero,sub_zero]
    split
    · exact d.budgetK wx u
    · rename_i n
      rcases le_or_gt u (-amplitude) with l|l
      · rw [(d.boxK x).low l,top]; simp
      · rw [(d.boxK x).high (lt_of_not_ge (fun c=>n ⟨l,c⟩)),Curve.Bundle.d_bot]
        simp
  · have m:(QS 4200).Mod amplitude:=N36.mq (by decide:1100≤4200)
    have n:(QS 4200).Mod (Q 4200):=N36.mq le_rfl
    have a:=((QS_strictMono.monotone (by decide:4200≤1000000)).trans (gS_G z))
    have b:=(N36.mq (by decide:4300≤1000000)).mono (gS_G z)
    rw [←Scale.res_sub ma ma.neg,←Scale.res_mul (ma.sub ma.neg) (n.mono a)]
    exact B35.res (((m.sub m.neg).mul n).mono a) b
      (K36.cap (Grow.change ((m.sub m.neg).mul n) (QS_cmp _).1) (Q_gap (by decide:4200<4300)) (Q_pos _)).le
set_option synthInstance.maxSize 2048 in
theorem post_height (r:Post z k) :
    k.height (o.K k.len)≤z.main.G.res (Q 4300) :=
  d.sectionCost_bound r.len.wide
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
-- OAI.NumberTheory.RankCircuits.VF.Source
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
open Tally
variable [PlaceAPI] {z:Archive} {k:SQ.Setup z.main} {s:Slot} {g:Scale}
variable {x:(NSA.fixed ℝ)}
variable {o:Output z}
namespace Dawn
variable (d:Dawn o)
include d
set_option synthInstance.maxSize 2048 in
theorem post_in_source (r:Post z k) (sx:Sized x) (u) :
    (HX.LeAt (NSA.Scale.eye (gS) _) ((o.K x).cut u) (k.source x ((o.K k.len).cut u))) :=
  Hom.image_leAt.mp <|
    ((d.ev (good_pin r.B_good) sx u).weaken_eye gS_pin.le).trans
      (d.critical r.B_good u).2
set_option synthInstance.maxSize 2048 in
theorem post_loss (r:Post z k) (rx:Regular x) (u) :
    (pinEq (gS.v) ((k.loss x ((o.K k.len).cut u)).val) (((o.K x).cut u).dim.val-(k.source x ((o.K k.len).cut u)).dim.val)):=by
  have xl:=rx.2.1.mono (gS_G z)
  have xapprox:(pinEq (gS.v) ((z.main.G.res x).val) (x)):=by
    exact Scale.Tiny.mono (AlmostEq.symm (Scale.res_approx xl)) (gS_G z)
  rw [k.loss_eq (rx.width z),Scale.R.val_sub,Scale.R.val_mul]
  have eq:=AlmostEq.trans (AlmostEq.symm (frac_res_at (gS_G z) (r.len.2.1.mono (gS_G z))
      (r.len.2.2.mono (gS_G z)) r.len.1 ((o.K k.len).cut u).dim)) (d.density_wide r.len.wide u)
  have xm:=B35.resMod (gS_G z) rx.2.1
  rw [pinEq,sub_sub_sub_cancel_right]
  exact AlmostEq.trans (AlmostEq.trans (AlmostEq.mul_left eq xm) (AlmostEq.mul_right xapprox (o.density_bound u).2.2))
    (AlmostEq.symm (d.densityK rx u))
variable [SQ.Tight]
omit d [SQ.Tight] in
private theorem ws66 (r:Post z k):k.W≤gS:=k.gaps_W.2.2.2.1.le.trans (k.gaps_J.2.2.1.le.trans r.J_gS)
set_option synthInstance.maxSize 2048 in
theorem post_source (r:Post z k) (rx:Regular x) (le:x≤2*k.W.v) (u) :
    (HX.EqAt (NSA.Scale.eye (k.W) _) (k.source x ((o.K k.len).cut u)) ((o.K x).cut u)):=by
  have w:=ws66 r
  refine (((d.post_in_source r rx.sized u).weaken_eye w).eq_of_approx_dim ?_).symm
  exact B35.combine (SQ.Tight.loss_nonneg (d.fixed r u) rx.1.le le) (B35.left w (d.post_loss r rx u))
    (by apply le_of_eq;abel)
set_option synthInstance.maxSize 2048 in
theorem post_loss_tiny (r:Post z k) (rx:Regular x) (le:x≤2*k.W.v) (u) :
    k.W.Tiny (k.loss x ((o.K k.len).cut u)).val:=by
  have e:=Scale.Tiny.mono (d.post_loss r rx u) (ws66 r)
  have m:=AlmostEq.symm (d.post_source r rx le u).approx_dim
  simpa only [sub_add_cancel] using e.add m
set_option synthInstance.maxSize 2048 in
theorem post_debt (r:Post z k) (u) :
    k.W.Tiny (k.debt ((o.K k.len).cut u)).val :=
  d.post_loss_tiny r ⟨k.W.v_pos,(B35.selfMod _).mono (ws66 r),B35.unit _ (inv_pos.mpr k.W.v_pos).le
    (inv_le_one_of_one_le₀ (one_le_two.trans k.W.two_le))⟩
    (by linarith only [k.W.two_le]) u
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem post_deficit (r:Post z k) :
    (pinEq (z.main.G.res k.W.v) (k.deficit (o.K k.len)) (0)):=by
  unfold SQ.Setup.deficit
  simp -failIfUnchanged (disch:=solve_by_elim (maxDepth:=8) [legal_auto,Legal.app,legal_fun,Plot.app,HX.Obj.Sub.legal_dim,k.legal_debt]) only [HX.Obj.Flag.lift_layer]; apply Piece.Layer.left; intro u; simp -failIfUnchanged only [Piece.Layer.Rule.Goal,HX.Obj.Flag.density_val]
  by_cases m:k.f.Mod u
  · have e:k.debt (Flag.cut 0 u)=0:=by rw [Flag.cut_zero]; split <;> first | exact k.debt_top | exact k.debt_bot
    rw [e,sub_zero]
    have a:Camp.main.G=z.main.G:=rfl
    have w:k.W≤Camp.main.G:=by rw [a]; exact (ws66 r).trans (gS_G z)
    right
    rw [Piece.zero_val]
    refine ⟨(C38.same w).mpr ?_,C38.rise w (m.mono k.gaps_W.2.2.1.le)⟩
    change k.W.Tiny (_-(0:Camp.main.G.R).val)
    rw [Scale.R.val_zero,sub_zero];exact d.post_debt r u
  · left; rw [(d.fixedFlag r).fits.far m,sub_self,Piece.zero_val]
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
-- OAI.NumberTheory.RankCircuits.VF.Match
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
open Tally
section
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {I:NSA.Obj.{0}} [G.Small I] [g.Small I]
set_option synthInstance.maxSize 2048 in
private lemma smallSum66 {f:I→G.R} (hf:Legal f) (nn:∀ i,0≤f i) (b:∀ i,g.Tiny (f i).val) :
    g.Tiny (Scale.sum f).val:=by
  by_cases h:Nonempty I
  · letI:=h
    letI:=G.small_hFinite I
    letI:Testable I:=Scale.Small.testable G I
    obtain ⟨i,p⟩:=hf.exists_max
    have v:=Scale.sum_mono hf (show Legal (fun _:I=>f i) from legal_fun fun _ _ _=>(legal_all _).plot) p
    rw [Scale.sum_const,mul_comm] at v
    have m:g.Mod (G.res (hcard I)).val:=by
      rcases le_total g G with u|u
      · exact B35.resMod u (g.small_mod I)
      · exact (G.res _).mod.mono u
    refine Grow.trans_much (Grow.of_abs_le ?_) ((b i).mul_mod m)
    rw [abs_of_nonneg (Scale.R.val_le.mpr (Scale.sum_nonneg hf nn))]
    exact (Scale.R.val_le.mpr v).trans (le_abs_self _)
  rw [show f=(fun _:I=>(0:G.R)) from funext (fun i=>False.elim (h ⟨i⟩)),Scale.sum_const,mul_zero,Scale.R.val_zero]
  exact g.tiny_zero
set_option synthInstance.maxSize 2048 in
lemma eqAt_pi {F:I→C.Obj} (f:Legal F)
    {U V: ∀ i,(F i).Sub} (l:Legal U) (r:Legal V) (h: ∀ i,(HX.EqAt (NSA.Scale.eye (g) _) (U i) (V i))) :
    (HX.EqAt (NSA.Scale.eye (g) _) (Sub.pi U) (Sub.pi V)):=by
  have n:=g.small_mod I
  constructor
  · rw [Sub.leAt_eye,Sub.leak_pi U V f l r]
    have m:Legal (fun i=>(U i).leak (V i)):=legal_fun fun _ _ a=>
      ((Sub.legal_leak.map (f.map a)).app (l.map a)).app (r.map a)
    refine smallSum66 m (fun _=>Sub.leak_nonneg ..) ?_
    exact fun i=>(h i).1.tiny
  · rw [Sub.leAt_eye,Sub.leak_pi V U f r l]
    have m:Legal (fun i=>(V i).leak (U i)):=legal_fun fun _ _ a=>
      ((Sub.legal_leak.map (f.map a)).app (r.map a)).app (l.map a)
    refine smallSum66 m (fun _=>Sub.leak_nonneg ..) ?_
    exact fun i=>(h i).2.tiny
end
variable [PlaceAPI]
variable {z:Archive} {s t:Slot} {x y:(NSA.fixed ℝ)} {p:HPrime} {o:Output z}
variable {L H:Slot}
namespace Dawn
variable (d:Dawn o)
include d
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 780000 in
theorem lens_match {k:(NSA.fixed ℕ)} (l:L.Good gS) (h:H.Good gS)
    (a:s≤L) (b:t≤H) (pair:z.main.Pairing s t p k) (u) :
    (HX.EqAt (NSA.Scale.eye (gS) _) ((z.main.loOn s t L p).image (o.photo p L u)) ((z.main.hiOn s t H p).image (o.photo p H u))):=by
  have sl:=HB.subset.mp ((Slot.le_def ..).mp a).1
  have th:=HB.subset.mp ((Slot.le_def ..).mp b).1
  have pk:p.num≤p.num^k:=by
    have r:1≤p.num:=one_le_two.trans p.num_two_le
    have kp:=pair.pos
    open NSA.Pin21 in
      revert kp r
      refine (ask (ad (ad start p) k) _).use ?_
      rintro ⟨⟨_,p⟩,k⟩ r kp
      exact le_self_pow₀ (le_of_lt_or_eq r) (ne_of_gt kp)
  have im:gS.Mod s.a⁻¹:=l.1.2.1.of_between (inv_pos.mpr s.a_pos).le (inv_anti₀ L.a_pos sl.1)
  have jm:gS.Mod t.a⁻¹:=h.1.2.1.of_between (inv_pos.mpr t.a_pos).le (inv_anti₀ H.a_pos th.1)
  have m:gS.Mod t.a:=(Slot.mb36 h.1).of_between t.a_pos.le (t.lt.le.trans th.2)
  have n:gS.Mod p.num:=by
    apply (m.mul im).of_between p.num_pos.le
    rw [pair.left,mul_assoc,mul_inv_cancel₀ s.a_pos.ne',mul_one]
    exact pk
  let depth:=(t.t+s.t)*p.log/t.a
  have t1:=h.1.2.2.of_between t.t_pos.le ((Slot.le_def ..).mp b).2
  have s1:=l.1.2.2.of_between s.t_pos.le ((Slot.le_def ..).mp a).2
  have pl:=n.of_between p.log_pos.le p.log_bounds.2
  have i:Inspection z p depth:=
    ⟨pair.has,n,(div_pos (mul_pos (add_pos t.t_pos s.t_pos) p.log_pos) t.a_pos).le,
      by unfold depth;rw [div_eq_mul_inv];exact ((t1.add s1).mul pl).mul jm⟩
  have ll:=live_pin z (good_pin l)
  have lh:=live_pin z (good_pin h)
  have kill:(z.main.Lens s t p).rollIm i.r = ⊥:=by
    rw [← Sub.roll_top,← (z.main.loOn_surj pair ll a).range,← Hom.image_rollIm]
    exact bot_unique (Hom.image_le.mpr (z.main.le_loOn_ker pair L))
  have plain (U:(z.main.Lens s t p).Sub):seen i.r U=U:=by
    rw [seen,kill,sup_bot_eq]
  have rg:Regular (max (L.t*p.log) (H.t*p.log)):=by
    rcases max_choice (L.t*p.log) (H.t*p.log) with e|e
    · rw [e]; exact i.pay l
    · rw [e]; exact i.pay h
  have el:=Seen.congr (z.main.loOn s t L p)
    (d.ey_reel i l rg.sized (AlmostLE.of_le (le_max_left ..)) u)
  have eh:=Seen.congr (z.main.hiOn s t H p)
    (d.ey_reel i h rg.sized (AlmostLE.of_le (le_max_right ..)) u)
  rw [plain,plain,← Hom.image_comp] at el eh
  rw [z.main.lensOn_ey pair ll a lh b (rg.width z)] at el
  exact el.symm.trans eh
set_option synthInstance.maxSize 2048 in
theorem joint_match (l:L.Good gS) (h:H.Good gS) (c:z.main.PoolCross L H) (u) :
    (HX.EqAt (NSA.Scale.eye (gS) _) (z.main.poolLow L H ((o.Y L).cut u)) (z.main.poolHigh L H ((o.Y H).cut u))):=by
  let:gS.Light (z.main.hits L H):=c.light (by rw [hitRatio,div_eq_mul_inv];exact h.1.1.mul l.1.2.1)
  let:gS.Small (z.main.hitIdx L H):=Scale.light_small ..
  rw [z.main.poolLow_eq,z.main.poolHigh_eq]
  have v:Legal (fun i:z.main.hitIdx L H=>z.main.lensObj .lo L H (ival i)):=legal_fun fun I i h=>
    ((((z.main.legal_lensObj .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h))
  have w:Legal (fun i:z.main.hitIdx L H=>z.main.lensLowAt .lo L H (ival i) ((o.Y L).cut u)):=legal_fun fun I i h=>
    (((((z.main.legal_lensLowAt .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h)).app (legal_auto _ I))
  have r:Legal (fun i:z.main.hitIdx L H=>z.main.lensHighAt .lo L H (ival i) ((o.Y H).cut u)):=legal_fun fun I i h=>
    (((((z.main.legal_lensHighAt .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h)).app (legal_auto _ I))
  refine eqAt_pi v w r (fun i=> ?_)
  exact d.lens_match l h (HitSide.lo.low_sub ..).le (HitSide.lo.high_sub ..).le
    (c.pairing (z.main.mem_hits_ival i)) u
set_option synthInstance.maxSize 2048 in
theorem joint_nd₁ (l:L.Good gS) (h:H.Good gS) (c:z.main.PoolCross L H) :
    pinEq (z.main.G.res gS.v) (((z.main.poolLow L H).map (o.Y L)).nd₁ ((z.main.poolHigh L H).map (o.Y H))) (
          0):=by
  rw [Flag.nd₁_eq,c.pool_unit]
  have m:gS.Mod (z.main.pool L H).dim.val⁻¹:=by
    apply Grow.inv_bounded
    have im:gS.Mod (hitVolume L H)⁻¹:=by
      rw [hitVolume,mul_inv];exact (Slot.miNu37 l).mul (Slot.miMu37 h)
    have p:0<hitVolume L H:=mul_pos L.nu_pos H.mu_pos
    have q:=Grow.mul im (Grow.refl (hitVolume L H))
    rw [inv_mul_cancel₀ p.ne',one_mul] at q
    exact q.trans (Grow.weaken c.dim_pool_range.1)
  have v:=edge_v (gS_G z)
  simp -failIfUnchanged only [HX.Obj.Flag.over_layer,HX.Obj.Flag.d₁,←Piece.integral_add,←Piece.integral_div]; apply Piece.Layer.left; intro u; simp -failIfUnchanged only [Piece.Layer.Rule.Goal,HX.Obj.Flag.overDensity_val,Piece.add_val,Piece.div_val]
  simp only [CutMap.cut_map,Piece.zero_val]
  rcases le_or_gt u (-amplitude) with a|a
  · left
    rw [(d.boxY L).low a,(d.boxY H).low a]
    simp [HX.Obj.Sub.leak_eq,CutMap.top,CutMap.bot]
  rcases le_or_gt u amplitude with b|b
  · right
    have e:=d.joint_match l h c u
    refine ⟨(C38.same (gS_G z)).mpr ?_,Grow.trans (Grow.of_abs_le ((abs_le.mpr ⟨a.le,b⟩).trans (le_abs_self _))) (C38.rise (gS_G z) (N36.mq (by decide:1100≤1000000)))⟩
    rw [Scale.R.val_zero,Scale.R.val_div,Scale.R.val_add,div_eq_mul_inv]
    change gS.Tiny (_-0)
    rw [sub_zero]
    exact (e.1.tiny.add e.2.tiny).mul_mod m
  left
  rw [(d.boxY L).high b,(d.boxY H).high b]
  simp [HX.Obj.Sub.leak_eq,CutMap.top,CutMap.bot]
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b : Stage} {p : Prop} {G : Type u} {A : G → Type v} {I : Obj.{v}} {e : Prog.Env G}
variable {s : Sample → G} {y : ∀ i, A (s i)} {x : I} {f : ∀ t, A t}
private abbrev zm := @models_empty j
private abbrev zp := @models_push j G A I e x s y
private abbrev zt := @rep_readType j G A e s
private abbrev zr {h : Fits G A f e I} := @rep_read j G A f e I h s
private abbrev zf := @Prog.fits j G A f e I s
private abbrev zd (w : I) (a : Sample → Type v) := @discharge j b p I w a
private abbrev zx (w : I) (a : Type v) := @dischargeFixed j b p I w a
private abbrev zb := doneBase j p
private abbrev zc := doneClose b p
private abbrev zs {C : Type u} := @rep_std j C
private abbrev zi {C : Sample → Type v} {w : ∀ i, C i} := @Rep.reidx j I C x w
private abbrev zu (u : Prog.Env G) (F : G → Type v) {J : Obj.{v}} (w : J) := Prog.push G F J u w
private abbrev za (u : Prog.Env G) (P : G → Prop) {p : Prop} (h : p) := Prog.assumeProof G P p u h
private abbrev zv (u : Prog.Env G) (A : G → Type v) (f : ∀ t, A t) (I : Obj.{v})
    (h : Prog.Fits G A f u I) := Prog.read G A f u I h
private abbrev zn (u : Prog.Env G) (F : G → Type v) := Prog.readType G F u
private abbrev zw (u : Prog.Env G) (P : G → Prop) := Prog.readProp G P u
end

-- OAI.NumberTheory.EllipticRank.Oscillator.Buttonhole
-- Provided by B063Span, B074Dial
-- OAI.NumberTheory.RankCircuits.Echo.Carrier
-- Provided by B063Beam
-- OAI.NumberTheory.RankCircuits.Ramp.Beacon
-- Provided by B063Rack
-- OAI.NumberTheory.RankCircuits.Window.End.Gaps
-- Provided by B063Span
-- OAI.NumberTheory.EllipticRank.Oscillator.Louver
-- Provided by B074Molt
-- OAI.NumberTheory.RankCircuits.Echo.Scroll
-- Provided by B063Echo
-- OAI.NumberTheory.RankCircuits.Ramp.Arm
-- Provided by B063Rack
-- OAI.NumberTheory.RankCircuits.Ramp.Rewrap
-- Provided by B063Rack, B063Ramp
-- OAI.NumberTheory.RankCircuits.Window.End.Cancel
-- Provided by B063Span
-- OAI.NumberTheory.EllipticRank.Oscillator.Shed
-- Provided by B074Molt
-- OAI.NumberTheory.RankCircuits.Echo.Resume
-- Provided by B063Echo
-- OAI.NumberTheory.RankCircuits.Ramp.Errand
-- Provided by B063Ramp
-- OAI.NumberTheory.RankCircuits.Window.End.Polar
-- Provided by B063Span
-- OAI.NumberTheory.EllipticRank.Oscillator.Clay.Armory
-- Provided by B069Imports
-- OAI.NumberTheory.EllipticRank.Oscillator.Molt
-- Provided by B074Molt
-- OAI.NumberTheory.EllipticRank.Oscillator.Skip
-- Provided by B063Span
-- OAI.NumberTheory.RankCircuits.Echo.Optical
-- Provided by B063Echo
-- OAI.NumberTheory.RankCircuits.Glaze.Ribbon
-- Provided by B063Ramp
-- OAI.NumberTheory.RankCircuits.Window.End.Large
-- Provided by B063Span

-- OAI.NumberTheory.RankCircuits.Collision.Dye.Postmark
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX Growth Square ScaleSeq
namespace Sign
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open Igneous
variable (z:Archive)
abbrev sign:=dye z (-1)
theorem ok:Dye.Ok z (-1) :=
  ⟨z.main.ok_one.neg,by simp⟩
def shade (a:Station) (p:HPrime) (f:IPred (a.k.fin p)):a.localMat p :=
  1 + -(a.mask f + a.mask f)
def Shadow (p:HPrime) (e:(NSA.fixed ℕ)):Prop :=
  ∃ c,NF.Whole c ∧
    NF.home c ≤ e * p.log + std (|(z.E.rad:ℝ)| + 1) ∧
    ∃ f A,z.main.OkLocal (p:=p) A ∧
      z.main.atPrime p (sign z) =
        shade z.main p f * z.main.vertical p (z.main.scalar c) +
        z.main.vertical p (z.main.powMat p e) * A
open Classical
private theorem pack {E:EC.Env} (J:EC.Job E) (p:Nat.Primes) (e:ℕ)
    (h:Letter J p e) {I:Type} [Fintype I] [DecidableEq I] :
    ∃ c:J.K,IsIntegral ℤ c ∧
    house c ≤ e * Real.log p.val + (|(E.rad:ℝ)| + 1) ∧
    ∃ (f:FinEmb J.K p → Prop) (A:FinEmb J.K p → J.Gal → Matrix I I J.K),
      (∀ v:FinEmb J.K p,∀ (σ:J.Gal) i j,‖v (σ (A v σ i j))‖ ≤ 1) ∧
      let g:=fun v =>if f v then (1:J.Gal → Matrix I I J.K) else 0
      (fun _ σ =>if bit J σ then -1 else 1) =
        (1 + -(g+g)) * (fun _ _ =>c • 1) +
        (fun _ _ =>((p.val:J.K)^(e:ℤ)) • 1) * A:=by
  obtain ⟨c,hc,hs,f,hf⟩:=h
  let m v:=if f v then -c else c
  refine ⟨c,hc,hs,f,fun v σ =>((value J σ - m v)/(p.val:J.K)^e) • 1,?_,?_⟩
  · intro v σ i j
    dsimp only
    rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split
    · rw [mul_one,map_div₀,map_pow,map_natCast,map_div₀,map_pow,map_natCast,norm_div]
      exact div_le_one_of_le₀ (hf v σ) (norm_nonneg _)
    · simp
  · dsimp only
    funext v σ
    simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.one_apply]
    rw [zpow_natCast]
    rw [show (if bit J σ then -1 else (1:Matrix I I J.K)) = value J σ • 1 by
      unfold value; cases bit J σ <;> simp]
    have hz:(p.val:J.K)^e ≠ 0:=pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
    rw [smul_mul_assoc,one_mul,smul_smul,mul_div_cancel₀ _ hz]
    by_cases hv:f v <;> simp [hv,m,sub_smul,add_smul]

open NF NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Square.FlightRep Filter
section
variable {z:Params} {j:ShelfModel.Stage} {k:Sample→StationField} {L:Sample→Type}
  {p:HPrime} {q:Sample→Nat.Primes} (g:Rep j z.k k) (l:Rep j z.L L) (u:Rep j p q)
include g l u
private lemma mask63 {S:IPred (z.k.fin p)} {s:∀ i,FinEmb (k i).K (q i)→Prop}
    (h:Rep j S s):
    Rep j (z.mask S) (fun i v=>if s i v then (1:Row (k i) (L i)) else 0):=by
  have V:=rep_fin g u
  have U:=rep_Gal g
  have T:=rep_mat g l l
  have W:=rep_arr U T
  refine opack_rep _ _ _ _ _ _ V W ?_
  intro v r t e
  have d:=rep_truth (rep_ieval (V.reidx r) (rep_std r.stage Prop) (h.reidx r) e)
  obtain ⟨Y,w⟩:=(W.reidx r).exists_represented
    (fun i=>if s (r i) (t i) then 1 else 0)
  by_cases a:v∈S
  · rw [if_pos a]
    have hh:Rep r.stage (1:z.branch) _:=(rep_iconst U T (rep_matrixOne g l)).reidx r
    have y:(1:z.branch)=Y:=(hh.eq_iff w).mpr (by
      filter_upwards [d.mp a] with i hi
      exact (if_pos hi).symm)
    exact y.symm ▸ w
  · rw [if_neg a]
    have hh:Rep r.stage (0:z.branch) _:=(rep_iconst U T (rep_matrixZero g l l)).reidx r
    have y:(0:z.branch)=Y:=(hh.eq_iff w).mpr (by
      filter_upwards [(tr_not _ _ d).mp a] with i hi
      exact (if_neg hi).symm)
    exact y.symm ▸ w
end

section
variable {j:ShelfModel.Stage} {k:Sample→StationField} {L:Sample→Type}
  {a:Params} {p:HPrime} {b:Sample→ Nat.Primes} {e:Hy ℤ} {E:Sample→ ℤ}
private theorem pow63 (g:Rep j a.k k) (l:Rep j a.L L) (hp:Rep j p b) (he:Rep j e E):
    Rep j (a.powMat p e) (fun i=> ((b i).val:(k i).K)^E i • (1:Matrix (L i) (L i) (k i).K)) := by
  refine rep_matrixSMul g l l ?_ (rep_matrixOne g l)
  exact rep_read ((_:((_:((_:PUnit.{1}) × (StationField))) × (Nat.Primes))) × (ℤ))
    (fun ρ=> ρ.1.1.2.K) (fun ρ=> (ρ.1.2.val:ρ.1.1.2.K)^ρ.2) _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty g) hp) he)
end
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1850000 in
private theorem post {p:Nat.Primes} (h: ∀ J:EC.Job z.E,∀ e,Letter J p e)
    (e:(NSA.fixed ℕ)) :
    Shadow z (std p) e:=by
  obtain ⟨j,J,L,N,hj,hl,he⟩:=NSA.Pin27.reps₃ (job z.E) z.main.L e
  obtain ⟨r,_,finite⟩:=reindex_of_eventually ((rep_finite hl).mp z.main.finite.out)
  let U:=fun i=>J (r i)
  let I:=fun i=>L (r i)
  let D:=fun i=>N (r i)
  let K:=fun i=>Igneous.Job.nf (U i)
  have jh:Rep r.stage (job z.E) U:=hj.reidx r
  have l:Rep r.stage z.main.L I:=hl.reidx r
  have n:Rep r.stage e D:=he.reidx r
  have g:Rep r.stage z.main.k K:=by
    change Rep r.stage (Igneous.field z.E) K
    unfold Igneous.field
    exact zr (zp zm jh)
  have m:=rep_std r.stage p
  letI : ∀i,Finite (I i):=finite
  letI : ∀i,Fintype (I i):=fun i=>Fintype.ofFinite (I i)
  choose c hc house f A integr eq using (fun i=>pack (U i) p (D i) (h _ _) (I:=I i))
  have V:=rep_fin g m
  have Q:=rep_Gal g
  have T:=rep_mat g l l
  have W:=rep_arr Q T
  obtain ⟨w,hw⟩:=(rep_K g).exists_represented c
  obtain ⟨s,hs⟩:=(rep_arr V (rep_std _ Prop)).exists_represented f
  obtain ⟨B,hB⟩:=(rep_arr V W).exists_represented A
  refine ⟨w,(FlightRep.whole g hw).mpr (.of_forall hc),?_,s,B,
    (FlightRep.ol g l m hB).mpr (.of_forall integr),?_⟩
  · have ln:=Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun a:Nat.Primes=>a.val) m))
    exact (ple (rep_home g hw) (pa (pm (phnat (α:=ℝ) n) ln)
      (rep_std _ (|(z.E.rad:ℝ)|+1)))).mpr (.of_forall house)
  have one:=rep_matrixOne g l
  have neg:=rep_matrixNeg g l l one
  have dyeR:Rep r.stage (sign z) (fun i σ=>if bit (U i) σ then (-1:Matrix (I i) (I i) (K i).K) else 1):=by
    unfold sign dye
    exact zr (zp (zp (zp zm jh) l) neg)
  have lhs:=rep_iconst V W dyeR
  have oneL:=rep_iconst V W (rep_iconst Q T one)
  have mask:=mask63 (z:=z.main.toParams) g l m hs
  have shadeR:=FlightRep.addL g l m oneL (FlightRep.negL g l m (FlightRep.addL g l m mask mask))
  have cv:=rep_iconst V W (rep_iconst Q T (rep_matrixSMul g l l hw one))
  have pw:=pow63 (a:=z.main.toParams) g l m (phnat (α:=ℤ) n)
  have pv:=rep_iconst V W (rep_iconst Q T pw)
  have left:=FlightRep.loc g l m shadeR cv z.main.finite.out finite
  have right:=FlightRep.loc g l m pv hB z.main.finite.out finite
  have rhs:=FlightRep.addL g l m left right
  exact (lhs.eq_iff rhs).mpr (.of_forall eq)
theorem postmark: ∃ p:Nat.Primes,z.E.C < p.val ∧ ∀ e,Shadow z (std p) e:=by
  obtain ⟨p,hp,h⟩:=exists_prime z.E
  exact ⟨p,hp,post z h⟩
end Sign
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.Collision.Dye.Shade
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
namespace Sign
variable (z:Station)
variable {p:HPrime} {s:Slot} {m:Mode}
private theorem mask_flies (f:IPred (z.k.fin p)):z.Flies s p m m (z.mask f):=by
  apply z.flies_coherent _ _ le_rfl le_rfl s
  · exact (z.test64 f).1
  · exact (z.test64 f).2
private theorem flies_one:z.Flies s p m m 1:=by
  rw [← z.vertical_one p]; exact z.ok_one.flies s p m
theorem shade_flies (f:IPred (z.k.fin p)):z.Flies s p m m (shade z p f) :=
  z.flies_add (flies_one z)
    (z.flies_neg (z.flies_add (mask_flies z f) (mask_flies z f)))
theorem shade_image (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m) (f) (U) :
    (z.fly s p m m (shade z p f)).image U ≤ U:=by
  have h:z.Flies s p m m (z.mask f):=mask_flies z f
  rw [shade,z.fly_add hs hp hm hm (flies_one z) (z.flies_neg (z.flies_add h h)),
    z.fly_one hs hp hm,z.fly_neg hs hp hm hm (z.flies_add h h),
    z.fly_add hs hp hm hm h h,Hom.image_le_iff]
  intro x hx
  rw [Hom.add_apply,Hom.id_apply,Hom.neg_apply,Hom.add_apply]
  have t:=(z.fly_mask_le hs hp hm U f) ((z.fly ..).mem_image_of_mem hx)
  exact U.add_mem hx (U.neg_mem (U.add_mem t t))
theorem shadow_image [PlaceAPI] (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
    (hu: ¬ z.k.Ram p) (e:(NSA.fixed ℕ)) {A B:z.localMat p} {C}
    (hc:z.OK C) (hb:z.OkLocal B) (f)
    (eq:A = shade z p f * z.vertical p C + z.vertical p (z.powMat p e) * B) (U) :
    (z.fly s p m m A).image U ≤
      (z.verY s p m m C).image U ⊔ (z.powY s p m e).range:=by
  have a:z.Flies s p m m (shade z p f):=shade_flies z f
  have b:=hc.flies s p m
  have c:=z.flies_pow s p m e
  have d:z.Flies s p m m B :=
    z.flies_coherent hb (z.coherent_unram hu B) le_rfl le_rfl s
  rw [eq,z.fly_add hs hp hm hm (z.flies_mul a b) (z.flies_mul c d),
    z.fly_mul hs hp hm hm hm a b,z.fly_mul hs hp hm hm hm c d,Hom.image_le_iff]
  intro x hx
  rw [Hom.add_apply,Hom.comp_apply,Hom.comp_apply]
  apply Sub.mem_sup.mpr
  refine ⟨_,shade_image z hs hp hm f _ ((z.fly ..).mem_image_of_mem
    ((z.verY ..).mem_image_of_mem hx)),_,?_,rfl⟩
  exact Hom.mem_range.mpr ⟨_,rfl⟩
end Sign
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.Collision.Dye.SignRefund
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
open Igneous VF
open scoped Square.CastFees
namespace Sign
variable [PlaceAPI] {z:Archive} {s:Slot} {p:HPrime}
set_option maxHeartbeats 1450000 in
set_option synthInstance.maxSize 2048 in
theorem rebate_mod [SQ.Passage] {o:Output z} (d:Dawn o) (hs:s.Good gS) (t) :
    let U:=(o.Y s).cut t
    let a:=z.vf.body s 0
    gS.Mod (a.rebate a (z.main.br s (sign z)) U U):=by
  intro U a
  have gp:=gS_brisk.le.trans brisk_pin.le
  have gf:=gp.trans (pin_f z)
  have gu:=gf.trans (f_u z)
  have gr:=gf.trans (f_r z)
  have gs:=Slot.good37 hs gp
  have tax:=z.vf.modTax35 hs.1
  have upper (V):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE gS.v (a.d V).val (z.vf.tax s):=by
    have h:=z.vf.body_upper (s:=s) (x:=0) (Slot.good37 hs gf) z.vf.f.mod_zero V
    rw [max_self,zero_mul,add_zero] at h
    exact B35.weaken gf h
  have u:gS.Mod (allowance s):=by as_aux_lemma =>
    have w:gS.Mod wickRatio:=gS.mod_one.of_between (inv_pos.mpr (Q_pos 10000000)).le
      (inv_le_one_of_one_le₀ (N36.one _))
    exact (N36.mq (by decide:4200≤1000000)).mul
      (((gS.mod_one.add (Slot.nu35 hs.1)).mul ((Slot.mu35 hs.1).add w)).add (Slot.self35 hs.1))
  have du:gS.Mod (a.d U).val:=by
    have l:=Scale.R.val_le.mpr (d.budget gs t)
    rw [Scale.R.val_neg] at l
    have q:-(z.main.G.res (allowance s)).val≤(a.d U).val:=neg_le.mp l
    exact B35.bounded (B35.resMod (gS_G z) u).neg tax (B35.le q) (upper U)
  let f:=z.main.br s (sign z)
  have pm:gS.Mod (a.pole a f).val:=by as_aux_lemma =>
    have h:=(ok z).bill z.vf (Slot.later35 hs.1 gu)
    have mt:gS.Mod (z.main.tax s):=(Grow.weaken (z.main.tax_std s)).trans (Slot.self35 hs.1)
    have mu:gS.Mod (6*z.main.tax s):=(show gS.Mod 6 from gS.mod_std 6).mul mt
    exact B35.bounded gS.mod_zero mu (B35.weaken (gr.trans z.main.on_h.2.le) (a.pole_nonneg a f)) (B35.weaken gu h.2)
  have v:=a.grade_rebate a f U U (du.mono gr) (du.mono gr) (pm.mono gr)
  simp -failIfUnchanged only [Scale.R.val_add] at v
  have w:=B35.plus (B35.plus (upper (f.stop U U)) (upper (f.pass U U))) (B35.le (g:=gS) (le_refl (a.pole a f).val))
  have v0:=Scale.R.val_le.mpr (a.rebate_nonneg a f U U)
  rw [Scale.R.val_zero] at v0
  exact B35.ht (du.add du) ((tax.add tax).add pm) v0
    (B35.seq (B35.weaken gr v) w)
end Sign
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.Collision.Dye.Sticks
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
open Igneous VF
open scoped Square.CastFees
namespace Sign
variable [PlaceAPI] {z:Archive} {s:Slot} {p:HPrime}
set_option maxHeartbeats 1050000 in
private theorem harvest (hs:z.main.Live s)
    (hp:z.main.Has p) (hu: ¬ z.k.Ram p)
    (pay:p ∈ z.vf.roof.pays)
    (e:(NSA.fixed ℕ)) (c) (hc:NF.Whole c) (cheap:z.main.Cheap (z.main.scalar c))
    (f A) (ha:z.main.OkLocal (p:=p) A)
    (eq:z.main.atPrime p (sign z) =
      shade z.main p f * z.main.vertical p (z.main.scalar c) +
      z.main.vertical p (z.main.powMat p e) * A)
    {r:(NSA.fixed ℝ)} (hr:0 ≤ r) (rs:r ≤ z.vf.roof.bar)
    (depth:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.sharp.v) (r * s.b) (z.main.fare p e - s.t * p.log)))
    (U) :
    let g:=z.main.br s (sign z)
    let b:=z.vf.body s 0
    z.main.G.res r * (g.image U).leak U ≤ b.rebate b g U U +
      z.main.G.res r * ((z.main.ver s (z.main.scalar c)).image U).leak U:=by
  intro g b
  have v:=z.vf.ready_coat.worn p hp
  have sg:b.Spec b p g _ :=
    (z.vf.slot_spec_iff ..).mpr (z.main.slot_spec_br hs hp 0 0 v v
      (ok z).cheap ((ok z).flies hu s _))
  have co:=z.main.ok_scalar hc
  have cg:b.Spec b p (z.main.ver s (z.main.scalar c)) _ :=
    (z.vf.slot_spec_iff ..).mpr (z.main.slot_spec_ver hs hp 0 0 v v cheap (co.flies s p _))
  have high:z.main.G.Mod z.vf.roof.bar:=z.main.on_r.2.mono (z.main.on_h.2.trans z.main.on_G.2.1).le
  have m:=B35.down high hr rs
  refine le_trans (leak_refund sg cg U U (B35.nonneg m hr) (B35.res m high rs) ?_)
    (add_le_add (b.refund_le b g U U pay) le_rfl)
  refine (shadow_image z.main hs hp v hu e co ha f eq _).trans (sup_le_sup_left ?_ _)
  refine z.main.powY_range_le hs hp v m (B35.seq depth (B35.le (sub_le_sub_left ?_ _)))
  exact mul_le_of_le_one_right (mul_nonneg s.t_pos.le p.log_pos.le) (by unfold Mode.flag;split <;> simp)
open NSA.Pin21
private theorem has_stamp (z:Archive) :
    ∃ p:HPrime,z.main.Has p ∧ ¬ z.k.Ram p ∧ p ∈ z.vf.roof.pays ∧
      (Grow (2) (p.num) (1)) ∧ ∀ e,Shadow z p e:=by
  obtain ⟨p,hp,q⟩:=postmark z
  have h:z.main.Has (std p):=Camp.main.standard_mem _
  refine ⟨_,h,?_,(z.vf.pays_iff _).mpr ⟨h,fun r =>r.not_small (Archive.numStd p)⟩,
    Archive.numStd p,q⟩
  intro hr
  apply hp.not_ge
  have s:∀ q:HPrime,z.k.Ram q→q.num ≤ std (z.E.C:ℝ):=by
    intro q hq
    have t:=z.staff.ram q hq
    revert t
    refine (Pin21.ask (Pin21.ad Pin21.start q) _).use ?_
    rintro ⟨_,u⟩ hu
    exact_mod_cast z.E.bad_le u hu
  have n:=s _ hr
  have d:HPrime.num (std p)=std (p.val:ℝ):=by
    refine (Pin21.ask Pin21.start _).use ?_
    rintro _; rfl
  rw [d,std_le] at n
  exact_mod_cast n
variable [SQ.Passage]

private lemma crush63 {G:Scale} (u:pin≤G) {x y t:G.R}
    (hx:0≤x) (hy:pin.Tiny y.val) (ht:gS.Mod t.val)
    (pay:G.res (Q 1500000)*x ≤ t+G.res (Q 1500000)*y):gS.Tiny x.val:=by
  have a:pin.Mod (Q 1500000):=N36.mq (by decide:1500000≤30000000)
  have b:=B35.resMod u a
  have p:=Scale.R.val_le.mpr (B35.nonneg (a.mono u) (Q_pos _).le)
  have l:=Scale.R.val_le.mpr hx
  rw [Scale.R.val_zero] at p l
  have e:=Scale.R.val_le.mpr pay
  rw [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_mul] at e
  have gp:=gS_brisk.le.trans brisk_pin.le
  have v:gS.Tiny ((G.res (Q 1500000)).val*y.val):=by
    rw [mul_comm]
    exact Scale.Tiny.mono (hy.mul_mod b) gp
  have c:=B35.down (ht.add v.mod) (mul_nonneg p l) e
  intro h
  have j:=Grow.mul (Grow.refl (g:=gS.v) (G.res (Q 1500000)).val) h
  rw [mul_one] at j
  have m:=B35.approx (g:=gS) (Scale.Tiny.mono (Scale.res_approx (a.mono u)) (gp.trans u)) (j.trans c)
  exact Q_gap (by decide:1000000<1500000) (Grow.change m (QS_cmp 1000000).1)
set_option maxHeartbeats 1100000 in
theorem sticks {o:Output z} (d:Dawn o) (hs:s.Good gS) (t) :
    (HX.LeAt (NSA.Scale.eye (gS) _) ((z.main.br s (sign z)).image ((o.Y s).cut t)) ((o.Y s).cut t)):=by
  obtain ⟨p,hp,hu,pay,small,q⟩:=has_stamp z
  let e:=z.main.step p (Q 2000000)
  obtain ⟨c,hc,cs,f,A,ha,eq⟩:=q e
  have distance:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.v) (z.main.fare p e) (Q 2000000)) :=
    z.main.step_approx hp (Q_pos _).le
  have gp:=gS_brisk.le.trans brisk_pin.le
  have pu:pin≤z.main.u:=(pin_f z).trans (f_u z)
  have pd:=pu.trans z.main.gaps_d.1.le
  have pg:=pu.trans z.main.ug35
  have cost:pin.Mod (z.main.price (z.main.scalar c)):=by
    have m:pin.Mod (z.main.fare p e):=B35.approx (Scale.Tiny.mono distance pg)
      (N36.mq (by decide:2000000≤30000000))
    have i:=N36.inv ((Cash.L.HRules.hnatGap z.main.n).resolve_left z.main.on_n.1.ne') pin.mod_one
    refine B35.down (m.add ((pin.mod_std (|(z.E.rad:ℝ)|+1)).mul i))
      (z.main.price_nonneg _) ((z.main.price_scalar hc).trans ?_)
    have k:=div_le_div_of_nonneg_right cs z.main.on_n.1.le
    rw [add_div] at k
    unfold Params.fare
    rw [hintCast_hnatCast,one_div,← div_eq_mul_inv]
    exact k
  have m:pin.Mod (Q 1500000):=N36.mq (by decide:1500000≤30000000)
  have upper:Q 1500000 ≤ z.vf.roof.bar:=
    (B35.far (m.mono pd) z.main.gaps_d.2 z.main.gaps.2.2.1).le
  have level:Q 1500000 * s.b + s.t*p.log ≤ Q 2000000:=by
    have ml:gS.Mod p.log:=B35.down (B35.unif small _) p.log_pos.le p.log_bounds.2
    have mi:=QS_strictMono.monotone (by decide:1000000≤1500000)
    have t: (QS 1500000).Mod (Q 1500000 * s.b + s.t*p.log):=
      ((N36.mq le_rfl).mul ((Slot.mb36 hs.1).mono mi)).add ((hs.1.2.2.mul ml).mono mi)
    exact (K36.cap (Grow.change t (QS_cmp 1500000).1)
      (Q_gap (by decide:1500000<2000000)) (Q_pos _)).le
  have P:=harvest (z.main.live (Slot.later35 hs.1 (gp.trans pu))) hp hu pay e c hc (cost.mono pd)
    f A ha eq (r:=Q 1500000) (Q_pos _).le upper
    (B35.le (le_sub_iff_add_le.mpr (level.trans (z.main.fare_step p _).1)))
    ((o.Y s).cut t)
  have tiny:=((d.stable (s:=s) (Slot.good37 hs gp) t).scalar c cost).tiny
  rw [Sub.leAt_eye]
  exact crush63 pg (Sub.leak_nonneg _ _) tiny (rebate_mod d hs t) P
end Sign
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.Collision.Dye.Adhere
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
open NSA.Pin21 in
theorem cancel_double
    {z:Station} {s} (hs:z.Live s) {U:(z.X s).Sub}
    {r} {x:(z.X s).El r} (h:((U).contains (x+x))):((U).contains (x)):=by
  let f:=Hom.id (z.X s) + Hom.id _
  have one:z.Cheap 1:=B35.down z.d.mod_zero (z.price_nonneg _)
    ((z.price_le z.ok_one).trans_eq z.ht_one)
  have inj:f.Injective:=by
    have two:z.scalar (1+1) = 1+1:=by rw [z.scalar_add,z.scalar_one]
    have a:=z.ver_scalar_bijective hs (b:=1+1) (by rw [two]; exact one.add one)
      (by
        refine (Pin21.ask (Pin21.ad Pin21.start z.k) _).use ?_
        rintro ⟨_,k⟩
        norm_num)
    rw [two,z.ver_add hs one one,z.ver_one hs] at a
    exact a.1
  have e:f.image U = U:=Sub.eq_of_le_of_dim_ge
    (Hom.image_le_iff.mpr (fun _ h =>by simpa [f] using U.add_mem h h))
    (inj.dim_image _).ge
  apply inj.apply_mem_image.mp
  rw [e]; simpa [f]
namespace Dye
open Igneous VF
variable {z:Archive} {P:z.main.mat}
theorem Ok.vertCheap (hp:Ok z P):z.main.Cheap P:=by
  exact B35.down z.main.d.mod_zero (z.main.price_nonneg _) ((z.main.price_le hp.ok).trans_eq hp.ht)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private theorem split (z:Archive) (P) :
    dye z P + dye z P =
      (1 + Sign.sign z) + (1 + -Sign.sign z) * z.main.vert P:=by
  unfold Sign.sign
  refine (Pin25.ask ((Pin25.ask
    (Pin25.ad (Pin25.ad (Pin25.ad Pin25.sx (job z.E)) z.main.L) P) _).keep z.main.finite.out) _).use ?_
  rintro ⟨⟨⟨⟨_,j⟩,L⟩,P⟩,f⟩
  letI:=Classical.typeDecidableEq L
  letI:=Fintype.ofFinite L
  funext σ
  simp
  split <;> simp [add_mul]
variable [PlaceAPI] [SQ.Passage]
theorem Ok.sticks (hp:Ok z P) {o:Output z} (d:Dawn o)
    {s:Slot} (hs:s.Good gS) (t)
    (h:(HX.LeAt (NSA.Scale.eye (gS) _) ((z.main.ver s P).image ((o.Y s).cut t)) ((o.Y s).cut t))) :
    (HX.LeAt (NSA.Scale.eye (gS) _) ((z.main.br s (dye z P)).image ((o.Y s).cut t)) ((o.Y s).cut t)):=by
  have live:z.main.Live s:=z.main.live (Slot.later35 hs.1 (QS_strictMono.monotone (by decide:1000000≤200000000)))
  have a:z.main.CheapB 1:=by
    have h:Ok z 1:=⟨z.main.ok_one,z.main.ht_one⟩
    simpa only [one] using h.cheap
  have b:=(Sign.ok z).cheap
  have c:z.main.CheapB (z.main.vert P):=by simpa using hp.vertCheap
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
  have st:=Sign.sticks d hs t
  apply cancel_double live
  rw [← Hom.add_apply,← z.main.br_add live hp.cheap hp.cheap,split,
    z.main.br_add live (a.add b) ((a.add b.neg).mul c),
    z.main.br_mul live (a.add b.neg) c,
    z.main.br_add live a b,z.main.br_add live a b.neg,z.main.br_neg live b,z.main.br_one live]
  simp only [Hom.add_apply,Hom.comp_apply,Hom.id_apply,Hom.neg_apply]
  have yp:=h ((z.main.ver ..).mem_image_of_mem hy)
  exact Sub.add_mem _ (Sub.add_mem _ hy (st ((z.main.br ..).mem_image_of_mem hy)))
    (Sub.add_mem _ yp (Sub.neg_mem _ (st ((z.main.br ..).mem_image_of_mem yp))))
end Dye
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Toll.Still
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
variable {z:Station} {s:Slot}
namespace Square.Station
structure Unruffled (z:Station) (s:Slot) (F:(z.X s).Flag):Prop where
  rad (t):F.Via (z.rad s t) F
  scalar (c):z.Cheap (z.scalar c) → F.Via (z.ver s (z.scalar c)) F
variable {F B:(z.X s).Flag}
namespace Unruffled
variable (h:z.Unruffled s F)
include h
lemma settled:z.Settled s z.u F where
  pieced t:=Flag.SoftVia.of_via (h.rad t)
  scalar c hc:=Flag.SoftVia.of_via (h.scalar c (Scale.Mod.mono hc z.gaps_d.1.le))
lemma plus (k:z.Unruffled s B):z.Unruffled s (F+B) where
  rad t:=(h.rad t).plus (k.rad t)
  scalar c hc:=(h.scalar c hc).plus (k.scalar c hc)
lemma scale (a ma):z.Unruffled s (F.scale a ma) where
  rad t:=(h.rad t).resize a ma
  scalar c hc:=(h.scalar c hc).resize a ma
lemma move (hs:z.Live s) {A} (a:z.CheapB A)
    (u:(z.X s).Aut) (e:u.hom = z.br s A) :
    z.Unruffled s (u.move F):=by
  have g {f} (l:f.comp (z.br s A) = (z.br s A).comp f) (k:F.Via f F) :
      (u.move F).Via f (u.move F):=by
    intro x
    rw [Iso.cut_move]
    rw [e,← Hom.image_comp,l,Hom.image_comp]
    exact Hom.image_mono _ (k x)
  exact ⟨fun t =>g (z.rad_br hs a t) (h.rad t),
    fun c hc =>g (z.br_scalar_comm hs hc a).symm (h.scalar c hc)⟩
end Unruffled
lemma rampX_unruffled (z:Station) (hs:z.Live s) :
    z.Unruffled s (z.rampX s) :=
  ⟨z.rampX_rad hs,fun _ =>z.rampX_ver hs⟩
end Square.Station
namespace Pas.Hawser
variable {S:NSA.Obj.{0}} [HIdx S] (w:Hawser z S)
lemma striped_unruffled (hs:z.Live s)
    {F:(z.X s).Flag} {f} (h:(w.cold s).Striped f F) :
    z.Unruffled s F:=by
  have g {m:(z.X s).End}
      (k: ∀ A,z.Cheap A → m.comp (z.ver s A) = (z.ver s A).comp m) :
      F.Via m F:=by
    intro x
    rw [h x]
    let c:=patch f x
    change m.image (z.ver s (w.map (zMask c))).range ≤ (z.ver s (w.map (zMask c))).range
    unfold Hom.range
    rw [← Hom.image_comp,k _ (w.cheap ((w.cold_covers hs).ok_mask c)),Hom.image_comp]
    exact Hom.image_mono _ le_top
  exact ⟨fun t =>g (fun _ a =>z.rad_ver hs a t),
    fun _ hc =>g (fun _ a =>(z.ver_scalar_comm hs hc a).symm)⟩
end Pas.Hawser
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Toll.Token
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
namespace SQ.Fixture
variable {z:Station} (k:Fixture z)
def debit (s:Slot) (r:(NSA.fixed ℝ)):(NSA.fixed ℝ) :=
  39*k.tax s + 32*r*s.nu
def toll (s:Slot) (r:(NSA.fixed ℝ)):(NSA.fixed ℝ) :=
  k.debit s r / s.mu
structure Voucher (s:Slot) (F:(z.X s).Flag) (r:(NSA.fixed ℝ)):Prop where
  nonneg:0 ≤ r
  box:F.box 2
  unruffled:z.Unruffled s F
  price:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (-(k.debit s r)) ((k.bank s).dg F)
variable {s:Slot}
private lemma tax63 (s:Slot):0≤k.tax s:=
  mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le
private lemma lower63 (s:Slot):-(k.debit s 0) ≤ -(7*k.tax s):=by
  unfold debit
  linarith only [k.tax63 s]
set_option maxHeartbeats 950000 in
private lemma divide63 {g:Scale} (gs:g≤z.G) (hs:s.Good g) {x:z.G.R} {c:Hy ℝ}
    (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g.v |x.val| c):
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g.v |(-x/z.G.res s.mu).val| (c/s.mu):=by
  have iv:g.Mod s.mu⁻¹:=by rw [Slot.mu,mul_inv];exact hs.2.1.mul hs.2.2
  have im:=iv.mono gs
  have m:=(Slot.mu35 hs.1).mono gs
  have n:¬z.G.Tiny s.mu:=by
    intro e
    have t:=e.mul_mod im
    rw [mul_inv_cancel₀ s.mu_pos.ne'] at t
    exact t (Grow.refl _)
  have d:z.G.Mod (-x.val/s.mu):=by
    rw [div_eq_mul_inv]
    exact x.mod.neg.mul im
  have w:=Scale.res_approx d
  rw [Scale.res_div x.mod.neg m n,Scale.res_neg,Scale.res_val] at w
  refine B35.seq (B35.right gs (AlmostEq.abs w)) ?_
  rw [abs_div,abs_neg,abs_of_pos s.mu_pos,div_eq_mul_inv,div_eq_mul_inv]
  exact AlmostLE.mul_right_nonneg h (inv_pos.mpr s.mu_pos).le iv
lemma voucher_rampX (hs:s.Mod z.u):k.Voucher s (z.rampX s) 0 where
  nonneg:=le_rfl
  box:=(z.rampX_box s).mono (by norm_num)
  unruffled:=z.rampX_unruffled (z.live hs)
  price:=B35.seq (B35.le (k.lower63 s)) (k.rampX_lower hs)
open Pas in
lemma voucher_striped (hs:s.Mod z.u)
    {S:NSA.Obj.{0}} [HIdx S] (w:Hawser z S)
    {F:(z.X s).Flag} (hf:F.box 1)
    {f} (h:(w.cold s).Striped f F) :
    k.Voucher s F 0 where
  nonneg:=le_rfl
  box:=hf.mono (by norm_num)
  unruffled:=w.striped_unruffled (z.live hs) h
  price:=B35.seq (B35.le (k.lower63 s)) (k.striped_lower w hs hf h)
namespace Voucher
variable {k} {F:(z.X s).Flag} {r:(NSA.fixed ℝ)} (v:k.Voucher s F r)
include v
lemma bound (hs:s.Mod z.u) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (|((k.bank s).dg F:(NSA.fixed ℝ))|) (k.debit s r):=by
  have p:=v.price
  have q:=k.bank_upper hs v.box
  rcases le_total 0 ((k.bank s).dg F).val with e|e
  · rw [abs_of_nonneg e]
    apply B35.seq q
    apply B35.le
    unfold debit
    linarith only [k.tax63 s,mul_nonneg v.nonneg s.nu_pos.le]
  · rw [abs_of_nonpos e]
    exact B35.move p (by linarith only)
lemma ticket (hs:s.Good z.u) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (|((k.bank s).height F:(NSA.fixed ℝ))|) (k.toll s r):=by
  rw [height,z.volumeUnit_X hs]
  exact divide63 z.ug35 hs (v.bound hs.1)
end Voucher
end SQ.Fixture
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Toll.Ticket
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
namespace SQ.Setup
variable [Passage] [PassagePlus]
variable {z:Station} (k:Setup z)
variable {s:Slot} (hs:s.Good k.f)
variable {F:(z.X s).Flag} {r:(NSA.fixed ℝ)} (v:k.Voucher s F r) (mr:k.f.Mod r)
include hs v mr
set_option maxHeartbeats 850000 in
lemma charged :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (k.f.v) ((k.body s 0).dg F) ((k.bank s).dg F):=by
  have m:k.f.Mod ((k.bank s).dg F):=by
    have a:k.f.Mod (k.debit s r):=by
      unfold Fixture.debit
      have b:k.f.Mod 39:=by simpa using k.f.mod_std 39
      have c:k.f.Mod 32:=by simpa using k.f.mod_std 32
      exact (b.mul (k.modTax35 hs.1)).add ((c.mul mr).mul (Slot.nu35 hs.1))
    have l:=B35.weaken k.fu37 (v.bound (Slot.later35 hs.1 k.fu37))
    have m:=B35.afford (r:=k.f) le_rfl (B35.le (abs_nonneg _)) l le_rfl a
    exact Grow.trans (Grow.of_abs_le (abs_abs _).ge) m
  exact k.dg_strong hs k.f.mod_zero (v.box.fits (B35.twoMod k.f)) k.gaps_Ω.2.2.2.2 z.ug35
    v.unruffled.settled m
lemma ticket :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (k.f.v) (|((k.body s 0).height F:(NSA.fixed ℝ))|) (k.toll s r):=by
  have g:=Slot.good37 hs k.fu37
  have a:=B35.weaken k.fu37 (v.bound g.1)
  have h:=AlmostEq.abs (k.charged hs v mr)
  rw [Square.Curve.Bundle.height,z.volumeUnit_X g]
  exact Fixture.divide63 (k.fu37.trans z.ug35) hs (B35.seq (B35.left le_rfl h) a)
end SQ.Setup
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Ink.Stock
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
namespace Ink
variable [PlaceAPI]
structure Floats (z:Archive) (s:Slot) (X:(z.main.X s).Flag):Prop extends Still z s X where
  approx (e:z.main.G.R):0 < e → Grow (2) (1) (e) →
    ∃ X' lo hi,Back z s X' lo hi ∧ X.nd₁ X' ≤ e
structure Paid (z:Archive) (s:Slot) (H:(z.main.X s).Flag):Prop where
  cheap:(z.fixture.bank s).Cheap (flood z s) H
  travels:Travels z s false H H
set_option synthInstance.maxSize 2048 in
structure Toll (z:Archive) (s:Slot) (H:((HX.Obj.prod (z.main.X s) (z.main.X s))).Flag):Prop where
  within:H.Within 0 1
  cheap:(Square.Curve.Bundle.prod (z.fixture.bank s) (z.fixture.bank s)).Cheap (flood z s) H
  steady: ∀ f,Test z s false f → H.leak (f.prod f) H = 0
def Vertical (z:Archive) (s:Slot) (u:(z.main.X s).Aut) :=
  ∀ f,Test z s false f → f.comp u.hom = u.hom.comp f
variable {X X' Y Y' H:(z.main.X s).Flag}
  {Z:((HX.Obj.prod (z.main.X s) (z.main.X s))).Flag} {b:Bool}
  {u:(z.main.X s).Aut}
open Exchange
section
omit [PlaceAPI]
set_option maxHeartbeats 620000 in
private lemma sum63 {g G:Scale} {x a b:G.R}
    (p:0≤x) (h:x≤a+b) (u:g.Tiny a.val) (v:g.Tiny b.val) : g.Tiny x.val:=by
  have e:=Scale.R.val_le.mpr h
  rw [Scale.R.val_add] at e
  have k:=Scale.R.val_le.mpr p
  rw [Scale.R.val_zero] at k
  exact Grow.trans_much (K36.rise k e) (Scale.Tiny.add u v)
private lemma half63 {G:Scale} {e:G.R} (h:Grow 2 1 e) : Grow 2 1 (e/2):=by
  have t:=Grow.refl (g:=(2:G.R)) (e/2)
  exact h.trans (by simpa only [add_halves] using t.add t)
lemma Travels.add (a:Travels z s b X Y) (d:Travels z s b X' Y') :
    Travels z s b (X+X') (Y+Y'):=by
  intro f h
  exact sum63 (Flag.leak_nonneg ..) (X.leak_add_add f Y X' Y') (a f h) (d f h)
lemma Travels.move (a:Travels z s b X Y) (v:Vertical z s u) :
    Travels z s b (u.move X) (u.move Y):=by
  intro f h
  rw [Flag.leak_move_square _ _ _ _ _ (v _ h.full)]
  exact a f h
lemma Still.move (a:Still z s X) (v:Vertical z s u):Still z s (u.move X) :=
  ⟨a.fits.map u.cutMap,a.travels.move v⟩
lemma Still.add (a:Still z s X) (d:Still z s Y):Still z s (X+Y) :=
  ⟨a.fits.add d.fits,a.travels.add d.travels⟩
end
lemma Paid.still (a:Paid z s H):Still z s H :=
  ⟨a.cheap.fits pin,a.travels⟩
lemma Paid.scale (a:Paid z s H) {c} (f:Grow (2) (c) ((1:(NSA.fixed ℝ)))) :
    Paid z s (H.scale c (B35.unif f _)) where
  cheap:=a.cheap.scale f
  travels g h:=by
    rw [Flag.leak_scale,Scale.R.val_mul,Scale.R.val_max,Scale.R.val_zero,mul_comm]
    exact Scale.Tiny.mul_mod (a.travels g h) ((B35.resMod (pin_G z) (B35.unif f _)).max pin.mod_zero)
lemma Travels.exchange (a:Travels z s b X X') (d:Travels z s b Y Y')
    (t:Toll z s Z) (k m):Travels z s b (snd X Y Z k m) (snd X' Y' Z k m):=by
  intro f h
  exact sum63 (Flag.leak_nonneg ..) (leak_snd f f X X' Y Y' Z (m:=m) (t.steady f h.full)) (a f h) (d f h)
lemma Still.exchange (a:Still z s X) (d:Still z s Y)
    (t:Toll z s Z) {k:(NSA.fixed ℝ)} (p:0 ≤ k) (f:Grow (2) (k) (1)) :
    Still z s (snd X Y Z k (B35.unif f _)) where
  fits:=(radius X Y (mk:=B35.unif f _) p t.within).2.fits d.fits (B35.unif f _)
  travels:=a.travels.exchange d.travels t _ _
namespace Back
variable {x x' y y':(z.main.X s).Flag}
lemma move (a:Back z s X x x') (v:Vertical z s u)
    (p:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((z.fixture.bank s).pole (z.fixture.bank s) u.hom) (flood z s)) :
    Back z s (u.move X) (u.move x) (u.move x') where
  toStill:=a.toStill.move v
  lower:=a.lower.move v
  upper:=a.upper.move v
  close:=by rw [Iso.d₁_move]; exact a.close
  calm:=a.calm.move u a.calm.vol p
set_option maxHeartbeats 620000 in
lemma add (a:Back z s X x x') (p:Paid z s H) :
    Back z s (X+H) (x+H) (x'+H) where
  toStill:=a.toStill.add p.still
  lower:=a.lower.add p.travels.short
  upper:=a.upper.add p.travels.short
  close:=by
    have w:=x.d₁_add_add X H H
    rw [H.d₁_self,add_zero] at w
    have k:=Scale.R.val_le.mpr ((x+H).d₁_nonneg (X+H))
    rw [Scale.R.val_zero] at k
    exact Grow.trans_much (K36.rise k (Scale.R.val_le.mpr w)) a.close
  calm:=a.calm.add p.cheap
lemma exchange (a:Back z s X x x') (d:Back z s Y y y')
    (t:Toll z s Z) {k:(NSA.fixed ℝ)} (p:0 ≤ k) (f:Grow (2) (k) (1)) :
    Back z s (snd X Y Z k (B35.unif f _)) (snd x y Z k (B35.unif f _)) (snd x' y' Z k (B35.unif f _)) where
  toStill:=a.toStill.exchange d.toStill t p f
  lower:=a.lower.exchange d.lower t _ _
  upper:=a.upper.exchange d.upper t _ _
  close:=by
    exact sum63 (Flag.d₁_nonneg ..) (d₁_snd x X y Y Z (m:=B35.unif f _) p) a.close d.close
  calm:=(a.calm.exchange d.calm t.within t.cheap p f).2
lemma floats (a:Back z s X x x'):Floats z s X :=
  ⟨a.toStill,fun e p _ =>⟨_,_,_,a,by simpa [Flag.nd₁] using p.le⟩⟩
end Back
namespace Floats
lemma of_approx (a:Still z s X)
    (h: ∀ e:z.main.G.R,0 < e → Grow (2) (1) (e) → ∃ Y,Floats z s Y ∧ X.nd₁ Y ≤ e) :
    Floats z s X where
  toStill:=a
  approx e p m:=by
    obtain ⟨Y,y,d⟩:=h (e/2) (half_pos p) (half63 m)
    obtain ⟨B,_,_,b,f⟩:=y.approx (e/2) (half_pos p) (half63 m)
    refine ⟨_,_,_,b,?_⟩
    exact (X.nd₁_triangle Y B).trans ((add_le_add d f).trans_eq (add_halves _))
lemma move (a:Floats z s X) (v:Vertical z s u)
    (p:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((z.fixture.bank s).pole (z.fixture.bank s) u.hom) (flood z s)) :
    Floats z s (u.move X) where
  toStill:=a.toStill.move v
  approx e pos m:=by
    obtain ⟨_,_,_,b,d⟩:=a.approx e pos m
    exact ⟨_,_,_,b.move v p,by simpa [Flag.nd₁_eq] using d⟩
lemma add (a:Floats z s X) (p:Paid z s H) :
    Floats z s (X+H) where
  toStill:=a.toStill.add p.still
  approx e pos m:=by
    obtain ⟨B,_,_,b,d⟩:=a.approx e pos m
    refine ⟨_,_,_,b.add p,le_trans ?_ d⟩
    rw [Flag.nd₁_eq,Flag.nd₁_eq]
    exact div_le_div_of_nonneg_right (by simpa using X.d₁_add_add B H H)
      (z.main.X s).volumeUnit_pos.le
lemma exchange (a:Floats z s X) (j:Floats z s Y)
    (t:Toll z s Z) {k:(NSA.fixed ℝ)} (p:0 ≤ k) (f:Grow (2) (k) (1)) :
    Floats z s (snd X Y Z k (B35.unif f _)) where
  toStill:=a.toStill.exchange j.toStill t p f
  approx e pos m:=by
    obtain ⟨B,_,_,b,d⟩:=a.approx (e/2) (half_pos pos) (half63 m)
    obtain ⟨C,_,_,c,g⟩:=j.approx (e/2) (half_pos pos) (half63 m)
    refine ⟨_,_,_,b.exchange c t p f,?_⟩
    apply le_trans _ (show X.nd₁ B + Y.nd₁ C ≤ e from (add_le_add d g).trans_eq (add_halves _))
    rw [Flag.nd₁_eq,Flag.nd₁_eq,Flag.nd₁_eq,←add_div]
    exact div_le_div_of_nonneg_right (d₁_snd _ _ _ _ _ p) (z.main.X s).volumeUnit_pos.le
end Floats
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Ink.Lantern
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive} {s:Slot}
variable [PlaceAPI]
namespace Ink
variable (F:Cab z) (r:Ready s) {p:HParam} (hp:NS p)
omit [PlaceAPI] in
private lemma Ready.mod63 (u:Ready s) (z:Archive):s.Mod z.main.u:=
  Slot.later35 u.1.1 (QS_strictMono.monotone (by decide:200000≤200000000))
include r
omit [PlaceAPI] in
lemma Test.rep {b f} (t:Test z s b f) :
    ∃ (p:HPrime) (i:(NSA.fixed ℕ)),pin.Mod (z.main.fare p i) ∧
      (b = true → z.main.fare p i ≤ s.mu) ∧
      f = z.main.ver s (z.main.powMat p i):=by
  rcases t with e | e
  · refine ⟨z.main.q,0,?_⟩
    rw [show ((0:(NSA.fixed ℕ)):(NSA.fixed ℤ)) = 0 by simp -failIfUnchanged only [std_inj,std_le,std_lt]; simp,z.main.powMat_zero,z.main.ver_one (z.main.live (r.mod63 z))]
    rw [z.main.fare_zero_exp]
    exact ⟨pin.mod_zero,fun _ =>s.mu_pos.le,e⟩
  · exact e
omit r [PlaceAPI] in
private lemma sumSm63 {a b c:Hy ℝ}
 (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 a c)
 (k:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 b c):
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (a+b) c:=by
 intro w
 rcases le_total |a| |b| with e|e
 · exact k (w.trans ((Grow.of_abs_le e).add (Grow.refl _)))
 · exact h (w.trans ((Grow.refl _).add (Grow.of_abs_le e)))
omit r [PlaceAPI] in
private lemma growInv63 {g:Scale} {x:Hy ℝ} (p:0<x) (m:g.Mod x⁻¹):Grow g.v 1 x:=by
 have h:=Grow.mul m (Grow.refl (g:=g.v) x)
 rwa [inv_mul_cancel₀ p.ne',one_mul] at h
omit r [PlaceAPI] in
private lemma source63 : 1≤packetLog:=by
 exact (K36.cap (Grow.refl _) (logQ_large 10000003).2.1 (logQ_large _).1).le
omit r [PlaceAPI] in
private lemma root63 : 1≤hsqrt packetLog:=by
 have e:=Z37.ss (zero_le_one.trans source63)
 exact le_of_pow_le_pow_left₀ (by decide:2≠0) (trop_hsqrt _).1 (by rw [one_pow,e]; exact source63)
omit r [PlaceAPI] in
private lemma rootMod63 (z:Archive):z.main.u.Mod (hsqrt packetLog):=by
 have u:z.main.u.Mod packetLog:=(N36.logM 10000003).mono
   (QS_strictMono.monotone (by decide:0≤200000000))
 exact B35.down u (trop_hsqrt _).1
  (by nlinarith only [Z37.ss (zero_le_one.trans source63),root63])
omit [PlaceAPI] in
private lemma Ready.low63 (z:Archive):Grow z.main.u.v 1 (s.mu*hsqrt packetLog):=by
 have m:z.main.u.Mod s.mu⁻¹:=by
  rw [Slot.mu,mul_inv]
  exact (r.1.2.1.mul r.1.2.2).mono (QS_strictMono.monotone (by decide:200000≤200000000))
 exact (growInv63 s.mu_pos m).trans (K36.rise s.mu_pos.le (le_mul_of_one_le_right s.mu_pos.le root63))
omit [PlaceAPI] in
private lemma Ready.high63 (z:Archive):z.main.u.Mod (s.mu*hsqrt packetLog):=
 (Slot.mu35 (r.mod63 z)).mul (rootMod63 z)
omit [PlaceAPI] in
private lemma Ready.small63:
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 s.self (s.mu*hsqrt packetLog):=by
 intro h
 have a:=Grow.mul h (Grow.refl (g:=(2:Hy ℝ)) s.mu⁻¹)
 rw [mul_right_comm,mul_inv_cancel₀ s.mu_pos.ne',one_mul,← div_eq_mul_inv] at a
 have b:=(Grow.pow a 10).trans r.2.2
 have l:0<packetLog:=(logQ_large _).1
 rw [show hsqrt packetLog^10 = packetLog^5 by
   rw [show 10=2*5 by decide,pow_mul,Z37.ss l.le]] at b
 have c:=b.mul (Grow.refl (g:=(2:Hy ℝ)) packetLog⁻¹)
 rw [show packetLog^5=packetLog^4*packetLog by ring,mul_assoc,mul_inv_cancel₀ l.ne',mul_one] at c
 exact (logQ_large 10000003).2.1 ((K36.rise l.le (by
    simpa using pow_le_pow_right₀ source63 (by decide:1≤(4:ℕ)))).trans c)

open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → Sm63, AlmostLE → Le63
omit r [PlaceAPI] in
private lemma pull63 {g:Scale} {x y:Hy ℝ} (u:Grow g.v 1 x) (d:g.Tiny (x-y)) (px:0<x):
 0<y ∧ Grow 2 x y:=by
 have h:x≤y+y:=by
  by_contra! k
  have a:0≤x-y:=by linarith only[k,px]
  exact d (u.trans ((K36.rise px.le (by linarith only[k])).trans
    ((Grow.refl (x-y)).add (Grow.refl (x-y)))))
 have p:0<y:=by linarith only[h,px]
 exact ⟨p,(K36.rise px.le h).trans ((Grow.refl y).add (Grow.refl y))⟩
omit [PlaceAPI] in
private lemma Ready.pull63 (z:Archive):
 0<(flood z s).val ∧ Grow 2 (s.mu*hsqrt packetLog) (flood z s).val:=
 Ink.pull63 (r.low63 z)
    (Scale.Tiny.mono (G:=z.main.G) (Scale.res_approx ((r.high63 z).mono z.main.ug35)) z.main.ug35)
    (mul_pos s.mu_pos (zero_lt_one.trans_le root63))
omit [PlaceAPI] in
private lemma Ready.lower63 (z:Archive):Grow z.main.u.v 1 (flood z s).val:=
 (r.low63 z).trans (Grow.weaken (r.pull63 z).2)
omit [PlaceAPI] in
private lemma Ready.fee63 (z:Archive):Sm63 2 s.self (flood z s).val:=
 fun h=>r.small63 ((r.pull63 z).2.trans h)
omit r [PlaceAPI] in
private lemma upper63 {g:Scale} {x a b:Hy ℝ} (m:Grow g.v 1 b) (h:Sm63 2 a b)
 (q:Le63 g.v x a):Sm63 2 (max x 0) b:=by
 have w:Sm63 2 (max (x-a) 0) b:=fun v=>q (m.trans v.weaken)
 refine Grow.trans_much (K36.rise (le_max_right ..) ?_) (sumSm63 w
   (Grow.trans_much (Grow.of_abs_le ((abs_abs a).le)) h))
 exact max_le (by linarith only[le_max_left (x-a) 0,le_abs_self a])
   (add_nonneg (le_max_right ..) (abs_nonneg a))
omit [PlaceAPI] in
private lemma Ready.both63 (z:Archive) {x:z.main.G.R} {a:Hy ℝ}
 (h:Grow 2 a s.self) (l:Le63 z.main.u.v (-a) x.val) (u:Le63 z.main.u.v x.val a):
 Sm63 2 x (flood z s):=by
 have s1:=Grow.trans_much h (r.fee63 z)
 have t:=upper63 (r.lower63 z) s1 u
 have y:=upper63 (r.lower63 z) s1 (show Le63 z.main.u.v (-x.val) a from B35.move l (by apply le_of_eq; abel))
 intro d
 rw [RTrop.grow,Scale.R.val_ofNat] at d
 exact sumSm63 t y (d.trans (Grow.of_abs_le (by
   rw [abs_of_nonneg (add_nonneg (le_max_right x.val 0) (le_max_right (-x.val) 0))]
   exact abs_le.mpr ⟨by linarith only[le_max_left (-x.val) 0,le_max_right x.val 0],
     le_add_of_le_of_nonneg (le_max_left ..) (le_max_right ..)⟩)))
lemma Ready.vol (z:Archive):Sm63 2 (z.fixture.bank s).vol (flood z s):=by
 exact r.both63 z (B35.mulBound z.fixture.K_bounds.2 s.self)
   (z.fixture.vol_lower (r.mod63 z)) (z.fixture.vol_upper (r.mod63 z))

omit [PlaceAPI] in
private lemma Ready.twice63 (z:Archive):z.main.u.Mod (2*s.mu):=
 (B35.twoMod _).mul (Slot.mu35 (r.mod63 z))
omit r [PlaceAPI] in
private lemma base63 (z:Archive) (s:Slot):
 z.main.K0*s.self+s.mu*s.nu≤z.main.tax s ∧ 0≤z.main.K0*s.self ∧ 0 ≤ s.mu*s.nu :=
 ⟨z.main.tax_covers s,mul_nonneg (zero_le_one.trans z.main.bound_K0.1) s.self_pos.le,
  mul_nonneg s.mu_pos.le s.nu_pos.le⟩
omit [PlaceAPI] in
set_option maxHeartbeats 650000 in
private lemma dryCanon (z:Archive) :
    Sm63 2 (z.main.slot s (2*s.mu) .canon).vol (flood z s):=by
  have h:=z.main.live (r.mod63 z)
  obtain ⟨sn,k,l⟩:=base63 z s
  have a:=z.main.slot_vol_canon h (r.twice63 z)
  have b:=B35.weaken z.main.ur35 (z.main.intercept_lower h)
  have m:z.main.G.Mod (z.main.K0*s.self):=(B35.unif z.main.bound_K0.2 _).mul
    ((Slot.self35 (r.mod63 z)).mono z.main.ug35)
  have c:=B35.seq (B35.le (Scale.R.val_le.mpr (z.main.intercept_upper h)))
    (B35.right z.main.ug35 (Scale.res_approx m))
  have g:=z.main.tax_std s
  refine r.both63 z (g.add g) ?_ ?_
  · exact B35.combine b (B35.right le_rfl a) (by linarith only[sn,k,l])
  · exact B35.combine c (B35.left le_rfl a) (by linarith only[sn,k,l])
set_option maxHeartbeats 700000 in
private lemma rebank (X:(z.main.X s).Flag)
    (hx:(z.main.slot s (2*s.mu) .canon).Calm (flood z s) X) :
    (z.fixture.bank s).Calm (flood z s) X:=by
  rw [←Iso.move_refl X]
  refine hx.move _ (r.vol z) ?_
  as_aux_lemma =>
    have h:=z.main.live (r.mod63 z)
    have b:=((z.main.slot_shrink h 0 z.main.worn_canon z.fixture.worn_base
      (z.fixture.under_base s)).bill.comp
      (z.main.slot_price_width h (x:=2*s.mu) (r.twice63 z) z.main.u.mod_zero z.main.worn_canon)).2
    rw [Hom.comp_id] at b
    change Sm63 2 ((z.main.slot s (2*s.mu) .canon).pole (z.fixture.bank s) (Hom.id _)) _
    have n:=(z.main.slot s (2*s.mu) .canon).pole_nonneg (z.fixture.bank s) (Hom.id _)
    change Le63 z.main.u.v ((_:(NSA.fixed ℝ))) (_) at b
    obtain ⟨sn,k,l⟩:=base63 z s
    have g:=z.main.tax_std s
    have d:0≤2*s.mu:=mul_nonneg zero_le_two s.mu_pos.le
    rw [sub_zero,max_eq_right d] at b
    refine r.both63 z (g.add g) ?_ ?_
    · have j:=B35.weaken (z.main.ur35.trans z.main.on_h.2.le) n
      exact B35.move j (by linarith only[sn,k,l])
    · exact B35.move b (by linarith only[sn,k,l])

omit [PlaceAPI] in
private lemma Ready.muInv63:(QS 200000).Mod s.mu⁻¹:=by
  rw [Slot.mu,mul_inv]
  exact r.1.2.1.mul r.1.2.2
omit [PlaceAPI] in
private lemma Ready.wide63:Wide (2*s.mu):=by
  have u:Grow (Q 1000001) (Q 1000001*s.mu⁻¹) 1:=by
    have m:=(r.muInv63.mono (QS_strictMono.monotone (by decide:200000≤1000001)))
    have a:=Grow.change m (QS_cmp 1000001).1
    simpa only[one_mul] using Grow.mul (K36.same (Q 1000001)) a
  have g:Q 1000001*s.mu⁻¹<Q 10000000:=
    K36.cap u (Q_gap (by decide:1000001<10000000)) (Q_pos _)
  have t:pin.Mod s.mu:=(Slot.mu35 r.1.1).mono (QS_strictMono.monotone (by decide:200000≤30000000))
  refine ⟨?_,(B35.twoMod _).mul t⟩
  change (Q 10000000)⁻¹*Q 1000001 ≤ 2*s.mu
  rw [inv_mul_le_iff₀ (Q_pos _)]
  have b:Q 1000001 ≤ Q 10000000*s.mu:=by
    rw [← div_eq_mul_inv] at g
    exact ((div_lt_iff₀ s.mu_pos).mp g).le
  exact b.trans (mul_le_mul_of_nonneg_left (by linarith only[s.mu_pos]) (Q_pos _).le)
omit [PlaceAPI] in
private lemma Ready.short63 (z:Archive):Sm63 2 (2*s.mu) (flood z s).val:=by
  apply Grow.trans_much (B35.mulBound B35.twice s.mu)
  intro bad
  have e:=((r.pull63 z).2.trans bad).mul (Grow.refl (g:=(2:Hy ℝ)) s.mu⁻¹)
  rw [mul_right_comm,mul_inv_cancel₀ s.mu_pos.ne',one_mul] at e
  have q:=K36.pow e 2
  rw [Z37.ss (zero_le_one.trans source63)] at q
  exact (logQ_large 10000003).2.1 q
omit [PlaceAPI] in
private lemma Ready.target63 (z:Archive):
 Sm63 2 (z.main.G.res (2*s.mu)) (flood z s):=by
  have e:=Scale.Tiny.mono (G:=z.main.G) (Scale.res_approx ((r.twice63 z).mono z.main.ug35)) z.main.ug35
  intro h
  rw [RTrop.grow,Scale.R.val_ofNat] at h
  have k:Sm63 2 (-(2*s.mu-(z.main.G.res (2*s.mu)).val)) (flood z s).val:=
    fun m=>e.neg ((r.lower63 z).trans m.weaken)
  apply sumSm63 (r.short63 z) k
  rwa [← sub_eq_add_neg,sub_sub_cancel]

omit r [PlaceAPI] in
private lemma bounded63 {G:Scale} {a:Hy ℝ} (u:Grow 2 a 1):Grow 2 (G.res a) 1:=by
  rw [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
  have c:=Scale.res_approx (B35.unif u G)
  have b:Grow 2 (- (a-(G.res a).val)) 1:=by
    apply Grow.of_abs_le
    rw [abs_neg]
    exact le_of_not_ge (fun k=>c (Grow.of_abs_le k))
  simpa only[← sub_eq_add_neg,sub_sub_cancel] using u.add b
omit r [PlaceAPI] in
private lemma cost63 {G:Scale} {a:Hy ℝ} {x t:G.R} (p:0<t)
 (h:Le63 2 (x/t) (G.res a)) (m:Grow 2 a 1):Grow 2 (max x 0) t:=by
  have k:Grow 2 (G.res a) 1:=bounded63 m
  have l:Grow 2 (max (x/t-G.res a) 0) 1:=Sm63.grow h
  have y:Grow 2 (max (x/t) 0) 1:=by
    refine Grow.trans (Grow.of_abs_le ?_) (l.add ((Grow.of_abs_le (abs_abs (G.res a)).le).trans k))
    rw [abs_of_nonneg (le_max_right _ 0),abs_of_nonneg (add_nonneg (le_max_right ..) (abs_nonneg _))]
    refine max_le ?_ (add_nonneg (le_max_right ..) (abs_nonneg _))
    linarith only [le_max_left (x/t-G.res a) 0,le_abs_self (G.res a)]
  have d:=y.mul (Grow.refl (g:=(2:G.R)) t)
  rw [← zero_div t,max_div_div_right p.le,div_mul_cancel₀ _ p.ne',one_mul] at d
  exact d
omit [PlaceAPI] in
private lemma Ready.unit63 (z:Archive):
  Grow (z.main.G.res z.main.r.v) 1 (flood z s) ∧ Grow (z.main.G.res z.main.r.v) (flood z s) 1:=by
  have u:=z.main.on_h.2.le.trans z.main.on_G.2.1.le
  constructor
  · apply (C38.changeG u).mpr
    rw [Scale.R.val_one]
    exact Grow.mono_scale (r.lower63 z) (by
      change z.main.r.Mod (max 2 |z.main.u.v|)
      exact (B35.twoMod _).max ((show z.main.r.Mod z.main.u.v from Scale.le_def.mp z.main.ur35).abs))
  · exact D37.grow u ((B35.resMod z.main.ug35 (r.high63 z)).mono z.main.ur35)
omit [PlaceAPI] in
private lemma Ready.pos63 (z:Archive):0<z.main.G.res (2*s.mu):=by
  have h:Grow z.main.u.v 1 (2*s.mu):=by
    have u:z.main.u.Mod s.mu⁻¹:=r.muInv63.mono (QS_strictMono.monotone (by decide:200000≤200000000))
    exact (growInv63 s.mu_pos u).trans (K36.rise s.mu_pos.le (by linarith only[s.mu_pos]))
  have e:=Scale.Tiny.mono (G:=z.main.G) (Scale.res_approx ((r.twice63 z).mono z.main.ug35)) z.main.ug35
  apply Scale.R.val_lt.mp
  rw [Scale.R.val_zero]
  exact (Ink.pull63 h e (mul_pos zero_lt_two s.mu_pos)).1
set_option maxHeartbeats 900000 in
theorem calm_eval (hp:NS p) (X:(z.main.X s).Flag)
    (box:X.box amplitude)
    (hi: ∀ t,X.cut t =
      (z.main.ev s (2*s.mu)).image (((F.ret p).K (2*s.mu)).cut t)) :
    (z.fixture.bank s).Calm (flood z s) X:=by
  apply rebank r
  have h:=z.main.live (r.mod63 z)
  have w:z.main.Width (2*s.mu):=⟨mul_nonneg zero_le_two s.mu_pos.le,
    (r.twice63 z).mono z.main.gaps_d.1.le⟩
  have ar:=z.main.slot_arrow_ev h w (r.twice63 z) (B35.le le_rfl)
  have amp:z.main.r.Mod amplitude:=(N36.mq (by decide:1100≤200000000)).mono z.main.ur35
  have v:0<flood z s:=Scale.R.val_lt.mp (by rw [Scale.R.val_zero]; exact (r.pull63 z).1)
  refine ar.calm (z.main.sec_vol _) (fun _ =>z.main.sec_upper _)
    v (r.unit63 z) (dryCanon r z) ?_
    (((F.dawn_ret hp).boxK _).fits amp) (box.fits amp) hi
  have hp':NS (p.dome z.E):=HParam.ns_dome _ hp
  have c:=F.charge hp' (HParam.diagonal _ _) r.wide63
  unfold sectionCost at c
  exact Grow.trans_much (cost63 (r.pos63 z) c (charge_rate hp').1) (r.target63 z)
end Ink
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq77, AlmostLE → Le77, Much → Much77
-- OAI.NumberTheory.EllipticRank.Oscillator.Joggle
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Params Chassis Sheets Plates Trial Factory
variable {z: Station} {s: Slot} {p: HPrime} {Z: z.H.Obj}
set_option synthInstance.maxSize 2048 in
structure LightPipe (hs: s.Good z.u) (hp: z.Has p) (f: (HX.Hom (z.Y s p .canon) (Z)))
    (q: z.mat → Z.End): Prop where
  surj: f.Surjective
  comm {A}: z.OK A → (q A).comp f = f.comp (z.verY s p .canon .canon A)
namespace LightPipe
private theorem free77 (G : Scale) (n : NSA.fixed ℕ) : G.Mod (0 / (n : NSA.fixed ℝ)) := by
  rw [zero_div]
  exact G.mod_zero
variable {hs: s.Good z.u} {hp: z.Has p} {f: (HX.Hom (z.Y s p .canon) (Z))}
    {q: z.mat → Z.End} (k: z.LightPipe hs hp f q)
set_option synthInstance.maxSize 2048 in
abbrev cut: CutMap (z.X s) Z:= z.paintCut hp f k.surj
theorem gentle: k.cut.Gentle :=
  ⟨_,fun U V => (f.leak_image_le _ _).trans ((z.home ..).red_leak hp U V)⟩
set_option synthInstance.maxSize 2048 in
theorem posts {A} (h: z.OK A) (w: z.Cheap A): k.cut.Posts (z.ver s A) (q A):= by
  intro U
  change (q A).image (f.image _) ≤ f.image _
  rw [← Hom.image_comp,k.comm h,Hom.image_comp]
  exact f.image_mono ((z.home_spec_ver (z.live hs.1) hp z.valid_canon z.valid_canon w
    (h.flies ..)).red_image U)
include k
set_option synthInstance.maxSize 2048 in
theorem act {A} (h: z.OK A) (x: (z.Y s p .canon).El ⊤): q A (f x) = f (z.verY s p .canon .canon A x) :=
  by rw [← Hom.comp_apply,k.comm h,Hom.comp_apply]
theorem one: q 1 = Hom.id _:= by
  apply Hom.ext
  intro x
  obtain ⟨y,rfl⟩:= k.surj x
  rw [k.act z.ok_one,z.verY_one (z.live hs.1) hp z.valid_canon,Hom.id_apply,Hom.id_apply]
set_option synthInstance.maxSize 2048 in
theorem mul {A B} (h: z.OK A) (j: z.OK B): q (A*B) = (q A).comp (q B):= by
  apply Hom.ext
  intro x
  obtain ⟨y,rfl⟩:= k.surj x
  rw [k.act (h.mul j),Hom.comp_apply,k.act j,k.act h,z.verY_mul (z.live hs.1) hp
    z.valid_canon z.valid_canon z.valid_canon (h.flies ..) (j.flies ..),Hom.comp_apply]
set_option synthInstance.maxSize 2048 in
theorem add {A B} (h: z.OK A) (j: z.OK B): q (A+B) = q A + q B:= by
  apply Hom.ext
  intro x
  obtain ⟨y,rfl⟩:= k.surj x
  rw [k.act (h.add j),Hom.add_apply,k.act h,k.act j,z.verY_add (z.live hs.1) hp
    z.valid_canon z.valid_canon (h.flies ..) (j.flies ..),Hom.add_apply,Hom.apply_add]
open Scope
set_option synthInstance.maxSize 2048 in
theorem mask_posts (d: IPred z.L) :
    k.cut.Posts ((z.windowScope hs).shade (z.role d)) (q (z.k.panelMask d)):= by
  rw [← z.play_panel]
  apply k.posts (z.k.ok_panelMask _)
  unfold Cheap Params.price
  rw [NF.price_panelMask]
  exact free77 z.d z.n
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Classical Filter Square.NF
omit k in
set_option maxHeartbeats 800000 in
private theorem repPanel77 (k:Square.NF) {I:NSA.Obj.{0}} {j : Stage} {K : Sample → StationField} {A : Sample → Type}
    {p : IPred I} {P : ∀ i, A i → Prop}
    (hk : Rep j k K) (ha : Rep j I A) (hp : Rep j p P) :
    Rep j (k.panelMask p) (fun t => Matrix.diagonal
      (fun i : A t => if P t i then (1 : (K t).K) else 0)) := by
  unfold Square.NF.panelMask
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty ha) hk) hp)
omit k in
set_option maxHeartbeats 550000 in
private lemma diag77 (k:Square.NF) {I:NSA.Obj.{0}} [ff:HFinite I] (d:IPred I):
    k.panelMask d * k.panelMask d = k.panelMask d:=by
  obtain ⟨j,K,A,hk,ha⟩:=pair_rep_hy k I
  obtain ⟨r,P,hp⟩:=(rep_arr ha (rep_std j Prop)).exists_rep d
  obtain ⟨u,_,fin⟩:=reindex_of_eventually ((rep_finite (ha.reidx r)).mp ff.out)
  have g:=(hk.reidx r).reidx u
  have i:=(ha.reidx r).reidx u
  have w:=repPanel77 k g i (hp.reidx u)
  apply ((rep_mmul g i i i w w ff.out fin).eq_iff w).mpr
  apply Eventually.of_forall
  intro v
  letI:=fin v
  letI:=Fintype.ofFinite (A (r (u v)))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases p:P (u v) x <;> simp [p]
omit k in
set_option maxHeartbeats 550000 in
private lemma neg77 (k:Square.NF) {I:NSA.Obj.{0}} (d:IPred I):
    k.panelMask (otherSide d) + k.panelMask d = 1:=by
  obtain ⟨j,K,A,hk,ha⟩:=pair_rep_hy k I
  obtain ⟨r,P,hp⟩:=(rep_arr ha (rep_std j Prop)).exists_rep d
  have g:=hk.reidx r
  have i:=ha.reidx r
  have x:=repPanel77 k g i hp
  have y:=repPanel77 k g i (rep_arrLift i (fun a _=>¬a) hp hp)
  apply ((rep_matrixAdd g i i y x).eq_iff (rep_matrixOne g i)).mpr
  apply Eventually.of_forall
  intro v
  ext l m
  by_cases h:P v l <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
set_option maxHeartbeats 1800000 in
theorem sync (d: IPred z.L) :
    k.cut.Sync ((z.windowScope hs).shade (z.role d)) (q (z.k.panelMask d)) where
  cold:= shade_proj ..
  hot:= by
    have a:= z.k.ok_panelMask d
    rw [Hom.Projector,← k.mul a a]
    rw [diag77]
  positive:= k.mask_posts _
  negative:= by
    have e: q (z.k.panelMask (otherSide d)) = Hom.id _ - q (z.k.panelMask d):= by
      rw [eq_sub_iff_add_eq,← k.add (z.k.ok_panelMask _) (z.k.ok_panelMask _),← k.one]
      rw [neg77]
    have l: otherSide (z.role d) = z.role (otherSide d):= by
      apply ipred_ext
      intro i
      rw [mem_other]
      unfold role
      change (¬Truth (icomp d _ i)) ↔ Truth (icomp (otherSide d) _ i)
      rw [icomp_apply,icomp_apply]
      exact mem_other.symm
    rw [← e]
    have t:= k.mask_posts (otherSide d)
    rw [← l,shade_other] at t; exact t
set_option synthInstance.maxSize 2048 in
theorem perm_posts (σ: HPerm z.L) :
    k.cut.Posts ((z.windowScope hs).tint (pprod σ 1)).hom (q (z.k.pm σ)):= by
  rw [← z.play_pm]
  apply k.posts (z.k.ok_pm _)
  unfold Cheap Params.price
  rw [NF.price_pm]
  exact free77 z.d z.n
set_option synthInstance.maxSize 2048 in
omit k in
private theorem flip77 {I J:NSA.Obj.{0}} (σ:HPerm I):
    (pprod σ⁻¹ 1: HPerm (ProdObj I J))=(pprod σ 1)⁻¹:=by
  apply eq_inv_of_mul_eq_one_left
  apply HEquiv.ext
  intro x
  rw [← ipair_eta x,HPerm.mul_apply,pprod_pair,pprod_pair,HPerm.inv_apply_self,
    HPerm.one_apply,HPerm.one_apply,HPerm.one_apply]
set_option maxHeartbeats 1100000 in
theorem perm (σ: HPerm z.L) (U) :
    k.cut (((z.windowScope hs).tint (pprod σ 1)).image U) = (q (z.k.pm σ)).image (k.cut U):= by
  apply le_antisymm _ (k.perm_posts σ U)
  have t:= k.perm_posts σ⁻¹ (((z.windowScope hs).tint (pprod σ 1)).image U)
  rw [flip77 σ,
    tint_inv,Iso.inv_image_image] at t
  have a:= (q (z.k.pm σ)).image_mono t
  rw [← Hom.image_comp,← k.mul (z.k.ok_pm _) (z.k.ok_pm _),
    ← NF.pm_mul,mul_inv_cancel,NF.pm_one,k.one] at a
  exact le_trans (by intro _ x h; exact Hom.mem_image.mpr ⟨x,h,Hom.id_apply _⟩) a
end LightPipe
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.Glissando.Invoice
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glissando
open NSA Growth ScaleSeq Square HX HX.Obj Igneous VF Pas Tally
variable {z: Archive} {s: Slot} {p: HPrime} {r: (NSA.fixed ℝ)} {S: HFinset hPrimes}
variable [PlaceAPI] [SQ.Passage]
omit [PlaceAPI] [SQ.Passage] in
private lemma cap77 {x:Hy ℝ} (h:gS.Mod x):x≤Q 10000000:=
  (K36.cap h (fun b=>Q_gap (by decide:1000000<10000000)
    (Grow.change b (QS_cmp 1000000).1)) (Q_pos 10000000)).le
omit [SQ.Passage] in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
private theorem upper (hs: s.Good gS) (L): Le77 (pin.v) ((((z.main.slot s 0 z.fixture.base)).d L: (NSA.fixed ℝ))) ((Q 10000000)):= by
  have u:gS≤z.main.u:=QS_strictMono.monotone (by decide:1000000≤200000000)
  have w:pin≤z.main.u:=QS_strictMono.monotone (by decide:30000000≤200000000)
  have h:=z.fixture.base_upper (Slot.later35 hs.1 u) z.main.u.mod_zero L
  rw [max_self,zero_mul,add_zero] at h
  exact B35.seq (B35.weaken w h) (B35.le (cap77
    ((B35.unif z.fixture.K_bounds.2 gS).mul (Slot.self35 hs.1))))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
private theorem lower (hs: s.Good gS) {o: Output z} (d: Dawn o) (t) :
    Le77 (pin.v) (-(Q 10000000)) ((((z.main.slot s 0 z.fixture.base)).d ((o.Y s).cut t): (NSA.fixed ℝ))):= by
  have v:gS≤pin:=QS_strictMono.monotone (by decide:1000000≤30000000)
  have w:pin≤z.vf.f:=QS_strictMono.monotone (by decide:30000000≤40000000+1)
  have u:gS≤z.main.G:=(show gS≤z.main.u from
    QS_strictMono.monotone (by decide:1000000≤200000000)).trans z.main.ug35
  have m:gS.Mod wickRatio:=gS.mod_one.of_between (inv_pos.mpr (Q_pos _)).le
    (inv_le_one_of_one_le₀ (N36.one _))
  have b:gS.Mod (allowance s):=(N36.mq (by decide:4200≤1000000)).mul
    (((gS.mod_one.add (Slot.nu35 hs.1)).mul ((Slot.mu35 hs.1).add m)).add (Slot.self35 hs.1))
  have e:=Scale.R.val_le.mpr (d.budget (Slot.good37 hs v) t)
  rw [Scale.R.val_neg] at e
  have bound: -(Q 10000000) ≤ ((z.vf.body s 0).d ((o.Y s).cut t): (NSA.fixed ℝ)):=
    neg_le.mp (e.trans (cap77 (B35.resMod u b)))
  have mh:z.vf.f.Mod (min (((z.vf.body s 0).d ((o.Y s).cut t)):Hy ℝ) 0):=by
    rw [← neg_neg (min _ _)]
    apply Scale.Mod.neg
    exact B35.down (N36.mq (by decide:10000000≤40000000+1))
      (neg_nonneg.mpr (min_le_right ..))
      (neg_le.mpr (le_min bound (neg_nonpos.mpr (Q_pos _).le)))
  have k:=(SQ.Passage.forward z.vf (U:=(o.Y s).cut t)
    (Slot.good37 hs (v.trans w)) z.vf.f.mod_zero mh).1
  exact B35.seq (B35.le bound) (B35.weaken w k)
open NSA.Transfer.Prog NSA.HMeasure
omit [PlaceAPI] [SQ.Passage] in
set_option maxHeartbeats 700000 in
private lemma shallow77 (r:Hy ℝ):Legal (shallow r):=by
  unfold shallow
  exact legal_fun fun W _ h=>plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      (legal_auto r W)) (legal_auto (Q 1000000000) W)) h)
omit [PlaceAPI] [SQ.Passage] in
private lemma val77 (z:Archive) (s:Slot) (r:Hy ℝ):
    Legal (fun p=>z.main.vault s p (shallow r p)):=
  legal_fun fun W _ h=>((z.main.legal_vault.map (legal_auto s W)).app h).app ((shallow77 r).map h)
private lemma flag77 (z:Archive) (s:Slot) (r:Hy ℝ) (X:(z.main.X s).Flag):
    Legal (fun p=>z.main.engrave s p (shallow r p) X):=
  legal_fun fun W _ h=>(((z.main.legal_engrave.map (legal_auto s W)).app h).app
    ((shallow77 r).map h)).app (legal_auto X W)
omit [PlaceAPI] [SQ.Passage] in
private lemma sum77 {G:Scale} [G.Light S] {f g:HPrime→G.R} {d:G.R}
    (c:Grow d (G.res (HFinset.card S)) 1) (l:Legal f) (k:Legal g)
    (h:∀i,i∈S→Le77 d (f i) (g i)):Le77 d (Scale.sumOn S f) (Scale.sumOn S g):=by
  letI:=Scale.count_slim G S
  refine Attains.ale (Scale.sumOn (G:=G) S) false (p:=fun i=>i∈S) (fun _ t=>t) l k ?_ h
  change Grow d (G.res (mass (count S))) 1
  rw [mass_count]
  exact c
omit [PlaceAPI] [SQ.Passage] in
private lemma shift77 {G:Scale} {d x y c h v:G.R}
    (e:Le77 d (x*c-h) (v+y*c)):Le77 d ((x-y)*c) (h+v):=by
  unfold Le77 at e ⊢
  rw [show (x-y)*c-(h+v) = x*c-h-(v+y*c) by ring]
  exact e
variable [z.main.G.Light S] (hs: s.Good gS) (hr: PriceRate r) (pool: Pool S)
    {e: (NSA.fixed ℕ)} (room: z.main.Room pin s z.main.q e)
    (hf: Eq77 (z.main.u.v) (0 + z.main.fare z.main.q e) (widthBill r))
    (a: Ticket z s r)
include hs hr pool room hf
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 2500 in
private theorem cutwise (t u) :
    Le77 (((z.main.G.res) pin.v)) (((pot z r S * ((z.main.G.res) s.b⁻¹) - ((z.main.G.res) (z.main.fare z.main.q e)) * ((z.main.G.res) s.a⁻¹))) * (((a.f • a.src.Y s)).cut t).leak (((a.tgt.Y s)).cut u)) (
          Scale.sumOn S (fun p => (((z.main.engrave s p (shallow r p)) ((a.f • a.src.Y s))).cut t).leak (((z.main.engrave s p (shallow r p)) (a.tgt.Y s)).cut u)) + 5 * (z.main.G.res) (Q 10000000)):= by
  let c:= (((a.f • a.src.Y s)).cut t).leak (((a.tgt.Y s)).cut u)
  let h:= Scale.sumOn S (fun p => (((z.main.engrave s p (shallow r p)) ((a.f • a.src.Y s))).cut t).leak (((z.main.engrave s p (shallow r p)) (a.tgt.Y s)).cut u))
  let: z.main.G.Light z.main.primes:= z.main.g_small
  have b:=N36.mq (by decide:10000000≤30000000)
  have g:gS≤pin:=QS_strictMono.monotone (by decide:1000000≤30000000)
  have w:pin.Mod (widthBill r):=by
    have l:=logQ_large 10000001
    exact (B35.down (b.pow 20) ((pow_pos (Q_pos _) 18).le.trans hr.1) hr.2).mul
      (B35.down (N36.mq (by decide:0≤30000000)) l.1.le (K36.cap (K36.same _) l.2.2 (Q_pos _)).le)
  obtain ⟨k,lk,nn,total,low⟩:= coupon
    (z:=z.main) (M:=z.fixture.base) (V:=(a.tgt.Y s).cut u) (s:=s) (e:=e) (g:=pin) (w:=widthBill r)
    (f:= a.f.hom) (D:= (Q 10000000)) (U:= (a.src.Y s).cut t)
    b room w hf z.fixture.worn_base z.fixture.base_q
    (a.stable t) (a.dawnTgt.stable (Slot.good37 hs g) u)
    a.cost (upper hs) (lower hs a.dawnSrc t) (lower hs a.dawnTgt u)
  have sumlow: Le77 (((z.main.G.res) pin.v)) (pot z r S * ((z.main.G.res) s.b⁻¹) * c - h) (Scale.sumOn S k):= by
    have card:= card_mod z pool
    unfold pot h
    have wh:=legal_weight z r
    have lh:=legal_bin Scale.legal_mul (legalK (z.main.G.res s.b⁻¹)) wh
    have vh:=legal_bin Scale.legal_mul (legalK c) lh
    have u1:=flag77 z s r (a.f • a.src.Y s)
    have u2:=flag77 z s r (a.tgt.Y s)
    have l:Legal (fun p=>((z.main.engrave s p (shallow r p) (a.f • a.src.Y s)).cut t).leak
        ((z.main.engrave s p (shallow r p) (a.tgt.Y s)).cut u)):=by
      refine legal_fun fun W _ x=>?_
      have v:=(val77 z s r).map x
      exact ((Sub.legal_leak.map v).app (((Flag.legal_cut.map v).app (u1.map x)).app (legal_auto t W))).app
        (((Flag.legal_cut.map v).app (u2.map x)).app (legal_auto u W))
    rw [mul_comm (Scale.sumOn S _),←Scale.sumOn_mul S _ wh,mul_comm (Scale.sumOn S _) c,
      ←Scale.sumOn_mul S _ lh,←Scale.sumOn_sub S vh l]
    refine sum77 card (legal_bin Scale.legal_sub vh l) lk ?_
    intro p hp
    have ip:= pool.inPacket hp
    have l:= low (vault z r hr hs ip).room (canon_on z ip)
    rw [z.main.cut_engrave s _ (ip.has z),z.main.cut_engrave s _ (ip.has z)]
    have bg:z.main.G.Mod s.b⁻¹:=
      (B35.down hs.1.2.1 (inv_pos.mpr s.b_pos).le (inv_anti₀ s.a_pos s.lt.le)).mono
        ((show gS≤z.main.u from QS_strictMono.monotone (by decide:1000000≤200000000)).trans z.main.ug35)
    have bp:=B35.nonneg bg (inv_pos.mpr s.b_pos).le
    rw [mul_comm c, mul_comm (z.main.G.res s.b⁻¹)]
    refine (AlmostLE.of_le ?_).trans l
    exact sub_le_sub (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (fee_weight z r hr ip).1 bp)
        (Sub.leak_nonneg ..))
      le_rfl
  have sub:= Scale.sumOn_le_of_subset (f:= k) lk (pool.has z) (fun p _ _ => nn p)
  have est: Le77 (((z.main.G.res) pin.v)) (pot z r S * ((z.main.G.res) s.b⁻¹) * c - h) (5 * (z.main.G.res) (Q 10000000) + ((z.main.G.res) (z.main.fare z.main.q e)) * ((z.main.G.res) s.a⁻¹) * c) :=
    AlmostLE.trans sumlow (AlmostLE.trans (AlmostLE.of_le sub) total)
  change Le77 (((z.main.G.res) pin.v)) (((pot z r S * ((z.main.G.res) s.b⁻¹) - ((z.main.G.res) (z.main.fare z.main.q e)) * ((z.main.G.res) s.a⁻¹))) * c) (h + 5 * (z.main.G.res) (Q 10000000))
  exact shift77 est
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 2500 in
theorem invoice :
    Le77 (((z.main.G.res) pin.v)) (((pot z r S * ((z.main.G.res) s.b⁻¹) - ((z.main.G.res) (z.main.fare z.main.q e)) * ((z.main.G.res) s.a⁻¹))) * ((z.main.G.res) s.mu * a.cold^2)) (
          Scale.sumOn S (fun p => ((z.main.vault s p (shallow r p))).dim * a.hot p ^ 2) + err z):= by
  have gu:gS≤z.main.u:=QS_strictMono.monotone (by decide:1000000≤200000000)
  have pg:pin≤z.main.G:=(show pin≤z.main.u from
    QS_strictMono.monotone (by decide:30000000≤200000000)).trans z.main.ug35
  have q:=B35.nonneg ((N36.mq (by decide:10000000≤30000000)).mono pg) (Q_pos _).le
  have step:= lake pg S (N36.mq (by decide:1100≤30000000)) (mul_nonneg (by norm_num: (0:z.main.G.R)≤5) q)
    ((a.dawnSrc.boxY s).move a.f) (a.dawnTgt.boxY s)
    (fun p => (z.main.engrave s p (shallow r p)) ((a.f • a.src.Y s))) (fun p => (z.main.engrave s p (shallow r p)) (a.tgt.Y s)) (val77 z s r)
    (flag77 z s r _) (flag77 z s r _)
    (cutwise hs hr pool room hf a)
  rw [Ticket.cold,← Station.volume_X (z:=z.main) s (Slot.good37 hs gu),Flag.ntail_sq_pond,
    mul_div_cancel₀ _ ((z.main.X s)).volumeUnit_pos.ne']
  refine AlmostLE.trans step (AlmostLE.of_le (add_le_add ?_ le_rfl))
  refine Scale.sumOn_mono S (legal_fun fun W _ h=>((Flag.legal_pondSq.map ((val77 z s r).map h)).app
    ((flag77 z s r _).map h)).app ((flag77 z s r _).map h))
    (legal_bin Scale.legal_mul (legal_fun fun _ _ h=>Obj.legal_dim.map ((val77 z s r).map h))
      (legal_fun fun _ _ h=>(Scale.legal_pow 2).map (a.legal_hot.map h))) ?_
  intro p hp
  have vp:= vault z r hr hs (pool.inPacket hp)
  rw [← vp.volume_eq]
  dsimp only [Ticket.hot]
  rw [Flag.ntail_sq_pond,mul_div_cancel₀ _ ((z.main.vault s p (shallow r p))).volumeUnit_pos.ne']
omit room hf [SQ.Passage] [PlaceAPI] in
theorem hotvol :
    Eq77 (((z.main.G.res) pin.v)) (Scale.sumOn S (fun p => ((z.main.vault s p (shallow r p))).dim)) (pot z r S * (z.main.G.res) s.nu):= by
  have card:= card_mod z pool
  unfold pot
  have l:=legal_weight z r
  have w:=legal_bin Scale.legal_mul (legalK (z.main.G.res s.nu)) l
  have d:Legal (fun p=>(z.main.vault s p (shallow r p)).dim):=
    legal_fun fun _ _ h=>Obj.legal_dim.map ((val77 z s r).map h)
  rw [mul_comm,←Scale.sumOn_mul S _ l]
  suffices h:∀p,p∈S→Eq77 (z.main.G.res pin.v) (z.main.vault s p (shallow r p)).dim
      (z.main.G.res s.nu * weight z r p) from
    AlmostLE.antisymm (sum77 card d w fun p t=>AlmostEq.le (h p t)) (sum77 card w d fun p t=>AlmostEq.le (AlmostEq.symm (h p t)))
  intro p hp
  have ip:= pool.inPacket hp
  have vp:= vault z r hr hs ip
  rw [← vp.volume_eq]
  have pg:pin≤z.main.G:=(show pin≤z.main.u from QS_strictMono.monotone (by decide:30000000≤200000000)).trans z.main.ug35
  rw [mul_comm]
  exact AlmostEq.trans vp.volume (AlmostEq.mul_right (fee_weight z r hr ip).2.1
    (D37.grow pg (B35.resMod pg ((Slot.nu35 hs.1).mono (QS_strictMono.monotone (by decide:1000000≤30000000))))))
end OAI.NumberTheory.RankCircuits.Glissando
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Ballet.Prices
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {w: Curve C H t}
  {V: C.Obj} {V': HPrime → H.Obj} {a: w.Bundle V V'}
variable {d: Recipe} {q: Strip} {ε: (NSA.fixed ℝ)}
variable {p: Play d q ε V} {z: G.R} {m K: ℝ}
variable [C.Compact] [w.Graded]
variable {X Y: V.Flag}
set_option synthInstance.maxSize 2048 in
def slope (V: C.Obj) (ε: (NSA.fixed ℝ)) :=
  (V.volumeUnit)⁻¹ * (G.res ε)⁻¹
private lemma cn77 {m:ℝ} (h : 0 ≤ m) : 0 ≤ G.ofReal m:=std_le.mpr h
private lemma mv77 {x y a b:G.R} (h:Le77 2 x y) (k:a-b≤x-y):Le77 2 a b:=by
  apply Grow.trans_much _ h
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
  exact max_le_max k le_rfl
private lemma eqmv77 {x y a b:G.R} (h:Eq77 2 x y) (k:a-b=x-y):Eq77 2 a b:=by
  change Much77 2 (a-b) 1
  rw [k]
  exact h
private lemma half77 {x y:G.R} (h:Le77 2 x y):Le77 2 (x/2) (y/2):=by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply AlmostLE.mul_right_nonneg h (by norm_num)
  exact Grow.of_abs_le (by norm_num)
namespace Floor
variable (f: Floor t V ε) (a: w.Bundle V V')
include f
omit [C.Compact] in
lemma positive: 0 < slope V ε :=
  mul_pos (inv_pos.mpr V.volumeUnit_pos) (inv_pos.mpr f.res_pos)
omit [C.Compact] in
set_option synthInstance.maxSize 2048 in
lemma slope_mul {x y: G.R} (h: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.h.v) (x) (y)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (x * slope V ε) (y * slope V ε):= by
  have e:=AlmostLE.mul_right_nonneg h f.positive.le (show Grow (G.res t.h.v) (slope V ε) 1 from f.factor)
  exact fun m=>e (Grow.weaken m)
omit f [C.Compact] [w.Graded] in
set_option synthInstance.maxSize 2048 in
lemma fee_eq (X: V.Flag): fee a ε X = -(a.dg X * slope V ε):= by
  unfold fee Curve.Bundle.height slope; ring
set_option synthInstance.maxSize 2048 in
lemma fee_add (x: X.Fits t.h) (y: Y.Fits t.h) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (fee a ε (X+Y)) (fee a ε X + fee a ε Y):= by
  simp only [fee_eq]
  apply mv77 (f.slope_mul (a.dg_add x y))
  exact le_of_eq (by ring)
set_option synthInstance.maxSize 2048 in
lemma fee_mid (x: X.Fits t.h) (y: Y.Fits t.h) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (fee a ε (X.seg Y (std (1/2:ℝ)))) ((fee a ε X + fee a ε Y)/2):= by
  have e:= f.slope_mul (a.dg_seg x y (u:=std (1/2:ℝ)) (std_le.mpr (by norm_num)) (std_le.mpr (by norm_num)))
  rw [Scale.res_std,cast_div,cast_one,cast_ofNat] at e
  simp only [fee_eq]
  exact mv77 e (le_of_eq (by ring))
omit f [w.Graded] in
set_option synthInstance.maxSize 2048 in
lemma fee_scale (X: V.Flag) {r: ℝ} (hr: 0 ≤ r) :
    fee a ε (X.scale (std r) (G.mod_std r)) = G.ofReal r * fee a ε X:= by
  rw [fee_eq,fee_eq,a.dg_scale,Scale.res_std,max_eq_left (cn77 hr)]
  ring
omit f [w.Graded] in
lemma fee_cancel (r: ℝ) :
    fee a ε (V.const (std r) (G.mod_std r)) + fee a ε (V.const (std (-r)) (G.mod_std (-r))) = 0:= by
  rw [fee_eq,fee_eq,a.dg_const,a.dg_const,Scale.res_std,Scale.res_std,cast_neg]
  ring
omit f [C.Compact] [w.Graded] in
set_option synthInstance.maxSize 2048 in
lemma fee_zero: fee a ε 0 = 0:= by simp [fee_eq]
omit [C.Compact] in
set_option synthInstance.maxSize 2048 in
lemma duo_slope: slope ((HX.Obj.prod (V) (V))) ε = slope V ε /2:= by
  simp only [slope,f.wide.double]
  ring
set_option synthInstance.maxSize 2048 in
lemma fee_prod (x: X.Fits t.h) (y: Y.Fits t.h) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (fee ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a a)) ε (X.prod Y)) ((fee a ε X + fee a ε Y)/2):= by
  simp only [fee_eq,f.duo_slope]
  have h:=a.dg_prod a x y
  have e:=AlmostLE.antisymm (half77 (f.slope_mul (AlmostEq.le h))) (half77 (f.slope_mul (AlmostEq.le (AlmostEq.symm h))))
  exact eqmv77 (AlmostEq.symm e) (by ring)
set_option synthInstance.maxSize 2048 in
lemma fee_grade {Z: ((HX.Obj.prod (V) (V))).Flag} (z: Z.Fits t.h) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((fee a ε Z.left + fee a ε Z.right)/2) (fee ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a a)) ε Z):= by
  simp only [fee_eq,f.duo_slope]
  exact mv77 (half77 (f.slope_mul (a.dg_left_right a z))) (le_of_eq (by ring))
set_option synthInstance.maxSize 2048 in
lemma cost_mid (mp: 0 ≤ m) (x: X.Fits t.h) (y: Y.Fits t.h) (W: V.Flag) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (cost a ε m (X.seg Y (std (1/2:ℝ))) W) ((cost a ε m X W + cost a ε m Y W)/2):= by
  unfold cost
  apply mv77 (f.fee_mid a x y)
  simp only [HX.Obj.Flag.nd,unit_seg,cast_div,cast_ofNat,cast_one]
  have h:= X.unitPt.d_seg_sq Y.unitPt W.unitPt (t:=1/2) (by norm_num) (by norm_num)
  have nn:0 ≤ G.ofReal m:=cn77 mp
  have u:=mul_le_mul_of_nonneg_left h nn
  have v:=mul_nonneg nn (sq_nonneg (X.unitPt.d Y.unitPt))
  linarith only [u,v]
set_option synthInstance.maxSize 2048 in
lemma cost_prod (x: X.Fits t.h) (y: Y.Fits t.h) (U W: V.Flag) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (cost ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a a)) ε m (X.prod Y) (U.prod W)) (
          (cost a ε m X U + cost a ε m Y W)/2):= by
  rw [cost,f.wide.nd_sq,cost,cost]
  exact eqmv77 (f.fee_prod a x y) (by ring)
set_option synthInstance.maxSize 2048 in
lemma cost_grade (mp: 0 ≤ m) {Z: ((HX.Obj.prod (V) (V))).Flag} (z: Z.Fits t.h) (U W: V.Flag) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((cost a ε m Z.left U + cost a ε m Z.right W)/2) (
          cost ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a a)) ε m Z (U.prod W)):= by
  unfold cost
  apply mv77 (f.fee_grade a z)
  have u:=mul_le_mul_of_nonneg_left (f.wide.seat_bound U W Z) (show 0≤G.ofReal (m/2) from cn77 (by positivity))
  linarith only [u]
set_option synthInstance.maxSize 2048 in
lemma cost_drag (mp: 0 ≤ m) (x: X.Fits t.h) (y: Y.Fits t.h) (U: V.Flag) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (cost a ε m (X+Y) (U+Y)) (cost a ε m X U + fee a ε Y):= by
  have nn:0 ≤ G.ofReal (m/2):=cn77 (by positivity)
  unfold cost
  apply mv77 (f.fee_add a x y)
  have u:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Arena.Pt.d_nonneg ..) (nd_add X U Y) 2) nn
  linarith only [u]
end Floor
set_option synthInstance.maxSize 2048 in
structure Key (a: w.Bundle V V') (ε: (NSA.fixed ℝ)) (S T: V.Flag) (F: ℝ) (W: V.Flag): Prop where
  jog: Jog W 0 4
  cap: Capped (fee a ε W) F
  center: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (W.npair S) (W.npair T)
namespace Key
variable {S T W: V.Flag} {F B r: ℝ}
omit [C.Compact] [w.Graded] in
set_option synthInstance.maxSize 2048 in
lemma centered (k: Key a ε S T F W) (hx: Span X S B) (hy: Span Y T B) :
    Capped (W.npair X - W.npair Y) (4*B+4*B):= by
  have x:= k.jog.drift hx.cap
  have y:= k.jog.drift hy.symm.cap
  exact (x.add y).down (mv77 (AlmostEq.le k.center) (le_of_eq (by ring)))
omit [C.Compact] [w.Graded] in
set_option synthInstance.maxSize 2048 in
lemma gain (k: Key a ε S T F W) (hx: Span X S B) (hy: Span Y T B)
    (lo: 0 ≤ r) (hi: r ≤ B) :
    Capped ((X + W.scale (std r) (G.mod_std r)).nd Y ^ 2 - X.nd Y ^ 2) (r*(32*B)):= by
  have a₂: Capped (2*(W.npair X - W.npair Y)) (2*(4*B+4*B)):= by
    have x:= (k.centered hx hy).scale (by norm_num: (0:ℝ) ≤ 2)
    rwa [EmbedStd.ofNat] at x
  have diag: Capped (W.npair W) (4^2) :=
    by rw [Capped,EmbedStd.residue,cast_pow]; exact AlmostLE.of_le k.jog.diag
  refine (((a₂.add (diag.scale lo)).mono (by linarith)).scale lo).down
    (AlmostLE.of_le (lift_sq _ _ _ lo))
set_option synthInstance.maxSize 2048 in
lemma step (k: Key a ε S T F W) (f: Floor t V ε) (mp: 0 ≤ m)
    (x: X.Fits t.h) (hx: Span X S B) (hy: Span Y T B)
    (lo: 0 ≤ r) (hi: r ≤ B) :
    Capped (cost a ε m (X + W.scale (std r) (G.mod_std r)) Y - cost a ε m X Y)
      (r * (F + 16*m*B)):= by
  have w:= (k.jog.scale₀ lo).fits (HX.Obj.Flag.fits_zero (g:=t.h))
  have h:= f.fee_add a x w
  rw [Floor.fee_scale a W lo] at h
  unfold cost
  refine (((k.cap.scale lo).add ((k.gain hx hy lo hi).scale
    (show 0 ≤ m/2 by positivity))).mono (le_of_eq (by ring))).down ?_
  rw [EmbedStd.residue,EmbedStd.residue]
  exact mv77 h (le_of_eq (by ring))
lemma pair (f: Floor t V ε)
    {S' T' W': V.Flag} (k: Key a ε S T F W) (l: Key a ε S' T' F W') :
    Key ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a a)) ε (S.prod S') (T.prod T') F (W.prod W') where
  jog:= by rw [← HX.Obj.Flag.prod_zero]; exact k.jog.prod l.jog
  center:= by
    rw [f.wide.npair,f.wide.npair]
    have e:=AlmostEq.add k.center l.center
    exact AlmostLE.antisymm (half77 (AlmostEq.le e)) (half77 (AlmostEq.le (AlmostEq.symm e)))
  cap:= by
    have c:=(k.cap.add l.cap).div (by norm_num: (0:ℝ)≤2)
    rw [EmbedStd.ofNat,show (F+F)/2=F by ring] at c
    exact c.down (AlmostEq.le (f.fee_prod a (k.jog.fits HX.Obj.Flag.fits_zero) (l.jog.fits HX.Obj.Flag.fits_zero)))
omit [C.Compact] [w.Graded] in
set_option synthInstance.maxSize 2048 in
lemma zero (nn: 0 ≤ F): Key a ε S T F 0 where
  jog:= (Jog.refl _).mono (by norm_num)
  cap:= by rw [Floor.fee_zero]; exact Capped.zero.mono nn
  center:= by simpa [HX.Obj.Flag.npair] using! AlmostEq.refl (0:G.R)
end Key
end OAI.NumberTheory.RankCircuits.Ballet
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Jewel
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Params Chassis Sheets Plates Trial Factory
variable (z: Station) {p: HPrime}
set_option synthInstance.maxSize 2048 in
theorem sec_onMiddle {x} (h: z.Has p) (U: (z.V x).Sub) :
    (z.sec x).red p U = z.onMiddle p U:= by
  rw [sec_red,onMiddle,onDouble,← z.secBack_red h]
  have e (V: (z.V₂ x p).Sub): (z.V₂ x p).hull V.zone = V:= by
    apply Sub.zone_injective
    simp only [hull,inf_eq_left.mpr V.hi,sup_eq_left.mpr V.lo]
  rw [e]
set_option synthInstance.maxSize 2048 in
theorem fine_paint {U} (u: z.FineCut U) {s} (l: z.Live s) (h: z.Has p)
    {x} (a: z.Wide x) :
    z.paint s p .canon (z.restrict U s.mu) =
      (z.ey s p x).image (z.onMiddle p (z.restrict U x)):= by
  symm
  apply Sub.eq_of_le_of_dim_ge
  · rw [← z.sec_onMiddle h]
    exact (z.slot_spec_ev l h a.width 0).red_maps (u.ev l a.width)
  · rw [u.ey_image_dim l h a,paint,(z.home ..).dim_red h,u.dim_restrict l.mu]
variable {S T: Slot} (h: p ∈ z.hits S T)
set_option synthInstance.maxSize 2048 in
theorem fine_hit {U} (u: z.FineCut U) :
    z.poolLowCut h (z.restrict U S.mu) = z.poolHighCut h (z.restrict U T.mu):= by
  have a: z.Wide z.floorWide:= by
    have v:z.u.mid z.basic < z.d:= z.gaps_floorWide.2.2
    exact ⟨⟨zero_le_one.trans z.gaps_floorWide.1.le, Scale.le_def.mp v.le⟩,le_rfl⟩
  have g:= z.hits_has h
  have l:= z.hits_low h
  have r:= z.hits_high h
  rw [poolLowCut_eq,poolHighCut_eq,lensLowAt,lensHighAt,
    z.fine_paint u l g a,z.fine_paint u r g a,← Hom.image_comp,← Hom.image_comp,
    lensLow,lensHigh,z.lensOn_ey (z.hits_pairing h) l (HitSide.lo.low_sub ..).le r
      (HitSide.lo.high_sub ..).le a.width]
set_option synthInstance.maxSize 2048 in
theorem prism_pair (s: S.Good z.u) (t: T.Good z.u) :
    ∃ q,z.LightPipe s (z.hits_has h) (z.lensLow .lo S T p) q ∧
      z.LightPipe t (z.hits_has h) (z.lensHigh .lo S T p) q:= by
  have l:= z.hits_low h
  have r:= z.hits_high h
  have g:= z.hits_pairing h
  have e:= (HitSide.lo.low_sub S T p).le
  have d:= (HitSide.lo.high_sub S T p).le
  have w:= fun {A} (j: z.OK A) =>
    let a:= z.okLocal_vertical.mpr (j.integralAt p)
    let b:= z.coherent_vertical p A
    z.beam_commOn g l e r d a a b b (by intros; simp only [Params.vertical,Params.atPrime_apply,Params.vert_apply])
  exact ⟨fun A => z.beam _ _ p (z.vertical p A) (z.vertical p A),
    ⟨z.loOn_surj g l e,fun j => (w j).1⟩,⟨z.hiOn_surj g r d,fun j => (w j).2⟩⟩
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.Bard.Loft
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square NSA Growth Igneous Tally
namespace Archive
open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z: Archive)
open scoped Square.CastFees
set_option synthInstance.maxSize 2048 in
theorem attic_steps: topS ≤ z.main.u ∧ z.main.u ≤ z.main.G:=
  ⟨z.harpFloor.gaps.2.le.trans z.harpFloor.k.fu37,z.main.ug35⟩
set_option synthInstance.maxSize 2048 in
abbrev Loft:= z.Z.refine z.attic_steps
set_option synthInstance.maxSize 2048 in
abbrev stairs:= z.Z.drop z.attic_steps
set_option synthInstance.maxSize 2048 in
instance: Fact (Camp.main.u < Camp.main.G):=
  ⟨by
    apply lt_of_not_ge
    intro h
    have u:Camp.main.G.Mod (Slack 600000000):=(SlackS_cmp _).2
    have v:=(u.mono h).mono (QS_strictMono.monotone (by decide:200000000≤509999999))
    apply Q_Slack_gap 600000000
    apply Grow.mono_scale v
    change Grow _ (max 2 |(QS 509999999).v|) 1
    rw [abs_of_nonneg (zero_le_two.trans (QS _).two_le),max_eq_right (QS _).two_le]
    exact (QS_cmp _).1⟩
set_option synthInstance.maxSize 2048 in
abbrev ceiling: Loss z.Loft:= z.harpStage.lens_u.loss
set_option synthInstance.maxSize 2048 in
def house: Loss z.Z:= z.ceiling.envelope.shell (V:=z.Z) (e:=z.attic_steps)
variable {z} {X: z.Z.Pt} {Y: z.Z.carrier.Flag} {x: z.Loft.Pt} {c: (NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem shade_ceiling (p: z.Loft.Projects Y x) :
    Shade (z.harpStage.height Y) (z.ceiling x):= by
  rw [← p.eq]; exact z.harpStage.lens_u.shade p.fits
set_option synthInstance.maxSize 2048 in
theorem tracks_house (p: x.Fits topS) :
    Tracks (z.ceiling.envelope.D x) (z.house (z.stairs x)) :=
  z.ceiling.envelope.tracks_shell (V:=z.Z) (e:=z.attic_steps) p
set_option synthInstance.maxSize 2048 in
theorem ClearHarp.smul (h: z.ClearHarp X) (t: topS.R): z.ClearHarp (t • X):= by
  obtain ⟨Y,p,h⟩:= h
  refine ⟨_,p.scale (t:= t.val) (by rw [sub_self]; exact topS.tiny_zero)
    (t.mod.mono (z.attic_steps.1.trans z.attic_steps.2)),?_⟩
  erw [Stage.height,z.harpStage.levy.scale]
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (_) ((max (z.main.G.res t.val) 0 * z.harpStage.height Y).val) (0))
  have m:=B35.resMod (z.attic_steps.1.trans z.attic_steps.2) t.mod
  have u:=AlmostLE.mul_left_nonneg h (le_max_right _ (0:Hy ℝ)) (m.max topS.mod_zero)
  rw [mul_zero] at u
  rw [Scale.R.val_mul,Scale.R.val_max,Scale.R.val_zero]
  exact u
set_option synthInstance.maxSize 2048 in
theorem ClearHarp.house (h: z.ClearHarp X): z.house X = 0:= by
  obtain ⟨Y,p,h⟩:= h
  let x:= z.Loft.project Y (p.fits.up z.attic_steps.1)
  have r: z.Loft.Projects Y x:= z.Loft.projects_project ..
  have f:= z.Z.fits_refine z.attic_steps r p.fits
  rw [← show z.stairs x = X from (z.Z.drop_rep z.attic_steps r p.fits).uniq p]
  have t:=tracks_house f
  have low:=B35.right z.attic_steps.1 (shade_ceiling r).2
  have d:=B35.le (g:=topS) (Scale.R.val_le.mpr (z.ceiling.envelope_le_self x))
  have a:=B35.seq d (B35.seq low h)
  have k:=AlmostLE.antisymm a (B35.le (D37.lo (z.ceiling.envelope.D.nonneg x)))
  unfold AlmostEq at k
  rw [sub_zero] at k
  exact t.eq.symm.trans (B35.resTiny k)
set_option synthInstance.maxSize 2048 in
private theorem rehoused (h: z.house X = 0)
    (b: X.box ((topS.res) c)) (n: 0 ≤ c) (m: topS.Mod c) :
    ∃ Y,z.Z.Projects Y X ∧ Y.box c ∧ topS.Tiny (z.harpStage.height Y).val:= by
  obtain ⟨R,p,w⟩:= b.lift_raw n (Scale.res_approx m)
  let x:= z.Loft.project R (p.fits.up z.attic_steps.1)
  have r: z.Loft.Projects R x:= z.Loft.projects_project ..
  have fx:= z.Z.fits_refine z.attic_steps r p.fits
  have eq: z.stairs x = X:= (z.Z.drop_rep z.attic_steps r p.fits).uniq p
  let y:= z.ceiling.envelope.P x
  have byy: y.box (z.main.u.res c) :=
    z.ceiling.envelope.box (r.box (Scale.res_approx (m.mono z.attic_steps.1)) w)
  have fy:= byy.fits (g:= topS) (B35.resMod z.attic_steps.1 m)
  have e: z.ceiling.envelope.D x = z.ceiling y + y.d x ^ 2/2:= z.ceiling.envelope_eq _
  rw [← eq] at h
  have cheap: topS.Tiny (z.ceiling y).val ∧ topS.Tiny (y.d x).val:= by
    have t:=tracks_house fx
    unfold Tracks at t
    rw [h,Scale.R.val_zero,sub_zero] at t
    have l:=z.ceiling.nonneg y
    have d:=D37.td (x:=y.d x ^ 2) (y:=z.ceiling.envelope.D x+z.ceiling.envelope.D x)
      (g:=topS) (by rw [Scale.R.val_add]; exact t.add t) (sq_nonneg _) (by linarith only [e,l])
    rw [Scale.R.val_pow] at d
    exact ⟨D37.td (y:=z.ceiling.envelope.D x) t l (by linarith only [e,sq_nonneg (y.d x)]),D37.sq d⟩
  obtain ⟨Y,q,k⟩:= byy.lift_raw n (Scale.res_approx (m.mono z.attic_steps.1))
  refine ⟨Y,?_,k,?_⟩
  · rw [← eq,← (z.stairs.eq_iff fy fx).mpr cheap.2]
    exact z.Z.drop_rep z.attic_steps q (k.fits m)
  · have e:=Scale.Tiny.mono (shade_ceiling q).2 z.attic_steps.1
    simpa only [sub_add_cancel] using e.add cheap.1
set_option synthInstance.maxSize 2048 in
theorem ClearHarp.recover (h: z.ClearHarp X)
    (b: X.box ((topS.res) c)) (n: 0 ≤ c) (m: topS.Mod c) :
    ∃ Y,z.Z.Projects Y X ∧ Y.box c ∧ topS.Tiny (z.harpStage.height Y).val :=
  rehoused h.house b n m
set_option synthInstance.maxSize 2048 in
theorem clearHarp_house: z.ClearHarp X ↔ z.house X = 0:= by
  refine ⟨ClearHarp.house,fun h => ?_⟩
  obtain ⟨a,n,b⟩:= X.exists_box
  obtain ⟨Y,p,-,t⟩:= rehoused h (c:= a.val) (by simpa) (D37.lo n) a.mod
  exact ⟨_,p,B35.bound t (sub_zero _).le⟩
set_option synthInstance.maxSize 2048 in
private theorem house_le {i: z.Z.carrier.Aut} (f: z.harpStage.Free topS i) (X) :
    z.house (z.Z.act i X) ≤ z.house X:= by
  obtain ⟨x,a,rfl⟩:= z.Z.drop_onto z.attic_steps X
  rw [← z.Z.drop_act z.attic_steps a]
  obtain ⟨b,m,c⟩:= a
  have p: (z.Loft.act i x).Fits topS:= ⟨_,m,((z.Loft.act i).box ..).mpr c⟩
  let y:= z.ceiling.envelope.P x
  have h: y.box b:= z.ceiling.envelope.box c
  have mb: y.box (z.main.u.res (max b.val 0)):= h.mono (by
    rw [Scale.res_max b.mod z.main.u.mod_zero,Scale.res_val]
    exact le_max_left ..)
  obtain ⟨Y,r,k⟩:= mb.lift_raw (t:= max b.val 0) (le_max_right ..)
    (Scale.res_approx (b.mod.max z.main.u.mod_zero))
  have l:= f.height k (le_max_right ..) (m.max topS.mod_zero)
  have d:= z.ceiling.envelope_le (z.Loft.act i x) (z.Loft.act i y)
  rw [(z.Loft.act i).d] at d
  have e: z.ceiling.envelope.D x = _:= z.ceiling.envelope_eq x
  have j: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (topS.v) ((z.ceiling (z.Loft.act i y)).val) ((z.ceiling y).val)):= by
    have v:=(C38.pass (x:=z.harpStage.height (i.move Y)) (y:=z.harpStage.height Y)
      (z.attic_steps.1.trans z.attic_steps.2)).mp l
    exact B35.seq (B35.right z.attic_steps.1 (shade_ceiling (r.act (V:=z.Loft) i)).2)
      (B35.seq v (B35.left z.attic_steps.1 (shade_ceiling r).2))
  have w: z.ceiling.envelope.D (z.Loft.act i x) ≤
      z.ceiling.envelope.D x + (z.ceiling (z.Loft.act i y) - z.ceiling y):= by
    unfold y at d ⊢
    linarith only [d,e]
  have a:=Scale.R.val_le.mpr w
  rw [Scale.R.val_add,Scale.R.val_sub] at a
  apply Scale.R.le_iff.mpr
  apply B35.seq (B35.right le_rfl (tracks_house p))
  apply B35.seq _ (B35.left le_rfl (tracks_house (x:= x) ⟨_,m,c⟩))
  exact B35.move j (sub_le_iff_le_add'.mpr a)
set_option synthInstance.maxSize 2048 in
theorem house_invariant {i: z.Z.carrier.Aut} (f: z.harpStage.Free topS i) (X) :
    z.house (z.Z.act i X) = z.house X:= by
  apply le_antisymm (house_le f X)
  have v:= house_le (i:=i⁻¹) f.symm (z.Z.act i X)
  rw [Arena.Obj.act_inv (V:=z.Z),Arena.Obj.Iso.inv_apply_apply] at v; exact v
end Archive
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Glissando.Relative
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glissando
open NSA Growth Square HX HX.Obj Igneous VF Pas Tally
section
variable {G: Scale}
set_option synthInstance.maxSize 2048 in
private theorem maxOn {I: Obj.{0}} {S: HFinset I} [G.Light S] {w: I → G.R}
    (lw: Legal w) (pos: 0 < Scale.sumOn S w)
    (h: I → G.R) (lh: Legal h) :
    ∃ p ∈ S,∀ q ∈ S,h q ≤ h p:= by
  classical
  obtain ⟨i,hi⟩: ∃ i,i ∈ S:= by
    by_contra hn
    apply not_le.mpr pos
    have he: Scale.sumOn S w = Scale.sumOn S (fun _ => (0: G.R)) :=
      Scale.sumOn_congr S lw (legalK _)
        (fun i hi => (hn ⟨i,hi⟩).elim)
    rw [he,Scale.sumOn_const,mul_zero]
  have: Nonempty (ISub (HFinset.pred S)):= ⟨isub i (HFinset.mem_pred.mpr hi)⟩
  have:= Scale.Small.testable G (ISub (HFinset.pred S))
  obtain ⟨p,hp⟩:= Legal.exists_max (f:= fun q: ISub (HFinset.pred S) => h (ival q)) (legal_fun fun _ _ m=>lh.map (HMeasure.legal_ival.map m))
  refine ⟨ival p,HFinset.mem_pred.mp (ival_mem p),fun q hq => ?_⟩
  obtain ⟨r,rfl⟩: ∃ r: ISub (HFinset.pred S),q = ival r:= by
    exact ⟨isub q (HFinset.mem_pred.mpr hq),(ival_isub q (HFinset.mem_pred.mpr hq)).symm⟩
  exact hp r
set_option synthInstance.maxSize 2048 in
private lemma vol77 {v t:G.R} (hi:1<v) (e:Eq77 2 t v) :
    0<t ∧ Grow 2 t⁻¹ 1 ∧ Eq77 2 (v*t⁻¹) 1 :=by
  have two:Grow 2 (2:G.R) 1:=by simpa only [one_add_one_eq_two] using
    (Grow.refl (g:=(2:G.R)) 1).add (Grow.refl 1)
  have a:=Much.abs_lt (Much.mul_bounded e two)
  rw [abs_one,abs_lt] at a
  have l:1<t+t:=by linarith only [hi,a.1]
  have p:0<t:=by linarith
  have b:Grow 2 1 t:=Grow.trans (Grow.of_abs_le (by rw [abs_one]; exact l.le.trans (le_abs_self _)))
    ((Grow.refl t).add (Grow.refl t))
  have k:=AlmostEq.mul_right (AlmostEq.symm e) b.inv_bounded
  rw [mul_inv_cancel₀ p.ne'] at k
  exact ⟨p,b.inv_bounded,k⟩
private lemma div77 {x v:G.R} (h:Much77 2 x v):Much77 2 (x/v) 1:=by
  intro n
  have q:=Grow.mul (Grow.refl v) n
  rw [mul_one,mul_div_cancel₀ _ (Much.nonzero h)] at q
  exact h q
private theorem ratio {P q α β μ ν t: G.R}
    (nu: 0 < ν) (high: 1 < P * ν)
    (neglig: OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (q) (P))
    (a: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (α * μ / ν) (1)) (b: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (β * μ / ν) (1)) (tot: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (t) (P * ν)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) ((P * β - q * α) * μ / t) (1):= by
  obtain ⟨tp,bi,k⟩:=vol77 high tot
  have pp:=Much.nonzero neglig
  rw [show (P * β - q * α) * μ / t = (β * μ / ν - (q/P) * (α * μ / ν)) * (P*ν*t⁻¹) by
    field_simp]
  have j:Eq77 2 (q/P*(α*μ/ν)) 0:=by
    change Much77 2 (_-0) 1
    rw [sub_zero]
    exact Much.mul_bounded (div77 neglig) (AlmostEq.bounded a (Grow.refl _))
  have d:=AlmostEq.sub b j
  rw [sub_zero] at d
  simpa only [one_mul] using! AlmostEq.mul d k (AlmostEq.bounded d (Grow.refl _)) (AlmostEq.bounded k (Grow.refl _))
private theorem settle
    {I: Obj.{0}} {S: HFinset I} [G.Light S]
    {w h k: I → G.R}
    {P q α β μ ν x y d γ: G.R}
    (lw: Legal w) (wn: ∀ p,0 ≤ w p) (lh: Legal h) (lk: Legal k)
    (high: 0 < ν ∧ 1 < P * ν ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (d) (P * ν) ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (q) (P))
    (a: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (α * μ / ν) (1)) (b: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (β * μ / ν) (1))
    (tot: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (γ) (Scale.sumOn S w) (P * ν))
    (l: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (γ) ((P * β - q * α) * (μ * x)) (Scale.sumOn S (fun p => w p * h p) + d))
    (r: OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (γ) ((P * β - q * α) * (μ * y)) (Scale.sumOn S (fun p => w p * k p) + d)) :
    ∃ p ∈ S,∃ u: G.R,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (u) (1) ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (u * (x+y)) (h p + k p):= by
  let t:= Scale.sumOn S w
  have vol:Eq77 2 t (P*ν):=fun m=>tot (Grow.weaken m)
  obtain ⟨tp,bi,vt⟩:=vol77 high.2.1 vol
  obtain ⟨p,hp,max⟩:= maxOn lw tp (fun p => h p + k p) (legal_bin Scale.legal_add lh lk)
  refine ⟨p,hp,_,ratio high.1 high.2.1 high.2.2.2 a b vol,?_⟩
  have cap: Scale.sumOn S (fun p => w p * h p) + Scale.sumOn S (fun p => w p * k p) ≤
      t * (h p + k p):= by
    unfold t
    have l1:=legal_bin Scale.legal_mul lw lh
    have l2:=legal_bin Scale.legal_mul lw lk
    rw [←Scale.sumOn_add S l1 l2,mul_comm (Scale.sumOn S w),←Scale.sumOn_mul S _ lw]
    refine Scale.sumOn_mono S (legal_bin Scale.legal_add l1 l2)
      (legal_bin Scale.legal_mul (legalK _) lw) ?_
    intro j hj
    rw [← mul_add,mul_comm (h p+k p)]
    exact mul_le_mul_of_nonneg_left (max j hj) (wn j)
  have both:Le77 2 ((P * β - q * α) * μ * (x + y)) (t * (h p + k p) + (d+d)):= by
    have j:=AlmostLE.add l r
    rw [add_add_add_comm,←mul_add,←mul_add,←mul_assoc] at j
    exact AlmostLE.trans (show Le77 2 ((P*β-q*α)*μ*(x+y)) (Scale.sumOn S (fun i=>w i*h i)+Scale.sumOn S (fun i=>w i*k i)+(d+d)) from fun m=>j (Grow.weaken m)) (AlmostLE.of_le (add_le_add cap le_rfl))
  rw [div_eq_mul_inv,mul_right_comm _ t⁻¹]
  refine AlmostLE.trans (AlmostLE.mul_right_nonneg both (inv_nonneg.mpr tp.le) bi) ?_
  rw [add_mul,mul_comm t,mul_assoc,mul_inv_cancel₀ tp.ne',mul_one,add_mul]
  have dt:Much77 2 (d*t⁻¹) 1:=by
    intro h
    have m:=AlmostEq.bounded vt (Grow.refl _)
    have n:=Grow.mul (Grow.refl (P*ν)) h
    rw [mul_one,mul_left_comm] at n
    apply high.2.2.1
    exact Grow.trans n (by simpa only [mul_one] using (Grow.refl d).mul m)
  apply AlmostEq.le
  change Much77 2 (_ - _) 1
  rw [add_sub_cancel_left]
  exact Much.add dt dt
end
theorem relative
    [PlaceAPI] [SQ.Passage]
    (z: Archive): Relative z:= by
  intro s hs thin r hr a b S pool
  let:= pool.light z
  obtain ⟨e,room,hf⟩:= backup z r hr hs
  exact settle (w:=fun p=>(z.main.vault s p (shallow r p)).dim) (legal_fun fun _ _ h=>Obj.legal_dim.map ((val77 z s r).map h)) (fun _ => HX.Obj.dim_nonneg _)
    (h:= fun p => a.hot p ^ 2) (legal_fun fun _ _ h=>(Scale.legal_pow 2).map (a.legal_hot.map h)) (k:= fun p => b.hot p ^ 2) (legal_fun fun _ _ h=>(Scale.legal_pow 2).map (b.legal_hot.map h))
    (negligible hs hr pool hf)
    (squeeze z hs thin le_rfl s.lt.le)
    (squeeze z hs thin s.lt.le le_rfl)
    (hotvol hs hr pool)
    (invoice hs hr pool room hf a)
    (invoice hs hr pool room hf b)
end OAI.NumberTheory.RankCircuits.Glissando
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Ballet.Threshold
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {w: Curve C H t}
  {V: C.Obj} {V': HPrime → H.Obj} {a: w.Bundle V V'}
variable {d: Recipe} {q: Strip} {ε: (NSA.fixed ℝ)}
variable {p: Play d q ε V} {z: G.R} {m K: ℝ}
open HX.Obj
namespace Recovery
set_option synthInstance.maxSize 2048 in
def fit (X: V.Flag) (r: ℝ) (Z: V.Flag) :=
  (Z ⊔ X.shift (-(std r)) (G.mod_std r).neg) ⊓ X.shift (std r) (G.mod_std r)
variable {r: ℝ} {X Y: V.Flag}
set_option synthInstance.maxSize 2048 in
lemma fit_jog (hr: 0 ≤ r) (X Z: V.Flag): Jog (fit X r Z) X r:= by
  refine ⟨hr,Flag.Nudged.of_bracket (mk:=G.mod_std r) ?_ (show fit X r Z ≤ X.shift (std r) (G.mod_std r) from inf_le_right)⟩
  exact le_inf le_sup_right (Flag.shift_mono le_rfl (neg_le_self (std_le.mpr hr)))
set_option synthInstance.maxSize 2048 in
lemma fit_self (h: Jog Y X r): fit X r Y = Y:= by
  rw [fit,sup_eq_left.mpr (h.2.symm.shift_le (G.mod_std r)),inf_eq_left.mpr (h.2.le_shift (G.mod_std r))]
set_option synthInstance.maxSize 2048 in
lemma fit_nudge (h: Jog Y X r) {Z: V.Flag} {e: (NSA.fixed ℝ)} (he: 0 ≤ e) (k: Z.Nudged Y e) :
    (fit X r Z).Nudged Y e :=
  by
    have j:(fit X r Z).Nudged (fit X r Y) e:=
      (k.sup ((Flag.Nudged.refl _).mono he)).inf ((Flag.Nudged.refl _).mono he)
    rwa [fit_self h] at j
set_option synthInstance.maxSize 2048 in
lemma listed [C.Compact] (f: V.Flag → G.R) (l: Legal f)
    (s: Grain G) (Y: ℕ → V.Flag) (y: ∀ n,(Y n).On s) :
    ∃ Z,Z.On s ∧ ∀ n,f Z ≤ f (Y n):= by
  obtain ⟨r⟩:= Flag.stocked_on (fun _: fixed Unit => V) (fun _ => s) (legalK V) (legalK s)
  choose t e using fun n => r.surj (std ()) ⟨Y n,y n⟩
  obtain ⟨g,eg⟩:= extend_seq t
  have lg: Legal r.get:= by
    apply legal_fun; intro p₁ a₁ ha₁; apply plot_fun; intro I r₂ b hb; let a:= fun t: I => a₁ (r₂ t); have ha:= ha₁.reindex r₂
    exact plot_iff_legal.mpr (r.rich _ _ ha.internal hb.internal).legal
  have x: Legal (fun i: HFin horizonN => f (r.get (std ()) (g (hval i))).val) := by
    have d : Legal (fun i : HFin horizonN => g (hval i)) :=
      legal_fun fun P _ h => (legal_ieval_const g).map
        (NSA.P743Read.indexLeg.map h)
    exact legal_fun fun I _ h=>l.map (plot_val ((lg.map (legal_auto (std ()) I)).app (d.map h)))
  obtain ⟨i,m⟩:= x.exists_min
  refine ⟨_,(r.get (std ()) (g (hval i))).prop,fun n => ?_⟩
  obtain ⟨j,h⟩: ∃ j: HFin horizonN,hval j = std n:= by
    have p:= horizonN_gt n
    obtain ⟨j,d,hd⟩:= exists_rep_hy horizonN
    obtain ⟨r,_,hr⟩:= reindex_of_eventually ((plt (rep_std j n) hd).mp p)
    obtain ⟨i,hi⟩:= (rep_hfin (hd.reidx r)).exists_represented (fun k => ⟨n,hr k⟩)
    exact ⟨i,(rep_hval (hd.reidx r) hi).unique (rep_std r.stage n)⟩
  specialize m j
  rw [h,eg,e] at m
  exact m
set_option synthInstance.maxSize 2048 in
lemma sturdy [C.Compact] (f: V.Flag → G.R) (X: V.Flag)
    (hr: 0 ≤ r) {d: (NSA.fixed ℝ)} (hd: 0 < d) (md: G.Mod d) (nd: G.Mod d⁻¹)
    (lf: Legal f) (seq: ℕ → V.Flag) :
    ∃ Z,Jog Z X r ∧ ∀ n,let Y:= seq n; Jog Y X r → ∃ W,W.Nudged Y d ∧ f Z ≤ f W:= by
  obtain ⟨b,hb,mb,xb⟩:= X.fits_same.bound
  obtain ⟨s,hl,hu,h⟩:= Grain.exists_fine G (-(b+std r)) (b+std r) d
    (neg_le_self (add_nonneg hb (std_le.mpr hr))) hd ((mb.add (G.mod_std r)).neg) (mb.add (G.mod_std r)) nd
  obtain ⟨Z,-,min⟩:= listed (fun Y => f (fit X r Y)) (by
    refine legal_fun fun I _ h=>lf.map ?_
    exact ((Flag.legal_inf.map (legal_auto V I)).app
      (((Flag.legal_sup.map (legal_auto V I)).app h).app (legal_auto _ I))).app (legal_auto _ I))
    s (fun n => (seq n).round s.ends) (fun _ => Flag.round_on ..)
  refine ⟨_,fit_jog hr X Z,?_⟩
  intro n Y y
  have yb: Y.Within s.lo s.hi:= by
    rw [hl,hu]
    exact y.2.box xb
  have k:= yb.round_bounds s.ends h md
  exact ⟨_,fit_nudge y hd.le (Flag.Nudged.of_bracket k.1 k.2),
    min n⟩
lemma mesh (g: ⊥ < G) (x y: G.R) :
    ∃ d: (NSA.fixed ℝ),0 < d ∧ G.Mod d ∧ G.Mod d⁻¹ ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (G.res d) (1) ∧
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (x * G.res d) (1) ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (y * G.res d) (1):= by
  let u:= (G.res G.v * (1 + |x| + |y|))⁻¹
  have b:1 ≤ G.res G.v:=by
    rw [←Scale.res_one (G:=G)]
    exact (Scale.res_le_iff G.mod_one (B35.selfMod G)).mpr (AlmostLE.of_le (one_le_two.trans G.two_le))
  have big:Much77 2 1 (G.res G.v):=by
    intro h
    apply (not_le.mpr g)
    apply Scale.le_def.mpr
    rw [Scale.v_bot]
    change Grow (2:Hy ℝ) (G.res G.v).val 1 at h
    exact AlmostEq.bounded (fun m=>Scale.res_approx (B35.selfMod G) (Grow.weaken m)) h
  let v:=1+|x|+|y|
  have vp:0<v:=by unfold v;positivity
  have hu:0<u:=inv_pos.mpr (mul_pos (zero_lt_one.trans_le b) vp)
  have sm (z:G.R) (l:|z|≤v):Much77 2 (z*u) 1:=by
    intro h
    apply big
    have j:=Grow.mul (Grow.refl (G.res G.v)) h
    rw [mul_one,show G.res G.v*(z*u)=z/v by
      change G.res G.v*(z*(G.res G.v*v)⁻¹)=z/v
      have pp:=zero_lt_one.trans_le b
      field_simp] at j
    exact Grow.trans j (Grow.of_abs_le (by rw [abs_div,abs_one,abs_of_pos vp];exact (div_le_one vp).mpr l))
  have tu:=sm 1 (by unfold v;rw [abs_one];linarith [abs_nonneg x,abs_nonneg y])
  rw [one_mul] at tu
  refine ⟨u.val,hu,u.mod,?_,?_⟩
  · exact (u⁻¹).mod
  rw [Scale.res_val]
  exact ⟨tu,sm x (by unfold v;linarith [abs_nonneg y]),sm y (by unfold v;linarith [abs_nonneg x])⟩
set_option synthInstance.maxSize 2048 in
lemma nudge_d {d: (NSA.fixed ℝ)} (md: G.Mod d) (h: X.Nudged Y d): OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.nd Y) (G.res d):= by
  have q:=h.nd_sq md
  have u:=h.nd₁ md
  apply Grow.of_abs_le
  rw [abs_of_nonneg (X.nd_nonneg Y)]
  have v:=X.nd₁_nonneg Y
  rcases le_total 0 (G.res d) with p|p
  · rw [max_eq_left p] at u
    rw [abs_of_nonneg p]
    nlinarith only [q,p,mul_le_mul_of_nonneg_left u p]
  · nlinarith only [q,mul_nonpos_of_nonpos_of_nonneg p v,abs_nonneg (G.res d)]
set_option synthInstance.maxSize 2048 in
lemma square {W: V.Flag} {d: (NSA.fixed ℝ)} (md: G.Mod d) (tiny: OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (G.res d) (1))
    (h: W.Nudged Y d) (y: Jog Y X r) (U: V.Flag) (k: OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (X.nd U * G.res d) (1)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (W.nd U ^ 2) (Y.nd U ^ 2):= by
  have eq: OAI.NumberTheory.RankCircuits.Growth.Grow (2) (W.nd U - Y.nd U) (G.res d):= by
    exact Grow.trans (Grow.of_abs_le ((W.unitPt.abs_d_sub Y.unitPt U.unitPt).trans (le_abs_self _))) (nudge_d md h)
  have u:Much77 2 (Y.nd U * G.res d) 1:=by
    have t:Grow 2 (Y.nd U) (G.ofReal r+X.nd U):=
      Grow.of_abs_le ((abs_of_nonneg (Y.nd_nonneg U)).le.trans
        (((Y.nd_triangle X U).trans (add_le_add y.nd le_rfl)).trans (le_abs_self _)))
    apply Grow.trans_much (t.mul (Grow.refl (G.res d)))
    rw [add_mul,mul_comm (G.ofReal r)]
    exact Much.add (Much.mul_bounded tiny (HasSt.ofReal G r).bdd) k
  have v:Much77 2 (W.nd U * G.res d) 1:=by
    have a:=Much.mul_bounded tiny (Grow.trans eq (Much.grow tiny))
    rw [mul_comm] at a
    have e:=Much.add a u
    rwa [←add_mul,sub_add_cancel] at e
  change Much77 2 (_-_) 1
  rw [sq_sub_sq]
  apply Grow.trans_much ((Grow.refl _).mul eq)
  rw [add_mul]
  exact Much.add v u
variable [C.Compact] [w.Graded]
set_option synthInstance.maxSize 2048 in
lemma fee_mesh {d: (NSA.fixed ℝ)} (md: G.Mod d) (h: X.Nudged Y d)
    (k: OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (slope V ε * t.fast.rate * V.dim * G.res d) (1)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (fee a ε X) (fee a ε Y):= by
  rw [Floor.fee_eq,Floor.fee_eq]
  have p:=le_trans (a.dg_lip X Y) (mul_le_mul_of_nonneg_left (h.d₁ md) t.fast.nonneg)
  have l:max (G.res d) 0 ≤ |G.res d|:=max_le (le_abs_self _) (abs_nonneg _)
  have n:Grow 2 (a.dg X - a.dg Y) (t.fast.rate * V.dim * G.res d):=by
    apply Grow.of_abs_le
    rw [abs_mul,abs_mul,abs_of_nonneg t.fast.nonneg,abs_of_nonneg V.dim_nonneg,mul_right_comm,mul_assoc]
    exact p.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l V.dim_nonneg) t.fast.nonneg)
  change Much77 2 (_-_) 1
  rw [neg_sub_neg,←sub_mul]
  apply Grow.trans_much _ k
  rw [mul_assoc (slope V ε),mul_assoc (slope V ε)]
  apply Grow.trans _ ((Grow.refl _).mul n)
  exact Grow.of_abs_le (by rw [abs_mul,abs_mul,abs_sub_comm,mul_comm])
set_option synthInstance.maxSize 2048 in
lemma best (a: w.Bundle V V') (hr: 0 ≤ r) (X P U: V.Flag)
    (base: G.R) (bound: ℝ) (m: ℝ) (ε: (NSA.fixed ℝ)) (seq: ℕ → V.Flag) :
    ∃ Z,Jog Z X r ∧ ∀ n,let Y:= seq n; Jog Y X r →
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (max (Z.nd P) (cost a ε m Z U - base - G.ofReal bound)) (
          max (Y.nd P) (cost a ε m Y U - base - G.ofReal bound)):= by
  let obj (Z: V.Flag):= max (Z.nd P) (cost a ε m Z U - base - G.ofReal bound)
  have l: Legal obj:= by
    refine legal_fun fun I _ x=>?_
    have nd (Y:V.Flag):= ((Flag.legal_nd.map (legal_auto V I)).app x).app (legal_auto Y I)
    have dg:=((((Curve.Bundle.legal_dg.map (legal_auto V I)).app (a.legal_hot I)).app (legal_auto a I)).app x).app (legal_auto t.fast I)
    unfold obj cost
    rw [show fee a ε = fun X=>-(a.dg X*slope V ε) from funext (Floor.fee_eq a)]
    have l:=Scale.legal_neg.map ((Scale.legal_mul.map dg).app (legal_auto (slope V ε) I))
    have u:=(Scale.legal_mul.map (legal_auto (G.ofReal (m/2)) I)).app ((Scale.legal_pow 2).map (nd U))
    have c:=(Scale.legal_add.map l).app u
    exact (Scale.legal_max.map (nd P)).app ((Scale.legal_sub.map
      ((Scale.legal_sub.map c).app (legal_auto base I))).app (legal_auto (G.ofReal bound) I))
  obtain ⟨d,hd,md,nd,tiny,fine,charge⟩ :=
    mesh (t.gaps.1.trans (t.gaps.2.1.trans t.gaps.2.2)) (X.nd U) (slope V ε * t.fast.rate * V.dim)
  obtain ⟨Z,j,opt⟩:= sturdy obj X hr hd md nd l seq
  refine ⟨Z,j,?_⟩
  intro n Y y
  obtain ⟨W,h,le⟩:= opt n y
  change W.Nudged Y d at h
  apply AlmostLE.trans (.of_le le)
  have e:= fee_mesh (a:=a) md h charge
  unfold obj cost
  have s:= square md tiny h y U fine
  have nd:Eq77 2 (W.nd P) (Y.nd P):=Grow.trans_much
    (Grow.trans (Grow.of_abs_le ((W.unitPt.abs_d_sub Y.unitPt P.unitPt).trans (le_abs_self _))) (nudge_d md h)) tiny
  exact AlmostEq.le (AlmostEq.max nd (AlmostEq.sub (AlmostEq.sub
    (AlmostEq.add e (AlmostEq.mul_left s (HasSt.ofReal G (m/2)).bdd)) (AlmostEq.refl base)) (AlmostEq.refl (G.ofReal bound))))
set_option synthInstance.maxSize 2048 in
lemma close {P U: V.Flag} {base: G.R} {bound: ℝ}
    (h: ∀ c: ℝ,0 < c → ∃ Y,Jog Y X r ∧ Span Y P c ∧
      Capped (cost a ε m Y U - base) bound) :
    ∃ Y,Jog Y X r ∧ OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (Y.nd P) (1) ∧ Capped (cost a ε m Y U - base) bound:= by
  obtain ⟨_,j,-⟩:= h 1 one_pos
  choose seq pick using fun n: ℕ => h (1 / (n+1)) (by positivity)
  obtain ⟨Z,z,opt⟩:= best a j.nn X P U base bound m ε seq
  have tiny: OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (max (Z.nd P) (cost a ε m Z U - base - G.ofReal bound)) (1):= by
    apply tiny_of_le_real
    intro c hc
    obtain ⟨n,e⟩:= exists_nat_one_div_lt (show 0 < c/2 by positivity)
    obtain ⟨y,d,k⟩:= pick n
    replace d:= d.mono e.le
    have k1:Le77 2 (cost a ε m (seq n) U - base - G.ofReal bound) 0:=
      mv77 k (le_of_eq (by rw [EmbedStd.residue,sub_zero]))
    have k2:=AlmostLE.trans k1 (AlmostLE.of_le (cn77 (by positivity:0≤c/2)))
    have l:=AlmostLE.trans (opt n y) (AlmostLE.max_lub d k2)
    rw [abs_of_nonneg ((Z.nd_nonneg P).trans (le_max_left ..))]
    apply le_of_not_gt
    intro h
    apply ((HasSt.ofReal G (c/2)).lt (HasSt.ofReal G c)).mp (by linarith)
    exact AlmostLE.trans (AlmostLE.of_le h.le) l
  refine ⟨Z,z,?_,?_⟩
  · exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (Z.nd_nonneg P)).le.trans
      ((le_max_left ..).trans (le_abs_self _)))) tiny
  · exact Grow.trans_much (Grow.of_abs_le (by
      rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg ((Z.nd_nonneg P).trans (le_max_left ..))]
      exact max_le (le_max_right ..) ((Z.nd_nonneg P).trans (le_max_left ..)))) tiny
end Recovery
end OAI.NumberTheory.RankCircuits.Ballet
end
end
-- OAI.NumberTheory.RankCircuits.Bard.Hearthstone
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square NSA Growth Igneous Tally
namespace Archive
open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z: Archive)
open scoped Square.CastFees
set_option synthInstance.maxSize 2048 in
theorem kiln_clearHarp: Kiln z.ClearHarp:= by
  rw [show z.ClearHarp = fun x => z.house x = 0 from
    funext fun _ => propext clearHarp_house]
  apply z.house.kiln
  · exact fun _ h t => ((clearHarp_house.mpr h).smul t).house
  intro x h
  rw [← Loss.envelope_zero]
  refine le_antisymm (le_by_small 1 (fun t p q => ?_)) (Loss.nonneg ..)
  obtain ⟨y,a,b⟩:= h t p
  nlinarith [p,q,a,b,x.d_nonneg y,z.house.envelope_le x y,x.d_comm y]
end Archive
end OAI.NumberTheory.RankCircuits
end
end
end
