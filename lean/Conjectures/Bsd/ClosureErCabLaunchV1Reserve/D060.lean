import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D059
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
noncomputable section
open OAI.NumberTheory.RankCircuits NSA Growth Real
private theorem p66unit {G:Scale} {x:fixed ℝ} (a:0<x) (h:G.Mod x) (k:G.Mod x⁻¹):G.res x≠0:=by
 have p:=Scale.res_mul h k
 rw [mul_inv_cancel₀ a.ne',Scale.res_one] at p
 exact left_ne_zero_of_mul (p.symm ▸ one_ne_zero)
private theorem p66chart {G:Scale} (g a b c d u v:G.R) (h:AlmostEq g (a-b) u) (k:AlmostEq g (c-d) v):
 AlmostEq g ((a+c)-(b+d)) (u+v):=by
 rw [add_sub_add_comm]
 exact AlmostEq.add h k
end
-- OAI.NumberTheory.RankCircuits.Echo.Luminescence
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
set_option synthInstance.maxSize 2048 in
def Receives (k:Setup z) (s:Slot) (Z:k.space.Flag) (V:(z.X s).Flag) :=
  ∀ t v,k.Filament v→(HX.LeAt (NSA.Scale.eye (k.f) _) ((z.ev s v).image (k.source v (Z.cut t))) (V.cut t))
set_option synthInstance.maxSize 2048 in
theorem Portrait.receives [Soundness] [Tight] {s Z V C}
    (b:k.Portrait s Z V) (hs:s.Good k.f) (j:k.CleanFlag C Z):k.Receives s Z V :=
  fun t _ h=>(b.cut t).ev_source hs (j.cut t) h.1 h.2
set_option synthInstance.maxSize 2048 in
theorem Receives.arc {s u Z V} (r:k.Receives s Z V)
    (hs:z.Live s) (hu:u≤ s) :
    k.Receives u Z (z.arcFlags s u V):=by
  intro t v h
  rw [←z.res_ev hs hu h.width,Hom.image_comp,z.cut_arcFlags hs hu]
  exact (r t v h).im _
set_option synthInstance.maxSize 2048 in
def Illuminates (k:Setup z) (p:HPrime) (w:(NSA.fixed ℝ)) (Z:k.space.Flag)
    (I:(fieldOf z p w 1).Flag) :=
  ∀ ⦃s V⦄,k.Receives s Z V → ∀ ⦃a b h⦄
    (r:Fits (Aperture.mk p a b w h) z s)
    (l:(Aperture.mk p a b w h).depth z≤barLength z 1),
    ∀ t,(HX.LeAt (NSA.Scale.eye (k.f) _) ((r.ok.panelBar l).image (I.cut t)) ((Aperture.mk p a b w h).φCut z s (V.cut t)))
variable {p:HPrime} {w:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 530000 in
theorem Scroll.illuminates (u:Scroll k p w) {Z} (hz:k.FixedFlag Z)
    {i} (hi:i<u.n) :
    k.Illuminates p w Z (((u.step hi).contact 1).map ((u.draw (i+1)).map Z)):=by
  intro s V v a b h r l t
  have e:=(((u.restart (i+1) (hz.cut t)).1.weaken_eye (k.gaps_f.2.2.1.trans k.gaps_J.2.2.1).le).im
    (z.ev s _)).trans (v t _ (u.filament _))
  rw [CutMap.cut_map,CutMap.cut_map,Sub.leAt_eye]
  have le:=r.contact_leak (u.step hi) l (u.draw (i+1) (Z.cut t)) (V.cut t)
  have m:barLength z 1=1:=by
    have h:1≤z.bar:=(B35.far z.d.mod_one z.gaps_d.2 z.gaps.2.2.1).le
    unfold barLength Scale.res'
    rw [max_eq_right zero_le_one,min_eq_right h,Scale.res_one]
  exact D37.td e.tiny (Sub.leak_nonneg ..) (le.trans_eq (by rw [m,one_mul]))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 970000 in
theorem Pilot.rebate [Tight] {X A} (g:k.Pilot w X A)
    (hp:z.Has p) (wp:0<w) (wm:k.f.Mod w) (wr:k.f.Mod w⁻¹)
    {c:z.G.R} (cn:0≤c) (cm:k.f.Mod c)
    {C Z} (clean:k.CleanFlag C Z) {B} (box:Z.box B) :
    ∃ (I:(fieldOf z p w 1).Flag) (F:(z.V w).Flag),
      I.box B∧F.box B∧k.Illuminates p w Z I ∧
      (pinLe (z.G.res k.f.v) (-(z.sec w).dg F/z.G.res w+c*F.nd A^2+(Z.ntr-I.tr/z.G.res w)) (k.height Z+c*Z.nd X^2)):=by
  obtain ⟨u⟩:=Scroll.exists_scroll hp wp wm wr
  obtain ⟨i,hi,s⟩:=u.score_slope g clean cn cm
  have step:=u.score_step g clean cn cm hi
  dsimp only at step
  refine ⟨_,(u.step hi).headGrade.map ((u.draw (i+1)).map Z),
    ?_,?_,u.illuminates clean.fixed hi,?_⟩
  · exact (box.map _).map _
  · exact (box.map _).map _
  · have uG:k.f<z.G:=lt_of_lt_of_le (k.gaps_f.2.2.1.trans k.gaps_T.2.2) z.ug35
    have nt:¬k.f.Tiny w:=by
      intro t
      have a:=t.mul_mod wr
      rw [mul_inv_cancel₀ wp.ne'] at a
      exact a (Grow.refl _)
    have nv:¬k.f.Tiny (z.G.res w).val:=by
      intro h
      have a:=Scale.Tiny.mono (Scale.res_approx (wm.mono uG.le)) uG.le
      exact nt (by simpa only [sub_add_cancel] using a.add h)
    have vp:0<z.G.res w:=lt_of_le_of_ne (B35.nonneg (wm.mono uG.le) wp.le)
      (p66unit wp (wm.mono uG.le) (wr.mono uG.le)).symm
    have m:pinGrow (z.G.res k.f.v) ((z.G.res w)⁻¹) 1:=by
      apply (C38.changeG uG.le).mpr
      rw [Scale.R.val_inv,Scale.R.val_one]
      exact Scale.mod_inv_of_nontiny nv
    rw [Flag.nd_sq,Obj.volumeUnit_eq _ (by rw [z.dim_V u.fwidth.width];exact C38.unit uG vp.le nv),z.dim_V u.fwidth.width]
    have a:=AlmostLE.mul_right_nonneg step (inv_pos.mpr vp).le m
    rw [←div_eq_mul_inv,←div_eq_mul_inv] at a
    have b:=AlmostLE.add (AlmostLE.trans a s) (AlmostLE.refl Z.ntr)
    rw [sub_add_cancel] at b
    rw [sub_div,add_div,mul_div_assoc] at b
    convert b using 1 <;> abel
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Resonance
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism Eng Filter
set_option synthInstance.maxSize 2048 in
structure Backdrop (k:Setup z) (m:Scale) (Y:k.space.Flag)
    (y: ∀ s,(z.X s).Flag):Prop where
  box:Y.box m.v
  boxes (s):(y s).box m.v
  portrait {s}:s.Good k.f→k.Portrait s Y (y s)
  restriction {s u}:s.Good k.f→u.Good k.f→u≤ s→z.arcFlags s u (y s)=y u
  compat {r s t}:Solid r z m→s.Good k.f→t.Good k.f →
    r.Fits z s→ r.Fits z t → ∀ a,(HX.EqAt (NSA.Scale.eye (m) _) ((r.φ z s (y s)).cut a) ((r.φ z t (y t)).cut a))
set_option synthInstance.maxSize 2048 in
def LitFrom (k:Setup z) (m:Scale) (ε lam:(NSA.fixed ℝ)) (X Y:k.space.Flag):Prop :=
  0≤lam∧(pinGrow (2) (lam) (1)) ∧
  ∀ w,0<w→w≤ε→m.Mod w⁻¹ →
  ∃ A,k.Pilot w X A ∧
  ∀ F:(z.V w).Flag,F.box (20*m.v) →
    (pinLe (m.v) (prox k lam X Y) ((-(z.sec w).dg F/z.G.res w).val+lam*(F.nd A).val^2/2+ε^3))
variable {I:Type}
set_option synthInstance.maxSize 2048 in
abbrev side (Q:Board z I) (y: ∀ s,(z.X s).Flag) (L:Q.Flags) (i:I):Side z :=
  ⟨Q.s i,Q.d i,y (Q.s i),L i⟩
set_option synthInstance.maxSize 2048 in
structure Flash (k:Setup z) (m:Scale) (p:HPrime) (ε ξ η:(NSA.fixed ℝ))
    (Q:Board z (I×Bool)) (y: ∀ s,(z.X s).Flag) (L:Q.Flags):Prop where
  range:m<k.g
  photo:Photo z m p ε ξ
  blur:0≤η∧(pinGrow (2) (η) (1))
  fair:Q.Fair ε
  bonds (i):Bond p (Q.s (i,true)) (Q.s (i,false))
  matched (i):Q.p (i,true)=Q.p (i,false)
  span: ∃ a,0<a ∧ ∀ i,a≤(Q.s (i,true)).a∧(Q.s (i,true)).b≤a*p.num
  stable (i a):z.Stable (Q.s i) k.f ((L i).cut a)
  nudge (i):(L i).Nudged (y (Q.s i)) (Q.d i)
  demo (i):Demonstrated p m (side Q y L (i,true)) (side Q y L (i,false)) ε ξ η
set_option synthInstance.maxSize 2048 in
class Resonance:Prop where
  echo {z:Station} {k:Setup z} {I:Type} [Fintype I]
    {m:Scale} {p:HPrime} {ε ξ η lam:(NSA.fixed ℝ)}
    {Q:Board z (I×Bool)} {y: ∀ s,(z.X s).Flag} {L:Q.Flags}
    {X Y:k.space.Flag}
    (fl:k.Flash m p ε ξ η Q y L) (center:k.Backdrop m Y y)
    (prox:k.LitFrom m ε lam X Y) :
    Q.Ideal ε (fun i=>y (Q.s i)) L ∧
    ∀ᶠ b in Swell,Q.Echo k m ε lam b (4*η) X Y (fun i=>y (Q.s i)) L
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Fund
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
set_option synthInstance.maxSize 2048 in
structure Fund (k:Setup z) (m:Scale) (p:HPrime) (w:(NSA.fixed ℝ)) (Z:k.space.Flag) where
  I:(fieldOf z p w 1).Flag
  range:m<k.g
  screen:Screen z p w 1
  small:m.Mod p.num
  width:0<w∧m.Mod w∧m.Mod w⁻¹
  flags:Z.Fits m
  fits:I.Fits m
  backs:k.Illuminates p w Z I
  can {s}:s.Good k.f → ∃ V,k.Portrait s Z V∧k.Receives s Z V∧V.Fits m
namespace Fund
variable {m:Scale} {p:HPrime} {w:(NSA.fixed ℝ)} {Z:k.space.Flag} (f:k.Fund m p w Z)
set_option synthInstance.maxSize 2048 in
def image (a b:(NSA.fixed ℝ)):(((Aperture.mk p a b w 1)).chamber z).Flag :=
  (((Aperture.mk p a b w 1)).viewer_surj z).push f.I
set_option synthInstance.maxSize 2048 in
def grant (a b:(NSA.fixed ℝ)):z.G.R :=
  ((((Aperture.mk p a b w 1)).chamber z).dim*Z.ntr-(f.image a b).tr)/z.G.res w
set_option synthInstance.maxSize 2048 in
def balance:=Z.ntr-f.I.tr/z.G.res w
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 980000 in
theorem legal_image:Legal f.image:=by
  refine legal_fun fun _ X x=>plot_fun fun I r Y y=>?_
  have u:=((((Aperture.legal_mk.map (legal_auto p I)).app (x.reindex r)).app y).app (legal_auto w I)).app (legal_auto (1:fixed ℝ) I)
  have h:=(legal_viewer (z:=z)).map u
  have a:=(legal_chamber z).map u
  have b:=(Hom.Surjective.legal_push.map (legal_auto (fieldOf z p w 1) I)).app a
  have c:=b.app h
  exact (c.app (plot_proof (fun i=>viewer_surj z (Aperture.mk p (X (r i)) (Y i) w 1)))).app (legal_auto f.I I)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem legal_grant:Legal f.grant:=by
  refine legal_fun fun _ X x=>plot_fun fun I r Y y=>?_
  have u:=((((Aperture.legal_mk.map (legal_auto p I)).app (x.reindex r)).app y).app (legal_auto w I)).app (legal_auto (1:fixed ℝ) I)
  have d:=(legal_chamber z).map u
  have e:=(f.legal_image.map (x.reindex r)).app y
  exact (Scale.legal_div_const (z.G.res w)).map ((Scale.legal_sub.map
    ((Scale.legal_mul.map (Obj.legal_dim.map d)).app (legal_auto Z.ntr I))).app ((Flag.legal_tr.map d).app e))
variable {a b x:(NSA.fixed ℝ)}
include f
set_option synthInstance.maxSize 2048 in
private theorem mg66:m<z.G:=lt_of_lt_of_le f.range (k.gaps.2.1.le.trans (k.fu37.trans z.ug35))
theorem pos:0<z.G.res w:=lt_of_le_of_ne (B35.nonneg (f.width.2.1.mono f.mg66.le) f.width.1.le)
  (Ne.symm (p66unit f.width.1 (f.width.2.1.mono f.mg66.le) (f.width.2.2.mono f.mg66.le)))
set_option synthInstance.maxSize 2048 in
theorem cut_image (t):((f.image a b).cut t).dim =
    ((focus z p w 1 a b).image (f.I.cut t)).dim:=by
  rw [image,(viewer_surj z ((Aperture.mk p a b w 1))).cut_push,viewer_dim]
set_option synthInstance.maxSize 2048 in
theorem full (ha:0<a):f.grant a (a*p.num)=f.balance:=by
  have e:(f.image a (a*p.num)).tr=f.I.tr:=by
    unfold image
    simp -failIfUnchanged (disch:=exact Sub.legal_dim.app (legal_all _)) only [HX.Obj.Flag.lift_layer,HX.Obj.Flag.tr,←Piece.integral_add]; apply Piece.Layer.both; intro t; simp -failIfUnchanged only [Piece.Layer.Rule.Goal,HX.Obj.Flag.density_val,Piece.add_val]
    rw [← (viewer_surj z ((Aperture.mk p a ((a*p.num)) w 1))).push_zero,(viewer_surj z ((Aperture.mk p a ((a*p.num)) w 1))).cut_push,(viewer_surj z ((Aperture.mk p a ((a*p.num)) w 1))).cut_push,
      viewer_dim,viewer_dim]
    dsimp only
    rw [f.screen.focus_full ha,Screen.image_id,Screen.image_id]
  rw [grant,balance,e,f.screen.chamber_dim (Shell.full p ha),Shell.fraction_full p ha,
    mul_one,one_mul,sub_div,mul_div_cancel_left₀ _ f.pos.ne']
set_option synthInstance.maxSize 2048 in
theorem grows (s:Shell p a b) (ax:a≤x) (xb:x≤b) :
    f.grant a x+f.grant x b≤f.grant a b:=by
  unfold grant
  rw [f.screen.chamber_dim_step s ax xb,add_mul,←add_div,
    sub_add_sub_comm,div_le_div_iff_of_pos_right f.pos,sub_le_sub_iff_left]
  simp -failIfUnchanged (disch:=exact Sub.legal_dim.app (legal_all _)) only [HX.Obj.Flag.lift_layer,HX.Obj.Flag.tr,←Piece.integral_add]; apply Piece.Layer.both; intro t; simp -failIfUnchanged only [Piece.Layer.Rule.Goal,HX.Obj.Flag.density_val,Piece.add_val]
  rw [Flag.cut_zero,Flag.cut_zero,Flag.cut_zero]
  rw [cut_image,cut_image,cut_image]
  split
  · rw [Sub.dim_top,Sub.dim_top,Sub.dim_top,f.screen.chamber_dim_step s ax xb,
      sub_add_sub_comm,sub_le_sub_iff_right]
    exact f.screen.dim_image_step s ax xb _
  · simpa using f.screen.dim_image_step s ax xb _
set_option synthInstance.maxSize 2048 in
theorem image_fits (a b):(f.image a b).Fits m :=
  f.fits.map (viewer_surj z ((Aperture.mk p a b w 1))).cutMap
set_option synthInstance.maxSize 2048 in
theorem tiny (s:Shell p a b) (t:m.Tiny (fraction p a b)) :
    pinEq (z.G.res m.v) (f.grant a b) (0):=by
  let V:=((Aperture.mk p a b w 1)).chamber z
  have d:m.Tiny V.dim.val:=by
    rw [show V.dim=_ from f.screen.chamber_dim s]
    rw [one_mul,mul_comm w]
    have q:=t.mul_mod f.width.2.1
    simpa only [sub_sub_cancel] using q.sub (Scale.Tiny.mono (Scale.res_approx (q.mod.mono f.mg66.le)) f.mg66.le)
  have v:m.Tiny V.volumeUnit.val:=by
    rw [Obj.volumeUnit]
    rcases le_total V.dim (z.G.res z.G.v⁻¹) with h|h
    · rw [max_eq_right h]
      have q:=B35.bigInv (Scale.lt_def.mp f.mg66)
      simpa only [sub_sub_cancel] using q.sub (Scale.Tiny.mono (Scale.res_approx (q.mod.mono f.mg66.le)) f.mg66.le)
    · rw [max_eq_left h]; exact d
  have e:(f.image a b).tr=(f.image a b).ntr*V.volumeUnit:=by
    rw [Flag.ntr_eq,div_mul_cancel₀ _ V.volumeUnit_pos.ne']
  rw [grant,e]
  change pinEq (_) ((V.dim*_-_)/_) (_)
  apply (C38.same f.mg66.le).mpr
  rw [Scale.R.val_zero,Scale.R.val_div,Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_mul,mul_comm (f.image a b).ntr.val,div_eq_mul_inv]
  have u:=B35.resMod f.mg66.le f.width.2.2
  rw [Scale.res_inv (f.width.2.1.mono f.mg66.le) (fun q=>by
    have h:=q.mul_mod (f.width.2.2.mono f.mg66.le)
    rw [mul_inv_cancel₀ f.width.1.ne'] at h
    exact h (Grow.refl _)),Scale.R.val_inv] at u
  change m.Tiny (_-0)
  rw [sub_zero]
  exact ((d.mul_mod f.flags.ntr).sub (v.mul_mod (f.image_fits a b).ntr)).mul_mod u
set_option synthInstance.maxSize 2048 in
theorem lights {h} (u:((Aperture.mk p a b w 1)).CanTrim z w h)
    {s V} (t:(Aperture.mk p a b w h).Fits z s) (v:V.Fits m) (l:k.Receives s Z V) :
    pinEq (z.G.res m.v) ((u.trim_surj.push (f.image a b)).over ((Aperture.mk p a b w h).φ z s V)) (
          0):=by
  have g:=f.range
  have dh:(Aperture.mk p a b w h).depth z≤barLength z 1:=u.depth
  have eq:(((Aperture.mk p a b w 1)).trim z w h).comp (((Aperture.mk p a b w 1)).viewer z)
      = t.ok.panelBar dh:=by
    apply cancel_epi (toBar_surjective ..)
    rw [Hom.comp_assoc,viewer_toBar,u.trim_depth_panel]
    exact (t.ok.panelBar_toBar dh).symm
  simp -failIfUnchanged only [HX.Obj.Flag.over_layer]; apply Piece.Layer.left; intro c; simp -failIfUnchanged only [Piece.Layer.Rule.Goal,HX.Obj.Flag.overDensity_val]
  by_cases q:m.Mod c
  · right
    rw [u.trim_surj.cut_push,image,(viewer_surj z ((Aperture.mk p a b w 1))).cut_push,
      ←Hom.image_comp,eq,t.cut_φ]
    refine ⟨(C38.same f.mg66.le).mpr ?_,C38.rise f.mg66.le q⟩
    rw [Piece.zero_val,Scale.R.val_zero]
    change m.Tiny (_-0)
    rw [sub_zero]
    exact Scale.Tiny.mono (f.backs l t dh c).tiny (f.range.trans k.gaps.2.1).le
  · left
    have i:(u.trim_surj.push (f.image a b)).Fits m:=(f.image_fits a b).map _
    rw [i.far q,(t.φFits v).far q,Sub.leak_self,Piece.zero_val]
set_option synthInstance.maxSize 2048 in
theorem leads {s V}
    (t:((Aperture.mk p a b w 1)).Fits z s) (v:V.Fits m) (l:k.Receives s Z V) :
    pinEq (z.G.res m.v) ((f.image a b).over (((Aperture.mk p a b w 1)).φ z s V)) (0):=by
  have u:((Aperture.mk p a b w 1)).CanTrim z w 1:=⟨t.ok,f.width.1.le,le_rfl,zero_le_one,le_rfl⟩
  have e:u.trim_surj.push (f.image a b)=f.image a b:=by
    apply HX.Obj.Flag.ext; intro c
    rw [u.trim_surj.cut_push,t.ok.trim_self,Screen.image_id]
  exact e ▸ (f.lights u t v l)
end Fund
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Scene
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
set_option synthInstance.maxSize 2048 in
structure Scene (k:Setup z) where
  m:Scale
  p:HPrime
  ε:(NSA.fixed ℝ)
  ξ:(NSA.fixed ℝ)
  w:(NSA.fixed ℝ)
  q:(NSA.fixed ℝ)
  η:(NSA.fixed ℝ)
  h:(NSA.fixed ℝ)
  range:m<k.g
  photo:Photo z m p ε ξ
  width:0<w∧pinMuch (2) (w) (h)∧m.Mod w⁻¹
  target:0<h∧pinMuch (2) (h) (ε)∧pinMuch (2) (ε*ξ) (h)
  blur:0≤η∧pinGrow (2) (η) (1)
  speed:0<q∧pinGrow (q) (ε) (h)
namespace Scene
set_option synthInstance.maxSize 2048 in
theorem trigger (f:Scene k):f.m<k.g∧Photo z f.m f.p f.ε f.ξ ∧
    (0<f.w∧pinMuch (2) (f.w) (f.h)∧f.m.Mod f.w⁻¹) ∧
    (0<f.h∧pinMuch (2) (f.h) (f.ε)∧pinMuch (2) (f.ε*f.ξ) (f.h)) ∧
    (0≤f.η∧pinGrow (2) (f.η) (1)) ∧
    (0<f.q∧pinGrow (f.q) (f.ε) (f.h)) :=
  ⟨f.range,f.photo,f.width,f.target,f.blur,f.speed⟩
variable (f:Scene k)
set_option synthInstance.maxSize 2048 in
structure Still (s:Slot) (X:(z.X s).Flag):Prop where
  fits:X.Fits f.m
  stable (t):z.Stable s k.f (X.cut t)
set_option synthInstance.maxSize 2048 in
structure Face (e:Side z):Prop where
  size:Sized f.ε 1 e.s
  radius:0<e.d∧pinGrow (2) (e.d) (f.ε)∧pinGrow (2) (f.ε) (e.d)
  nudge:e.L.Nudged e.y e.d
  base:f.Still e.s e.y
  vote:f.Still e.s e.L
set_option synthInstance.maxSize 2048 in
structure Pair (l r:Side z):Prop where
  left:f.Face l
  right:f.Face r
  bond:Bond f.p l.s r.s
  diag:Illuminated f.p f.m l r f.q f.ε f.ξ f.η f.w
variable {f}
section
variable {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b c d:K}
private lemma up66 (n:0≤a) (h:a≤b):Grow 2 a b:=
  Grow.of_abs_le ((abs_of_nonneg n).le.trans (h.trans (le_abs_self _)))
private lemma reverse66 (p:a≠0) (q:b≠0) (h:Grow 2 a b):Grow 2 b⁻¹ a⁻¹:=by
  have k:=h.mul (show Grow 2 (a⁻¹*b⁻¹) (a⁻¹*b⁻¹) from Grow.refl _)
  rwa [show a*(a⁻¹*b⁻¹)=b⁻¹ by field_simp,show b*(a⁻¹*b⁻¹)=a⁻¹ by field_simp] at k
private lemma less66 (u:pinMuch 2 a b) (v:Grow 2 c d) (w:d≠0):pinMuch 2 (a*c) (b*d):=by
  intro h
  have l:=Grow.trans h ((Grow.refl a).mul v)
  have i:=l.mul (Grow.refl d⁻¹)
  rw [mul_assoc,mul_inv_cancel₀ w,mul_one,mul_assoc,mul_inv_cancel₀ w,mul_one] at i
  exact u i
private lemma lax66 (n:a-b≤c) (h:pinMuch 2 c d):Lax d a b:=by
  rcases le_total a b with j|j
  · exact Or.inl j
  exact Or.inr (Grow.trans_much (up66 (sub_nonneg.mpr j) n) h)
private lemma lessbound66 (h:|a|≤b) (t:pinMuch 2 b c):pinMuch 2 a c:=
  Grow.trans_much (Grow.of_abs_le (h.trans (le_abs_self _))) t
private lemma sqgrow66 (h:Grow 2 (a^2) (b^2)):Grow 2 a b:=by
  obtain ⟨n,w⟩:=h
  refine ⟨n,?_⟩
  have v:1≤Growth.scale (2:K)^n:=one_le_pow₀ (one_le_two.trans (le_max_left ..))
  rw [abs_pow,abs_pow] at w
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans v) (abs_nonneg _))
  rw [mul_pow]
  exact w.trans (mul_le_mul_of_nonneg_right (show Growth.scale (2:K)^n≤(Growth.scale (2:K)^n)^2 by nlinarith only [v]) (sq_nonneg _))
end
private lemma nt66 {G:Scale} {y:fixed ℝ} (p:0<y) (h:G.Mod y⁻¹):¬G.Tiny y:=by
  intro t
  have j:=t.mul_mod h
  rw [mul_inv_cancel₀ p.ne'] at j
  exact j (Grow.refl _)
private lemma eps66 (f:Scene k):z.G.Mod f.ε:=Grow.weaken (Much.grow f.photo.2.2.2.2.1)
private lemma epinv66 (f:Scene k):z.G.Mod f.ε⁻¹:=f.photo.2.2.2.2.2.1.mono (f.photo.1.trans z.ug35)
private lemma h66 (f:Scene k):z.G.Mod f.h:=Grow.trans (Grow.weaken (Much.grow f.target.2.1)) f.eps66
private lemma hinv66 (f:Scene k):z.G.Mod f.h⁻¹:=
  Grow.trans (Grow.weaken (reverse66 f.width.1.ne' f.target.1.ne' (Much.grow f.width.2.1)))
    (f.width.2.2.mono (f.photo.1.trans z.ug35))
private lemma ep66 (f:Scene k):0<z.G.res f.ε:=
  lt_of_le_of_ne (B35.nonneg f.eps66 f.photo.2.2.2.1.le) (Ne.symm (p66unit f.photo.2.2.2.1 f.eps66 f.epinv66))
private lemma hless66 (f:Scene k):pinMuch 2 (z.G.res f.h) (z.G.res f.ε):=
  ((Foam.Matches.of_res z.G _ f.h66).iff_much (Foam.Matches.of_res _ _ f.eps66)
    (Foam.Matches.ofNat _ 2) (nt66 f.photo.2.2.2.1 f.epinv66)).mpr f.target.2.1
set_option synthInstance.maxSize 2048 in
theorem Still.arc {s u X} (x:f.Still s X) (live:z.Live s) (sub:u≤ s) :
    f.Still u (z.arcFlags s u X) where
  fits:=by rw [z.arcFlags_eq live sub]; exact x.fits.map _
  stable t:=by
    rw [z.cut_arcFlags live sub]
    exact (x.stable t).res_image live (k.fu37.trans z.gaps_d.1.le) sub
set_option synthInstance.maxSize 2048 in
theorem Still.soft {s X} (x:f.Still s X) (t):z.Stable s f.m (X.cut t) :=
  (x.stable t).weaken (f.range.trans k.gaps.2.1).le
namespace Face
variable {e:Side z} (a:f.Face e) {u:Slot}
include a
set_option synthInstance.maxSize 2048 in
theorem good:e.s.Good f.m:=f.photo.parent a.size
set_option synthInstance.maxSize 2048 in
theorem live:z.Live e.s:=z.live (Slot.later35 a.good.1 f.photo.1)
set_option synthInstance.maxSize 2048 in
theorem bound (sub:u≤e.s) :
    pinGrow (2) ((e.base u).nd (e.vote u)) (z.G.res f.ε):=by
  have m:(e.vote u).Nudged (e.base u) e.d:=by
    unfold Side.vote Side.base
    rw [z.arcFlags_eq a.live sub]
    exact a.nudge.map _
  rw [Flag.nd_comm]
  have dm:z.G.Mod e.d:=Grow.trans a.radius.2.1.weaken f.eps66
  have dn:=B35.nonneg dm a.radius.1.le
  have q:=m.nd_sq dm
  have i:=m.nd₁ dm
  rw [max_eq_left dn] at i
  have l:=q.trans (mul_le_mul_of_nonneg_left i dn)
  rw [←sq] at l
  exact (up66 ((e.vote u).nd_nonneg _) (le_of_sq_le_sq l dn)).trans
    (((Foam.Matches.of_res _ _ dm).iff_grow (Foam.Matches.of_res _ _ f.eps66)
      (Foam.Matches.ofNat _ 2) (nt66 f.photo.2.2.2.1 f.epinv66)).mpr a.radius.2.1)
set_option synthInstance.maxSize 2048 in
theorem correction (size:Sized f.ε f.ξ u) (sub:u≤e.s) :
    let X:=e.base u
    let Y:=e.vote u
    let W:=z.weave u
    let d:=(W X).nd (W Y)
    pinGrow (2) (d) (z.G.res f.ε) ∧
    (OAI.NumberTheory.RankCircuits.Square.Prism.Lax (z.G.res f.ε*z.G.res f.h) (d^2) (X.nd Y^2)) ∧
    pinMuch (2) ((W X).ntr-(W Y).ntr-(X.ntr-Y.ntr)) (z.G.res f.h):=by
  dsimp only
  have i:=z.weftOK (Slot.good37 (f.photo.good size) f.photo.1)
  have em:Grow 2 (u.b/u.a-1) f.ξ:=
    (up66 (ratio u).1 (ratio u).2).trans (by simpa only [one_mul] using B35.twice.mul size.2.2.2.2.2)
  have m:z.G.Mod (u.b/u.a):=B35.down (B35.twoMod _) (div_pos u.b_pos u.a_pos).le (Slot.de37 u)
  have r:pinMuch (2) ((z.G.res (u.b/u.a)-1)*z.G.res f.ε) (z.G.res f.h):=by
    apply ((((Foam.Matches.of_res z.G _ m).sub (Foam.Matches.one _)).mul (Foam.Matches.of_res _ _ f.eps66)).iff_much
      (Foam.Matches.of_res _ _ f.h66) (Foam.Matches.ofNat _ 2) (nt66 f.target.1 f.hinv66)).mpr
    rw [mul_comm]
    exact Grow.trans_much ((Grow.refl _).mul em) f.target.2.2
  have b:=a.bound sub
  have c:=(i.nd_sq (e.base u) (e.vote u)).1
  have j:=Grow.trans_much ((Grow.refl (z.G.res (u.b/u.a)-1)).mul b) r
  have l:=less66 j b f.ep66.ne'
  rw [mul_assoc,←sq,mul_comm (z.G.res f.h)] at l
  have step:=sub_mul (z.G.res (u.b/u.a)) 1 ((e.base u).nd (e.vote u)^2)
  rw [one_mul] at step
  have m1:Grow 2 (z.G.res (u.b/u.a)) 1:=by
    exact ((Foam.Matches.of_res _ _ m).iff_grow (Foam.Matches.one _) (Foam.Matches.ofNat _ 2) (fun t=>t (Grow.refl _))).mpr
      ((up66 (div_pos u.b_pos u.a_pos).le (Slot.de37 u)).trans B35.twice)
  refine ⟨sqgrow66 ((up66 (sq_nonneg _) c).trans (by simpa only [one_mul] using m1.mul (b.pow 2))),
    lax66 (sub_le_iff_le_add.mpr (by rw [step,sub_add_cancel];exact c)) l,?_⟩
  exact lessbound66 (i.abs_ntr (e.base u) (e.vote u))
    (Grow.trans_much ((Grow.refl _).mul ((up66 ((e.base u).nd₁_nonneg _) ((e.base u).nd₁_le_nd _)).trans b)) r)
set_option synthInstance.maxSize 2048 in
structure Readings (f:Scene k) (e:Side z) (r:Aperture)
    (u:Slot) (B C:(r.chamber z).Flag):Prop where
  trace:pinMuch (2) ((e.base u).ntr-(e.vote u).ntr) (z.G.res f.h)
  trace_h:pinMuch (2) ((z.weave u (e.base u)).ntr-(z.weave u (e.vote u)).ntr) (z.G.res f.h)
  bound:pinGrow (2) ((z.weave u (e.base u)).nd (z.weave u (e.vote u))) (z.G.res f.ε)
  trace_C:pinMuch (2) (B.ntr-C.ntr) (z.G.res f.h)
  cast:pinMuch (2) ((e.castVote r u).nowe C 0) (z.G.res f.h)
  left:pinMuch (2) (B.ntail C (-e.ρ)) (z.G.res f.h)
  right:pinMuch (2) (C.ntail B (-e.ρ)) (z.G.res f.h)
  power:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (z.G.res f.ε*z.G.res f.h) ((z.weave u (e.base u)).nd (z.weave u (e.vote u))^2) (
          B.nd C^2)
omit a in
private lemma br66 {G:Scale} {x:fixed ℝ} (p:0<x) (m:G.Mod x) (i:G.Mod x⁻¹) :
    Grow 2 (G.res x).val x∧Grow 2 x (G.res x).val:=by
  have w:=Much.abs_lt ((Scale.Tiny.mul_mod (Scale.res_approx m) (B35.twoMod G)).mul_mod i)
  rw [abs_one,abs_mul,abs_inv,abs_of_pos p,←div_eq_mul_inv,div_lt_iff₀ p,one_mul] at w
  obtain ⟨l,r⟩:=abs_lt.mp w
  have q:=D37.lo (B35.nonneg m p.le)
  have u (z:fixed ℝ):Grow 2 (2*z) z:=by simpa only [one_mul] using B35.twice.mul (Grow.refl z)
  exact ⟨(up66 q (show (G.res x).val≤2*x by linarith only [l,p])).trans (u x),
    (up66 p.le (show x≤2*(G.res x).val by linarith only [r])).trans (u _)⟩
omit a in
private lemma fast66 (f:Scene k):Grow f.q (z.G.res f.ε).val (z.G.res f.h).val:=
  Grow.trans (br66 f.photo.2.2.2.1 f.eps66 f.epinv66).1.weaken
    (Grow.trans f.speed.2 (br66 f.target.1 f.h66 f.hinv66).2.weaken)
omit a in
private lemma pay66 {q b c x:fixed ℝ} (p:0<b) (t:Grow q b c) (e:pinMuch q (x/b) 1):pinMuch 2 x c:=by
  intro h
  have j:=(t.trans h.weaken).mul (Grow.refl b⁻¹)
  rw [mul_inv_cancel₀ p.ne',←div_eq_mul_inv] at j
  exact e j
omit a in
private lemma rate66 {f:Scene k} {x:z.G.R}
    (e:pinEq f.q (x/z.G.res f.ε).val 0):pinMuch 2 x (z.G.res f.h):=by
  rw [pinEq,sub_zero,Scale.R.val_div] at e
  exact pay66 (D37.positive38 f.ep66) (fast66 f) e
omit a in
set_option maxHeartbeats 650000 in
private lemma castPrice66 {f:Scene k} {d:fixed ℝ} {u:Slot} {p:HPrime}
    (sz:Sized f.ε f.ξ u) (a:Grow 2 d f.ε):
    Grow 2 (d/f.ε*(f.w/(u.t*p.log))*(z.G.res f.ε).val) f.w:=by
  let E:=(z.G.res f.ε).val
  let y:=d/f.ε*(f.w/(u.t*p.log))
  have et:=f.photo.2.2.2.1
  have i:Grow 2 p.log⁻¹ 1:=(up66 (inv_pos.mpr p.log_pos).le
    ((inv_le_comm₀ p.log_pos zero_lt_two).mpr (by simpa only [one_div] using p.log_bounds.1))).trans B35.twice
  have d1:Grow 2 (d/f.ε) 1:=by
    rw [div_eq_mul_inv]
    simpa only [mul_inv_cancel₀ et.ne'] using a.mul (Grow.refl f.ε⁻¹)
  have m:Grow 2 E u.t:=(br66 et f.eps66 f.epinv66).1.trans sz.2.2.1
  have u1:Grow 2 (E/u.t) 1:=by
    rw [div_eq_mul_inv]
    simpa only [mul_inv_cancel₀ u.t_pos.ne'] using m.mul (Grow.refl u.t⁻¹)
  have y1:Grow 2 (y*E) f.w:=by
    have j:=((d1.mul i).mul u1).mul (Grow.refl f.w)
    rw [one_mul,one_mul,one_mul] at j
    have e:y*E=d/f.ε*p.log⁻¹*(E/u.t)*f.w:=by
      unfold y
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [e];exact j
  exact y1
omit a in
set_option maxHeartbeats 650000 in
private lemma cast66 {f:Scene k} {d:fixed ℝ} {u:Slot} {p:HPrime} {x:z.G.R}
    (sz:Sized f.ε f.ξ u) (a:Grow 2 d f.ε) (n:0≤x)
    (c:pinLe f.q (x/z.G.res f.ε).val (d/f.ε*(f.w/(u.t*p.log)))):pinMuch 2 x (z.G.res f.h):=by
  let E:=(z.G.res f.ε).val
  let y:=d/f.ε*(f.w/(u.t*p.log))
  have ep:0<E:=D37.positive38 f.ep66
  have et:=f.photo.2.2.2.1
  have y1:Grow 2 (y*E) f.w:=castPrice66 (p:=p) sz a
  have tiny:pinMuch 2 (y*E) (z.G.res f.h).val:=
    Grow.trans_much y1 (Much.trans_grow f.width.2.1 (br66 f.target.1 f.h66 f.hinv66).2)
  rw [pinLe,Scale.R.val_div] at c
  have b:pinMuch 2 (max (x.val/E-y) 0 * E) (z.G.res f.h).val:=
    pay66 ep (fast66 f) (by rw [mul_div_cancel_right₀ _ ep.ne'];exact c)
  have le:x.val≤ max (x.val/E-y) 0*E+y*E:=by
    rw [←add_mul,←div_le_iff₀ ep]
    exact sub_le_iff_le_add.mp (le_max_left ..)
  change pinMuch (2:fixed ℝ) x.val (z.G.res f.h).val
  exact Grow.trans_much (up66 (D37.lo n) le) (Much.add b tiny)
omit a in
private lemma sq66 {f:Scene k} {x y:z.G.R}
    (e:pinLe f.q ((x-y)/(z.G.res f.ε)^2).val 0):Lax (z.G.res f.ε*z.G.res f.h) x y:=by
  rcases le_total x y with l|l
  · exact Or.inl l
  have ep:=D37.positive38 f.ep66
  have w:=D37.lo (sub_nonneg.mpr l)
  rw [pinLe,Scale.R.val_div,Scale.R.val_pow,sub_zero,max_eq_left (div_nonneg w (sq_nonneg _))] at e
  have j:=(Grow.refl (g:=f.q) (z.G.res f.ε).val).mul (fast66 f)
  rw [←sq] at j
  right
  change pinMuch 2 (x-y).val (z.G.res f.ε*z.G.res f.h).val
  rw [Scale.R.val_mul]
  exact pay66 (sq_pos_of_pos ep) j e
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 830000 in
theorem read (size:Sized f.ε f.ξ u) (sub:u≤e.s)
    {r B C} (w:r.w=f.w)
    (test:e.Test f.q f.ε r u B C) :
    Readings f e r u B C:=by
  obtain ⟨i,j,c,l,h,p⟩:=test
  rw [w] at c
  obtain ⟨b,q,t⟩:=a.correction size sub
  have tr:pinMuch (2) ((e.base u).ntr-(e.vote u).ntr) (z.G.res f.h):=
    Grow.trans_much (Grow.of_abs_le (abs_sub_comm _ _).le) (rate66 (f:=f) i)
  refine ⟨tr,?_,b,Grow.trans_much (Grow.of_abs_le (abs_sub_comm _ _).le) (rate66 (f:=f) j),?_,
    rate66 (f:=f) l,rate66 (f:=f) h,q.trans (sq66 (f:=f) p)⟩
  · have ans:=Much.add t tr
    rw [sub_add_cancel] at ans
    exact ans
  · exact cast66 (p:=r.p) size a.radius.2.1 ((e.castVote r u).nowe_nonneg C 0) c
end Face
set_option synthInstance.maxSize 2048 in
def SmallMeans
    (f:Scene k) (e:Side z) (u:Slot):Prop :=
  pinMuch (2) ((e.base u).ntr-(e.vote u).ntr) (z.G.res f.h) ∧
  pinMuch (2) ((z.weave u (e.base u)).ntr-(z.weave u (e.vote u)).ntr) (z.G.res f.h)
namespace Pair
variable {l r:Side z} (p:f.Pair l r) {u v:Slot}
include p
set_option synthInstance.maxSize 2048 in
theorem means (c:Cell f.ξ l.s r.s u v) :
    f.SmallMeans l u∧f.SmallMeans r v:=by
  obtain ⟨_,d,_⟩:=p.diag
  obtain ⟨a,b,_⟩:=d u v c
  obtain ⟨s,t⟩:=c.sizes p.left.size p.right.size
  have i:=p.left.read s c.left.le (by rfl) a
  have j:=p.right.read t c.right.le (by rfl) b
  exact ⟨⟨i.trace,i.trace_h⟩,j.trace,j.trace_h⟩
end Pair
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.VF.Talus
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI]
variable {z:Archive} {s:Slot} {x y:(NSA.fixed ℝ)} {p:HPrime} {o:Output z}
open Square.Curve
set_option synthInstance.maxSize 2048 in
structure Talus (o:Output z) (k:SQ.Setup z.main)
    (c w r:z.main.G.R) (U:k.space.Sub):Prop where
  dawn:Dawn o
  post:Post z k
  c0:0≤c
  cm:k.f.Mod c.val
  wm:k.f.Mod w.val
  r0:0<r
  rm:k.J.Mod (r⁻¹).val
  crest:k.globalSec.Crest (o.K k.len) c w r U
namespace Talus
variable {k:SQ.Setup z.main} {c w r:z.main.G.R} {U:k.space.Sub}
  (t:Talus o k c w r U)
include t
set_option synthInstance.maxSize 2048 in
lemma high:k.globalSec.pressure (o.K k.len) c w U =
    k.globalSec.peak (o.K k.len) c w:=t.crest.high t.r0.le
set_option synthInstance.maxSize 2048 in
lemma fixed:k.Fixed U:=by
  intro n hn
  have fJ:k.f≤k.J:=k.fw38.le.trans k.wj38
  have fit:=(t.dawn.boxK k.len).fits (t.post.amp.mono fJ)
  apply Obj.Sub.leAt_eye.mpr
  apply t.crest.land' (t.post.J_gS.trans (gS_G z)) t.r0 t.rm t.high
  exact Bundle.duct _ _ w (k.ju37.trans (z.main.ur35.trans z.main.roof.gaps.2.1.le)) t.c0 (t.cm.mono fJ) fit fit
    (fun u=>(t.dawn.fixed t.post u n hn).tiny) (k.global_ver hn).2
set_option synthInstance.maxSize 2048 in
omit t [PlaceAPI] in
def rate (c w:z.main.G.R):=2*c*z.main.G.res amplitude + |w|
set_option synthInstance.maxSize 2048 in
lemma regular:k.Regular (rate c w).val U:=by
  have m:z.main.G.Mod amplitude:=t.post.amp.mono (t.post.f_gS.trans (gS_G z))
  have p:0≤z.main.G.res amplitude:=B35.nonneg m (Q_pos _).le
  have r0:0≤rate c w:=add_nonneg (mul_nonneg (mul_nonneg (by norm_num) t.c0) p) (abs_nonneg w)
  refine ⟨t.fixed,by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr r0,?_,fun Z=> ?_⟩
  · unfold rate
    rw [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_abs]
    exact (((B35.twoMod k.f).mul t.cm).mul (B35.resMod (t.post.f_gS.trans (gS_G z)) t.post.amp)).add t.wm.abs
  have h:=k.globalSec.pressure_slope (o.K k.len) c w t.c0 (t.dawn.boxK _) m U Z
  have e:k.globalSec.d Z≤k.globalSec.d U+rate c w*U.delta Z:=by
    unfold rate
    linarith only [(abs_le.mp h).2,t.high,k.globalSec.pressure_le (o.K k.len) c w Z]
  have a:=Scale.R.val_le.mpr e
  rw [Scale.R.val_add,Scale.R.val_mul] at a
  exact B35.le a
variable {V:(z.main.V x).Sub}
set_option synthInstance.maxSize 2048 in
lemma lands (rx:Regular x) (le:x≤k.len)
    (mx:(z.main.sec x).pressure (o.K x) c w V=(z.main.sec x).peak (o.K x) c w) :
    (HX.LeAt (NSA.Scale.eye (gS) _) (V) (k.source x U)):=by
  apply Hom.image_leAt.mp
  apply Obj.Sub.leAt_eye.mpr
  apply t.crest.land' (gS_G z) t.r0 (t.rm.mono t.post.J_gS) mx
  have h:=(rx.width z).pass (t.post.len.width z) (AlmostLE.of_le le)
  have l:=live_pin z (good_pin t.post.B_good)
  have e:=z.main.ev_vx l h
  rw [z.main.ver_one l,z.main.ev_self l,Hom.id_comp,Hom.id_comp] at e
  rw [← e]
  exact t.dawn.ductK rx t.post.len w t.c0 (t.cm.mono t.post.f_gS)
    ⟨1,z.main.scalar_one.symm⟩ h
set_option synthInstance.maxSize 2048 in
omit t [PlaceAPI] in
private lemma width_pos66 {G:Scale} (g:gS≤G) (rx:Regular x):0<G.res x:=
  lt_of_le_of_ne (B35.nonneg (rx.2.1.mono g) rx.1.le) (Ne.symm (p66unit rx.1 (rx.2.1.mono g) (rx.2.2.mono g)))
omit t [PlaceAPI] in
private lemma inv_width66 {G:Scale} (g:gS≤G) (rx:Regular x):gS.Mod ((G.res x)⁻¹).val:=by
  have h:=B35.resMod g rx.2.2
  rw [Scale.res_inv (rx.2.1.mono g) (fun u=>by
    have q:=u.mul_mod (rx.2.2.mono g)
    rw [mul_inv_cancel₀ rx.1.ne'] at q
    exact q (Grow.refl _))] at h
  exact h
set_option synthInstance.maxSize 2048 in
lemma proportion (rx:Regular x)
    (mx:(z.main.sec x).pressure (o.K x) c w V=(z.main.sec x).peak (o.K x) c w) :
    (pinEq (z.main.G.res gS.v) (V.dim) (z.main.G.res x*(U.dim/z.main.G.res k.len))):=by
  have rxp:=width_pos66 (gS_G z) rx
  have rp:=width_pos66 (gS_G z) t.post.len
  have e:(pinEq (z.main.G.res gS.v) (z.main.G.res k.len/z.main.G.res x*V.dim) (U.dim)):=by
    apply t.crest.proportion _ t.r0 ((C38.changeG (gS_G z)).mpr (by rw [Scale.R.val_one];exact t.rm.mono t.post.J_gS))
      (div_nonneg rp.le rxp.le) _ mx
    intro u
    have len:Regular k.len:=t.post.len
    have j:=t.dawn.peak_width len rx u t.c0 (t.cm.mono t.post.f_gS)
    have a:=AlmostEq.mul_left (z:=z.main.G.res k.len) j ((C38.changeG (gS_G z)).mpr (by rw [Scale.R.val_one];exact B35.resMod (gS_G z) len.2.1))
    rw [mul_div_cancel₀ _ rp.ne',← mul_div_assoc,mul_div_right_comm] at a
    exact a
  have len:Regular k.len:=t.post.len
  have j:=AlmostEq.mul_left (z:=z.main.G.res x/z.main.G.res k.len) e
    ((C38.changeG (gS_G z)).mpr (by
      rw [Scale.R.val_one,div_eq_mul_inv,Scale.R.val_mul]
      exact (B35.resMod (gS_G z) rx.2.1).mul (inv_width66 (gS_G z) len)))
  rwa [← mul_assoc,← inv_div (z.main.G.res k.len),inv_mul_cancel₀ (div_ne_zero rp.ne' rxp.ne'),
    one_mul,inv_div,div_mul_eq_mul_div,mul_div_assoc] at j
set_option synthInstance.maxSize 2048 in
lemma clean [SQ.Tight]:k.Clean (rate c w).val U:=by
  have rx:Regular k.W.v:=⟨k.W.v_pos,(B35.selfMod _).mono (k.wj38.trans t.post.J_gS),
    B35.unit _ (inv_pos.mpr k.W.v_pos).le (inv_le_one_of_one_le₀ (one_le_two.trans k.W.two_le))⟩
  have le:=k.wle38
  obtain ⟨V,mx⟩:=(z.main.sec k.W.v).peak_attain (o.K k.W.v) c w
  have land:=t.lands rx le mx
  have share:=t.proportion rx mx
  have eq:(pinLe (z.main.G.res gS.v) (k.debt U) ((0:z.main.G.R))):=by
    rw [SQ.Setup.debt,k.loss_eq k.exp_width]
    apply (C38.pass (gS_G z)).mpr
    rw [Scale.R.val_sub,Scale.R.val_zero]
    exact B35.combine land.approx_dim (AlmostEq.le (AlmostEq.symm ((C38.same (gS_G z)).mp share))) (by apply le_of_eq;abel)
  refine ⟨t.regular,?_⟩
  have r:=(C38.pass (gS_G z)).mp eq
  rw [Scale.R.val_zero] at r
  exact B35.bounded k.f.mod_zero k.f.mod_zero (B35.weaken k.fw38.le (SQ.Setup.debt_nonneg t.fixed)) (B35.weaken t.post.f_gS r)
set_option synthInstance.maxSize 2048 in
lemma stable [SQ.Soundness] [SQ.Tight] (hs:s.Good k.f) {V}
    (mx:(z.main.sec s.mu).pressure (o.K s.mu) c w V=(z.main.sec s.mu).peak (o.K s.mu) c w) :
    z.main.Stable s k.f V:=by
  have rx:=regular_slot (t.post.good hs)
  have xw:s.mu≤k.W.v:=(B35.far (Slot.mu35 hs.1) (fun m=>k.fw38.not_ge (Scale.le_def.mpr m)) k.W.v_pos).le
  have le:=xw.trans k.wle38
  have land:=(t.lands rx le mx).weaken_eye t.post.f_gS
  have rep:=SQ.Tight.loose hs t.clean
  have src:=rep.ev_source hs t.clean rx.1.le xw
  rw [z.main.ev_self (live_pin z (good_pin (t.post.good hs))),
    show (Hom.id _).image _=k.source s.mu U from (?_)] at src
  swap; · exact image_id _
  apply (rep.paid.stable hs).congr
  apply EqAt.symm
  apply (land.trans src).eq_of_approx_dim
  have h:=AlmostEq.mul_left (z:=(z.main.G.res s.mu)⁻¹) (t.proportion rx mx)
    ((C38.changeG (gS_G z)).mpr (by rw [Scale.R.val_one];exact inv_width66 (gS_G z) rx))
  rw [← mul_assoc,inv_mul_cancel₀ (width_pos66 (gS_G z) rx).ne',
    one_mul,← div_eq_inv_mul] at h
  have len:Regular k.len:=t.post.len
  have eq:(pinEq (k.f.v) (V.dim.val/s.mu) (U.dim.val/k.len)):=by
    have h₁:=frac_res_at (gS_G z) (rx.2.1.mono (gS_G z)) (rx.2.2.mono (gS_G z)) rx.1 V.dim
    have h₂:=frac_res_at (gS_G z) (len.2.1.mono (gS_G z)) (len.2.2.mono (gS_G z)) len.1 U.dim
    exact Scale.Tiny.mono (AlmostEq.trans (AlmostEq.trans h₁ ((C38.same (gS_G z)).mp h)) (AlmostEq.symm h₂)) t.post.f_gS
  have j:=AlmostEq.mul_left (z:=s.mu) (AlmostEq.trans (rep.dim hs) (AlmostEq.symm eq)) (Slot.mu35 hs.1)
  rw [mul_div_cancel₀ _ rx.1.ne',mul_div_cancel₀ _ rx.1.ne'] at j
  exact j.le
end Talus
end OAI.NumberTheory.RankCircuits.VF
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Bounce
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
private theorem p66flip {G:Scale} {g a:G.R}:pinLe g (-a) 0 ↔ pinLe g 0 a:=by
  constructor
  · intro h
    have t:=AlmostLE.add h (AlmostLE.refl a)
    rw [neg_add_cancel,zero_add] at t
    exact t
  · intro h
    have t:=AlmostLE.add h (AlmostLE.refl (-a))
    rw [add_neg_cancel,zero_add] at t
    exact t
variable {z:Station} {k:Setup z}
namespace Fund
variable {m:Scale} {p:HPrime} {w:(NSA.fixed ℝ)} {Z:k.space.Flag}
variable (f:k.Fund m p w Z) {a b:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
structure Bounce (f:k.Fund m p w Z) (a b:(NSA.fixed ℝ)) (s:Slot) (V:(z.X s).Flag):Prop where
  solid:((Aperture.mk p a b w 1)).Solid z m
  good:s.Good k.f
  backlit:((Aperture.mk p a b w 1)).Backlit z m s
  fits:V.Fits m
  portrait:k.Portrait s Z V
  receives:k.Receives s Z V
set_option synthInstance.maxSize 2048 in
theorem bounce (s:Shell p a b) (mass: ¬m.Tiny (fraction p a b)) (narrow:b≤2*a) :
    ∃ u V,Bounce f a b u V:=by
  have g:=f.range
  have nw:¬m.Tiny w:=by
    intro t
    have q:=t.mul_mod f.width.2.2
    rw [mul_inv_cancel₀ f.width.1.ne'] at q
    exact q (Grow.refl _)
  have solid:((Aperture.mk p a b w 1)).Solid z m :=
    ⟨f.screen.ok s,f.small,f.width.2.1,nw,m.mod_one,fun t=>t (Grow.refl _),mass⟩
  obtain ⟨u,good,t⟩:=solid.ok.backlight (g.trans k.gaps.2.1) k.fu37
    f.small f.width.2.1 nw m.mod_one mass narrow
  obtain ⟨V,c,r,v⟩:=f.can good
  exact ⟨u,V,solid,good,t,v,c,r⟩
variable [Soundness]
namespace Bounce
variable {f} {s:Slot} {V:(z.X s).Flag} (c:f.Bounce a b s V)
include c
set_option synthInstance.maxSize 2048 in
theorem balance :
    pinEq (z.G.res m.v) ((((Aperture.mk p a b w 1)).φ z s V).over (f.image a b)) (
          f.grant a b*z.G.res w):=by
  have l:=f.leads c.backlit.fits c.fits c.receives
  rw [Flag.over_eq,sup_comm] at l
  rw [grant,div_mul_cancel₀ _ f.pos.ne',Flag.over_eq]
  have r:=c.backlit.tr_rate (c.backlit.slot c.solid) c.fits
  have e:=(c.portrait.dist c.good).ntr
  have d:=c.solid.spacious c.backlit.2.1
  have mf:=(f.range.trans k.gaps.2.1).le
  have mg:=mf.trans (k.fu37.trans z.ug35)
  have q:=(C38.same mg).mpr (Scale.Tiny.mono ((C38.same (k.fu37.trans z.ug35)).mp e) mf)
  have md:Grow (z.G.res m.v) ((Aperture.mk p a b w 1).chamber z).dim 1:=
    (C38.changeG mg).mpr (by rw [Scale.R.val_one];exact d.1)
  have y:=AlmostEq.trans r (AlmostEq.mul_left q md)
  rw [pinEq,sub_zero] at l
  rw [pinEq,sub_sub_sub_cancel_right]
  exact AlmostEq.trans l y
set_option synthInstance.maxSize 2048 in
theorem nonneg:pinLe (z.G.res m.v) (0) (f.grant a b):=by
  have mg:=((f.range.trans k.gaps.2.1).le.trans k.fu37).trans z.ug35
  have inv:Grow (z.G.res m.v) (z.G.res w)⁻¹ 1:=by
    apply (C38.changeG mg).mpr
    rw [Scale.R.val_one]
    have q:=B35.resMod mg f.width.2.2
    rw [Scale.res_inv (f.width.2.1.mono mg) (fun t=>by
      have x:=t.mul_mod (f.width.2.2.mono mg)
      rw [mul_inv_cancel₀ f.width.1.ne'] at x
      exact x (Grow.refl _))] at q
    exact q
  have l:=AlmostLE.trans (AlmostLE.of_le (Flag.over_nonneg _ _)) (AlmostEq.le c.balance)
  have y:=AlmostLE.mul_right_nonneg l (inv_pos.mpr f.pos).le inv
  rwa [zero_mul,mul_inv_cancel_right₀ f.pos.ne'] at y
set_option synthInstance.maxSize 2048 in
theorem owes {h} (u:((Aperture.mk p a b w 1)).CanTrim z w h)
    {s' V'} (t:(Aperture.mk p a b w h).Fits z s') (v:V'.Fits m) (l:k.Receives s' Z V') :
    pinLe (z.G.res m.v) (((Aperture.mk p a b w h).φ z s V).over ((Aperture.mk p a b w h).φ z s' V')) (
          f.grant a b*z.G.res w):=by
  let A:=(Aperture.mk p a b w h).φ z s V
  let B:=(Aperture.mk p a b w h).φ z s' V'
  let C:((Aperture.mk p a b w h).chamber z).Flag:=u.trim_surj.push (f.image a b)
  have i:pinEq (z.G.res m.v) (C.over B) (0):=f.lights u t v l
  have j:A.over C≤(((Aperture.mk p a b w 1)).φ z s V).over (f.image a b):=by
    rw [show A=_ from (u.trim_φ c.backlit.fits V).symm]
    unfold C
    simp -failIfUnchanged only [HX.Obj.Flag.over_layer]; apply Piece.Layer.both; intro x; simp -failIfUnchanged only [Piece.Layer.Rule.Goal,HX.Obj.Flag.overDensity_val]
    rw [u.trim_surj.cut_push,u.trim_surj.cut_push]
    exact Hom.leak_image_le ..
  change pinLe (_) (A.over B) (_)
  have q:=AlmostLE.add (AlmostLE.trans (AlmostLE.of_le j) (AlmostEq.le c.balance)) (AlmostEq.le i)
  rw [add_zero] at q
  exact AlmostLE.trans (AlmostLE.of_le (A.over_triangle C B)) q
end Bounce
set_option synthInstance.maxSize 2048 in
theorem nonneg (s:Shell p a b):pinLe (z.G.res m.v) (0) (f.grant a b):=by
  have mg:=((f.range.trans k.gaps.2.1).le.trans k.fu37).trans z.ug35
  have lg:Legal (fun a b=> - f.grant a b):=legal_fun fun _ _ x=>plot_fun fun _ r _ y=>
    Scale.legal_neg.map ((f.legal_grant.map (x.reindex r)).app y)
  have i:=Shell.sweep (f:=fun a b=> - f.grant a b) mg f.small
    (fun h ax xb=>AlmostLE.of_le (by rw [←neg_add];exact neg_le_neg (f.grows h ax xb)))
    (fun {x y} h n=>by
      have z:pinLe (z.G.res m.v) (0) (f.grant x y):=by
        by_cases t:m.Tiny (fraction p x y)
        · exact AlmostEq.le (AlmostEq.symm (f.tiny h t))
        · obtain ⟨_,_,c⟩:=f.bounce h t n
          exact c.nonneg
      exact p66flip.mpr z) s lg
  exact (p66flip (a:=f.grant a b)).mp i
set_option synthInstance.maxSize 2048 in
theorem pay {J:Type*} (t:Finset J) (s:J→Slot)
    (apart:Pairwise fun i j=>(s i).Apart (s j))
    (h:Shell p a b) (span: ∀ i∈t,a≤(s i).a∧(s i).b≤b) :
    pinLe (z.G.res m.v) (∑ i∈t,f.grant (s i).a (s i).b) (f.grant a b):=by
  classical
  induction t using Finset.strongInductionOn generalizing a with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with e|n
    · rw [e,Finset.sum_empty]; exact f.nonneg h
    obtain ⟨i,it,small⟩:=t.exists_min_image (fun i=>(s i).a) n
    obtain ⟨lo,hi⟩:=span i it
    have le:=(s i).lt.le
    have l:=f.grows (h.left (lo.trans le) hi) lo le
    have r:=f.grows h (lo.trans le) hi
    have p:=f.nonneg (h.left lo (le.trans hi))
    have e:=ih (t.erase i) (Finset.erase_ssubset it)
      (h.right (lo.trans le) hi) (by
        intro j jt
        obtain ⟨ne,mem⟩:=Finset.mem_erase.mp jt
        refine ⟨?_,(span j mem).2⟩
        rcases apart ne.symm with l|l
        · exact l
        · exact False.elim ((not_lt.mpr (small j mem)) ((s j).lt.trans_le l)))
    rw [← Finset.add_sum_erase t _ it]
    have x:=AlmostLE.add p (AlmostLE.refl (g:=z.G.res m.v) (f.grant (s i).a (s i).b))
    rw [zero_add] at x
    exact AlmostLE.trans (AlmostLE.add (AlmostLE.trans x (AlmostLE.of_le l)) e) (AlmostLE.of_le r)
end Fund
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Charting
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
set_option synthInstance.maxSize 2048 in
def Charted (f:Scene k) (s:Slot) (F:Slot→z.G.R):Prop :=
  ∃ A:(NSA.fixed ℝ)→z.G.R,Legal A ∧
    ∀ u,u.RadSub s→u.Good f.m →
      pinEq (z.G.res f.m.v) (A u.b-A u.a) (F u)
namespace Charted
variable {s:Slot} {F G:Slot→z.G.R}
set_option synthInstance.maxSize 2048 in
theorem fromMass (h:s.RadMass f.m F):f.Charted s F:=by
  have lg:Legal F:=h.legal
  refine ⟨s.radCDF F,(Slot.legal_radCDF.app (legal_all s)).app lg,fun _ sub _=> ?_⟩
  apply (C38.same (f.photo.1.trans z.ug35)).mpr
  rw [Scale.R.val_sub]
  exact h.increment sub
set_option synthInstance.maxSize 2048 in
theorem of_close (h:f.Charted s F)
    (eq: ∀ u,u.RadSub s→u.Good f.m→pinEq (z.G.res f.m.v) (F u) (G u)) :
    f.Charted s G:=by
  obtain ⟨A,lg,i⟩:=h
  exact ⟨A,lg,fun _ u g=>by exact AlmostEq.trans (i _ u g) (eq _ u g)⟩
set_option synthInstance.maxSize 2048 in
theorem zero:f.Charted s (fun _=>0) :=
  ⟨fun _=>0,legalK _,fun _ _ _=>by (rw [sub_self]; exact AlmostEq.refl _)⟩
set_option synthInstance.maxSize 2048 in
theorem rewrite (h:f.Charted s F) (eq: ∀ u,F u=G u) :
    f.Charted s G:=funext eq ▸ h
set_option synthInstance.maxSize 2048 in
theorem add (l:f.Charted s F) (r:f.Charted s G) :
    f.Charted s (fun u=>F u+G u):=by
  obtain ⟨A,lg,i⟩:=l
  obtain ⟨B,mg,j⟩:=r
  exact ⟨fun x=>A x+B x,by exact legal_bin Scale.legal_add lg mg,fun _ u g=>by exact p66chart _ _ _ _ _ _ _ (i _ u g) (j _ u g)⟩
set_option synthInstance.maxSize 2048 in
theorem sub (l:f.Charted s F) (r:f.Charted s G) :
    f.Charted s (fun u=>F u-G u):=by
  obtain ⟨A,lg,i⟩:=l
  obtain ⟨B,mg,j⟩:=r
  exact ⟨fun x=>A x-B x,by exact legal_bin Scale.legal_sub lg mg,fun _ u g=>by (rw [sub_sub_sub_comm]; exact AlmostEq.sub (i _ u g) (j _ u g))⟩
set_option synthInstance.maxSize 2048 in
theorem mul (l:f.Charted s F) (c:z.G.R) (m:pinGrow (z.G.res f.m.v) (c) (1)) :
    f.Charted s (fun u=>c*F u):=by
  obtain ⟨A,lg,i⟩:=l
  refine ⟨fun x=>c*A x,by exact legal_bin Scale.legal_mul (legalK _) lg,fun _ u g=> ?_⟩
  rw [←mul_sub]
  exact AlmostEq.mul_left (i _ u g) m
set_option synthInstance.maxSize 2048 in
theorem neg (l:f.Charted s F) :
    f.Charted s (fun u=> -F u):=by simpa only [zero_sub] using zero.sub l
set_option synthInstance.maxSize 2048 in
theorem nu (g:s.Good f.m):f.Charted s (fun u=>z.G.res u.nu):=by
  have mg:=f.photo.1.trans z.ug35
  have m (x:fixed ℝ):z.G.Mod (-(s.t*(max s.a x)⁻¹)):=by
    have l:s.a≤ max s.a x:=le_max_left .. 
    exact ((g.1.2.2.mul (B35.down g.1.2.1 (inv_pos.mpr (s.a_pos.trans_le l)).le (inv_anti₀ s.a_pos l))).neg).mono mg
  have lg:Legal (fun x:fixed ℝ=> -(s.t*(max s.a x)⁻¹)):=legal_fun fun I _ q=>
    Lift.plot_map (fun x:ℝ=> -x) (Lift.plot_map₂ (·*·) (legal_auto s.t I)
      (Lift.plot_map (·⁻¹) (Lift.plot_map₂ max (legal_auto s.a I) q)))
  refine ⟨fun x=>z.G.res (-(s.t*(max s.a x)⁻¹)),Scale.legal_res_of_mod lg m,fun u sub _=> ?_⟩
  change pinEq _ (z.G.res (-(s.t*(max s.a u.b)⁻¹))-z.G.res (-(s.t*(max s.a u.a)⁻¹))) (z.G.res u.nu)
  rw [←Scale.res_sub (m _) (m _),max_eq_right sub.1,max_eq_right (sub.1.trans u.lt.le),
    Slot.nu,sub.t,mul_sub,neg_sub_neg]
  exact AlmostEq.refl _
end Charted
section
variable {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b c d e g:K}
private lemma shift66 (m:Grow g 1 e) (k:Lax e a b) (q:AlmostEq g (c-d) (a-b)):Lax e c d:=by
  have h:pinMuch 2 ((c-d)-(a-b)) e:=fun l=>q (m.trans l.weaken)
  rcases k with k|k
  · exact lax66 (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (sub_nonpos.mpr k))) h
  right
  have v:=Much.add h k
  rw [sub_add_cancel] at v
  exact v
private lemma pair66 {i j k l x y z w:K} (a:AlmostEq g (i-j) x) (b:AlmostEq g (k-l) y):
    AlmostEq g ((j+l+w)-(i+k+z)) (0-(x+y+z-w)):=by
  have n:=AlmostEq.sub (AlmostEq.refl (w-z)) (AlmostEq.add a b)
  convert n using 1 <;> abel
private lemma two66 (u:Lax e 0 a) (v:Lax e 0 (-a)) (p:0<e):pinMuch 2 a e:=by
  rcases le_total a 0 with h|h
  · rcases u with l|l
    · rw [le_antisymm h l];exact fun q=>p.ne' q.eq_zero
    · rw [zero_sub] at l
      exact Grow.trans_much (Grow.of_abs_le (abs_neg _).ge) l
  · rcases v with l|l
    · rw [le_antisymm (neg_nonneg.mp l) h];exact fun q=>p.ne' q.eq_zero
    · rwa [zero_sub,neg_neg] at l
private lemma down66 (h:pinMuch 2 a e):Lax e 0 a∧Lax e 0 (-a):=by
  constructor <;> right <;> rw [zero_sub]
  · exact Grow.trans_much (Grow.of_abs_le (abs_neg _).le) h
  · rwa [neg_neg]
end
private lemma large66 {x:fixed ℝ} (u:f.m≤z.G) (xp:0<x) (xm:f.m.Mod x) (xi:f.m.Mod x⁻¹) :
    Grow (z.G.res f.m.v) 1 (z.G.res x):=by
  have w:=B35.resMod u xi
  rw [Scale.res_inv (xm.mono u) (nt66 xp (xi.mono u)),Scale.R.val_inv] at w
  have y:=D37.positive38 (lt_of_le_of_ne (B35.nonneg (xm.mono u) xp.le)
    (Ne.symm (p66unit xp (xm.mono u) (xi.mono u))))
  apply (C38.changeG u).mpr
  rw [Scale.R.val_one]
  have v:=Grow.mul w (show Grow f.m.v (z.G.res x).val (z.G.res x).val from Grow.refl _)
  rwa [inv_mul_cancel₀ y.ne',one_mul] at v
namespace Pair
variable {l r:Side z} (p:f.Pair l r)
include p
variable {F G:Slot→z.G.R}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 990000 in
theorem budget (left:f.Charted l.s F) (right:f.Charted r.s G)
    (D:(NSA.fixed ℝ)→z.G.R)
    (cell: ∀ u v,Cell f.ξ l.s r.s u v →
      OAI.NumberTheory.RankCircuits.Square.Prism.Lax (z.G.res u.nu*z.G.res f.h) (0) (F u+G v+D u.b-D u.a))
    (legal:Legal D:=by first | assumption | exact legalK _) :
    OAI.NumberTheory.RankCircuits.Square.Prism.Lax (z.G.res f.ε*z.G.res f.h) (0) (F l.s+G r.s+D l.s.b-D l.s.a):=by
  obtain ⟨A,la,i⟩:=left
  obtain ⟨B,lb,j⟩:=right
  have g:=f.photo.1.trans z.ug35
  have ei:=f.photo.2.2.2.2.2.1
  have xi:=f.photo.2.2.2.2.2.2
  have em:f.m.Mod f.ε:=(Much.grow f.photo.2.2.2.2.1).weaken
  have hm:f.m.Mod f.h:=Grow.trans (Much.grow f.target.2.1).weaken em
  have hi:f.m.Mod f.h⁻¹:=Grow.trans (reverse66 f.width.1.ne' f.target.1.ne'
    (Much.grow f.width.2.1)).weaken f.width.2.2
  have amp:=Grow.mul (large66 (f:=f) g f.photo.2.2.2.1 em ei) (large66 (f:=f) g f.target.1 hm hi)
  rw [one_mul] at amp
  suffices Lax (z.G.res f.ε*z.G.res f.h) (A l.s.a+B r.s.a+D l.s.a) (A l.s.b+B r.s.b+D l.s.b) by
    exact shift66 amp this (AlmostEq.symm (pair66 (i _ (.refl _) p.left.good) (j _ (.refl _) p.right.good)))
  have m:Legal (fun x y=>A x+B y+D x):=legal_fun fun _ _ x=>plot_fun fun _ u _ y=>
    (Scale.legal_add.map ((Scale.legal_add.map (la.map (x.reindex u))).app (lb.map y))).app (legal.map (x.reindex u))
  refine sweep_cell (F:=fun x y=>A x+B y+D x) (ξ:=f.ξ) p.bond.ratio
    ⟨p.left.size.2.2.2.2.1,xi.1,xi.2.1,xi.2.2.mono g⟩ ?_ m
  intro u v c
  obtain ⟨s,t⟩:=c.sizes p.left.size p.right.size
  have rx:=large66 (f:=f) g xi.1 (Much.grow xi.2.1).weaken xi.2.2
  have ai:Grow 2 u.a⁻¹ 1:=by simpa only [inv_one] using reverse66 one_ne_zero u.a_pos.ne' s.1
  have b:Grow 2 u.nu (f.ε*f.ξ):=by
    have n:=(up66 u.nu_pos.le u.nu_bounds.2)
    rw [Slot.mu,div_eq_mul_inv] at n
    exact n.trans (by simpa only [mul_one] using ((s.2.2.2.1.mul s.2.2.2.2.2).mul ai))
  have un:=((Foam.Matches.of_res z.G u.nu ((Slot.nu35 (f.photo.good s).1).mono g)).iff_grow
    ((Foam.Matches.of_res z.G _ f.eps66).mul (Foam.Matches.of_res z.G _ (show z.G.Mod f.ξ from (Much.grow xi.2.1).weaken)))
    (Foam.Matches.ofNat _ 2) (nt66 (mul_pos f.photo.2.2.2.1 xi.1) (by rw [mul_inv];exact f.epinv66.mul (xi.2.2.mono g)))).mpr b
  have cost:=un.mul (show Grow 2 (z.G.res f.h) (z.G.res f.h) from Grow.refl _)
  rw [mul_comm (z.G.res f.ε),mul_assoc] at cost
  have full:=rx.mul amp
  rw [one_mul] at full
  exact shift66 full ((cell u v c).weaken cost) (pair66 (i _ c.left (f.photo.good s)) (j _ c.right (f.photo.good t)))
set_option synthInstance.maxSize 2048 in
theorem small (left:f.Charted l.s F) (right:f.Charted r.s G)
    (cell: ∀ u v,Cell f.ξ l.s r.s u v →
      pinMuch (2) (F u) (z.G.res u.nu*z.G.res f.h)∧pinMuch (2) (G v) (z.G.res u.nu*z.G.res f.h)) :
    pinMuch (2) (F l.s) (z.G.res f.ε*z.G.res f.h)∧pinMuch (2) (G r.s) (z.G.res f.ε*z.G.res f.h):=by
  have a:=p.budget left .zero (fun _=>0) (fun u v c=>by simpa using (down66 (cell u v c).1).1)
  have b:=p.budget left.neg .zero (fun _=>0) (fun u v c=>by simpa using (down66 (cell u v c).1).2)
  have x:=p.budget .zero right (fun _=>0) (fun u v c=>by simpa using (down66 (cell u v c).2).1)
  have y:=p.budget .zero right.neg (fun _=>0) (fun u v c=>by simpa using (down66 (cell u v c).2).2)
  have e:=mul_pos f.ep66 (lt_of_le_of_ne (B35.nonneg f.h66 f.target.1.le)
    (Ne.symm (p66unit f.target.1 f.h66 f.hinv66)))
  simp only [add_zero,zero_add,sub_zero] at a b x y
  exact ⟨two66 a b e,two66 x y e⟩
end Pair
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Lighthouse
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF.Dawn
open NSA HX Growth
open ScaleSeq Square HX.Obj Igneous Aperture
variable [PlaceAPI]
variable {z:Archive} {o:Output z} (d:Dawn o)
variable {k:SQ.Setup z.main} {m:Scale} {s:Slot} {r:Aperture}
include d
set_option synthInstance.maxSize 2048 in
theorem aperture_match (i:Inspection z r.p r.h)
    (f:r.Fits z.main s) (hs:s.Good gS) (w:Regular r.w) (u) :
    (HX.EqAt (NSA.Scale.eye (gS) _) ((r.φ z.main s (o.Y s)).cut u) ((r.plate z.main (o.K r.w)).cut u)):=by
  have a:=Seen.congr (r.shutter z.main s) (d.ey_at i hs u)
  have b:=Seen.congr (r.panel z.main) (d.cut_reel i w (i.pay hs).sized f.ww u)
  have k (U:(r.chamber z.main).Sub):seen i.r U=U:=by
    change _ ⊔ (r.chamber z.main).rollIm (z.main.G.res r.h)=U
    rw [←f.ok.depth,f.ok.free.kill,sup_bot_eq]
  rw [k,k,← Hom.image_comp] at a b
  rw [f.shutter_ey f.wide f.ww] at a
  rw [f.cut_φ,f.ok.cut_plate]
  exact a.symm.trans b
set_option synthInstance.maxSize 2048 in
theorem backdrop [SQ.Soundness] (post:Post z k)
    (cap:amplitude≤ m.v) (mg:m≤gS) :
    k.Backdrop m (o.K k.len) o.Y where
  box:=(d.boxK _).mono cap
  boxes _:=(d.boxY _).mono cap
  portrait hs:=d.post_portrait post hs
  restriction hs hu le:=by
    replace hs:=good_pin (post.good hs)
    apply Obj.Flag.ext
    intro
    rw [z.main.cut_arcFlags (live_pin z hs) le,d.res hs (good_pin (post.good hu)) le]
  compat {r s t} a hs ht fs ft u:=by
    have i:Inspection z r.p r.h:=⟨a.ok.has,a.2.1.mono mg,a.ok.screen.2.2.2.1,a.2.2.2.2.1.mono mg⟩
    have w:Regular r.w:=by
      have p:0<r.w:=lt_of_le_of_ne a.ok.width.1 (fun e=>a.2.2.2.1 (e ▸ m.tiny_zero))
      exact ⟨p,a.2.2.1.mono mg,(Scale.mod_inv_of_nontiny a.2.2.2.1).mono mg⟩
    exact ((d.aperture_match i fs (post.good hs) w u).trans
      (d.aperture_match i ft (post.good ht) w u).symm).weaken_eye mg
set_option synthInstance.maxSize 2048 in
theorem pilot [SQ.Tight] (post:Post z k)
    {w} (hw:Regular w) (le:w≤2*k.W.v) :
    k.Pilot w (o.K k.len) (o.K w) where
  fixed:=d.fixedFlag post
  paid:=d.post_debt post
  fits:=(d.boxK _).fits post.amp
  cut u:=(d.post_source post hw le u).symm.weaken_eye k.fw38.le
end OAI.NumberTheory.RankCircuits.VF.Dawn
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth HX HX.Obj Square Igneous SQ
variable [PlaceAPI]
set_option synthInstance.maxSize 2048 in
def SectionFloor (z:Archive) (m:Scale) (ε lam:(NSA.fixed ℝ))
    (o:Output z) (Y:z.torque.space.Flag):Prop :=
  ∀ w,Regular w → ∀ F:(z.main.V w).Flag,F.box (20*m.v) →
    (pinLe (m.v) (Eng.prox z.torque lam (o.K z.torque.len) Y) ((sectionCost z w F).val+lam*(F.nd (o.K w)).val^2/2+ε^3))
variable {z:Archive} {o:Output z} {Y:z.torque.space.Flag}
variable {m:Scale} {ε lam:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem SectionFloor.prox (p:SectionFloor z m ε lam o Y) :
    Eng.Prox z.torque m ε lam (o.K z.torque.len) Y :=
  fun Z box _=>p _ (torquePost z).len Z box
set_option synthInstance.maxSize 2048 in
theorem SectionFloor.litFrom [SQ.Tight] (p:SectionFloor z m ε lam o Y)
    (d:Dawn o) (mg:m≤gS) (small:(pinGrow (2) (ε) (1)))
    (nn:0≤lam) (lim:(pinGrow (2) (lam) (1))) :
    z.torque.LitFrom m ε lam (o.K z.torque.len) Y:=by
  refine ⟨nn,lim,fun w wp le rw=> ?_⟩
  have wm:Grow 2 w 1:=(Grow.of_abs_le ((abs_of_pos wp).le.trans (le.trans (le_abs_self _)))).trans small
  have reg:Regular w:=⟨wp,wm.weaken,rw.mono mg⟩
  have cap:w≤z.torque.W.v:=(B35.far (g:=z.torque.f) wm.weaken (Scale.lt_def.mp z.torque.fw38) z.torque.W.v_pos).le
  exact ⟨_,d.pilot (torquePost z) reg (by rw [two_mul];exact cap.trans (le_add_of_nonneg_left z.torque.W.v_pos.le)),p _ reg⟩
end OAI.NumberTheory.RankCircuits.VF
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Sponsor
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
variable [Soundness] [Tight]
open Eng
variable {m:Scale} {ε lam:(NSA.fixed ℝ)} {X Y Z:k.space.Flag}
set_option synthInstance.maxSize 2048 in
private theorem can {s} (good:s.Good k.f) {c} (clean:k.CleanFlag c Z) (fits:Z.Fits m) :
    ∃ V,k.Portrait s Z V∧k.Receives s Z V∧V.Fits m:=by
  let M:CutMap k.space (z.X s) :=
    { toFun:=k.loose s
      legal:=k.legal_loose.app (legal_all s)
      mono:=k.loose_mono s
      top:=k.loose_top good
      bot:=k.loose_bot s }
  have d:k.Portrait s Z (M.map Z) :=
    ⟨clean.fixed.fits,clean.fixed.fits.map M,fun t=>by
      rw [M.cut_map]
      exact Tight.loose good (clean.cut t)⟩
  exact ⟨_,d,d.receives good clean,fits.map M⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem LitFrom.sponsor (l:k.LitFrom m ε lam X Y)
    (g:m<k.g) (e:pinGrow (2) (ε) (1))
    {p w} (hp:z.Has p) (pm:m.Mod p.num)
    (wp:0<w) (we:w≤ε) (wm:m.Mod w⁻¹)
    {c} (clean:k.CleanFlag c Z) (box:Z.box (20*m.v)) :
    ∃ f:k.Fund m p w Z,
      pinLe (m.v) (f.balance.val) (prox k lam X Z-prox k lam X Y+ε^3):=by
  obtain ⟨nn,lim,L⟩:=l
  obtain ⟨A,h,price⟩:=L w wp we wm
  have fg:=k.fu37.trans z.ug35
  have mf:=(g.trans k.gaps.2.1).le
  have mg:=mf.trans fg
  have lm:z.G.Mod lam:=lim.weaken
  have half (s:Scale):s.Mod (2:fixed ℝ)⁻¹:=B35.unit s (inv_pos.mpr zero_lt_two).le (inv_le_one_of_one_le₀ one_le_two)
  have cap:Grow 2 w 1:=(Grow.of_abs_le ((abs_of_pos wp).le.trans (we.trans (le_abs_self _)))).trans e
  have cm:k.f.Mod (z.G.res lam/2).val:=by
    rw [Scale.R.val_div,Scale.R.val_ofNat,div_eq_mul_inv]
    exact (B35.resMod fg (show k.f.Mod lam from lim.weaken)).mul (half _)
  obtain ⟨I,F,i,fb,backs,t⟩:=h.rebate (c:=z.G.res lam/2) hp wp
    cap.weaken (wm.mono mf) (div_nonneg (B35.nonneg lm nn) zero_le_two) cm clean box
  have M:m.Mod (20*m.v):=by
    have v:m.Mod 20:=by
      have r:Grow 2 (20:fixed ℝ) 1:=by simpa only [std_ofNat] using grow_std (20:ℝ)
      exact r.weaken
    exact v.mul (B35.selfMod m)
  have bound:w≤z.d.v^4:=(B35.far (g:=z.u) cap.weaken (Scale.lt_def.mp z.gaps_d.1) z.d.v_pos).le.trans
    (le_self_pow₀ (one_le_two.trans z.d.two_le) (by decide))
  have bar:1≤z.bar:=(B35.far z.d.mod_one z.gaps_d.2 z.gaps.2.2.1).le
  refine ⟨⟨I,g,⟨hp,wp.le,bound,zero_le_one,bar⟩,pm,⟨wp,cap.weaken,wm⟩,
    box.fits M,i.fits M,backs,fun good=>can good clean (box.fits M)⟩,?_⟩
  change pinLe (_) ((Z.ntr-I.tr/z.G.res w).val) (_)
  have s:=price F fb
  unfold prox at *
  have n:=B35.weaken mf ((C38.pass fg).mp t)
  simp only [Scale.R.val_add,Scale.R.val_pow,Scale.R.val_mul,Scale.R.val_div,Scale.R.val_ofNat,Scale.R.val_neg,Scale.R.val_sub] at n s
  have u:z.G.Tiny (lam-(z.G.res lam).val):=Scale.res_approx lm
  have d:=Scale.Tiny.mono (u.mul_mod ((((F.nd A).mod.pow 2).sub ((Z.nd X).mod.pow 2)).mul (half z.G))) mg
  rw [Scale.R.val_sub,Scale.R.val_div]
  unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE at n s
  apply B35.bound (Scale.Tiny.add (Scale.Tiny.add n s) d)
  exact le_trans (by apply le_of_eq;ring) (add_le_add_left (add_le_add (le_max_left ..) (le_max_left ..)) _)
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Eng.ShiftLens
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {W:C.Obj}
set_option synthInstance.maxSize 2048 in
private theorem delta_shift_bound {U U' V V':W.Sub} {c:G.R} (f:(HX.Hom (W) (W)))
    (h:f.image U≤U') (k:f.image V≤V')
    (cost:V'.dim≤V.dim+c) (coker:(⊤: W.Sub).dim≤(f.image ⊤).dim+c) :
    |U'.delta V'-U.delta V| ≤ U'.dim-U.dim+3*c:=by
  have loss {T T':W.Sub} (m:f.image T≤T'):T.dim≤T'.dim+c:=by
    have l:T ⊓ f.ker ≤ ⊤ ⊓ f.ker:=inf_le_inf le_top le_rfl
    linarith only [Sub.dim_mono l,Sub.dim_mono m,coker,f.dim_inf_ker_add_image T,f.dim_inf_ker_add_image ⊤]
  have p:f.image (U ⊔ V)≤U' ⊔ V':=by rw [Hom.image_sup]; exact sup_le_sup h k
  have q:f.image (U ⊓ V)≤U' ⊓ V' :=
    le_inf ((f.image_mono inf_le_left).trans h) ((f.image_mono inf_le_right).trans k)
  rw [Sub.delta_eq,Sub.delta_eq]
  rw [abs_le]; constructor <;> linarith only [loss p,loss q,cost,U.dim_inf_add_sup V,U'.dim_inf_add_sup V']
end
variable {z:Station} {s L H:Slot} {p:HPrime} {A:z.mat}
set_option synthInstance.maxSize 2048 in
private theorem steer_cut (hs:z.Live s) (hp:z.Has p)
    (ha:z.ReadyVer z.u A)
    {u:(z.X s).Aut} (hu:u.hom=z.ver s A)
    {V:z.H.Obj} {f:(HX.Hom (V) (V))} (q:(HX.Hom (z.Y s p .canon) (V)))
    (comm:f.comp q=q.comp (z.verY s p .canon .canon A)) (U) :
    let r W:=q.image (z.paint s p .canon W)
    let a:=z.home s .canon
    f.image (r U)≤r (u.image U) ∧
      (r (u.image U)).dim≤(f.image (r U)).dim+a.refund a u.hom ⊤ ⊥ p:=by
  intro r a
  have sp:a.Spec a p u.hom (z.verY s p .canon .canon A):=by
    rw [hu]
    exact z.slot_spec_ver (M:= .const .canon) (N:= .const .canon) hs hp 0 0 z.valid_canon z.valid_canon
      (ha.mod.mono z.gaps_d.1.le) (ha.ok.flies ..)
  dsimp only [r]
  rw [←Hom.image_comp,comm,Hom.image_comp]
  have l:=q.image_mono (sp.red_image U)
  refine ⟨l,?_⟩
  rw [add_comm,← sub_le_iff_le_add]
  apply le_trans _ (sp.refund_inj_image u.bijective.1 U)
  rw [sp.refund_eq]
  simp only [Hom.pass,a.red_bot hp,sup_bot_eq]
  apply le_trans _ (q.leak_image_le ..)
  rw [Sub.leak_eq,sup_eq_left.mpr l]
  exact le_rfl
variable {u:(z.X L).Aut} {v:(z.X H).Aut}
set_option synthInstance.maxSize 2048 in
private theorem vert66 (z:Station) (p:HPrime) (A:z.mat) :
    ∀ i σ,z.vertical p A i σ=z.vertical p A i (z.k.asHigh i 1 σ):=by
  intro i σ
  have w:z.vertical p A i=z.vert A:=iconst_apply (z.vert A) i
  have a (t:z.k.Gal):z.vert A t=A:=iconst_apply A t
  rw [w,a,a]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 750000 in
private theorem shift_hit (ha:z.ReadyVer z.u A) (hu:u.hom=z.ver L A)
    (hv:v.hom=z.ver H A) (hp:p∈z.hits L H) (U V) :
    let P:=z.poolLowCut hp
    let Q:=z.poolHighCut hp
    let a:=z.home H .canon
    |(P (u.image U)).delta (Q (v.image V))-(P U).delta (Q V)| ≤
      (P (u.image U)).dim-(P U).dim+3*a.refund a v.hom ⊤ ⊥ p:=by
  intro P Q a
  have ok:=z.okLocal_vertical.mpr (ha.ok.integralAt p)
  have c:=z.coherent_vertical p A
  have ll:=z.hits_low hp
  have lh:=z.hits_high hp
  have beam:=z.beam_commOn (z.hits_pairing hp) ll (HitSide.lo.low_sub ..).le lh
    (HitSide.lo.high_sub ..).le ok ok c c (vert66 z p A)
  have i:=steer_cut ll (z.hits_has hp) ha hu _ beam.1 U
  have j:=steer_cut lh (z.hits_has hp) ha hv _ beam.2
  refine delta_shift_bound _ i.1 (j V).1 ((j V).2.trans (add_le_add_left (Hom.dim_image_le ..) _)) ?_
  have t:=(j ⊤).2
  rw [Hom.image_top,v.range_eq] at t
  rw [← Q.top]
  exact t
set_option synthInstance.maxSize 2048 in
private theorem sumErr66 {G:Scale} {I:NSA.Obj.{0}} [G.Small I]
    {a b d f r:I→G.R} (la:Legal a) (lb:Legal b) (ld:Legal d) (lf:Legal f) (lr:Legal r)
    (h:∀ i,|a i-b i|≤d i-f i+3*r i) :
    |Scale.sum a-Scale.sum b|≤Scale.sum d-Scale.sum f+3*Scale.sum r:=by
  have h1:=legal_bin Scale.legal_sub ld lf
  have h2:=legal_bin Scale.legal_mul (legalK (3:G.R)) lr
  have k:=legal_bin Scale.legal_add h1 h2
  rw [abs_le,neg_le,neg_sub,←Scale.sum_sub ld lf,←Scale.sum_mul _ lr,←Scale.sum_add h1 h2,
    ←Scale.sum_sub lb la,←Scale.sum_sub la lb]
  constructor
  · refine Scale.sum_mono (legal_bin Scale.legal_sub lb la) k (fun i=>?_ )
    simpa only [neg_sub] using neg_le.mp (abs_le.mp (h i)).1
  · exact Scale.sum_mono (legal_bin Scale.legal_sub la lb) k (fun i=>(abs_le.mp (h i)).2)
set_option synthInstance.maxSize 2048 in
private theorem piErr66 {G:Scale} {κC:HX.Sig G} {C:HX G κC} {I:NSA.Obj.{0}} [G.Small I]
    {F:I→C.Obj} (f:Legal F) {A B D E:∀ i,(F i).Sub} (a:Legal A) (b:Legal B) (d:Legal D) (e:Legal E)
    {r:I→G.R} (lr:Legal r)
    (h:∀ i,|(A i).delta (B i)-(D i).delta (E i)|≤(A i).dim-(D i).dim+3*r i) :
    |(Sub.pi A).delta (Sub.pi B)-(Sub.pi D).delta (Sub.pi E)|≤
      (Sub.pi A).dim-(Sub.pi D).dim+3*Scale.sum r:=by
  have lk {U V:∀ i,(F i).Sub} (u:Legal U) (v:Legal V):Legal (fun i=>(U i).leak (V i)):=
    legal_fun fun _ _ w=>((Sub.legal_leak.map (f.map w)).app (u.map w)).app (v.map w)
  have dm {U:∀ i,(F i).Sub} (u:Legal U):Legal (fun i=>(U i).dim):=
    legal_fun fun _ _ w=>(Sub.legal_dim.map (f.map w)).app (u.map w)
  rw [Sub.delta,Sub.delta,Sub.leak_pi _ _ f a b,Sub.leak_pi _ _ f b a,
    Sub.leak_pi _ _ f d e,Sub.leak_pi _ _ f e d,Sub.dim_pi _ f a,Sub.dim_pi _ f d,
    ←Scale.sum_add (lk a b) (lk b a),←Scale.sum_add (lk d e) (lk e d)]
  exact sumErr66 (legal_bin Scale.legal_add (lk a b) (lk b a))
    (legal_bin Scale.legal_add (lk d e) (lk e d)) (dm a) (dm d) lr h
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 960000 in
theorem shift_pool (ha:z.ReadyVer z.u A) (hu:u.hom=z.ver L A)
    (hv:v.hom=z.ver H A) (U V) :
    let P:=z.poolLow L H
    let Q:=z.poolHigh L H
    let a:=z.home H .canon
    |(P (u.image U)).delta (Q (v.image V))-(P U).delta (Q V)| ≤
      (P (u.image U)).dim-(P U).dim+3*a.rebate a v.hom ⊤ ⊥:=by
  intro P Q a
  have l:=a.legal_refund_p a v.hom ⊤ ⊥
  have r:Scale.sum (fun i:z.hitIdx L H=>a.refund a v.hom ⊤ ⊥ (ival i)) ≤
      a.rebate a v.hom ⊤ ⊥:=by
    rw [z.sum_hitIdx L H _ l]
    exact Scale.sumOn_le_of_subset (t:=z.primes) l (fun _ hp=>z.hits_has hp)
      (fun _ _ _=>a.refund_nonneg ..)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by norm_num)))
  have w:Legal (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)):=legal_fun fun I i h=>
    ((((z.legal_lensObj .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h))
  have x (D:(z.X L).Sub):Legal (fun i:z.hitIdx L H=>z.lensLowAt .lo L H (ival i) D):=legal_fun fun I i h=>
    (((((z.legal_lensLowAt .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h)).app (legal_auto _ I))
  have y (D:(z.X H).Sub):Legal (fun i:z.hitIdx L H=>z.lensHighAt .lo L H (ival i) D):=legal_fun fun I i h=>
    (((((z.legal_lensHighAt .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h)).app (legal_auto _ I))
  have b:Legal (fun i:z.hitIdx L H=>a.refund a v.hom ⊤ ⊥ (ival i)):=legal_fun fun _ _ h=>l.map (HMeasure.legal_ival.map h)
  exact piErr66 w (x (u.image U)) (y (v.image V)) (x U) (y V) b
    (fun i=>shift_hit ha hu hv (z.mem_hits_ival i) U V)
set_option synthInstance.maxSize 2048 in
private theorem shift_cost_tiny (m:Scale) (mh:m<z.u)
    (hh:H.Good m) (deep:m.Tiny L.nu⁻¹)
    (cross:z.PoolCross L H) (ha:m.Mod (z.price A))
    (hv:v.hom=z.ver H A) :
    let a:=z.home H .canon
    pinLe (z.G.res m.v) ((a.rebate a v.hom ⊤ ⊥)/(z.pool L H).volumeUnit) ((0:z.G.R)):=by
  intro a
  have b:a.Budget z.u a v.hom (2*z.price A*H.nu):=by
    rw [hv]
    exact z.slot_ver_price (Slot.later35 hh.1 mh.le) z.u.mod_zero z.worn_canon (ha.mono mh.le)
  have mc:=((B35.twoMod m).mul ha).mul (Slot.nu35 hh.1)
  have r:=b.rebate_full v.bijective (mc.mono (mh.le.trans z.ur35))
  rw [add_sub_cancel_right] at r
  rw [cross.pool_unit]
  have large:m.Tiny (z.pool L H).dim.val⁻¹:=by
    apply B35.bigInv
    intro h
    have j:=Grow.trans cross.dim_pool_range.1.weaken h
    rw [hitVolume] at j
    have q:=j.mul (Slot.miMu37 hh)
    rw [mul_assoc,mul_inv_cancel₀ H.mu_pos.ne',mul_one,one_mul] at q
    have u:=deep.mul_mod q
    rw [inv_mul_cancel₀ L.nu_pos.ne'] at u
    exact u (Grow.refl _)
  apply (C38.pass (mh.le.trans z.ug35)).mpr
  rw [Scale.R.val_zero,Scale.R.val_div,div_eq_mul_inv]
  have p:=D37.positive38 cross.dim_pool_pos
  have t:m.Tiny (max ((a.rebate a v.hom ⊤ ⊥).val-2*z.price A*H.nu) 0):=Scale.Tiny.mono r mh.le
  apply B35.bound ((t.mul_mod large.mod).add (large.mul_mod mc))
  rw [sub_zero,mul_comm _ (2*_ * _),←add_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (le_max_left ..)) (inv_pos.mpr p).le
section
variable {m:Scale} (mh:m<z.u)
    (hh:H.Good m) (deep:m.Tiny L.nu⁻¹)
    (cross:z.PoolCross L H) (small:m.Tiny (HitSide.lo.error L H))
include mh hh deep cross small
set_option synthInstance.maxSize 2048 in
private theorem shift_pool_reg (ha:z.ReadyVer m A)
    (hu:u.hom=z.ver L A) (hv:v.hom=z.ver H A) (U V) :
    let P:=z.poolLow L H
    let Q:=z.poolHigh L H
    pinEq (z.G.res m.v) ((P (u.image U)).delta (Q (v.image V))/(z.pool L H).volumeUnit) (
          (P U).delta (Q V)/(z.pool L H).volumeUnit):=by
  have e:=div_le_div_of_nonneg_right
    (shift_pool (ha.up mh.le) hu hv U V) (z.pool L H).volumeUnit_pos.le
  dsimp only at e ⊢
  have pos:=(z.pool L H).volumeUnit_pos
  conv_lhs at e =>
    rw [← abs_of_pos pos,← abs_div,sub_div]
  rw [add_div,sub_div,mul_div_assoc] at e
  have u':=cross.low_length_err (u.image U)
  rw [Iso.dim_image] at u'
  have g:=mh.le.trans z.ug35
  have tiny:pinMuch (z.G.res m.v) (z.G.res (HitSide.lo.error L H)) (1):=
    ((Foam.Matches.of_res z.G _ (small.mod.mono g)).iff_much (Foam.Matches.one _)
      (Foam.Matches.of_res _ _ (Scale.le_def.mp g)) (fun t=>t (Grow.refl _))).mpr small
  have e₁:=Grow.trans_much (Grow.weaken u') tiny
  have e₂:=Grow.trans_much (Grow.weaken (cross.low_length_err U)) tiny
  have cost:=shift_cost_tiny m mh hh deep cross ha.mod hv
  have inc:=AlmostEq.trans (show AlmostEq _ _ _ from e₁) (AlmostEq.symm (show AlmostEq _ _ _ from e₂))
  apply (C38.same g).mpr
  have b:=Scale.R.val_le.mpr e
  rw [Scale.R.val_abs,Scale.R.val_sub,Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_ofNat] at b
  have r:=(C38.pass g).mp cost
  rw [Scale.R.val_zero] at r
  have j:=(C38.same g).mp inc
  refine Grow.trans_much (Grow.of_abs_le (b.trans (le_trans ?_ (le_abs_self _)))) (Scale.Tiny.add j (Scale.Tiny.mul_mod r ((B35.twoMod m).add m.mod_one)))
  rw [show (2:fixed ℝ)+1=3 by norm_num,mul_comm _ (3:fixed ℝ),sub_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
set_option synthInstance.maxSize 2048 in
theorem shift_pool_eq (ha:m.Mod (z.price A))
    (hu:u.hom=z.ver L A) (hv:v.hom=z.ver H A) (U V) :
    let P:=z.poolLow L H
    let Q:=z.poolHigh L H
    pinEq (z.G.res m.v) ((P (u.image U)).delta (Q (v.image V))/(z.pool L H).volumeUnit) (
          (P U).delta (Q V)/(z.pool L H).volumeUnit):=by
  obtain ⟨D,N,d,n,_,f⟩:=z.clear_ver ha mh.le
  obtain ⟨b,hb,eb⟩:=f cross.low
  obtain ⟨w,hw,ew⟩:=f cross.high
  rw [← hu] at eb
  rw [← hv] at ew
  have q:=shift_pool_reg mh hh deep cross small n (u:=b*u) (v:=w*v) eb ew U V
  have p:=shift_pool_reg mh hh deep cross small d hb hw (u.image U) (v.image V)
  dsimp only at q p ⊢
  rw [Iso.image_mul,Iso.image_mul] at q
  exact AlmostEq.trans (AlmostEq.symm p) q
set_option synthInstance.maxSize 2048 in
theorem shift_pool_nd₁ (ha:m.Mod (z.price A))
    (hu:u.hom=z.ver L A) (hv:v.hom=z.ver H A)
    {X Y} (hx:Flag.Fits X m) (hy:Flag.Fits Y m) :
    let P:=z.poolLow L H
    let Q:=z.poolHigh L H
    pinEq (z.G.res m.v) ((P.map (u.move X)).nd₁ (Q.map (v.move Y))) (
          (P.map X).nd₁ (Q.map Y)):=by
  intro P Q
  rw [Flag.nd₁_eq,Flag.nd₁_eq]
  simp -failIfUnchanged only [HX.Obj.Flag.over_layer,HX.Obj.Flag.d₁,←Piece.integral_add,←Piece.integral_div]; apply Piece.Layer.both; intro t; simp -failIfUnchanged only [Piece.Layer.Rule.Goal,HX.Obj.Flag.overDensity_val,Piece.add_val,Piece.div_val]
  by_cases ht:m.Mod t
  · exact .inr ⟨shift_pool_eq mh hh deep cross small ha hu hv (X.cut t) (Y.cut t),
      C38.rise (mh.le.trans z.ug35) ht⟩
  · have hx':(u.move X).Fits m:=hx.map _
    have hy':(v.move Y).Fits m:=hy.map _
    left
    rw [(hx'.map P).far ht,(hx.map P).far ht,(hy'.map Q).far ht,(hy.map Q).far ht]
end
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.VF.Spur
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI]
variable {z:Archive} {s t:Slot} {x y:(NSA.fixed ℝ)} {p:HPrime} {o:Output z}
open Square.Curve
section
set_option synthInstance.maxSize 2048 in
theorem Post.fG {k:SQ.Setup z.main} (p:Post z k):k.f≤z.main.G :=
  p.f_gS.trans (gS_G z)
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
theorem edge_res {G g:Scale} (h:g≤G) {x} (m:g.Mod x) :
    g.Mod (G.res x).val :=
  B35.resMod h m
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
theorem edge_pos {G g:Scale} (h:g≤G):0<G.res g.v:=by
  have r:=B35.res G.mod_one (Scale.le_def.mp h) (one_le_two.trans g.two_le)
  rw [Scale.res_one] at r
  exact zero_lt_one.trans_le r
set_option synthInstance.maxSize 2048 in
theorem mu_edge {k:SQ.Setup z.main} (p:Post z k) (hs:s.Good k.f) :
    k.f.Mod (z.main.G.res s.mu).val :=
  edge_res p.fG (Slot.mu35 hs.1)
end
namespace Dawn
variable (d:Dawn o)
include d
variable {k:SQ.Setup z.main} {c:z.main.G.R}
set_option synthInstance.maxSize 2048 in
private lemma sprout (p:Post z k) (c0:0≤c) (cm:k.f.Mod c.val)
    {v:z.main.G.R} (vm:k.f.Mod v.val) :
    ∃ w r U,Talus o k c w r U∧(pinEq (z.main.G.res k.f.v) (w) (v)):=by
  let r:=(z.main.G.res k.J.v)⁻¹
  have j:=p.J_gS.trans (gS_G z)
  have j0:=edge_pos j
  have ej:=edge_v j
  have ef:=edge_v p.fG
  have r0:0<r:=inv_pos.mpr j0
  obtain ⟨w,gap,U,h⟩:=k.globalSec.crest (o.K k.len) c v r0.le
  have e:(pinEq (z.main.G.res k.f.v) (w) (v)):=by
    unfold r at gap
    rw [k.dim_space] at gap
    have t:k.T.Mod (z.main.G.res k.len).val:=edge_res
      k.tg37 k.lm37
    apply (C38.same p.fG).mpr
    have a:k.T.Tiny ((z.main.G.res k.J.v).val)⁻¹:=
      B35.bigInv (fun u=>(Scale.lt_def.mp k.gaps_J.2.2.1) (Grow.trans ej.1.weaken u))
    have b:=Scale.R.val_le.mpr gap
    rw [Scale.R.val_abs,Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_inv,mul_comm 2] at b
    exact Scale.Tiny.mono (Grow.trans_much (Grow.of_abs_le (b.trans (le_abs_self _))) ((a.mul_mod (B35.twoMod k.T)).mul_mod t)) k.ft37
  exact ⟨w,r,U,⟨d,p,c0,cm,B35.approx ((C38.same p.fG).mp e) vm,r0,
    (by unfold r; rw [inv_inv]; exact B35.resMod j (B35.selfMod k.J)),h⟩,e⟩
variable [SQ.Soundness] [SQ.Tight]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 940000 in
theorem stable_peak (p:Post z k) (hs:s.Good k.f)
    (c0:0≤c) (cm:k.f.Mod c.val) {v:z.main.G.R} (vm:k.f.Mod v.val) :
    ∃ U,z.main.Stable s k.f U ∧
      (pinEq (z.main.G.res k.f.v) ((z.main.sec s.mu).pressure (o.K s.mu) c v U) ((z.main.sec s.mu).peak (o.K s.mu) c v)):=by
  obtain ⟨w,r,Z,T,e⟩:=d.sprout p c0 cm vm
  obtain ⟨U,u⟩:=(z.main.sec s.mu).peak_attain (o.K s.mu) c w
  refine ⟨U,T.stable hs u,?_⟩
  have m (V) :
      (pinEq (z.main.G.res k.f.v) ((z.main.sec s.mu).pressure (o.K s.mu) c v V) ((z.main.sec s.mu).pressure (o.K s.mu) c w V)):=by
    rw [pinEq,Bundle.pressure_shift]
    have dv:=V.dim_le
    rw [z.main.dim_V ((regular_slot (p.good hs)).width z)] at dv
    have n:k.f.Mod V.dim.val:=D37.md (mu_edge p hs) V.dim_nonneg dv
    change ¬ Grow (z.main.G.res k.f.v) 1 ((w-v)*V.dim)
    rw [C38.changeG p.fG,Scale.R.val_one,Scale.R.val_mul,Scale.R.val_sub]
    exact Scale.Tiny.mul_mod ((C38.same p.fG).mp e) n
  obtain ⟨V,x⟩:=(z.main.sec s.mu).peak_attain (o.K s.mu) c v
  apply AlmostLE.antisymm (AlmostLE.of_le ((z.main.sec s.mu).pressure_le (o.K s.mu) c v U))
  rw [←x]
  have le:=(z.main.sec s.mu).pressure_le (o.K s.mu) c w V
  rw [←u] at le
  exact AlmostLE.trans (AlmostEq.le (m V)) (AlmostLE.trans (AlmostLE.of_le le) (AlmostEq.le (AlmostEq.symm (m U))))
set_option synthInstance.maxSize 2048 in
omit [SQ.Soundness] [SQ.Tight] in
set_option maxHeartbeats 900000 in
theorem sec_affordable (p:Post z k) (hs:s.Good k.f)
    (cm:k.f.Mod c.val) {v:z.main.G.R} (vm:k.f.Mod v.val) {U}
    (opt:(pinLe (z.main.G.res k.f.v) ((0:z.main.G.R)) ((z.main.sec s.mu).pressure (o.K s.mu) c v U))) :
    k.f.Mod ((z.main.sec s.mu).d U).val:=by
  have m:=Curve.Bundle.moment_delta _ (d.boxK s.mu) (p.amp.mono p.fG) U ⊥
  rw [Obj.Flag.moment_bot,sub_zero,Obj.Sub.delta_bot] at m
  have l:=U.dim_le
  rw [z.main.dim_V ((regular_slot (p.good hs)).width z)] at l
  unfold Curve.Bundle.pressure at opt
  have du:k.f.Mod U.dim.val:=D37.md (mu_edge p hs) U.dim_nonneg l
  have mb:=Scale.R.val_le.mpr m
  rw [Scale.R.val_abs,Scale.R.val_mul] at mb
  have mm:k.f.Mod ((o.K s.mu).moment U).val:=Z37.absmod ((edge_res p.fG p.amp).mul du) mb
  have a:=(C38.pass p.fG).mp opt
  simp only [Scale.R.val_zero,Scale.R.val_sub,Scale.R.val_add,Scale.R.val_mul,Scale.R.val_ofNat] at a
  apply B35.bounded ((vm.mul du).sub (((B35.twoMod k.f).mul cm).mul mm)) k.f.mod_zero
  · exact B35.move a (by apply le_of_eq;abel)
  · have w:=Scale.R.val_le.mpr (z.main.sec_upper U)
    rw [Scale.R.val_zero] at w
    exact B35.le w
set_option synthInstance.maxSize 2048 in
omit [SQ.Soundness] [SQ.Tight] in
set_option maxHeartbeats 850000 in
theorem critical_moment (hs:s.Good gS) (U) :
    (pinEq (z.main.G.res gS.v) ((o.K s.mu).moment U) ((o.Y s).moment U)):=by
  unfold Obj.Flag.moment
  simp (disch:=exact legal_fun fun _ _ b=>(Sub.legal_dim.app (legal_all _)).map (((Sub.legal_inf.app (legal_all _)).app (legal_all _)).map b)) only [Flag.lift_layer]
  apply Piece.Layer.both
  intro u
  simp only [Piece.Layer.Rule.Goal,HX.Obj.Flag.density_val]
  by_cases m:gS.Mod u
  · refine .inr ⟨?_,C38.rise (gS_G z) m⟩
    have i:=d.critical hs u
    have j:(HX.EqAt (NSA.Scale.eye (gS) _) (U ⊓ (o.K s.mu).cut u) (U ⊓ (o.Y s).cut u)):=by
      constructor
      · intro x; rw [Obj.Sub.mem_inf,Obj.Sub.mem_inf]; rintro ⟨a,b⟩; exact ⟨a,i.1 b⟩
      · intro x; rw [Obj.Sub.mem_inf,Obj.Sub.mem_inf]; rintro ⟨a,b⟩; exact ⟨a,i.2 b⟩
    rw [pinEq,sub_sub_sub_cancel_right]
    exact (C38.same (gS_G z)).mpr j.approx_dim
  · left
    have a:gS.Mod amplitude:=N36.mq (by decide:1100≤1000000)
    rw [((d.boxK _).fits a).far m,((d.boxY _).fits a).far m]
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Collision.Tie

-- OAI.NumberTheory.RankCircuits.Frost.Twist
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square NumberField Module
variable {L : Type}

abbrev Fork (K L : Type) [Field K] [NumberField K] := Gal(K/ℚ) → Matrix L L K

def Denomu (a : Fork K L) (d : ℕ) :=
  0 < d ∧ ∀ σ, Integral ((d : K) • a σ)

lemma one_denom (a : Fork K L) (h : ∀ σ, Integral (a σ)) : Denomu a 1 :=
  ⟨one_pos, fun σ => by simpa using h σ⟩

variable [Fintype L]

lemma exists_denomu (a : Fork K L) : ∃ d, Denomu a d := by
  obtain ⟨t,tn,h⟩ := exists_recast (fun i : (Gal(K/ℚ)) × L × L => a i.1 i.2.1 i.2.2)
  let d := Ideal.absNorm (Ideal.span {t})
  obtain ⟨v,hv⟩ : t ∣ (d : 𝓞 K) := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  refine ⟨d, Nat.pos_of_ne_zero ?_, ?_⟩
  · exact mt (Ideal.absNorm_eq_zero_iff.trans Ideal.span_singleton_eq_bot).mp tn
  intro σ i j
  convert (show IsIntegral ℤ ((v * recast t (a σ i j) : 𝓞 K) : K) from
    (v * recast t (a σ i j)).property) using 1
  have hd : (d : K) = (t:K)*v := by exact_mod_cast hv
  change (d : K) * a σ i j = (v : K) * (recast t (a σ i j) : K)
  rw [show (recast t (a σ i j) : K) = (t : K)*a σ i j from h (σ,i,j),hd]
  ring

def twist (a : Fork K L) (d : ℕ) (σ : (Gal(K/ℚ))) (p : Rod K L × Rod K L) : Rod K L :=
  d • p.2 - Track.act ((d : K) • a σ) p.1

variable {a : Fork K L} {d : ℕ}

lemma twist_K (hd : Denomu a d) (σ : (Gal(K/ℚ))) (p) (i) :
    (twist a d σ p i : K) = d * maskMap a p σ i := by
  change ((d • p.2 i - _ : 𝓞 K) : K) =
    d * ((p.2 i : K) - (a σ).mulVec (fun j => p.1 j) i)
  have act := congrFun (Track.coe_act (hd.2 σ) p.1) i
  rw [Matrix.smul_mulVec] at act
  rw [mul_sub,nsmul_eq_mul]
  exact congrArg (fun t : K => (d:K)*(p.2 i:K) - t) act

variable {s : Stamp} {n : ℕ} {f : α → Rod K L × Rod K L}

lemma twist_tag [PrismAPI] [IsGalois ℚ K]
    (hd : Denomu a d) (x : Desk P α) :
    (dyeMask P n s a).check x f ↔
      ∀ σ i, x.Tagged (entry n s σ) (fun t => twist a d σ (f t) i) := by
  refine forall_congr' fun σ => forall_congr' fun i => ?_
  apply (hue P n s σ).pass_iff (d := (d : 𝓞 K))
  exact ⟨Nat.cast_ne_zero.mpr hd.1.ne', fun _ => twist_K hd _ _ _⟩

def flare (k : Kit K) (a : Fork K L) (d : ℕ) (g u v : ℝ) :=
  max (u + ⨆ σ, rowHt ((d:K) • a σ)) (v + log d) + 2*k.surcharge + g+10

variable {k : Kit K} {g u v : ℝ}

omit [Fintype L] in
lemma flare_v (hd : Denomu a d) :
    v + g + 10 ≤ flare k a d g u v := by
  have h := log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd.1)
  unfold flare
  linarith [k.surcharge_nonneg,
    le_max_right (u + ⨆ σ, rowHt ((d:K) • a σ)) (v + log d)]

omit [Fintype L] in
lemma flare_one :
    flare k a 1 g u v =
      max (u + ⨆ σ, rowHt (a σ)) v + 2*k.surcharge + g+10 := by
  simp [flare]

lemma twist_size (hd : Denomu a d) {p : Rod K L × Rod K L} (hp : Bounds k u v p)
    (σ : (Gal(K/ℚ))) :
    Fits k (flare k a d g u v - g - 4) (twist a d σ p) := by
  let H (σ : (Gal(K/ℚ))) := rowHt ((d:K) • a σ)
  have hs : H σ ≤ ⨆ σ, H σ := le_ciSup (Set.finite_range H).bddAbove σ
  intro i
  rw [twist, map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
  push_cast
  apply (abs_sub ..).trans
  let q := max (u + ⨆ σ, H σ) (v + log d) + 2*k.surcharge
  rw [show flare k a d g u v - g - 4 = q + 6 by unfold flare q H; ring,exp_add]
  refine le_trans (b := exp q + exp q) (add_le_add ?_ ?_) ?_
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ d * exp v := mul_le_mul_of_nonneg_left (hp.2 i) (Nat.cast_nonneg _)
      _ = exp (v + log d) := by rw [exp_add,exp_log (Nat.cast_pos.mpr hd.1), mul_comm]
      _ ≤ exp q := exp_le_exp.mpr
        ((le_max_right _ _).trans (le_add_of_nonneg_right (by linarith [k.surcharge_nonneg])))
  · exact (k.size_act (hd.2 σ) hp.1 i).trans (exp_le_exp.mpr
      (add_le_add ((add_le_add le_rfl hs).trans (le_max_left ..)) le_rfl))
  · nlinarith [add_one_le_exp 6,exp_pos q]

end OAI.NumberTheory.RankCircuits.Frost
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Dock.Fees
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square


open NumberField WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

set_option synthInstance.maxSize 2048 in
lemma clean : P.Clean X.code := (P.clean_X X.j).pow X.m

variable [IsGalois ℚ K]

open Module

set_option synthInstance.maxSize 2048 in
lemma fee_U : StepCost P.uu X.lat (X.m * finrank ℚ K * P.μ) := by
  rw [mul_comm (X.m : ℝ), ← Nat.cast_mul]
  refine P.step_of_mult X.clean P.uu_val ?_
  rw [code,mult_comm,(P.X_U _).symm.mult_pow,mult_comm,P.mult_X_U,←pow_mul]

set_option synthInstance.maxSize 2048 in
lemma fee_P : StepCost P.pp X.lat
    (X.m * finrank ℚ K * ((p.val:ℝ)^(-(X.j:ℤ)) * Real.log p.val)) := by
  rw [← P.e_mul, ←mul_assoc, mul_assoc (X.m:ℝ) _ (P.e X.j:ℝ),
    mul_comm (X.m:ℝ),←Nat.cast_mul,←Nat.cast_mul]
  refine P.step_of_mult X.clean P.pp_val ?_
  rw [code,mult_comm,(P.X_pi _).symm.mult_pow,mult_comm,P.mult_X_pi,←pow_mul]

set_option synthInstance.maxSize 2048 in
lemma link_rack (i) : Linked X.lat (X.rack i) := by
  have h : Linked X.lat X.sep := P.linked_sep ..
  have g := ((X.fee_P.of_link h).pow X.m).1
  have k : (WPrism.move (P.pp ^ X.m) X.ratio) ≤ X.sep := P.ratio_clear ..
  have t := (g.sub le_rfl (P.pp_le _ _) (shift_mono _ (P.sep_ratio ..)) k).shift (P.pp ^ X.m)⁻¹
  rw [shift_inv,shift_inv] at t
  rw [rack]
  split
  · exact Linked.refl _
  split
  · exact h
  · exact h.trans t

set_option synthInstance.maxSize 2048 in
lemma link (a) : Linked X.lat (X.berth a) :=
  (X.link_rack _).trans (((X.fee_P.of_link (X.link_rack _)).zpow _).1.symm)

end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Dock.Letter
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square


open NumberField WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

variable {ι : Type} [Fintype ι]

def Letter (r : (((ι → P.F) →ₗ[P.T] (ι → P.F)))) (M : ((Gal(K/ℚ) → Matrix ι ι K))) :=
  ∃ A, penNib A = r ∧ ∀ i j, P.Represents X.j X.m (A i j) (fun σ => M σ i j)

def poem (M : ((Gal(K/ℚ) → Matrix ι ι K))) : (((ι → P.F) →ₗ[P.T] (ι → P.F))) :=
  penNib (Matrix.of (fun i j => P.portray X.j X.m (fun σ => M σ i j)))

lemma letter_poem (M : ((Gal(K/ℚ) → Matrix ι ι K))) : X.Letter (X.poem M) M :=
  ⟨_,rfl,fun _ _ => P.represents_portray _ _ _⟩

lemma letter_zero : X.Letter (ι := ι) 0 0 := by
  refine ⟨0, ?_, fun _ _ _ => by simp⟩
  ext; change (0 : Matrix _ _ _).mulVec _ _ = 0; simp

lemma letter_float (A : Matrix ι ι K) :
    X.Letter (penNib (P.float A)) (fun _ => A) :=
  ⟨_,rfl,fun _ _ _ => rfl⟩

variable {X} {r s : (ι → P.F) →ₗ[P.T] (ι → P.F)} {M N : Gal(K/ℚ) → Matrix ι ι K}
namespace Letter

lemma add (h : X.Letter r M) (k : X.Letter s N) :
    X.Letter (r+s) (M+N) := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  refine ⟨_,penNib_add ..,fun i j σ => ?_⟩
  simp [a i j σ,b i j σ]

lemma sub (h : X.Letter r M) (k : X.Letter s N) :
    X.Letter (r-s) (M-N) := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  refine ⟨_,penNib_sub ..,fun i j σ => ?_⟩
  simp [a i j σ,b i j σ]

lemma mul (h : X.Letter r M) (k : X.Letter s N) :
    X.Letter (r.comp s) (M*N) := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  refine ⟨_,penNib_mul ..,fun i j σ => ?_⟩
  simp [Matrix.mul_apply,fun l => a i l σ,fun l => b l j σ]

lemma mono {Y : Cabin P} (h : Y.Letter r M) (l : X.Part Y) : X.Letter r M :=
  let ⟨_,e,a⟩ := h
  ⟨_,e,fun i j σ => P.atX_mono (l.beta σ) (a i j σ)⟩

lemma agree (h : X.Letter r M) (k : X.Letter s M) (x) :
    (r-s) x ∈ lanes ι X.ghost := by
  obtain ⟨A,rfl,a⟩ := h; obtain ⟨B,rfl,b⟩ := k
  rw [←penNib_sub,mem_lanes]; intro i
  refine sum_mem (fun j _ => ?_)
  change (A-B) i j * x j ∈ _
  rw [mul_comm,Matrix.sub_apply]
  exact P.I_mul _ (P.mem_I.mpr (by rw [code,map_sub,P.combine_B _ _
    (fun σ => (a i j σ).trans (b i j σ).symm),sub_self]))

lemma stable [PrismAPI] (h : X.Letter r M) (a : Gauge)
    (int : ∀ (σ : Gal(K/ℚ)) i j, ‖v (σ (M σ i j))‖ ≤ 1)
    (co : 1 ≤ a.shape ∨ ∀ g σ, IsInertia v g → M (g*σ) = M σ) :
    lanes ι (X.berth a) ≤ (lanes ι (X.berth a)).comap r := by
  obtain ⟨A,rfl,e⟩ := h
  refine (penNib_le ..).mpr (fun i j => ?_)
  rcases co with hs|hc
  · rw [berth,scale_shift,shift_le_shift]
    exact X.scale_sep ((e i j).mem_sep (fun _ => int ..)) hs
  · refine (X.on_berth a).scale_lat ((e i j).mem_lat (fun _ => int ..) (fun σ τ h => ?_))
    have d : IsInertia v (τ*σ⁻¹) := by
      intro x hx
      have l : ‖v (σ (σ.symm x))‖ ≤ 1 := by simpa
      change ‖v (τ (σ.symm x)) - v x‖ < 1
      simpa using P.c_residue h 0 (by simp) _ l
    rw [← hc _ σ d,inv_mul_cancel_right]

end Letter
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Lens.Side
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square


open NumberField WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} {X Y Z : Cabin P}

set_option synthInstance.maxSize 2048 in
def lock (X Y : Cabin P) := P.lat (X.code * Y.code)

set_option synthInstance.maxSize 2048 in
def slit (X Y : Cabin P) := P.cut X.code Y.code

set_option synthInstance.maxSize 2048 in
def polar (X Y : Cabin P) := P.focusOn X.code Y.code

set_option synthInstance.maxSize 2048 in
def SplitJoint (X Y : Cabin P) := P.Fork X.code Y.code

set_option synthInstance.maxSize 2048 in
lemma lock_swap (X Y : Cabin P) : X.lock Y = Y.lock X := by
  rw [lock,lock,mul_comm]

set_option synthInstance.maxSize 2048 in
lemma lock_off (x : X.m = 0) (y : Y.m = 0) : X.lock Y = ⊤ := by
  rw [lock,X.code_off x,Y.code_off y,mul_one,P.lat_one]

set_option synthInstance.maxSize 2048 in
lemma lat_off (x : X.m = 0) : X.lat = ⊤ := by rw [lat,X.code_off x,P.lat_one]

set_option synthInstance.maxSize 2048 in
lemma slit_off (x : X.m = 0) (Y : Cabin P) : X.slit Y = ⊤ :=
  X.top_off x (P.on_cut ..)

set_option synthInstance.maxSize 2048 in
lemma split_off (x : X.m = 0) (y : Y.m = 0) : X.SplitJoint Y := by
  rw [SplitJoint,X.code_off x,Y.code_off y]
  exact ⟨P.clean_one,P.clean_one, ⟨1,0,by simp⟩⟩

set_option synthInstance.maxSize 2048 in
lemma split_of (h : X.j < Y.j) : X.SplitJoint Y :=
  (P.fork_X h.ne).powers _ _

variable [IsGalois ℚ K]

set_option synthInstance.maxSize 2048 in
lemma lock_vol (h : X.j < Y.j) :
    rix (X.lock Y) (X.lat ⊓ Y.lat) = rix ((WPrism.move (P.pp^X.m) Y.lat)) Y.lat := by
  have f : P.Fork X.code Y.code := split_of h
  refine f.rix_double.trans ?_
  rw [lat,← P.cut_shift _ (P.pp_pow _),P.rix_cut f.right,code,code,
    (P.X_X h.ne).mult_powers,(P.X_pi _).mult_powers,
    P.mult_X_X h,P.mult_X_pi,mul_comm X.m]

variable {d : ℕ}

set_option synthInstance.maxSize 2048 in
lemma slits_u (h : X.j < Y.j) (l : P.e Y.j * (X.m + Y.m) ≤ d) :
    (WPrism.move (P.uu^d) X.lat) ≤ X.slit Y ∧ (WPrism.move (P.uu^d) Y.lat) ≤ Y.slit X := by
  have s : P.U^d ∈ box X.code Y.code := by
    refine Ideal.mem_of_dvd _ (pow_dvd_pow _ l) ?_
    rw [pow_mul]
    exact box_pow (by rw [P.box_lo h]; exact box_right _ _) (Nat.le_succ _)
  rw [lat,lat,← P.cut_shift _ (P.uu_pow d),← P.cut_shift _ (P.uu_pow d)]
  exact ⟨P.cut_order s,P.cut_order (by rwa [box_comm])⟩

omit [IsGalois ℚ K] in
set_option synthInstance.maxSize 2048 in
lemma room_left {e m n : ℕ} (p : 0 < e) (l : d + e*m ≤ e*n) :
    ∃ k, d ≤ e*k ∧ m+k ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le
    (le_of_mul_le_mul_left (le_add_self.trans l) p)
  rw [mul_add] at l
  exact ⟨k, by omega⟩

set_option synthInstance.maxSize 2048 in
lemma box_below (h : X.j < Y.j) (l : d + P.e Y.j * X.m ≤ P.e Y.j * Y.m) :
    Y.code ∈ box X.code (P.U^d) := by
  obtain ⟨k,dk,mk⟩ := room_left (P.e_pos _) l
  refine box_mono dvd_rfl (pow_dvd_pow _ dk) ?_
  rw [pow_mul]
  exact box_pow (by rw [← P.box_lo h]; exact box_right _ _) (mk.trans (Nat.le_succ _))

set_option synthInstance.maxSize 2048 in
lemma slit_lo (h : X.j < Y.j) (l : d + P.e Y.j * X.m ≤ P.e Y.j * Y.m) :
    X.slit Y ≤ (WPrism.move (P.uu^d) X.lat) := by
  rw [lat,← P.cut_shift _ (P.uu_pow d)]
  exact P.cut_order (box_below h l)

set_option synthInstance.maxSize 2048 in
lemma slit_layer (h : X.j < Y.j) (i : Z.j = X.j) (m : Z.m ≤ X.m)
    (l : d + P.e Y.j * (X.m - Z.m) ≤ P.e Y.j * Y.m) :
    X.slit Y ⊓ Z.ghost ≤ (WPrism.move (P.uu^d) X.lat) := by
  let D : Cabin P := ⟨X.j,X.m - Z.m⟩
  have mz : X.code = Z.code * D.code := by simp [code,D,i,← pow_add,m]
  have bz : Z.code * Y.code ∈ box X.code (P.U^d) := by
    rw [mz,box_comm]
    exact mul_box Z.code (by rw [box_comm]; exact box_below (X := D) h l)
  rw [lat,← P.cut_shift _ (P.uu_pow d)]
  refine le_trans ?_ (P.cut_order bz)
  have f : P.Fork Z.code Y.code := split_of (by rwa [i])
  rintro a ⟨xa,za⟩
  obtain ⟨t,e⟩ := P.mem_cut.mp xa
  have dv := P.atX_mono (show Z.code ∣ X.code by rw [mz]; exact dvd_mul_right ..) e.symm
  rw [P.mem_I.mp za, map_mul,P.atX_zero] at dv
  obtain ⟨t,rfl⟩ := (P.atX_ι_zero f.left).mp
    (P.atX_zero.mpr (f.cop.dvd_of_dvd_mul_left dv))
  exact P.mem_cut.mpr ⟨t,by rw [mul_comm Z.code, mul_assoc,e]⟩
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Virtual.Dominated
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip MeasureTheory Momentum

variable {F : Frame S}

lemma upper_integral {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → F.M → ℝ} {g : F.M → ℝ}
    (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k) (cf : ∀ i, Continuous (f i))
    {C : ℝ} (upper : ∀ᶠ i in l, ∀ k, f i k ≤ C)
    (zero : ∀ᶠ p in l ×ˢ 𝓝 (0 : F.M), f p.1 p.2 ≤ 0)
    (excess : ∀ᵐ k ∂(Λ F.M), ∀ r > g k, ∀ᶠ i in l, f i k < r)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∀ᶠ i in l, (∫ k, max 0 (f i k) ∂Λ F.M) ≤ b := by
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp zero
  obtain ⟨s,hs,hball⟩ := Metric.eventually_nhds_iff.mp hq
  let U := {k : F.M | s/2 < ‖k‖}
  let bound := fun k => g k + U.indicator (fun _ => |C|) k
  have ib : Integrable bound (Λ F.M) :=
    hg.add ((integrable_indicator_iff (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos hs)).ne))
  let w := fun i k => max (g k) (f i k)
  have meas (i) : AEStronglyMeasurable (w i) (Λ F.M) :=
    hg.1.sup (cf i).aestronglyMeasurable
  have bd : ∀ᶠ i in l, ∀ᵐ k ∂Λ F.M, ‖w i k‖ ≤ bound k := by
    filter_upwards [hp, upper] with i hi hu
    apply Eventually.of_forall; intro k
    unfold w bound
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]; rw [Real.norm_of_nonneg (le_max_of_le_left (g0 k))]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) ((hu k).trans ((le_abs_self _).trans (le_add_of_nonneg_left (g0 k))))
    · rw [indicator_of_notMem hk]
      have hk' : dist k 0 < s := by
        rw [dist_zero_right]; exact (le_of_not_gt hk).trans_lt (half_lt_self hs)
      have hz : f i k ≤ 0 := h hi (hball hk')
      rw [max_eq_left (hz.trans (g0 k)),Real.norm_of_nonneg (g0 k),add_zero]
  have lim : ∀ᵐ k ∂Λ F.M, Tendsto (fun i => w i k) l (𝓝 (g k)) := excess.mono fun k hx =>
    tendsto_order.2 ⟨fun _ hr => Eventually.of_forall fun _ => hr.trans_le (le_max_left ..),
      fun _ hr => (hx _ hr).mono fun _ hi => max_lt hr hi⟩

  have tend := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall meas) bd ib lim
  filter_upwards [bd,tend.eventually (ge_mem_nhds hb)] with i hi hle
  exact le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
    (ib.mono' (meas i) hi) (Eventually.of_forall fun k => max_le_max (g0 k) le_rfl)) hle

lemma wall_null {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {u : E} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂Λ E, ⟪u,k⟫ ≠ b := by
  let wall : AffineSubspace ℝ E := ⟨{k | ⟪u,k⟫ = b}, by
    intro c x y z hx hy hz
    simp only [mem_ofPred_eq,vsub_eq_sub,vadd_eq_add] at *
    rw [inner_add_right,inner_smul_right,inner_sub_right,hx,hy,hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq,not_not]
  refine ac_Λ E (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (k : E) : ⟪u,k⟫ = b := show k ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he,← he 0,inner_zero_right]))

lemma clean (s : Gates F) :
    ∀ᵐ k ∂Λ F.M, ∀ f ∈ s, ⟪f.u,k⟫ ≠ f.b :=
  (ae_ball_iff s.countable_toSet).mpr fun f _ => wall_null f.ne f.b

lemma escapes (f : Fence F) (x a : ℝ) {k : F.M} (hk : f.b < ⟪f.u,k⟫) :
    Tendsto (fun p : ℕ × F.M => (f.line x a p.1).profile p.2) (atTop ×ˢ 𝓝 k) atTop := by
  simp only [Fence.line_profile]
  have acont : Continuous fun k : F.M => a + x*k.fst := by fun_prop
  have bcont : Continuous fun k : F.M => ⟪f.u,k⟫ - f.b := by fun_prop
  exact ((acont.tendsto k).comp tendsto_snd).add_atTop
    ((tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos (sub_pos.mpr hk)
      ((bcont.tendsto k).comp tendsto_snd))

abbrev Limits := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)

def Witness (s : Gates F) (t : Finset (Pair F.M)) (p : Pair F.M) (k : F.M) (r : ℝ) :=
  (∃ q ∈ t, p.profile k - r < q.profile k) ∨ (∃ f ∈ s, f.b < ⟪f.u,k⟫)

def flat {X : Type} (q : Pair X) : Line X := fun _ => q

variable {s : Gates F} {t : Finset (Pair F.M)} {p : Pair F.M}

lemma Witness.eventually {k r} (w : Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k) :
    ∀ᶠ j in Limits ×ˢ 𝓝 k, p.profile j.2 - (A j.1.1 j.1.2).profile j.2 < r := by
  let l := Limits ×ˢ 𝓝 k
  have e : Tendsto (fun j => slack j.1.1) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.comp tendsto_fst)
  have g (u : Pair F.M) : Tendsto (fun j => u.profile j.2) l (𝓝 (u.profile k)) :=
    ((pair_cont u).tendsto k).comp tendsto_snd
  rcases w with ⟨q,hq,h⟩ | ⟨f,hf,h⟩
  · have ht := ((g p).sub (g q)).add (e.const_mul 2)
    exact (ht.eventually (gt_mem_nhds (a := r) (by linarith only [h]))).mono fun j hj => by
      change p.profile j.2 - q.profile j.2 + 2*slack j.1.1 < r at hj
      linarith only [hj,fixed q hq j.1.1 j.1.2 j.2]
  · obtain ⟨x,a,ha⟩ := steep f hf
    have inj : Tendsto (fun j => (j.1.2,j.2)) l (atTop ×ˢ 𝓝 k) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    have he := (escapes f x a h).comp inj
    have ht := he.atTop_add (((g p).add e).neg)
    exact (ht.eventually (eventually_gt_atTop (-r))).mono fun j hj => by
      dsimp at hj
      linarith only [hj,ha j.1.1 j.1.2 j.2]

lemma witness_limit {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k)
    (same : ∃ q ∈ t, q.site = p.site)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∃ m, ∀ᶠ n in atTop,
      p.score < (A m n).row.score ∧ tapBill F (A m n) p ≤ b := by
  let f (i : ℕ × ℕ) k := p.profile k - (A i.1 i.2).profile k
  have zero := w.eventually fixed steep
  have at_fixed (k : F.M) : Tendsto (fun i => (i,k)) Limits (Limits ×ˢ 𝓝 k) :=
    tendsto_id.prodMk tendsto_const_nhds
  have price : ∀ᶠ i in Limits, tapBill F (A i.1 i.2) p ≤ b := by
    obtain ⟨q,hq,h⟩ := same
    refine upper_integral (f := f) hg g0 (fun i => (pair_cont p).sub (book_cont _))
      (C := p.score - q.score + 2) ?_ (zero.mono fun _ h => h.le) ?_ hb

    · refine Eventually.of_forall fun i k => ?_
      have e := fixed q hq i.1 i.2 k
      simp only [f,Pair.profile,h,slack] at e ⊢
      have u : 1 / ((i.1:ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
      linarith only [e,u]
    · exact point.mono fun k hk r hr => by
        have := (at_fixed k).eventually ((hk _ hr).eventually fixed steep)
        exact this
  have low := (at_fixed 0).eventually zero
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := eventually_prod_iff.mp (price.and low)
  obtain ⟨m,hm⟩ := h₂.exists
  refine ⟨m, h₄.mono fun n hn => ?_⟩
  obtain ⟨pr,lo⟩ := h₅ hm hn
  refine ⟨lt_of_lt_of_le (b := (A m n).profile 0) ?_ ?_, pr⟩
  · have : p.profile 0 < (A m n).profile 0 := sub_neg.mp lo
    rwa [Pair.profile,inner_zero_right,add_zero] at this
  · unfold Book.profile
    exact Finset.sup'_le _ _ fun _ h => by rw [Pair.profile,inner_zero_right,add_zero]; exact score_le h

namespace World

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
    {z : Sig S L α}

def Weak (W : World S v α) (z : Sig S L α) (x : S.Site) (a : ℝ) :=
  ∀ b < a, W.Tap z (rod x b)

lemma Tap.weak {x a} (h : W.Tap z (rod x a)) : W.Weak z x a :=
  fun _ hb => h.lower hb.le

lemma Eval.weak {x} (h : W.Eval x z) {a}
    (g : ‖W.val x z‖ ≤ exp (-a)) : W.Weak z (S.core x) a :=
  fun _ hb => h.tap (g.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hb)))

lemma Guard.collect (h : W.Guard z s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ f ∈ s, ∃ x a, f.line x a ∈ T := by
  choose x a hx using h
  refine ⟨s.attach.image (fun f => f.val.line (x _ f.property) (a _ f.property)), ?_, ?_⟩
  · intro p hp; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact hx _ _
  · intro f hf; exact ⟨_,_, Finset.mem_image_of_mem _ (s.mem_attach ⟨f,hf⟩)⟩

lemma Guard.buy (h : W.Guard z s)
    (tap : ∀ q ∈ t, W.Weak z (F.site q.site) q.score)
    (same : ∃ q ∈ t, q.site = p.site)
    {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (plot F (flat p))) := by
  obtain ⟨T,hT,steep⟩ := h.collect
  let test (m) (q : Pair F.M) := flat (bump (-slack m) q)
  let V m := T ∪ t.image (test m)
  have vt {q} (hq : q ∈ t) m : test m q ∈ V m :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have tapped m : W.Tapped F z (V m) := by
    refine tapped_union.mpr ⟨hT,?_⟩
    intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact tap q hq (q.score + -slack m) (by linarith only [slack_pos m])
  obtain ⟨o,ho,eq⟩ := same
  have ne m n : (level (V m) n).Nonempty := ⟨_,to_level (vt ho m) n⟩
  choose A hA using fun m n => round_book (ne m n) (neg_neg_of_pos (slack_pos m))

  refine can_close fun b hb => ?_
  obtain ⟨m,hm⟩ := witness_limit hg g0 w point (A := A) (by
      intro q hq m n k
      have e := (hA m n).below (to_level (vt hq m) n) k
      simp only [test,flat,bump_profile] at e
      linarith only [e])
    (fun f hf => by
      obtain ⟨x,a,ha⟩ := steep f hf
      refine ⟨x,a,fun m n k => ?_⟩
      rw [sub_eq_add_neg]
      exact (hA m n).below (to_level (Finset.mem_union_left _ ha) n) k)
    ⟨o,ho,eq⟩ hb
  refine (tapped m).buy (A m) _ ?_ (fun _ he => hm.mono fun _ hn =>
    hn.2.trans (le_add_of_nonneg_right he.le))
  filter_upwards [hm] with n hn
  refine ⟨⟨?_,hn.1⟩,fun _ => (hA m n).under⟩
  rw [(hA m n).sites]
  exact ⟨_,to_level (vt ho m) n,eq⟩

variable {x : ℝ}

lemma Guard.improve (h : W.Guard z s) (hx : W.Eval x z)
    {u v' : F.M} {a b : ℝ} (hu : W.Weak z (F.site u) a) (hv : W.Weak z (F.site v') b)
    (d : ℝ) (low : Away s ∨ d < a)
    (g : F.M → ℝ) (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (ex : ∀ k ∈ region s, d+x*k.fst ≤ g k + max (a+⟪u,k⟫) (b+⟪v',k⟫)) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (rod (S.core x) d)) := by
  obtain ⟨c,hc⟩ := hx
  rw [← site_core F x] at hc ⊢
  refine h.buy (p := ⟨_,d⟩)
    (t := {⟨u,a⟩,⟨v',b⟩,⟨x • F.H,c⟩}) ?_ ⟨⟨x • F.H,c⟩,by simp,rfl⟩ hg g0 ?_ ?_
  · simpa [hu,hv] using hc.weak
  · rcases low with ⟨f,hf,hb⟩|hb
    · exact .inr ⟨f,hf,by simpa using hb⟩
    · exact .inl ⟨⟨u,a⟩,by simp,by simpa only [Pair.profile,inner_zero_right,add_zero,sub_zero]⟩

  · filter_upwards [clean s] with k clean r hr
    by_cases hk : k ∈ region s
    · have := ex k hk
      left
      rcases le_total (a+⟪u,k⟫) (b+⟪v',k⟫) with g|g
      · exact ⟨⟨v',b⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          rw [max_eq_right g] at this; linarith only [this,hr]⟩
      · exact ⟨⟨u,a⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          rw [max_eq_left g] at this; linarith only [this,hr]⟩
    · simp only [region,mem_ofPred_eq,Fence.side,mem_half,not_forall,not_lt] at hk
      obtain ⟨f,hf,hb⟩ := hk
      exact .inr ⟨f,hf,hb.lt_of_ne (clean f hf).symm⟩

lemma Guard.transport (h : W.Guard z s) (hx : W.Eval x z)
    (ok : 0 ∈ region s ∨ Away s) {u : F.M} {a : ℝ} (hu : W.Weak z (F.site u) a)
    (d : ℝ) (hd : ∀ k ∈ region s, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.val x z‖ ≤ exp (-d) := by
  refine exp_test (Real.exp_pos _).le ?_
  intro b hb
  rw [Real.exp_lt_exp,neg_lt_neg_iff] at hb
  suffices tap : W.Tap z (rod (S.core x) b) from tap.norm_le

  have low : Away s ∨ b < a := ok.symm.imp_right fun hz =>
    hb.trans_le (by simpa using hd 0 hz)
  simpa only [Tap,integral_zero] using
    h.improve hx hu hu b low (fun _ => 0) (integrable_zero ..) (fun _ => le_rfl)
      (fun k hk => by rw [max_self]; linarith only [hd k hk,hb])

lemma Guard.zero (h : W.Guard z s) (hx : W.Eval x z) (ok : Away s)
    (empty : region s = ∅) : W.val x z = 0 := by
  refine norm_le_zero_iff.mp (exp_test le_rfl fun a _ => ?_)
  have g := hx
  obtain ⟨b,hb⟩ := g
  rw [← site_core F x] at hb
  exact h.transport hx (.inr ok) hb.weak a (by simp [empty])

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end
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
-- OAI.NumberTheory.EllipticRank.Flux.Normalize
noncomputable section
namespace Flux
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
namespace Quote
-- Provided by B067Code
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
section
variable {j:Stage} {F:Sample→Frame} {A B:∀ i,Shape (F i).g}
private theorem codeN67 (h:Rep j z.f F) (u:Rep j a.1 A):
 Rep j (codeReg a).1 (fun i=>(A i).code.shape):=zr (Z (Y h) u)
private theorem homN67 (h:Rep j z.f F) (u:Rep j a.1 A) (v:Rep j b.1 B):
 Rep j (z.Map a b) (fun i=>Shape.Hom (A i) (B i)):=O (Z (Z (Y h) u) v)
end
private abbrev shapeSpace67:=Σ q:(Σ _:Unit,Frame),Shape q.2.g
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
variable (y:z.Ore b) (test:(NSA.Arr (z.Ω) (z.Map (z.pair a b) c)))
-- Provided by B067Fog
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private theorem omegaRep67 {j:Stage} {F:Sample→Frame} (hf:Rep j z.f F):
   Rep j z.Ω (fun i=>(F i).roll.Ω):=
 rep_readType (Σ _:Unit,Frame) (fun q=>q.2.roll.Ω) (zF z) (fun i=>⟨(),F i⟩)
   (models_push Unit (fun _=>Frame) (fixed Frame) Prog.empty z.f (fun _=>()) F models_empty hf)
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
private abbrev pairBook67:=Σ q:(Σ q:(Σ _:Unit,Frame),Shape q.2.g),Shape q.1.2.g
private abbrev postBook67:=Σ _:(Σ q:(Σ q:(Σ q:pairBook67,Shape q.1.1.2.g),Bundle q.1.1.1.2.C q.1.2),q.1.1.1.1.2.roll.Ω→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.1.2),ℝ
section
variable {j:Stage} {F:Sample→Frame} {A B C:∀i,Shape (F i).g}
variable {D:∀i,Bundle (F i).C (B i)} {U:∀i,(F i).roll.Ω→((A i).prod (B i)).Hom (C i)}
private theorem fogN67 (f:Rep j z.f F) (w:Rep j b.1 B) (l:Rep j y D):
 Rep j (fogReg y).1 (fun i=>fog (F i) (D i)):=zr (Z (Z (Y f) w) l)
private theorem packetN67 (f:Rep j z.f F) (w:Rep j b.1 B) (l:Rep j y D):
 Rep j (packet y) (fun i=>pack (F i) (D i)):=zr (Z (Z (Y f) w) l)
private theorem eFogN67 (f:Rep j z.f F) (w:Rep j b.1 B) (l:Rep j y D):
 Rep j (fogEncode y) (fun i=>(packIso (F i) (D i)).toLinearMap):=zr (Z (Z (Y f) w) l)
set_option maxHeartbeats 580000 in
private theorem pairArrow67 {d:z.Reg} {Q:∀ i,Shape (F i).g}
 {g:z.Map d a} {k:z.Map d b} {u:∀ i,Shape.Hom (Q i) (A i)} {t:∀ i,Shape.Hom (Q i) (B i)}
 (h:Rep j z.f F) (p:Rep j d.1 Q) (m:Rep j a.1 A) (n:Rep j b.1 B)
 (w:Rep j g u) (x:Rep j k t):
 Rep j (@Knobs.Arr.pair z.knobs a b d g k) (fun i=>(u i).prod (t i)):=
 zr (Z (Z (Z (Z (Z (Y h) p) m) n) w) x)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
private theorem prN67 (f:Rep j z.f F) (v:Rep j a.1 A) (w:Rep j b.1 B) (l:Rep j y D):
 Rep j ((encode a).prod (fogEncode y)) (fun i=>
   (((A i).codeIso.toLinearMap).comp (LinearMap.fst (F i).g.𝕜 (A i).Sig (B i).Sig)).prod
    (((packIso (F i) (D i)).toLinearMap).comp (LinearMap.snd (F i).g.𝕜 (A i).Sig (B i).Sig))):=by
 have p:=pair67 (a:=a) (b:=b) f v w
 have ec:=codeN67 (a:=a) f v
 have ef:=fogN67 y f w l
 have u:Rep j (@Knobs.fst z.knobs a b) (fun i=>LinearMap.fst (F i).g.𝕜 (A i).Sig (B i).Sig):=zr (Z (Z (Y f) v) w)
 have q:Rep j (@Knobs.snd z.knobs a b) (fun i=>LinearMap.snd (F i).g.𝕜 (A i).Sig (B i).Sig):=zr (Z (Z (Y f) v) w)
 have i:=compN67 (a:=z.pair a b) (b:=a) (c:=codeReg a) f p v ec (enN67 (a:=a) f v) u
 have k:=compN67 (a:=z.pair a b) (b:=b) (c:=fogReg y) f p w ef (eFogN67 y f w l) q
 exact pairArrow67 (a:=codeReg a) (b:=fogReg y) (d:=z.pair a b) f p ec ef i k
end
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
def hpacked:(NSA.Arr (z.Ω) (z.Map (z.pair (codeReg a) (fogReg y)) (codeReg c))):=
 (zv (zu (zu (zu (zu (zu (zF z) (λ q=>Shape q.2.g) a.1) (λ q=>Shape q.1.2.g) b.1) (λ q=>Shape q.1.1.2.g) c.1) (λ q=>Bundle (q.1.1.1.2.C) q.1.2) y) (λ q=>(q.1.1.1.1.2.roll.Ω)→Shape.Hom (Shape.prod q.1.1.1.2 q.1.1.2) q.1.2) test) (λ q=>(q.1.1.1.1.1.2.roll.Ω)→Shape.Hom (Shape.prod (Shape.Code.shape (Shape.code q.1.1.1.1.2)) (Flux.Quote.fog q.1.1.1.1.1.2 q.1.2)) (Shape.Code.shape (Shape.code q.1.1.2))) (λ q=>Flux.Quote.packed q.1.1.1.1.1.2 q.1.2 q.2) (Arr (Input.Ω z) (Input.Map z (Input.pair z (Flux.Quote.codeReg a) (Flux.Quote.fogReg y)) (Flux.Quote.codeReg c))) (by
  apply samples67 y test 0
  intro j F A B C D U _ h v w x l u _
  have ca:=codeN67 (a:=a) h v
  have fb:=fogN67 y h w l
  have cc:=codeN67 (a:=c) h x
  have r:=pair67 (a:=codeReg a) (b:=fogReg y) h ca fb
  have n:=map67 (a:=z.pair (codeReg a) (fogReg y)) (b:=codeReg c) h r cc
  exact Prog.fits _ _ _ _ _ _ (Z (Z (Z (Z (Z (Y h) v) w) x) l) u)
    (rep_arr (omegaRep67 h) n)))
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
private theorem hpN67 {j:Stage} {F:Sample→Frame} {A B C:∀i,Shape (F i).g}
 {D:∀i,Bundle (F i).C (B i)} {U:∀i,(F i).roll.Ω→((A i).prod (B i)).Hom (C i)}
 (f:Rep j z.f F) (v:Rep j a.1 A) (w:Rep j b.1 B) (x:Rep j c.1 C) (l:Rep j y D) (u:Rep j test U):
 Rep j (hpacked y test) (fun i=>packed (F i) (D i) (U i)):=zr (Z (Z (Z (Z (Z (Y f) v) w) x) l) u)
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
theorem natural (i:z.Ω):
  (encode c).comp (test i) =
    Knobs.Arr.comp (K:=z.knobs) (hpacked y test i) ((encode a).prod (fogEncode y)):=by
 apply samples67 y test 0
 intro j F A B C D U _ hf ha hb hc hy hu _
 obtain ⟨s,T',t⟩:=(omegaRep67 hf).exists_rep i
 have f:=T hf s
 have h:=T ha s
 have w:=T hb s
 have q:=T hc s
 have e:=T hy s
 have ca:=codeN67 (a:=a) f h
 have fb:=fogN67 y f w e
 have cc:=codeN67 (a:=c) f q
 have p:=pair67 (a:=a) (b:=b) f h w
 have r:=pair67 (a:=codeReg a) (b:=fogReg y) f ca fb
 have m:=map67 (a:=z.pair a b) (b:=c) f p q
 have n:=map67 (a:=z.pair (codeReg a) (fogReg y)) (b:=codeReg c) f r cc
 have x:=rep_ieval (omegaRep67 f) m (T hu s) t
 have xx:=rep_ieval (omegaRep67 f) n (hpN67 y test f h w q e (T hu s)) t
 have L:=compN67 (a:=z.pair a b) (b:=c) (c:=codeReg c) f p q cc (enN67 (a:=c) f q) x
 have R:=compN67 (a:=z.pair a b) (b:=z.pair (codeReg a) (fogReg y)) (c:=codeReg c)
   f p r cc xx (prN67 (a:=a) y f h w e)
 apply (L.eq_iff R).mpr
 apply Eventually.of_forall
 intro n
 apply LinearMap.ext
 rintro ⟨x,y⟩
 simp [packed]
-- Provided by B067Bid
set_option maxHeartbeats 2350000 in
set_option synthInstance.maxSize 2048 in
theorem hposted_tender (r:Pool z) (hy:z.Fine y) (he:Eligible y r):
  hposted (packet y) (hpacked y test) (tender y test):=by
 have va:z.sz a≤z.Gbig:=by exact p67large a.property z.g_size.1 z.g_large
 have vb:z.sz b≤z.Gbig:=by exact p67large b.property z.g_size.1 z.g_large
 have vc:z.sz c≤z.Gbig:=by exact p67large c.property z.g_size.1 z.g_large
 have hs:z.countOre y≤z.Gbig:=by exact p67large hy z.g_size.1 z.g_large
 apply samples67 y test 0
 intro j F A B C D U _ hf ha hb hc hd hu _
 have br:Rep j (Book z) (fun i=>(F i).C.Key→Prop):=O (Y hf)
 obtain ⟨s,bk,m⟩:=br.exists_rep r.book
 have f:=T hf s
 have x:=T ha s
 have w:=T hb s
 have v:=T hc s
 have l:=T hd s
 have u:=T hu s
 have G:Rep s.stage z.Gbig (fun i=>((F (s i)).s.G:ℝ)):=Lift.rep_map (fun x:Frame=>(x.s.G:ℝ)) f
 have rich:∀ᶠ i in base s.stage,Inv.Palette.Rich (F (s i)).extra (bk i):=
   (tr_readProp _ _ _ _ (Z (Y f) m)).mp r.rich
 have ent:∀ᶠ i in base s.stage,∀k,bk i ((D (s i)).l.slot k):=
   (tr_readProp _ _ _ _ (Z (Z (Z (Y f) w) l) m)).mp he
 have va':=(ple (volN67 f x) G).mp va
 have vb':=(ple (volN67 f w) G).mp vb
 have vc':=(ple (volN67 f v) G).mp vc
 have hs':=(ple (countN67 (b:=b) f w l) G).mp hs
 have bt:Rep s.stage (tender y test) (fun i=>bid (F (s i)) (D (s i)) (U (s i))):=
   zr (Z (Z (Z (Z (Z (Y f) x) w) v) l) u)
 have pk:=packetN67 y f w l
 have hp:=hpN67 y test f x w v l u
 have ca:=codeN67 (a:=a) f x
 have fb:=fogN67 y f w l
 have cc:=codeN67 (a:=c) f v
 unfold hposted
 refine (tr_readProp postBook67 _ _ _ (Z (Z (Z (Z (Z (Z (Y f) ca) fb) cc) pk) hp) bt)).mpr ?_
 filter_upwards [rich,va',vb',vc',hs',ent] with i hr h1 h2 h3 h4 h5
 exact posted_bid _ _ _ hr h1 h2 h3 h4 h5
variable (m:Mill z) [z.G.Small z.Ω]
omit [z.G.Small z.Ω] in
private theorem image_encode_dim (U:m.C.Zone a):
  (U.image (encode a)).dim=U.dim:=
 dim_isWeight.image_retract U _ _ (decode_encode a)
set_option maxHeartbeats 1900000 in
set_option synthInstance.maxSize 2048 in
theorem score_packed (hy:z.Fine y) (U:m.C.Zone a) (r:z.G.R):
  score m (packet y) (hpacked y test) (U.image (encode a)) r =
  score m y test U r:=by
 have hp:(m.ingot y).image (fogEncode y)=m.ingot (packet y):=
  m.proj_ingot hy _ (by
   obtain ⟨j,F,r⟩:=exists_rep_hy z.f
   obtain ⟨s,B,v⟩:=(shapesN67 r).exists_rep b.1
   obtain ⟨t,D,l⟩:=(oreN67 (b:=b) (T r s) v).exists_rep y
   have h:=T (T r s) t
   have e:=T v t
   have w:=fogN67 y h e l
   have p:=packetN67 y h e l
   have u:=eFogN67 y h e l
   refine (tr_readProp _ _ _ _ (Z (Z (Z (Z (Z (Y h) e) w) l) p) u)).mpr ?_
   exact Eventually.of_forall fun i=>projects _ _)
 have he:z.gaugeAsk m.toQGauge (U.image (encode a)) (m.ingot (packet y)) (hpacked y test)=
    z.gaugeAsk m.toQGauge U (m.ingot y) test:=by
  unfold Input.gaugeAsk
  apply congrArg z.meanRoll
  funext i
  erw [←hp,←Zone.image_prod,←Zone.image_comp,←natural,Zone.image_comp,image_encode_dim]
 unfold score
 rw [he,image_encode_dim,m.ht_isWeight.image_retract U (encode a) _ (decode_encode a)]
set_option maxHeartbeats 1050000 in
theorem sandwich_tender (r:Pool z) (hy:z.Fine y) (he:Eligible y r):
  Sandwich m y test (tender y test):=by
 have t:=sandwich m (fine_packet y hy) (hposted_tender y test r hy he)
 obtain ⟨W,hW⟩:=t.upper
 refine ⟨t.mod,λ U=> ?_,W.image (decode a),?_⟩
 · rw [← score_packed y test m hy]
   apply t.lower
 · rw [← score_packed y test m hy,←Zone.image_comp,encode_decode,Zone.image_id]
   exact hW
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
-- OAI.NumberTheory.EllipticRank.Flux.Stamp
noncomputable section
namespace Flux
open scoped OAI.NumberTheory.EllipticRank.FQ
open Gems FQ NSA HX Growth
variable {z:FQ.Input}
-- Provided by B067Roll
namespace Stamp
open Knobs Quote
variable {a b c:z.Reg}
variable (y:z.Ore b) (f:(NSA.Arr (z.Ω) (z.Map b a))) (g:(NSA.Arr (z.Ω) (z.Map b c)))
variable [z.G.Small z.Ω]
variable (m:Mill z)
theorem blank_shine (a:z.Reg) (r:Pool z) (hy:z.Fine y) (he:Eligible y r):
  Shine (tender y (blank a g)) (-(2*m.lip*echo y g m)):=by
 have s:=sandwich_tender y (blank a g) m r hy he
 have lo:=s.lower ⊥
 rw [score_blank,Zone.dim_bot,m.ht_isWeight.bot] at lo
 obtain ⟨W,hi⟩:=s.upper
 rw [score_blank] at hi
 have e:z.G.res (tender y (blank a g)) = -(2*m.lip*echo y g m):=by
  linarith [m.ht_isWeight.nonneg W,mul_nonneg m.lip_nonneg W.dim_nonneg]
 exact e ▸ Shine.of_mod s.mod
theorem aware (r:Pool z) (hy:z.Fine y) (he:Eligible y r):
  z.G.Mod (ink y f g)∧Aware m (mist y f g m) (z.G.res (ink y f g)):=by
 have b1:=blank_shine y g m a r hy he
 have b2:=blank_shine y (joint f g) m a r hy he
 have s:=sandwich_tender y (test f g) m r hy he
 have sh:Shine (ink y f g)
    (-(m.lip*(echo y g m+echo y (joint f g) m))-z.G.res (tender y (test f g))):=by
  have h:=(b1.add b2).div Shine.two (by norm_num)
  apply Shine.sub (y:=tender y (test f g)) _ (Shine.of_mod s.mod)
  convert h using 1
  ring
 rw [sh.res_eq]
 obtain ⟨W,hi⟩:=s.upper
 refine ⟨sh.mod,λ U=> ?_,W,?_⟩
 · rw [split_formula];exact sub_le_sub le_rfl (s.lower U)
 · rw [←one_mul (m.ht W),split_formula];exact sub_le_sub le_rfl hi
end Stamp
end Flux
end
end OAI.NumberTheory.EllipticRank
end
