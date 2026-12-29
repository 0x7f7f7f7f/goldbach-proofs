import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B011
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- OAI.NumberTheory.RankCircuits.Assembly.BarDye
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Square.Curve.Bundle
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {w: Curve C H t}
  [H.Rolls] {X Y: C.Obj} {X' Y' : HPrime → H.Obj} {p: HPrime}
  (a: w.Bundle X X') {b: w.Bundle Y Y'}
def barRed (p: HPrime) (h: G.R) (U: X.Sub) :=
  ((X' p).toBar h).image (a.red p U)
theorem legal_barRed: Legal (@barRed G _ C _ H t w _) := by
  refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ b=>plot_fun fun _ t _ p=>
    plot_fun fun _ q _ h=>plot_fun fun _ l _ u=>?_
  have i:=((((x.reindex r).reindex s).reindex t).reindex q).reindex l
  have j:=(((y.reindex s).reindex t).reindex q).reindex l
  have k:=(p.reindex q).reindex l
  have v:=j.app k
  have w:=h.reindex l
  have d:=(((legal_red.map i).app j).app (((b.reindex t).reindex q).reindex l)).app k
  exact (((Hom.legal_image.map v).app ((Obj.legal_bar.map v).app w)).app
    ((Obj.legal_toBar.map v).app w)).app (d.app u)
variable [w.Sound]
def barDy (p: HPrime) (h: G.R) (F: X.Flag) :=
  ((X' p).toBar_surjective h).push (a.dy p F)
def barDye (hp: p ∈ t.primes) (h: G.R) : CutMap X ((X' p).bar h) :=
  (((X' p).toBar_surjective h).cutMap).comp (a.dye hp)
omit [w.Sound] in
theorem legal_barDy: Legal (@barDy G _ C _ H t w _) := by
  refine legal_fun fun _ _ x=>plot_fun fun _ r Y y=>plot_fun fun _ s _ b=>plot_fun fun _ t _ o=>
    plot_fun fun _ u P p=>plot_fun fun _ v H h=>plot_fun fun _ q _ z=>?_
  have i:=(((((x.reindex r).reindex s).reindex t).reindex u).reindex v).reindex q
  have j:=((((y.reindex s).reindex t).reindex u).reindex v).reindex q
  have k:=(p.reindex v).reindex q
  have l:=j.app k
  have m:=h.reindex q
  have d:=((((legal_dy.map i).app j).app ((((b.reindex t).reindex u).reindex v).reindex q)).app
    (((o.reindex u).reindex v).reindex q)).app k
  exact ((((Hom.Surjective.legal_push.map l).app ((Obj.legal_bar.map l).app m)).app
    ((Obj.legal_toBar.map l).app m)).app (plot_proof (fun i=>
      (Y (s (t (u (v (q i))))) (P (v (q i)))).toBar_surjective (H (q i))))).app (d.app z)
omit [w.Sound] in
theorem legal_barDye: Legal (@barDye G _ C _ H t w _) := by
  refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ p=>plot_fun fun _ t _ b=>
    plot_fun fun _ u _ _=>plot_fun fun _ v _ _=>plot_fun fun _ q _ h=>?_
  have i:=(((((x.reindex r).reindex s).reindex t).reindex u).reindex v).reindex q
  have j:=((((y.reindex s).reindex t).reindex u).reindex v).reindex q
  exact ((((legal_barRed.map i).app j).app (((b.reindex u).reindex v).reindex q)).app
    ((((p.reindex t).reindex u).reindex v).reindex q)).app h
variable (h: G.R) (F: X.Flag)
theorem cut_barDy (hp: p ∈ t.primes) (r) :
    (a.barDy p h F).cut r=a.barRed p h (F.cut r) := by
  simp [barDy,a.cut_dy hp,barRed]
theorem barDye_apply (hp: p ∈ t.primes) (U) :
    (a.barDye hp h) U=a.barRed p h U:= rfl
theorem barDy_eq (hp: p ∈ t.primes) :
    a.barDy p h F=(a.barDye hp h).map F:= by
  apply HX.Obj.Flag.ext;intro r;exact a.cut_barDy _ _ hp _
variable {h a F}
variable {f:Hom X Y} {f':Hom (X' p) (Y' p)}
theorem Spec.barRed_maps (s: a.Spec b p f f') (h: G.R) {U V} (i: f.image U≤V) :
    (f'.bar h).image (a.barRed p h U)≤b.barRed p h V:= by
  rw [barRed,f'.bar_image_toBar]
  exact Hom.image_mono _ (s.red_maps i)
theorem Spec.barDy_via (s: a.Spec b p f f') (h: G.R) {L} (i: F.Via f L) :
    (a.barDy p h F).Via (f'.bar h) (b.barDy p h L) := by
  intro r
  rw [a.cut_barDy _ _ s.mem,b.cut_barDy _ _ s.mem]
  exact s.barRed_maps _ (i _)
variable [w.IsFree]
variable (a)
theorem barRed_free (hp: p ∈ t.primes) (l: 0≤h) (u: h≤G.res t.bar) (U) :
    (a.barRed p h U).Free h U.dim :=
  (a.free_red hp _).image_toBar (a.free hp) l u
theorem barDye_homothetic (hp: p ∈ t.primes) (l: 0≤h) (u: h≤G.res t.bar) :
    (a.barDye hp h).Homothetic h :=
  fun U => (a.barRed_free hp l u U).dim
variable {a}
theorem Spec.barRed_loss (s: a.Spec b p f f') (l: 0≤h) (u: h≤G.res t.bar) (U V) :
    h*(f.image U).leak V - ((f'.bar h).image (a.barRed p h U)).leak (b.barRed p h V)
      ≤ a.refund b f U V p:= by
  rw [s.refund_eq]
  let T:= (Y' p).toBar h
  apply le_trans _ (T.leak_image_le ..)
  rw [barRed,f'.bar_image_toBar]
  change h*_ - (T.image _).leak (T.image _)≤_
  rw [Sub.leak_eq,Sub.leak_eq,← T.image_sup]
  change h*_ - ((T.image (f'.pass _ _)).dim - (b.barRed p h V).dim)
    ≤ (b.barRed p h (f.pass U V)).leak _
  have i:= (b.barRed_free s.mem l u (f.pass U V)).dim
  have j:= (b.barRed_free s.mem l u V).dim
  rw [show f.image U ⊔ V=f.pass U V from rfl]
  nlinarith [(b.barRed p h (f.pass U V)).dim_le_add_leak
    (T.image (f'.pass (a.red p U) (b.red p V)))]
theorem Spec.barRed_leak (s: a.Spec b p f f') (l: 0≤h) (u: h≤G.res t.bar) (U V) :
    ((f'.bar h).image (a.barRed p h U)).leak (b.barRed p h V)
      ≤ h*(f.image U).leak V :=
  (Sub.leak_mono_left (s.barRed_maps h (le_refl (f.image U))) _).trans
    ((b.barDye_homothetic s.mem l u).leak (f.image U) V)
theorem Spec.barDy_leak (s: a.Spec b p f f') (l: 0≤h) (u: h≤G.res t.bar) (F L) :
    (a.barDy p h F).leak (f'.bar h) (b.barDy p h L)≤h*F.leak f L:= by
  rw [Flag.leak_layer,Flag.leak_layer,← Piece.integral_smul]
  apply Piece.integral_le
  intro r
  rw [Piece.smul_val,Flag.leakDensity_val,Flag.leakDensity_val]
  rw [a.cut_barDy _ _ s.mem,b.cut_barDy _ _ s.mem]
  exact s.barRed_leak l u ..
omit [w.IsFree] in
theorem Spec.barDy_move {u:Iso X Y} {v:Iso (X' p) (Y' p)}
    (s: a.Spec b p u.hom v.hom) (h: G.R) (F) :
    b.barDy p h (u.move F)=(v.bar h).move (a.barDy p h F) := by
  simp only [barDy,s.dy_move]
  apply HX.Obj.Flag.ext;intro r
  rw [Hom.Surjective.cut_push,Iso.cut_move,Iso.cut_move,v.bar_hom,
    Hom.Surjective.cut_push,Hom.bar_image_toBar]
end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Cone
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
namespace Param
private def view (q: Param) (a: ℝ) := (q.shear (-a)).row.pull SPD.swapXY
private def align (q: Param) (a: ℝ) : Param :=
  ⟨(view q a).logV,(view q a).logH,a,q.c⟩
variable {r: ℝ}
theorem step_add (r: ℝ) (p: Param) (s t: ℝ) :
    step r (step r p s) t=step r p (s+t) := by
  simp [step];constructor <;> ring
theorem L_step (r: ℝ) (p: Param) (t: ℝ) :
    L r (step r p t)=L r p*exp (b r*t) := by
  simp only [L,step,b]
  rw [mul_assoc (r*p.θ ^ 2),← exp_add]
  congr 2
  ring
private def coeff (q: Param) (t: ℝ) :=
  (exp q.h*exp q.v) / (exp q.h*t^2+exp q.v*(q.θ*t - 1)^2)
private theorem coeff_continuous (q: Param) : Continuous (coeff q) := by
  have c:Continuous (fun t:ℝ=>exp q.h*t^2+exp q.v*(q.θ*t-1)^2):=by fun_prop
  refine continuous_const.div c ?_
  intro t
  change exp q.h*t^2+exp q.v*(q.θ*t-1)^2≠0
  by_cases e:t=0
  · simp [e,(exp_pos _).ne']
  exact ne_of_gt (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
private theorem coeff_max (q: Param) :
    ∃ t,coeff q t=q.row.mat 0 0:= by
  use exp q.v*q.θ / (exp q.h+exp q.v*q.θ ^ 2)
  have hd (t: ℝ) : exp q.h*t^2+exp q.v*(q.θ*t - 1)^2 ≠ 0:= by
    by_cases e:t=0
    · simp [e,(exp_pos _).ne']
    exact ne_of_gt (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
  rw [coeff,row,SPD.mat_hv,div_eq_iff (hd _)]
  change _=(exp q.h+exp q.v*q.θ ^ 2)*_
  field_simp [show 0<exp q.h+exp q.v*q.θ^2 by positivity]
  ring
private theorem L_align (r: ℝ) (q: Param) {t: ℝ} (ht: t ≠ 0) :
    L r (align q t⁻¹)=r*exp q.c*coeff q t:= by
  have h: t⁻¹ ^ 2*exp (view q t⁻¹).logH=coeff q t:= by
    rw [view,SPD.logH,exp_sub,SPD.logdet_swap,SPD.exp_logV,SPD.mat_swap]
    simp [row,shear,SPD.logdet_hv,SPD.mat_hv,exp_add,coeff]
    field_simp
    ring
  rw [← h,L,exp_add]
  simp only [align]
  ring
private theorem exists_align (q: Param) {H w: ℝ} (hh: H<J r q*w) :
    ∃ a ≠ 0,H<L r (align q a)*w:= by
  obtain ⟨s,hs⟩ := coeff_max q
  have hf: Continuous fun t => r*exp q.c*coeff q t*w :=
    (continuous_const.mul (coeff_continuous q)).mul continuous_const
  have hn: ∀ᶠ t in 𝓝 s,H<r*exp q.c*coeff q t*w :=
    (hf.tendsto s).eventually (lt_mem_nhds (by rw [hs]; exact hh))
  have ht: ∀ᶠ t in 𝓝[≠] s,t ≠ 0:= by
    by_cases h: s=0
    · rw [h]; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hz,hb⟩ := (ht.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,inv_ne_zero hz,by rw [L_align _ _ hz]; exact hb⟩
private theorem dsq_align (hr: 0<r) (q: Param) (a: ℝ) :
    ∃ C: ℝ,∀ u≥(0:ℝ),dsq r q (step r (align q a) u)≤b r*u^2+C:= by
  let s:= view q a
  refine ⟨2*(exp (s.logV-s.logH)*s.theta^2),fun u hu => ?_⟩
  have e: exp ((s.logV-s.logH+s.logV-(s.logH+u))/2)≤exp (s.logV-s.logH) :=
    exp_le_exp.mpr (by linarith)
  have h:= SPD.dsq_hv_le s.logH s.logV (s.logH+u) s.logV s.theta 0
  rw [s.hv_coords] at h
  rw [← dsq_shear _ _ _ (-a),dsq,← SPD.dsq_pull _ _ SPD.swapXY]
  have k: ((step r (align q a) u).shear (-a)).row.pull SPD.swapXY =
      SPD.hv (s.logH+u) s.logV 0:= by simp [step,align,shear,row,s,SPD.swap_hv_zero]
  rw [k]
  change s.dsq _+r/2*(q.c+2*u/r-q.c)^2≤_
  rw [add_sub_cancel_left,sub_self,zero_sub,neg_sq] at h
  have y:=mul_le_mul_of_nonneg_right e (sq_nonneg s.theta)
  have x:r/2*(q.c+2*u/r-q.c)^2=2/r*u^2:=by field_simp;ring
  rw [x,b]
  linarith
theorem shoot (hr: 0<r) (q: Param) {H D: ℝ} (hD: 0≤D)
    (hh: H<J r q*exp (-√(b r)*D)) :
    ∃ p: Param,p.θ ≠ 0 ∧ H<L r p ∧
      ∃ t>(0:ℝ),D+ρ r q (step r p t) < √(b r)*t:= by
  have hb:= b_pos hr
  have he: ∀ᶠ s in 𝓝[>] (D/√(b r)),H<J r q*exp (b r * -s) := by
    have c: Continuous fun s => J r q*exp (b r * -s) := by fun_prop
    apply (c.continuousWithinAt).eventually
    refine lt_mem_nhds ?_
    dsimp
    rwa [show b r * -(D / √(b r)) = -√(b r)*D by
      field_simp [Real.sqrt_pos.mpr hb]
      nlinarith [congrArg (·*D) (Real.sq_sqrt hb.le)]]
  obtain ⟨s,hs,hh⟩ := (eventually_mem_nhdsWithin.and he).exists
  change D / √(b r)<s at hs
  have hp0:=Real.sqrt_pos.mpr hb
  have hD':= (div_lt_iff₀ hp0).mp hs
  have hd:0<√(b r)*s-D:=by linarith
  have sp:=lt_of_le_of_lt (div_nonneg hD hp0.le) hs
  obtain ⟨a,ha,hp⟩ := exists_align q hh
  refine ⟨step r (align q a) (-s),ha,by rwa [L_step],?_⟩
  obtain ⟨C,hC⟩ := dsq_align hr q a
  obtain ⟨u,hu,hlarge⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and
      ((tendsto_id.atTop_mul_const (show 0<2*√(b r)*(√(b r)*s-D) by positivity)).eventually
        (eventually_gt_atTop C))).exists
  change C<u*_ at hlarge
  refine ⟨s+u,by positivity,?_⟩
  rw [step_add,neg_add_cancel_left]
  suffices ρ r q (step r (align q a) u) < √(b r)*u+(√(b r)*s-D) by linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_ρ hr]
  apply lt_of_le_of_lt (hC u hu)
  rw [add_sq,mul_pow,sq_sqrt hb.le]
  nlinarith only [hlarge,sq_nonneg (√(b r)*s-D)]
theorem horizontal (hr: 0<r) {m: ℝ} (hm: 0< m) (v D: ℝ) :
    r+m/2*dsq r (x r m v) (y v) ≤
    J r (x r m v)*exp (-√(b r)*D)+m/2*D^2:= by
  rw [dsq_xy hr,J_zero _ _ rfl]
  dsimp [x]
  rw [mul_assoc r,←exp_add]
  calc
    _≤r*((r/m+2/m+-√(b r)*D)+1)+m/2*D^2:= by
      have e:r/m+2/m=b r*(r/m):=by unfold b;field_simp
      rw [e]
      have sq:0≤ m/2*(√(b r)*(r/m)-D)^2:=by positivity
      rw [sub_sq,mul_pow,sq_sqrt (b_pos hr).le] at sq
      have k:m*(r/m)=r:=mul_div_cancel₀ _ hm.ne'
      nlinarith only [sq,congrArg (·*(b r*(r/m))) k,congrArg (·*(√(b r)*D)) k]
    _≤_:= by gcongr; apply add_one_le_exp
end Param
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.DuoGrade
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
open HX HX.Obj
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {V W: C.Obj}
variable {X: V.Flag} {Y: W.Flag} {Z: (Obj.prod V W).Flag}
namespace HX.Obj.Flag.Fits
variable {g: Scale}
theorem prod (p: X.Fits g) (q: Y.Fits g) : (X.prod Y).Fits g :=
  let ⟨_,_,m,x,y⟩ := p.both q
  ⟨_,m,x.prod y⟩
theorem left (p: Z.Fits g) : Z.left.Fits g:= p.map (leftMap ..)
theorem right (p: Z.Fits g) : Z.right.Fits g:= p.map (rightMap ..)
end HX.Obj.Flag.Fits
namespace Square.Curve.Bundle
variable {t: Roof G} {c: Curve C H t} {V' W' : HPrime → H.Obj}
variable (a: c.Bundle V V') (b: c.Bundle W W')
theorem dy_prod [c.Sound] (p) :
    (a.prod b).dy p (X.prod Y)=(a.dy p X).prod (b.dy p Y) := by
  by_cases h: p ∈ t.primes
  · apply HX.Obj.Flag.ext;intro u; simp [cut_dy _ h,red_prod _ _ h]
  · simp [dy,h]
variable [C.Compact] [c.Graded]
private theorem grows {u:fixed ℝ} (x:t.h.Mod u):Grow (G.res t.h.v).val u 1:=by
  have m:=Scale.le_def.mp t.gaps.2.2.le
  have l:AlmostEq (G.res t.h.v).val t.h.v (G.res t.h.v).val:=
    fun q=>Scale.res_approx m (q.change (G.res t.h.v).mod)
  exact Grow.change x (AlmostEq.bounded l (Grow.base_of_le le_rfl))
private theorem shiftE {x y:G.R} (e:AlmostEq t.h.v x.val y.val):AlmostEq (G.res t.h.v) x y:=by
  intro h
  have m:=(RTrop.grow _ 1 (x-y)).mp h
  rw [Scale.R.val_one,Scale.R.val_sub] at m
  exact e (m.change (B35.resMod t.gaps.2.2.le (B35.selfMod t.h)))
private theorem shiftL {x y:G.R} (e:AlmostLE t.h.v x.val y.val):AlmostLE (G.res t.h.v) x y:=by
  intro h
  have m:=(RTrop.grow _ 1 (max (x-y) 0)).mp h
  rw [Scale.R.val_one,Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero] at m
  exact e (m.change (B35.resMod t.gaps.2.2.le (B35.selfMod t.h)))
theorem dg_prod (x: X.Fits t.h) (y: Y.Fits t.h) (s: t.Speed:= t.fast) :
    AlmostEq (G.res t.h.v) ((a.prod b).dg (X.prod Y) s) (a.dg X s+b.dg Y s):=by
  have: Legal V' := a.legal_hot
  have: Legal W' := b.legal_hot
  unfold dg
  rw [Flag.lift_layer _ _ ((a.prod b).ld38 s),Flag.lift_layer _ _ (a.ld38 s),
    Flag.lift_layer _ _ (b.ld38 s),← Piece.integral_add]
  refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res t.h.v)) ?_
  intro u
  dsimp only [Piece.Layer.Rule.Goal]
  rw [Piece.add_val,Flag.density_val,Flag.density_val,Flag.density_val]
  by_cases m: t.h.Mod u
  · rw [← Flag.prod_zero (V:=V) (W:=W),Flag.cut_prod,Flag.cut_prod]
    have d:= a.d_prod b (X.cut u) (Y.cut u) s
    have e:= a.d_prod b (Flag.cut 0 u) (Flag.cut 0 u) s
    right
    refine ⟨shiftE (t:=t) ?_,grows (t:=t) m⟩
    rw [Scale.R.val_sub,Scale.R.val_add,Scale.R.val_sub,Scale.R.val_sub,sub_add_sub_comm]
    exact AlmostEq.sub d e
  · left
    rw [(x.prod y).far m,x.far m,y.far m]
    simp
theorem d_left_right (z) (s: t.Speed:= t.fast) :
    AlmostLE t.h.v ((a.prod b).d z s)
      ((a.d ((Hom.inl _ _).preimage z) s+b.d ((Hom.snd _ _).image z) s:G.R).val):=by
  have h:= (a.arrow_snd b).push_d z s
  rw [← Flag.Duo.left_zero] at h
  have e:= a.d_prod b ((Hom.inl _ _).preimage z) ⊥ s
  rw [d_bot _ s] at e
  rw [Scale.R.val_add]
  rw [Scale.R.val_zero,add_zero] at e
  exact AlmostLE.trans h ((AlmostEq.le e).add (.refl _))
theorem dg_left_right (z: Z.Fits t.h) (s: t.Speed:= t.fast) :
    AlmostLE (G.res t.h.v) ((a.prod b).dg Z s) (a.dg Z.left s+b.dg Z.right s):=by
  have: Legal V' := a.legal_hot
  have: Legal W' := b.legal_hot
  unfold dg
  rw [Flag.lift_layer _ _ ((a.prod b).ld38 s),Flag.lift_layer _ _ (a.ld38 s),
    Flag.lift_layer _ _ (b.ld38 s),← Piece.integral_add]
  refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.h.v)) ?_
  intro u
  dsimp only [Piece.Layer.Rule.Goal]
  rw [Piece.add_val,Flag.density_val,Flag.density_val,Flag.density_val]
  by_cases m: t.h.Mod u
  · rw [← Flag.prod_zero (V:=V) (W:=W),Flag.cut_prod,Flag.cut_left,Flag.cut_right]
    have d:= a.d_left_right b (Z.cut u) s
    have e:= a.d_prod b (Flag.cut 0 u) (Flag.cut 0 u) s
    right
    refine ⟨shiftL (t:=t) ?_,grows (t:=t) m⟩
    simp only [Scale.R.val_sub,Scale.R.val_add] at *
    exact almost_shift d (AlmostEq.le (AlmostEq.symm e)) (by ring)
  · left
    rw [z.far m,z.left.far m,z.right.far m]
    simp
end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Exchange
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open HX HX.Obj
namespace Exchange
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {V W: C.Obj}
section
variable (X: V.Flag) (Y: W.Flag) (Z: (Obj.prod V W).Flag)
def base (k: (fixed ℝ)) (mk: G.Mod k:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :=
  (X.shift (-(2*k)) ((B35.twoMod G).mul mk).neg).prod (Y.shift (-k) mk.neg)
def pair (k: (fixed ℝ)) (mk: G.Mod k:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :=
  base X Y k mk+Z.scale (2*k) ((B35.twoMod G).mul mk)
def fst (k: (fixed ℝ)) (mk: G.Mod k:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :=
  (pair X Y Z k mk).left.shift k mk
def snd (k: (fixed ℝ)) (mk: G.Mod k:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :=
  (pair X Y Z k mk).right
end
theorem legal_base: Legal (@base G _ C) := by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ s _ x=>plot_fun fun _ t _ y=>
    plot_fun fun _ u _ k=>plot_fun fun P l M m=>?_
  have v:=(((((v.reindex r).reindex s).reindex t).reindex u).reindex l)
  have w:=((((w.reindex s).reindex t).reindex u).reindex l)
  have x:=(((x.reindex t).reindex u).reindex l)
  have y:=((y.reindex u).reindex l)
  have k:=(k.reindex l)
  have d:=Lift.plot_map₂ (· * · : ℝ → ℝ → ℝ) (legal_auto (2:fixed ℝ) P) k
  have a:=(((Flag.legal_shift.map v).app x).app (Lift.plot_map (Neg.neg:ℝ→ℝ) d)).app
    (plot_proof fun i=>((B35.twoMod G).mul (M i)).neg)
  have b:=(((Flag.legal_shift.map w).app y).app (Lift.plot_map (Neg.neg:ℝ→ℝ) k)).app
    (plot_proof fun i=>(M i).neg)
  exact (((Flag.legal_prod.map v).app w).app a).app b
theorem legal_pair: Legal (@pair G _ C) := by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ s _ x=>plot_fun fun _ t _ y=>
    plot_fun fun _ u _ z=>plot_fun fun _ l _ k=>plot_fun fun P q M m=>?_
  have v:=((((((v.reindex r).reindex s).reindex t).reindex u).reindex l).reindex q)
  have w:=(((((w.reindex s).reindex t).reindex u).reindex l).reindex q)
  have x:=((((x.reindex t).reindex u).reindex l).reindex q)
  have y:=(((y.reindex u).reindex l).reindex q)
  have z:=((z.reindex l).reindex q)
  have k:=(k.reindex q)
  have d:=Lift.plot_map₂ (· * · : ℝ → ℝ → ℝ) (legal_auto (2:fixed ℝ) P) k
  have t:=(Obj.legal_prod.map v).app w
  have a:=((((legal_base.map v).app w).app x).app y).app k
  have b:=(((Flag.legal_scale.map t).app z).app d).app (plot_proof fun i=>(B35.twoMod G).mul (M i))
  exact ((Flag.legal_add.map t).app (a.app m)).app b
theorem legal_fst: Legal (@fst G _ C) := by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ s _ x=>plot_fun fun _ t _ y=>
    plot_fun fun _ u _ z=>plot_fun fun _ l _ k=>plot_fun fun P q M m=>?_
  have v:=((((((v.reindex r).reindex s).reindex t).reindex u).reindex l).reindex q)
  have w:=(((((w.reindex s).reindex t).reindex u).reindex l).reindex q)
  have x:=((((x.reindex t).reindex u).reindex l).reindex q)
  have y:=(((y.reindex u).reindex l).reindex q)
  have z:=((z.reindex l).reindex q)
  have k:=(k.reindex q)
  have a:=((((((legal_pair.map v).app w).app x).app y).app z).app k).app m
  exact (((Flag.legal_shift.map v).app (((Flag.legal_left.map v).app w).app a)).app k).app m
theorem legal_snd: Legal (@snd G _ C) := by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ s _ x=>plot_fun fun _ t _ y=>
    plot_fun fun _ u _ z=>plot_fun fun _ l _ k=>plot_fun fun P q M m=>?_
  have v:=((((((v.reindex r).reindex s).reindex t).reindex u).reindex l).reindex q)
  have w:=(((((w.reindex s).reindex t).reindex u).reindex l).reindex q)
  have x:=((((x.reindex t).reindex u).reindex l).reindex q)
  have y:=(((y.reindex u).reindex l).reindex q)
  have z:=((z.reindex l).reindex q)
  have k:=(k.reindex q)
  have a:=((((((legal_pair.map v).app w).app x).app y).app z).app k).app m
  exact ((Flag.legal_right.map v).app w).app a
variable {X X' : V.Flag} {Y Y' : W.Flag} {Z Z' : (Obj.prod V W).Flag}
variable {k: (fixed ℝ)} {mk: G.Mod k}
theorem monotone (x: X≤X') (y: Y≤Y') (z: Z≤Z') :
    fst X Y Z k mk≤fst X' Y' Z' k mk ∧ snd X Y Z k mk≤ snd X' Y' Z' k mk :=
  have p: pair X Y Z k mk≤pair X' Y' Z' k mk :=
    Flag.add_mono (Flag.prod_mono (Flag.shift_mono x le_rfl) (Flag.shift_mono y le_rfl))
      (Flag.scale_mono z)
  ⟨Flag.shift_mono (Flag.left_mono p) le_rfl,Flag.right_mono p⟩
variable (X Y)
theorem fst_eq (u: Iso V W) (hk: 0<k) :
    fst X Y u.graph.flag k mk =
      X.shift (-k) mk.neg ⊔ u.symm.move Y ⊓ X.shift k mk:= by
  apply HX.Obj.Flag.ext;intro t
  rw [fst,pair,base,Flag.cut_shift,Flag.cut_left,gate _ _ _ (k:=2*k) (by positivity) ((B35.twoMod G).mul mk)]
  simp only [Flag.cut_prod,Flag.cut_sup,Flag.cut_inf,Flag.cut_shift,Iso.cut_move]
  rw [kernel _ _ _ (Y.antitone (by linarith))]
  ring_nf
theorem snd_eq (u: Iso V W) (hk: 0<k) :
    snd X Y u.graph.flag k mk =
      Y.shift (-k) mk.neg ⊔ u.move X ⊓ Y.shift k mk:= by
  apply HX.Obj.Flag.ext;intro t
  rw [snd,pair,base,Flag.cut_right,gate _ _ _ (k:=2*k) (by positivity) ((B35.twoMod G).mul mk)]
  simp only [Flag.cut_prod,Flag.cut_sup,Flag.cut_inf,Flag.cut_shift,Iso.cut_move]
  rw [projection]
  ring_nf
theorem radius (hk: 0≤k) (h: Z.Within 0 1) :
    (fst X Y Z k mk).Nudged X k ∧ (snd X Y Z k mk).Nudged Y k:= by
  have m:=(B35.twoMod G).mul mk
  have p: (Z.scale (2*k) m).Within 0 (2*k) := by
    have t:= h.scale (2*k) m
    rwa [max_eq_left (by positivity : 0≤2*k),mul_one,mul_zero] at t
  obtain ⟨l,r⟩ := (Flag.within_iff _ _ _ G.mod_zero m).mp p
  have lo: base X Y k mk≤pair X Y Z k mk:= by
    simpa only [pair,Flag.plus_const,Flag.shift_zero] using
      (Flag.add_mono (le_refl (base X Y k mk)) l)
  have hi: pair X Y Z k mk≤(base X Y k mk).shift (2*k) m := by
    rw [← Flag.plus_const]
    exact Flag.add_mono le_rfl r
  have e: -(2*k)+k = -k:= by ring
  have w: -k+2*k=k:= by ring
  unfold fst snd
  constructor
  · refine Flag.Nudged.of_bracket (mk:=mk) ?_ ?_
    · have t:= Flag.shift_mono (ma:=mk) (mb:=mk) (Flag.left_mono lo) le_rfl
      simpa [base,e] using t
    · have t:= Flag.shift_mono (ma:=mk) (mb:=mk) (Flag.left_mono hi) le_rfl
      simpa only [Flag.left_shift,base,Flag.left_prod,Flag.shift_shift,neg_add_cancel,
        zero_add] using t
  · refine Flag.Nudged.of_bracket (mk:=mk) ?_ ?_
    · simpa [base] using Flag.right_mono lo
    · simpa [base,w] using Flag.right_mono hi
theorem distance (hk: 0≤k) :
    (fst X Y Z k mk).d₁ (fst X' Y' Z' k mk) +
    (snd X Y Z k mk).d₁ (snd X' Y' Z' k mk) ≤
    X.d₁ X' + Y.d₁ Y' + 2*G.res k*Z.d₁ Z' := by
  unfold fst snd
  rw [Flag.d₁_shift]
  apply (Flag.d₁_left_right ..).trans
  apply (Flag.d₁_add_add ..).trans
  rw [base,base,Flag.d₁_prod,Flag.d₁_shift,Flag.d₁_shift,Flag.d₁_scale,
    max_eq_left (B35.nonneg ((B35.twoMod G).mul mk) (by positivity)),Scale.res_mul (B35.twoMod G) mk,
    Scale.res_ofNat]
theorem approx (u: Iso V W) (hk: 0<k) :
    (fst X Y Z k mk).d₁ (X.shift (-k) mk.neg ⊔ u.symm.move Y ⊓ X.shift k mk) +
    (snd X Y Z k mk).d₁ (Y.shift (-k) mk.neg ⊔ u.move X ⊓ Y.shift k mk) ≤
      2*G.res k*Z.d₁ u.graph.flag:= by
  rw [← fst_eq (mk:=mk) X Y u hk,← snd_eq (mk:=mk) X Y u hk]
  exact (distance X Y hk.le).trans (by simp)
end Exchange
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Flats
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
namespace Param
open scoped Matrix
abbrev Vec:= (Fin 2 → ℝ) × ℝ
def flat (g: (GL (Fin 2) ℝ)) (u: Vec) := ofRow (SPD.flat g u.1) u.2
theorem dsq_flat (r: ℝ) (g: (GL (Fin 2) ℝ)) (u v: Vec) :
    dsq r (flat g u) (flat g v) =
      ∑ i,(v.1 i-u.1 i)^2+r/2*(v.2-u.2)^2:= by
  rw [dsq,flat,flat,row_ofRow,row_ofRow,SPD.dsq_flat]
  rfl
theorem chord_flat (g: (GL (Fin 2) ℝ)) (u v: Vec) (t) :
    (flat g u).chord (flat g v) t=flat g ((1-t) • u+t • v) := by
  rw [chord,flat,flat,row_ofRow,row_ofRow,SPD.chord_flat]
  rfl
def Generic (g: (GL (Fin 2) ℝ)) : Prop:= ∀ i,g.val i 1 ≠ 0
theorem sum_two {i j: Fin 2} (h: i ≠ j) (f: Fin 2 → ℝ) :
    ∑ k,f k=f i+f j:= by
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · contradiction
  · rfl
  · exact add_comm ..
  · contradiction
private theorem kill {g: (GL (Fin 2) ℝ)} {i j: Fin 2} (h: i ≠ j) (hj: g.val j 1=0) :
    ∃ a b θ,∀ v: Fin 2 → ℝ,
      SPD.flat g v=SPD.hv (a+v j) (b+v i) θ:= by
  let o:= SPD.flat g 0
  refine ⟨o.logH,o.logV,o.theta,fun v => ?_⟩
  have entry (v: Fin 2 → ℝ) k :
      (SPD.flat g v).mat k 1=g.val i k*exp (v i)*g.val i 1:= by
    rw [SPD.flat,SPD.mat_pull,SPD.mat_diagE,Matrix.mul_apply,sum_two h]
    simp [hj]
  have hv: (SPD.flat g v).logV=o.logV+v i:= by
    apply exp_injective
    rw [exp_add,SPD.exp_logV,SPD.exp_logV,entry,entry]
    simp; (first | linarith | nlinarith | ring | positivity | grind)
  have hh: (SPD.flat g v).logH=o.logH+v j:= by
    rw [SPD.logH,SPD.logH,hv,SPD.logdet_flat,SPD.logdet_flat,sum_two h]
    simp; (first | linarith | nlinarith | ring | positivity | grind)
  have ht: (SPD.flat g v).theta=o.theta:= by
    rw [SPD.theta,SPD.theta,div_eq_div_iff (SPD.posDef _).diag_pos.ne'
      (SPD.posDef _).diag_pos.ne',entry,entry,entry,entry]
    (first | linarith | nlinarith | ring | positivity | grind)
  rw [← hh,← hv,← ht,SPD.hv_coords]
theorem exists_flat_generic {p q: Param} (h: p.θ ≠ q.θ) :
    ∃ g,Generic g ∧ ∃ u v,p=flat g u ∧ q=flat g v:= by
  obtain ⟨g,u,v,hu,hv⟩ := SPD.exists_flat p.row q.row
  have hp: p=ofRow (SPD.flat g u) p.c:= by rw [← hu,ofRow_row]
  have hq: q=ofRow (SPD.flat g v) q.c:= by rw [← hv,ofRow_row]
  refine ⟨g,?_,(u,p.c),(v,q.c),hp,hq⟩
  intro j hj
  obtain ⟨i,hi⟩ := exists_ne j
  obtain ⟨a,b,θ,hv⟩ := kill hi hj
  apply h
  rw [hp,hq,hv,hv]
  simp [ofRow]
theorem chart {g: (GL (Fin 2) ℝ)} (hg: Generic g) {i j: Fin 2} (h: i ≠ j) :
    ∃ k a b θ,∀ v,((flat g v).shear k).row.pull SPD.swapXY =
      SPD.hv (a+v.1 j) (b+v.1 i) θ:= by
  let k:= -(g.val j 0) / g.val j 1
  let G:= g*(SPD.shear k*SPD.swapXY)
  have hG: G.val j 1=0:= by
    rw [show G.val=g.val*((SPD.shear k).val*SPD.swapXY.val) from rfl,
        Matrix.mul_apply]
    simp [SPD.val_shear,SPD.swapXY,Fin.sum_univ_two]
    dsimp [k];rw [mul_div_cancel₀ _ (hg j),add_neg_cancel]
  obtain ⟨a,b,θ,hv⟩ := kill h hG
  refine ⟨k,a,b,θ,fun v => ?_⟩
  rw [shear_row,SPD.pull_pull,flat,row_ofRow,SPD.pull_flat]
  exact hv _
theorem chart_J {r: ℝ} (hr: 0<r) {g: (GL (Fin 2) ℝ)} (hg: Generic g) (i: Fin 2) :
    ∃ k c,∀ v,log (J r ((flat g v).shear k))=c+v.1 i+v.2:= by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,a,b,θ,hv⟩ := chart hg (Ne.symm hj)
  refine ⟨k,log r+b,fun v => ?_⟩
  have h: ((flat g v).shear k).row.mat 0 0=exp (b+v.1 i) := by
    simpa [SPD.mat_swap,SPD.mat_hv] using
      congrArg (fun row => row.mat 1 1) (hv v)
  apply exp_injective
  rw [exp_log (J_pos hr _),J,h,show ((flat g v).shear k).c=v.2 from rfl]
  simp only [exp_add,exp_log hr]
  ring
end Param
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Gain
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
namespace Param
def gain (r m v k: ℝ) : ℝ :=
  let t:= (x r m 0).shear k
  m/2*(dsq r t (y v) - dsq r t (x r m v) - dsq r (x r m v) (y v))
private theorem tilted (a k: ℝ) :
    ∃ z,exp z=exp a+k^2 ∧
      (SPD.hv a 0 k).pull SPD.swapXY=SPD.hv (a-z) z (k*exp (-z)) := by
  let t:= (SPD.hv a 0 k).pull SPD.swapXY
  have ez: exp t.logV=exp a+k^2:= by
    simp [t,SPD.exp_logV,SPD.mat_swap,SPD.mat_hv]
  have eh: t.logH=a - t.logV:= by
    simp [t,SPD.logH,SPD.logdet_swap,SPD.logdet_hv]
  have ek: t.theta=k*exp (-t.logV) := by
    simp [t,SPD.theta,exp_neg,SPD.exp_logV,SPD.mat_swap,SPD.mat_hv,div_eq_mul_inv]
  refine ⟨t.logV,ez,?_⟩
  rw [← eh,← ek,t.hv_coords]
variable {r m: ℝ}
private theorem gain_bound (hr: 0<r) (hm: 0< m) (v k) :
    (r - m*exp (-v/2))*(k^2 / (exp (r/m)+k^2))≤gain r m v k:= by
  let a:= r/m
  obtain ⟨z,ez,et⟩ := tilted a k
  have gap: k^2*exp (-z)≤z - a:= by
    have h:= add_one_le_exp (a-z)
    rw [exp_sub] at h
    have hratio: exp a / exp z=1 - k^2 / exp z:= by
      field_simp [(exp_pos z).ne'] <;> linarith only [ez]
    rw [hratio] at h
    rw [exp_neg,← div_eq_mul_inv]
    linarith only [h]
  have lo:= SPD.coord_le_dsq_hv (a-z) z v 0 (k*exp (-z)) 0
  have hi:= SPD.dsq_hv_le (a-z) z v a (k*exp (-z)) 0
  rw [show (z-(a-z)+a-v)/2 = -v/2+z by ring,
    show exp (-v/2+z)*(0-k*exp (-z))^2=exp (-v/2)*(k^2*exp (-z)) by
      rw [exp_add,exp_neg z]
      field_simp [(exp_pos z).ne'] <;> ring] at hi
  have er: m*a=r:= by
    unfold a
    field_simp [hm.ne'] <;> ring
  rw [show k^2 / (exp (r/m)+k^2)=k^2*exp (-z) by rw [exp_neg,ez,div_eq_mul_inv]]
  unfold gain
  rw [dsq_theta _ (x r m v) (y v) rfl]
  simp only [dsq,shear,x,y,row,zero_add]
  rw [← SPD.dsq_pull _ (SPD.hv 0 v 0) SPD.swapXY,
      ← SPD.dsq_pull _ (SPD.hv (r/m) v 0) SPD.swapXY,et,
      SPD.swap_hv_zero,SPD.swap_hv_zero]
  linear_combination (m/2)*lo+(m/2)*hi+r*gap - (z-a)*er
end Param
structure Gear (r: ℝ) where
  m: ℝ
  hm: 1≤ m
  v: ℝ
  g: ℝ
  hg: 0<g
  bracket: ∀ᶠ k in 𝓝 (0:ℝ),g*k^2≤Param.gain r m v k
namespace Gear
variable {r: ℝ}
def charge (G: Gear r) : ℝ:= G.m*r*(exp (2/G.m) - 1)
theorem charge_nonneg (G: Gear r) (hr: 0<r) : 0≤G.charge:= by
  have hm: 0<G.m:= lt_of_lt_of_le zero_lt_one G.hm
  unfold charge
  exact mul_nonneg (mul_nonneg hm.le hr.le)
    (sub_nonneg.mpr (one_le_exp (div_nonneg (by norm_num) hm.le)))
theorem choose (hr: 0<r) {c: ℝ} (hc: c<r) :
    ∃ G: Gear r,G.charge - 4*G.g < -2*c:= by
  let g:= (3*r+max c 0)/4
  have hmc: max c 0<r:= max_lt hc hr
  have hm0: 0≤ max c 0:= le_max_right _ _
  have hcm: c≤ max c 0:= le_max_left _ _
  have hg: 0<g:= by
    dsimp [g]
    linarith only [hr,hm0]
  have hgr: g<r:= by
    dsimp [g]
    linarith only [hmc]
  have hlim: 2*r - 4*g < -2*c:= by
    dsimp [g]
    linarith only [hc,hcm]
  have h: ∀ᶠ m in atTop,2*r*exp (2/m)-4*g < -2*c:= by
    have hh:= ((tendsto_const_nhds.div_atTop tendsto_id (a:= (2:ℝ))).rexp.const_mul (2*r)).sub_const (4*g)
    exact hh.eventually (gt_mem_nhds (by simpa only [exp_zero,mul_one] using hlim))
  have h' : ∀ᶠ m in atTop,g*exp (r/m)<r :=
    ((tendsto_const_nhds.div_atTop tendsto_id).rexp.const_mul g).eventually
      (gt_mem_nhds (by simpa only [exp_zero,mul_one] using hgr))
  obtain ⟨m,hm,h₁,h₂⟩ := ((eventually_ge_atTop 1).and (h.and h')).exists
  have hmpos: 0< m:= lt_of_lt_of_le zero_lt_one hm
  have ev: ∀ᶠ a in atBot,m*exp a<r-g*exp (r/m) :=
    (tendsto_exp_atBot.const_mul m).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using sub_pos.mpr h₂))
  obtain ⟨a,ha⟩ := ev.exists
  have hcont: Continuous fun k: ℝ => g*(exp (r/m)+k^2) := by fun_prop
  have hnear: g*(exp (r/m)+(0:ℝ)^2)<r - m*exp a:= by
    have he: g*exp (r/m)<r-m*exp a:= by linarith only [ha]
    simpa using he
  refine ⟨⟨m,hm,-2*a,g,hg,?_⟩,?_⟩
  · filter_upwards [(hcont.tendsto 0).eventually (gt_mem_nhds hnear)] with k hk
    apply le_trans _ (Param.gain_bound hr hmpos _ _)
    rw [show -(-2*a)/2=a by ring]
    have hden: 0<exp (r/m)+k^2:= by positivity
    have hscale: g≤(r-m*exp a)/(exp (r/m)+k^2) :=
      (le_div_iff₀ hden).mpr hk.le
    calc
      _≤((r-m*exp a)/(exp (r/m)+k^2))*k^2 :=
        mul_le_mul_of_nonneg_right hscale (sq_nonneg k)
      _=_:= by ring
  · change m*r*(exp (2/m)-1) - 4*g < -2*c
    have hE:= exp_pos (2/m)
    have hneg: 1-2/m≤(exp (2/m))⁻¹:= by
      rw [← exp_neg]
      simpa [sub_eq_add_neg,add_comm] using add_one_le_exp (-(2/m))
    have hmul: (1-2/m)*exp (2/m)≤1:= by
      calc
        _≤(exp (2/m))⁻¹*exp (2/m) :=
          mul_le_mul_of_nonneg_right hneg hE.le
        _=1:= inv_mul_cancel₀ hE.ne'
    have hh:= mul_le_mul_of_nonneg_left hmul hmpos.le
    rw [show m*((1-2/m)*exp (2/m))=(m-2)*exp (2/m) by
      field_simp [hmpos.ne'] <;> ring,mul_one] at hh
    have hu: m*(exp (2/m)-1)≤2*exp (2/m) := by nlinarith only [hh]
    have hru:= mul_le_mul_of_nonneg_right hu hr.le
    nlinarith only [hru,h₁]
end Gear
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Gauge
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Assembly
open Square Curve
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {w: Curve C H t}
  {V: C.Obj} {V' : HPrime → H.Obj}
def Gauge (a: w.Bundle V V') (P Q: V.unitView.Pt) (miss charge: ℝ) :=
  ∀ k: ℝ,0<k → ∃ (u: V.Aut) (Z: (Obj.prod V V).Flag),
    Capped ((V.unitView.act u P).gap Q (G.ofReal k)) miss ∧
    Z.Within 0 1 ∧
    Much 2 (Z.d₁ u.graph.flag / V.volumeUnit) 1 ∧
    Capped (-(a.prod a).dg Z / V.volumeUnit) charge
end Assembly
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.HParam
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
namespace Param
def vec (p: Param) := (p.h,p.v,p.θ,p.c)
instance: TopologicalSpace Param:= .induced vec inferInstance
theorem continuous_vec: Continuous vec:= continuous_induced_dom
theorem continuous_h: Continuous h:= continuous_vec.fst
theorem continuous_v: Continuous v:= continuous_vec.snd.fst
theorem continuous_θ: Continuous θ:= continuous_vec.snd.snd.fst
theorem continuous_c: Continuous c:= continuous_vec.snd.snd.snd
theorem continuous_row: Continuous row:= SPD.continuous_hv continuous_h continuous_v continuous_θ
variable {X: Type*} [TopologicalSpace X]
theorem continuous_mk {a b k u: X → ℝ}
    (ha: Continuous a) (hb: Continuous b) (hk: Continuous k) (hu: Continuous u) :
    Continuous (fun x =>mk (a x) (b x) (k x) (u x)) :=
  continuous_induced_rng.mpr (ha.prodMk (hb.prodMk (hk.prodMk hu)))
theorem continuous_shear {p: X → Param} {k: X → ℝ}
    (hp: Continuous p) (hk: Continuous k) :
    Continuous (fun x =>(p x).shear (k x)) := 
  continuous_mk (continuous_h.comp hp) (continuous_v.comp hp) ((continuous_θ.comp hp).add hk) (continuous_c.comp hp)
theorem continuous_dsq {r: X → ℝ} {p q: X → Param}
    (hr: Continuous r) (hp: Continuous p) (hq: Continuous q) :
    Continuous (fun x =>dsq (r x) (p x) (q x)) := 
  (SPD.continuous_dsq (continuous_row.comp hp) (continuous_row.comp hq)).add
    ((hr.div_const 2).mul (((continuous_c.comp hq).sub (continuous_c.comp hp)).pow 2))
variable (n: Type*) [Fintype n] [DecidableEq n]
def panel (p: Param) : Panel n:= ⟨p.h,p.v,SPD.diagE (fun _ =>p.c)⟩
theorem continuous_panel: Continuous (panel n) := 
  Panel.continuous_mk continuous_h continuous_v (SPD.continuous_diagE.comp (continuous_pi fun _=>continuous_c))
omit [Fintype n] in
lemma panel_shear (p: Param) (k: ℝ) : (p.shear k).panel n=p.panel n:= rfl
lemma dsq_chamber (p q: Param) :
    ((p.panel n).chamber p.θ).dsq ((q.panel n).chamber q.θ) =
    dsq (Fintype.card n) p q:= by
  simp [Panel.chamber,panel,Chamber.dsq,dsq,row,SPD.dsq_diagE]
  ring
end Param
abbrev HParam:= Hy Param
namespace HParam
def h (p: HParam) : (fixed ℝ) := (hmap (fun p =>Param.h p) p)
def v (p: HParam) : (fixed ℝ) := (hmap (fun p =>Param.v p) p)
def θ (p: HParam) : (fixed ℝ) := (hmap (fun p =>Param.θ p) p)
def c (p: HParam) : (fixed ℝ) := (hmap (fun p =>Param.c p) p)
def mk (a b k u: (fixed ℝ)) : HParam:= (hmap₂ (fun η u =>Param.mk η.1.1 η.1.2 η.2 u) (hpair (hpair a b) k) u)
def shear (p: HParam) (k: (fixed ℝ)) : HParam:= (hmap₂ (fun p k =>Param.shear p k) p k)
def dsq (r: (fixed ℝ)) (p q: HParam) : (fixed ℝ) := (hmap₂ (fun η q =>Param.dsq η.1 η.2 q) (hpair r p) q)
def panel (n: Type*) [DecidableEq n] (p: HParam) : Hy (Panel n) := (hmap (fun p =>Param.panel n p) p)
lemma near_iff {p: HParam} {a: Param} :
    Near p a ↔ HasSt p.h a.h ∧ HasSt p.v a.v ∧ HasSt p.θ a.θ ∧ HasSt p.c a.c:= by
  constructor
  · intro z
    exact ⟨(z.map Param.continuous_h.continuousAt).almost,
      (z.map Param.continuous_v.continuousAt).almost,
      (z.map Param.continuous_θ.continuousAt).almost,
      (z.map Param.continuous_c.continuousAt).almost⟩
  · rintro ⟨t,u,s,w⟩
    exact ((near_real.mpr t).pair ((near_real.mpr u).pair
      ((near_real.mpr s).pair (near_real.mpr w)))).map'
      (fun z =>Param.mk z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Param.continuous_mk continuous_fst continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd).continuousAt (by
        obtain ⟨j,u,e⟩:=exists_rep_hy p
        exact Rep.unique e (Pin27.mapRep (fun z:ℝ×ℝ×ℝ×ℝ=>Param.mk z.1 z.2.1 z.2.2.1 z.2.2.2)
          (Pin27.mapRep₂ Prod.mk (Pin27.mapRep Param.h e) (Pin27.mapRep₂ Prod.mk (Pin27.mapRep Param.v e)
            (Pin27.mapRep₂ Prod.mk (Pin27.mapRep Param.θ e) (Pin27.mapRep Param.c e))))))
lemma ns_iff {p: HParam} :
    NS p ↔ Grow 2 p.h 1 ∧ Grow 2 p.v 1 ∧ Grow 2 p.θ 1 ∧ Grow 2 p.c 1:= by
  constructor
  · rintro ⟨_,i⟩
    obtain ⟨a,b,j,d⟩ := near_iff.mp i
    exact ⟨a.bdd,b.bdd,j.bdd,d.bdd⟩
  · rintro ⟨a,b,j,d⟩
    exact ⟨⟨_,_,_,_⟩,near_iff.mpr ⟨has_sts a,has_sts b,has_sts j,has_sts d⟩⟩
lemma dsq_near {r: (fixed ℝ)} {p q: HParam} {r' : ℝ} {p' q' : Param}
    (hr: HasSt r r') (hp: Near p p') (hq: Near q q') :
    HasSt (dsq r p q) (Param.dsq r' p' q') :=
  (((near_real.mpr hr).pair hp).map₂ hq (f:=fun z q=>Param.dsq z.1 z.2 q)
    (Param.continuous_dsq continuous_fst.fst continuous_fst.snd continuous_snd).continuousAt).almost
lemma dsq_bdd {r: (fixed ℝ)} {p q: HParam} (hr: Grow 2 r 1) (hp: NS p) (hq: NS q) :
    Grow 2 (dsq r p q) 1:= (dsq_near (has_sts hr) hp.choose_spec hq.choose_spec).bdd
lemma panel_near (n: Type*) [DecidableEq n] [Fintype n] {p: HParam} {p' : Param}
    (hp: Near p p') : Near (p.panel n) (p'.panel n) :=
  hp.map (Param.continuous_panel n).continuousAt
lemma shear_near {p: HParam} {p' : Param} {k: (fixed ℝ)} {k' : ℝ}
    (hp: Near p p') (hk: HasSt k k') : Near (p.shear k) (p'.shear k') :=
  hp.map₂ (near_real.mpr hk) (f:=Param.shear) (Param.continuous_shear continuous_fst continuous_snd).continuousAt
end HParam
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Limits
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
variable {g: Scale} {x y: g.R} {a b: ℝ}
namespace Capped
open St
lemma tiny (h: Much 2 x 1) : Capped x 0:= st (HasSt.zero.of_approx (by change Much 2 (x-0) 1;rwa [sub_zero]))
private lemma between (h:Capped x a) (l:y≤ x) (b:Grow 2 y 1):Grow 2 x 1:=by
  rcases le_total x 0 with n|n
  · exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonpos n,abs_of_nonpos (l.trans n)];exact neg_le_neg l)) b
  let z:=g.ofReal a
  have m:Much 2 (max (x-z) 0) 1:=h
  exact Grow.trans (Grow.of_abs_le (by
    rw [abs_of_nonneg n]
    exact (show x≤ max (x-z) 0+z from sub_le_iff_le_add.mp (le_max_left ..)).trans (le_abs_self _)))
    (m.grow.add (HasSt.ofReal g a).bdd)
lemma two: Capped (2:g.R) 2:= st (HasSt.ofNat 2)
lemma one: Capped (1:g.R) 1:= st .one
lemma settle (h: Capped x a) (k: AlmostLE 2 (y) (x)) (l: a≤ b) : Capped y b :=
  (h.down k).mono l
lemma twice (h: Capped x a) : Capped (2*x) (2*a) :=
  h.mul (HasSt.ofNat 2) (by norm_num)
lemma left (h: Capped x a) (hb: 0≤ b) : Capped (g.ofReal b*x) (b*a) := h.scale hb
lemma both (h: Capped x a) (k: Capped y b)
    (xy: 0≤ x ∧ 0≤ y:= by first | constructor <;> (first | linarith | nlinarith | ring | positivity | grind) | positivity) :
    Capped (x*y) (a*b) := by
  have p:=has_sts (between h xy.1 (Grow.zero _))
  apply (k.mul p xy.1).mono
  gcongr
  · exact (k.down (AlmostLE.of_le xy.2)).nonneg
  · exact h.back p
lemma square (h: Capped x a) (hx: 0≤ x:= by (first | linarith | nlinarith | ring | positivity | grind)) : Capped (x^2) (a^2) := by
  rw [sq,sq]; exact h.both h ⟨hx,hx⟩
lemma root (hp: 0≤ a) (h: Capped (x^2) (a^2)) : Capped x a:= by
  have d:=between h (sq_nonneg x) (Grow.zero _)
  have e:Grow 2 x 1:=Grow.trans (Grow.of_abs_le (by
    rw [abs_of_nonneg (by positivity : 0≤x^2+1)]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩)) (d.add (Grow.refl 1))
  have p:=has_sts e
  exact (st p).mono (by nlinarith [h.back (p.pow 2)])
lemma closed (h: ∀ e: ℝ,0< e → Capped x (a+e)) : Capped x a:= by
  rcases le_total x (g.ofReal a) with l|l
  · exact AlmostLE.of_le l
  have p:=has_sts (between (h 1 zero_lt_one) l (HasSt.ofReal g a).bdd)
  exact (st p).mono (le_of_forall_pos_le_add (fun e he =>(h e he).back p))
lemma refineScale {s t: g.R} (ht: 0< t) (u: Grow s (t⁻¹) (1))
    (h: Capped (x/t) a) (k: AlmostLE s (y) (x)) : Capped (y/t) a:= by
  apply h.down
  rw [div_eq_inv_mul,div_eq_inv_mul]
  have:= k.mul_left_nonneg (inv_pos.mpr ht).le u
  exact fun e=>this (Grow.change e (by simpa only [one_add_one_eq_two] using (Grow.refl (g:=s) 1).add (Grow.refl 1)))
end Capped
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Mixed
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Arena
variable {g: Scale} {A: Arena g} {V: A.Obj}
variable (X Y Z: V.Pt) {k: g.R}
theorem grab_gain {reward: V.Pt → g.R}
    (sort: ∀ P Q,reward P+reward Q≤ reward (P ⊓ Q)+reward (P ⊔ Q))
    {c: g.R} (shift: ∀ (P: V.Pt) (t: g.R),reward (P.shift t)=reward P+t*c)
    (hk: 0≤ k) :
    reward X+reward Y≤ reward (X.grab Y k)+reward (Y.grab X k) := by
  have h (P Q: V.Pt) :
      reward P+reward (Q ⊓ P.shift k)≤ reward (P.grab Q k)+reward (P ⊓ Q.shift k) := by
    have e: P.shift (-k) ⊓ (Q ⊓ P.shift k)=(P ⊓ Q.shift k).shift (-k) := by
      let j:=P.joint Q
      apply (j.rep_eq (j.rep_inf (j.rep_shift (-k) j.rep_X) (j.rep_inf j.rep_Y (j.rep_shift k j.rep_X)))
        (j.rep_shift (-k) (j.rep_inf j.rep_X (j.rep_shift k j.rep_Y)))).mpr
      apply j.of_all;intro x y
      simp only [min_def];split_ifs <;> linarith
    have t:= sort (P.shift (-k)) (Q ⊓ P.shift k)
    rw [e,shift,shift] at t
    unfold Pt.grab
    linarith
  nlinarith [h X Y,h Y X]
theorem grab_pair (hk: 0≤ k) :
    X.pair Z+Y.pair Z≤(X.grab Y k).pair Z+(Y.grab X k).pair Z :=
  grab_gain X Y (reward:=fun P =>P.pair Z) (fun P Q =>by simpa using P.pair_sort Z Q Z)
    (fun P =>P.shift_pair Z) hk
set_option maxHeartbeats 1200000 in
theorem grab_contract (hk: 0≤ k) :
    (X.grab Y k).d Z ^ 2+(Y.grab X k).d Z ^ 2≤ X.d Z ^ 2+Y.d Z ^ 2:= by
  have n: (X.grab Y k).norm ^ 2+(Y.grab X k).norm ^ 2≤ X.norm ^ 2+Y.norm ^ 2:= by
    unfold Pt.grab
    let j:=X.joint Y
    have a:=j.rep_sup (j.rep_shift (-k) j.rep_X) (j.rep_inf j.rep_Y (j.rep_shift k j.rep_X))
    have b:=j.rep_sup (j.rep_shift (-k) j.rep_Y) (j.rep_inf j.rep_X (j.rep_shift k j.rep_Y))
    apply j.stat_le (j.stat_add (j.stat_norm a) (j.stat_norm b)) (j.stat_add (j.stat_norm j.rep_X) (j.stat_norm j.rep_Y))
    apply j.of_all;intro x y
    let u:= max (x + -k) (min y (x+k))
    let v:= max (y + -k) (min x (y+k))
    change u^2+v^2≤ x^2+y^2
    have e:u+v=x+y ∧ |u-v|≤ |x-y|:=by
      unfold u v
      rcases le_total y (x+k) with l|l
      · rcases le_total x (y+k) with h|h
        · rw [min_eq_left l,min_eq_left h,max_eq_right (by linarith : x+ -k≤ y),max_eq_right (by linarith : y+ -k≤ x)]
          exact ⟨add_comm ..,(abs_sub_comm ..).le⟩
        rw [min_eq_left l,min_eq_right h,max_eq_left (by linarith : y≤ x+ -k),max_eq_right (by linarith : y+ -k≤ y+k)]
        rw [abs_of_nonneg (by linarith : 0≤ x-y)]
        exact ⟨by ring,abs_le.mpr ⟨by linarith,by linarith⟩⟩
      rw [min_eq_right l,min_eq_left (by linarith : x≤ y+k),max_eq_right (by linarith : x+ -k≤ x+k),
        max_eq_left (by linarith : x≤ y+ -k),abs_of_nonpos (by linarith : x-y≤0)]
      exact ⟨by ring,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    obtain ⟨s,r⟩:=e
    nlinarith [congrArg (·^2) s,sq_le_sq.mpr r]
  simp only [Pt.d_sq]
  nlinarith [grab_pair X Y Z hk]
private theorem pair_bound {X Y U V' : V.Pt} (h: X≤ Y.shift k) (e: V' ≤ U) :
    X.pair U+Y.pair V' - Y.pair U - X.pair V' ≤ k*(U.tr-V'.tr) := by
  have a:= X.pair_sort U (Y.shift k) V'
  simp only [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr e,sup_eq_left.mpr e,
    Pt.shift_pair] at a
  linarith
theorem pair_mixed (U V' : V.Pt) (h: X≤ Y.shift k) (j: Y≤ X.shift k) :
    X.pair U+Y.pair V' - Y.pair U - X.pair V' ≤ k*U.d₁ V' := by
  rw [show U.d₁ V' = (U.tr-(U ⊓ V').tr)+(V'.tr-(U ⊓ V').tr) by
    let j:=U.joint V'
    have w:=j.stat_tr (j.rep_inf j.rep_X j.rep_Y)
    apply j.stat_eq (j.stat_d₁ j.rep_X j.rep_Y)
      (j.stat_add (j.stat_sub (j.stat_tr j.rep_X) w) (j.stat_sub (j.stat_tr j.rep_Y) w))
    apply j.of_all;intro x y
    rcases le_total x y with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e),min_eq_left e];ring
    · rw [abs_of_nonneg (sub_nonneg.mpr e),min_eq_right e];ring]
  nlinarith [pair_bound h (inf_le_left (a:=U) (b:=V')),pair_bound j (inf_le_right (a:=U) (b:=V'))]
theorem d_mixed (U V' : V.Pt) (h: X≤ Y.shift k) (j: Y≤ X.shift k) :
    X.d U ^ 2+Y.d V' ^ 2≤ Y.d U ^ 2+X.d V' ^ 2+2*k*U.d₁ V' := by
  simp only [Pt.d_sq]
  nlinarith [pair_mixed Y X U V' j h]
theorem grab_mixed (U V' : V.Pt) (hk: 0≤ k) :
    (X.grab Y k).d U ^ 2+(Y.grab X k).d V' ^ 2 ≤
      X.d U ^ 2+Y.d V' ^ 2+2*k*U.d₁ V' := by
  have l: Y≤(Y.grab X k).shift k:= by
    simpa using Pt.shift_mono (Y.le_grab X k) (le_refl k)
  nlinarith [grab_contract X Y U hk,d_mixed Y _ U V' l (Y.grab_le X k hk)]
theorem replay_sq (T X' Y' T' F: V.Pt) (hk: 0≤ k) :
    let F' := F.grab Y k
    let G:= Y.grab F k
    G.d T ^ 2 - Y.d X ^ 2≤ F.d T' ^ 2 - F'.d X' ^ 2 +
      ((Y.d T ^ 2 - Y'.d T' ^ 2) - (Y.d X ^ 2 - Y'.d X' ^ 2)) +
      2*(F'.d Y' * X'.d T' + k*T.d₁ T') := by
  intro F' G
  have m:=grab_mixed Y F T T' hk
  have d:=F'.d_quad Y' T' X'
  rw [T'.d_comm X'] at d
  change G.d T^2+F'.d T'^2≤_ at m
  linarith only [m,d]
theorem grab_rest (Y' F R: V.Pt) (hk: 0≤ k) (h: F≤ R.shift k) (l: R≤ F.shift k) :
    (F.grab Y k).d Y' ≤ (2*k*Y.d₁ Y').sqrt+2*R.d Y' := by
  have r: F.grab R k=R:= by
    have e:=Pt.shift_mono h (le_refl (-k))
    simp only [Pt.shift_shift,add_neg_cancel,Pt.shift_zero] at e
    rw [Pt.grab,inf_eq_left.mpr l,sup_eq_right.mpr e]
  have p:= Y.d_grab_gap Y' F k hk
  have q: (F.grab Y k).d (F.grab Y' k)≤(2*k*Y.d₁ Y').sqrt:= by
    have e:=p.trans (mul_le_mul_of_nonneg_left (Y.gap_le_d₁ Y' (2*k)) (by positivity))
    obtain ⟨t,d⟩:=Scale.R.sqrt_props (2*k*Y.d₁ Y')
    nlinarith [le_max_left (2*k*Y.d₁ Y') 0]
  have u:= R.d_grab Y' F k
  rw [r] at u
  nlinarith [(F.grab Y k).d_triangle (F.grab Y' k) Y',(F.grab Y' k).d_triangle R Y',
    R.d_comm (F.grab Y' k)]
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.NearFlag
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace HX.Obj.Flag
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {V: C.Obj}
variable {X Y Z T: V.Flag} {k: (fixed ℝ)}
def Close (X Y: V.Flag) := ∃ k: (fixed ℝ),0< k ∧ Grow 2 k 1 ∧ X.Nudged Y k
namespace Nudged
private lemma finMod (g:Scale) (f:Grow 2 k 1):g.Mod k:=
  Grow.change f (B35.twoMod g)
private lemma finRes (g:Scale) (f:Grow 2 k 1):Grow 2 (g.res k) 1:=by
  have e:=B35.resMod (bot_le:(⊥:Scale)≤g) (finMod _ f)
  rw [Scale.Mod,Scale.v_bot] at e
  rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
private lemma finMax (f:Grow 2 k 1):Grow 2 (max k 1) 1:=by
  rcases le_total k 1 with h|h
  · rw [max_eq_right h];exact Grow.refl _
  · rwa [max_eq_left h]
theorem close (h: X.Nudged Y k) (f: Grow 2 k 1) : X.Close Y :=
  ⟨_,lt_max_of_lt_right one_pos,finMax f,h.mono (le_max_left ..)⟩
theorem fits {g: Scale} (h: X.Nudged Y k) (y: Y.Fits g) (m: g.Mod k) : X.Fits g :=
  let ⟨_,p,b⟩ := y; (h.box b).fits (p.add m)
theorem unit (h: X.Nudged Y k) (m: G.Mod k:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :
    X.unitPt≤ Y.unitPt.shift (G.res k) := by
  rw [← Y.unitPt_shift m]
  exact unitPt_mono (h.le_shift m)
theorem nd_sq (h: X.Nudged Y k) (m: G.Mod k:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :
    X.nd Y ^ 2≤ G.res k*X.nd₁ Y :=
  X.unitPt.d_sq_le_d₁ _ _ (h.unit m) (h.symm.unit m)
theorem nd₁ (h: X.Nudged Y k) (m: G.Mod k:= by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :
    X.nd₁ Y≤ max (G.res k) 0:= by
  rw [nd₁_eq]
  exact (div_le_iff₀ V.volumeUnit_pos).mpr ((h.d₁ m).trans
    (mul_le_mul_of_nonneg_left V.dim_le_volumeUnit (le_max_right ..)))
end Nudged
namespace Close
theorem refl (X: V.Flag) : X.Close X:= (Nudged.refl X).close (Grow.zero _)
theorem symm: X.Close Y → Y.Close X
  | ⟨k,p,f,h⟩ =>⟨k,p,f,h.symm⟩
theorem trans: X.Close Y → Y.Close Z → X.Close Z
  | ⟨_,_,f,h⟩,⟨_,_,g,i⟩ => (h.trans i).close (f.add g)
theorem fits {g: Scale} (h: X.Close Y) (y: Y.Fits g) : X.Fits g :=
  let ⟨_,_,f,i⟩:=h;i.fits y (Nudged.finMod g f)
set_option maxHeartbeats 650000 in
theorem nd (h: X.Close Y) : Grow 2 (X.nd Y) 1:= by
  obtain ⟨k,p,f,i⟩:=h
  have m:=Nudged.finMod G f
  have l:=i.nd₁ m
  rw [max_eq_left (B35.nonneg m p.le)] at l
  have b:Grow 2 (G.res k) 1:=Nudged.finRes G f
  have e:= (i.nd_sq m).trans (mul_le_mul_of_nonneg_left l (B35.nonneg m p.le))
  have d:X.nd Y≤G.res k:=le_of_sq_le_sq (by rwa [sq (G.res k)]) (B35.nonneg m p.le)
  exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg (nd_nonneg ..),abs_of_nonneg (B35.nonneg m p.le)];exact d)) b
theorem tiny_nd (h: X.Close Y) (e: Much 2 (X.nd₁ Y) 1) : Much 2 (X.nd Y) 1:= by
  obtain ⟨k,_,f,i⟩:=h
  have u:=i.nd_sq (Nudged.finMod G f)
  have t:Much 2 (G.res k*X.nd₁ Y) 1:=by rw [mul_comm];exact e.mul_bounded (Nudged.finRes G f)
  intro n
  have b:Grow 2 1 (X.nd Y^2):=by simpa only [one_pow] using n.pow 2
  exact t (b.trans (Grow.of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)];exact u.trans (le_abs_self _))))
theorem seg (x: X.Close Z) (y: Y.Close Z) {r: (fixed ℝ)} (p: 0≤ r) (u: r≤1) :
    (X.seg Y r).Close Z:= by
  obtain ⟨_,_,f,h⟩:=x;obtain ⟨_,_,g,i⟩:=y
  have e:Grow 2 r 1:=Grow.of_abs_le (by rw [abs_of_nonneg p,abs_one];exact u)
  have d:Grow 2 (1-r) 1:=Grow.of_abs_le (by rw [abs_of_nonneg (sub_nonneg.mpr u),abs_one];linarith)
  simpa only [seg_self] using (h.seg i p u).close (by simpa only [one_mul] using (d.mul f).add (e.mul g))
end Close
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.VolMap
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace HX
theorem Obj.Flag.unitPt_onto {G: Scale} {κC: HX.Sig G} {C: HX G κC} (V: C.Obj) :
    Function.Surjective (fun F: V.Flag =>F.unitPt) := by
  intro p
  obtain ⟨F,h⟩ := p.lift_raw
  exact ⟨F,h.eq⟩
namespace CutMap.Homothetic
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {X: C.Obj} {Y: H.Obj}
variable {f: CutMap X Y} {k: G.R} (hf: f.Homothetic k)
include hf
theorem unit_descends: X.unitView.Descends Y.unitView f:= by
  intro F L x y
  rw [← X.unitView.read_eq_zero (X.unitView.small_over x y),
    ← Y.unitView.read_eq_zero (Y.unitView.small_over (x.map f) (y.map f)),
    X.read_unitView,Y.read_unitView]
  intro h
  have z:= (div_eq_zero_iff.mp h).resolve_right X.volumeUnit_pos.ne'
  have e:= hf.over F L
  rw [z,mul_zero] at e
  rw [le_antisymm e (Flag.over_nonneg ..),zero_div]
theorem map_unitPt (F) :
    hf.unit_descends.map F.unitPt=(f.map F).unitPt :=
  hf.unit_descends.map_project F F.fits_same
theorem owe (F L) (x) :
    (f.map F).owe (f.map L) x≤ k*F.owe L x:= by
  rw [Flag.owe_eq_val,Flag.owe_eq_val,← f.map_shift]
  exact hf.over ..
variable (v: Y.volumeUnit=k*X.volumeUnit)
include v
theorem nowe (F L) (x) :
    (f.map F).nowe (f.map L) x≤ F.nowe L x:= by
  rw [Flag.nowe_eq,Flag.nowe_eq]
  apply (div_le_iff₀ Y.volumeUnit_pos).mpr
  rw [v,mul_comm k,← mul_assoc,div_mul_cancel₀ _ X.volumeUnit_pos.ne',mul_comm _ k]
  exact hf.owe ..
theorem unit_owe (p q: X.unitView.Pt) (x) :
    (hf.unit_descends.map p).owe (hf.unit_descends.map q) x≤ p.owe q x:= by
  obtain ⟨F,rfl⟩ := Flag.unitPt_onto X p
  obtain ⟨L,rfl⟩ := Flag.unitPt_onto X q
  simp only [hf.map_unitPt]
  exact hf.nowe v ..
end CutMap.Homothetic
end HX
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Orbit
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth NSA.Lift Filter
namespace Aperture
def Shell (p: HPrime) (a b: (fixed ℝ)) :=
  0< a ∧ a≤ b ∧ b≤ a*p.num
def fraction (p: HPrime) (a b: (fixed ℝ)) := hlog (b/a) / p.log
variable {p: HPrime} {a b x y: (fixed ℝ)}
theorem OK.shell {z: Station} {r: Aperture} (h: r.OK z) : Shell r.p r.a r.b :=
  ⟨h.pos,h.le,h.band⟩
namespace Shell
theorem sub (h: Shell p a b) (hx: a≤ x) (xy: x≤ y) (hy: y≤ b) :
    Shell p x y :=
  ⟨h.1.trans_le hx,xy,hy.trans (h.2.2.trans
    (mul_le_mul_of_nonneg_right hx p.num_pos.le))⟩
theorem left (h: Shell p a b) (hx: a≤ x) (xb: x≤ b) : Shell p a x :=
  h.sub le_rfl hx xb
theorem right (h: Shell p a b) (hx: a≤ x) (xb: x≤ b) : Shell p x b :=
  h.sub hx xb le_rfl
theorem full (p) (ha: 0< a) : Shell p a (a*p.num) :=
  ⟨ha,le_mul_of_one_le_right ha.le (one_le_two.trans p.num_two_le),le_rfl⟩
theorem tail (h: Shell p a b) : Shell p b (a*p.num) :=
  (full p h.1).right h.2.1 h.2.2
theorem fraction_full (p) (ha: 0< a) : fraction p a (a*p.num)=1:= by
  rw [fraction,mul_div_cancel_left₀ _ ha.ne']
  exact div_self p.log_pos.ne'
theorem fraction_bounds (h: Shell p a b) : 0≤ fraction p a b ∧ fraction p a b≤1:= by
  have lo: 1≤ b/a:= (le_div_iff₀ h.1).mpr (by simpa using h.2.1)
  have hi: b/a≤ p.num:= (div_le_iff₀ h.1).mpr (h.2.2.trans_eq (mul_comm _ _))
  have hp:=p.log_pos
  unfold fraction
  obtain ⟨j,u,v,l,r⟩:=pair_rep_hy (b/a) p.num
  have k:=(ple (po j) l).mp lo
  constructor
  · refine div_nonneg ((ple (pz j) (rep_map Real.log l)).mpr ?_) hp.le
    exact k.mono fun _ e=>Real.log_nonneg e
  · apply (div_le_one hp).mpr
    apply (ple (rep_map Real.log l) (rep_map Real.log r)).mpr
    exact (k.and ((ple l r).mp hi)).mono fun _ w=>Real.log_le_log (zero_lt_one.trans_le w.1) w.2
theorem fraction_add (h: Shell p a b) (hx: a≤ x) :
    fraction p a b=fraction p a x+fraction p x b:= by
  have a0:= h.1
  have x0:= a0.trans_le hx
  have b0:= a0.trans_le h.2.1
  unfold fraction
  have d {u v:fixed ℝ} (i:0<u) (k:0<v):hlog (u/v)=hlog u-hlog v:=by
    obtain ⟨j,s,t,l,r⟩:=pair_rep_hy u v
    apply ((rep_map Real.log (pd l r)).eq_iff (ps (rep_map Real.log l) (rep_map Real.log r))).mpr
    exact (((plt (pz j) l).mp i).and ((plt (pz j) r).mp k)).mono fun _ w=>Real.log_div w.1.ne' w.2.ne'
  rw [d b0 a0,d x0 a0,d b0 x0]
  ring
set_option maxHeartbeats 600000 in
theorem sweep {g G: Scale} (hg: g≤ G) (pm: g.Mod p.num)
    {f: (fixed ℝ) → (fixed ℝ) → G.R}
    (step: ∀ {a b x},Shell p a b → a≤ x → x≤ b →
        AlmostLE (G.res g.v) (f a b) (f a x+f x b))
    (small: ∀ {a b},Shell p a b → b≤2*a → AlmostLE (G.res g.v) (f a b) (0))
    (h: Shell p a b) (l: Legal f:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
    AlmostLE (G.res g.v) (f a b) (0) := by
  have ab: 1≤ b/a:= (le_div_iff₀ h.1).mpr (by simpa using h.2.1)
  have hi: b/a≤ p.num:= (div_le_iff₀ h.1).mpr (h.2.2.trans_eq (mul_comm _ _))
  have sub {x y: (fixed ℝ)} (hx: 1≤ x) (xy: x≤ y) (hy: y≤ b/a) :
      Shell p (x*a) (y*a) :=
    h.sub (le_mul_of_one_le_left h.1.le hx) (mul_le_mul_of_nonneg_right xy h.1.le)
      ((le_div_iff₀ h.1).mp hy)
  have mb:=pm.of_between (zero_le_one.trans ab) hi
  have t:=telescope_chunk (f:=fun x y=>f (x*a) (y*a)) hg ab (mb.sub g.mod_one)
    (d:=1) zero_lt_one (by rw [inv_one];exact g.mod_one)
    (fun x y hx xy hy=>by
      have t:=step (a:=1*a) (b:=y*a) (x:=x*a) (sub le_rfl (hx.trans xy) hy)
        (mul_le_mul_of_nonneg_right hx h.1.le) (mul_le_mul_of_nonneg_right xy h.1.le)
      have e:=(C38.pass (x:=f (1*a) (y*a)) (y:=f (1*a) (x*a)+f (x*a) (y*a)) hg).mp t
      rw [Scale.R.val_add] at e
      exact e)
    (fun x y hx xy hy d =>by
      have e:y*a≤2*(x*a):=by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) h.1.le
      have j:=(C38.pass (x:=f (x*a) (y*a)) (y:=0) hg).mp (small (sub hx xy hy) e)
      rw [Scale.R.val_zero] at j
      exact j)
    (legal_fun fun P _ i=>(l.app (legal_auto (1*a))).map (PV.mul i (legal_auto a P)))
  rw [one_mul,div_mul_cancel₀ _ h.1.ne'] at t
  apply (C38.pass (x:=f a b) (y:=0) hg).mpr;rw [Scale.R.val_zero];exact t
end Shell
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Panel
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
variable {z: Station} {r: Aperture}
theorem panel_dim (r: Aperture) (z: Station) (U: (z.Vy r.w r.p).Sub) :
    ((r.panel z).image U).dim =
      ((z.arc r.p r.w r.a r.b).image U).leak ((z.Vy r.w r.p).rollIm (r.depth z)) := by
  rw [←Obj.Sub.leak_bot,Hom.leak_image,Hom.preimage_bot,panel_ker,Hom.leak_image,blind]
theorem panel_roll (r: Aperture) (z: Station) :
    (z.Vy r.w r.p).rollIm (r.depth z)≤(r.panel z).ker:= by
  rw [panel_ker,blind,←Hom.image_le,Hom.image_rollIm]
  exact Obj.Sub.roll_le_rollIm ..
theorem OK.panel_arc (h: r.OK z) :
    (r.panel z).comp (z.arc r.p r.w r.a r.b)=r.panel z:= by
  apply Hom.ext;intro x
  rw [Hom.comp_apply,←sub_eq_zero,←Hom.apply_sub,←Hom.mem_ker,panel_ker,blind,Hom.mem_preimage,
    Hom.apply_sub,(z.arc_on h.has h.width h.pos).comp_apply,min_self,sub_self]
  simp
theorem OK.free (h: r.OK z) :
    (r.chamber z).Free (r.depth z) (z.G.res (r.w*r.mass)) := by
  let a:= z.arc r.p r.w r.a r.b
  have proj: a.Projector:= (z.arc_on h.has h.width h.pos).proj _
  change (⊤ : (r.chamber z).Sub).Free _ _
  have: (r.panel z).image a.range = ⊤ := by
    rw [←Hom.image_top,←Hom.image_comp,show (r.panel z).comp a=_ from h.panel_arc,
        Hom.image_top,(r.panel_surj z).range]
  rw [←this]
  have hf: a.range.Free z.B (z.G.res (r.w*r.mass)) :=
    z.arc_free h.has h.width h.pos h.le h.band
  apply hf.image_prefix (r.depth_nonneg z) (r.depth_le z)
  apply le_antisymm
  · intro i x hx
    obtain ⟨hr,hk⟩ := Obj.Sub.mem_inf.mp hx
    rw [panel_ker,blind,Hom.mem_preimage] at hk
    have e:= proj.mem_range.mp hr
    rw [e] at hk
    obtain ⟨y,rfl⟩ := Obj.mem_rollIm.mp hk
    exact Obj.Sub.mem_roll.mpr ⟨a y,a.apply_mem_range y,by rw [←Hom.apply_roll,e]⟩
  · exact le_inf (Obj.Sub.roll_le_self ..) ((Obj.Sub.roll_le_rollIm ..).trans (r.panel_roll z))
theorem OK.dim (h: r.OK z) :
    (r.chamber z).dim=z.G.res (r.h*(r.w*r.mass)) := by
  have dr:z.d< z.r:=lt_of_not_ge fun e=>z.gaps_d.2 (z.gaps.2.2.2.1.mono e)
  have dg:=dr.le.trans (z.on_h.2.trans z.on_G.2.1).le
  have v:=z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
  have n:=v.of_between h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  have m:=(h.width.2.mono dg).mul (z.G.mod_one.of_between h.mass.1 h.mass.2)
  rw [h.free.dim,h.depth,←Scale.res_mul n m]
theorem OK.panel_preimage (h: r.OK z) {t} (ht: t≤ r.depth z) :
    (r.panel z).preimage ((r.chamber z).rollIm t) =
      (z.arc r.p r.w r.a r.b).preimage ((z.Vy r.w r.p).rollIm t) := by
  apply le_antisymm
  · rw [←Obj.Sub.roll_top,←(r.panel_surj z).range,←Hom.image_rollIm,Hom.preimage_image]
    apply sup_le
    · rw [panel_ker,blind]
      exact Hom.preimage_mono _ (Obj.rollIm_anti _ ht)
    · rw [←Hom.image_le,Hom.image_rollIm]
      exact Obj.Sub.roll_le_rollIm ..
  · rw [←h.panel_arc,Hom.preimage_comp]
    apply Hom.preimage_mono
    rw [←Hom.image_le,Hom.image_rollIm,(r.panel_surj z).range]
    exact le_rfl
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Shutter
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
variable {z: Station} {r: Aperture} {s: Slot}
theorem Fits.wide (h: r.Fits z s) : z.Width (s.t*r.p.log) := by
  exact ⟨mul_nonneg s.t_pos.le r.p.log_pos.le,h.live.mod.2.2.mul ((z.log_mod _ h.ok.has).mono z.gaps_d.1.le)⟩
theorem Fits.ww (h: r.Fits z s) : AlmostLE z.sharp.v (r.w) (s.t*r.p.log) := by
  have x:= h.2.2.2
  have: r.w≤ s.t*r.p.log :=
    (le_add_of_nonneg_right (mul_nonneg h.ok.2.2.2.2.2.2.1 s.b_pos.le)).trans x
  exact AlmostLE.of_le this
theorem OK.step (h: r.OK z) : AlmostEq z.sharp.v (r.w) (z.fare r.p (z.step r.p r.w)) := by
  exact AlmostEq.symm (z.step_sharp h.has h.width.1)
theorem OK.arc (h: r.OK z) (hs: r.Aligned s) {x} (hx: z.Width x) :
    z.arc r.p x s.a s.b=z.arc r.p x r.a r.b:= by
  obtain ⟨k,ha,hb⟩ := hs
  rw [ha,hb,z.arc_shift h.has hx h.pos]
theorem Fits.preimage (h: r.Fits z s) {x} (hx: z.Width x) (hw: AlmostLE z.sharp.v (r.w) (x))
    {e: (fixed ℕ)} (he: AlmostEq z.sharp.v (r.w) (z.fare r.p e)) :
    (z.ey s r.p x).preimage
      ((z.powY s r.p .canon e).range ⊔ (z.Y s r.p .canon).rollIm (r.depth z))
    = ((r.panel z).comp (z.cut r.p x r.w)).ker:= by
  have m:=z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
  have n:=m.of_between h.ok.2.2.2.2.2.2.1 h.ok.2.2.2.2.2.2.2
  rw [h.ok.depth,
      z.ey_prefix_eq h.live h.ok.has hx h.ok.width hw he n (AlmostLE.of_le h.2.2.2),
      h.ok.arc h.aligned h.ok.width,Hom.preimage_comp,
      ←Hom.preimage_bot,Hom.preimage_comp,Hom.preimage_bot,panel_ker,←h.ok.depth]
  rfl
theorem Fits.descends (h: r.Fits z s) {x} (hx: z.Width x) (hw: AlmostLE z.sharp.v (r.w) (x)) :
    (z.ey s r.p x).ker≤((r.panel z).comp (z.cut r.p x r.w)).ker:= by
  rw [←h.preimage hx hw h.ok.step,←Hom.preimage_bot]
  exact Hom.preimage_mono _ bot_le
def atWidth (h: r.Fits z s) {x} (hx: z.Width x)
    (hw: AlmostLE z.sharp.v (s.t*r.p.log) (x)) :
    Hom (z.Y s r.p .canon) (r.chamber z) :=
  (z.ey s r.p x).epiDesc ((r.panel z).comp (z.cut r.p x r.w))
    (z.ey_surj h.live h.ok.has hx hw) (h.descends hx (AlmostLE.trans h.ww hw))
open Classical in
def shutter (r: Aperture) (z: Station) (s: Slot) : Hom (z.Y s r.p .canon) (r.chamber z) :=
  if h: r.Fits z s then atWidth h h.wide (AlmostLE.refl _) else 0
set_option maxHeartbeats 1600000 in
theorem legal_shutter: Legal (fun r =>shutter r z) := by
  classical
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>?_
  have l:=a.reindex r
  have p:=legal_p.map l
  have y:=((z.legal_Y.map b).app p).app (legal_all Mode.canon).plot
  have c:=(legal_chamber z).map l
  unfold shutter
  refine plot_dite (((legal_Fits z).map l).app b) (plot_fun fun _ s H _=>?_)
    (plot_fun fun _ s _ _=>(Hom.legal_zero.map (y.reindex s)).app (c.reindex s))
  have u:=p.reindex s
  have v:=b.reindex s
  have w:=legal_w.map (l.reindex s)
  have k:=PV.mul (Lift.plot_map Stamp.t v)
    (PV.log (PV.castN (Lift.plot_map (fun p:Nat.Primes=>p.val) u)))
  have x:=(z.legal_Vy.map k).app u
  have n:=(z.legal_Vy.map w).app u
  have m:=c.reindex s
  have e:=((z.legal_ey.map v).app u).app k
  have d:=((((Hom.legal_comp.map x).app n).app m).app ((legal_panel z).map (l.reindex s))).app
    (((z.legal_cut.map u).app k).app w)
  exact ((((((Hom.legal_epiDesc.map x).app (y.reindex s)).app m).app e).app d).app
    (plot_proof fun i=>z.ey_surj (H i).live (H i).ok.has (H i).wide (AlmostLE.refl _))).app
    (plot_proof fun i=>(H i).descends (H i).wide (H i).ww)
private theorem atWidth_ey (h: r.Fits z s) {x} (hx: z.Width x)
    (hw: AlmostLE z.sharp.v (s.t*r.p.log) (x)) :
    (atWidth h hx hw).comp (z.ey s r.p x)=(r.panel z).comp (z.cut r.p x r.w) := by
  apply Hom.ext;intro x;simp [atWidth]
private theorem atWidth_narrow (h: r.Fits z s) {x y} (hx: z.Width x)
    (hw: AlmostLE z.sharp.v (s.t*r.p.log) (x)) (hy: z.Width y)
    (wy: AlmostLE z.sharp.v (r.w) (y)) (yx: AlmostLE z.sharp.v (y) (x)) :
    (atWidth h hx hw).comp (z.ey s r.p y)=(r.panel z).comp (z.cut r.p y r.w) := by
  have e:= z.ey_vy h.live h.ok.has (hy.pass hx yx)
  rw [z.verY_one h.live h.ok.has z.valid_canon,Hom.id_comp] at e
  rw [←e,←Hom.comp_assoc,atWidth_ey,Hom.comp_assoc,
    ←z.cut_comp h.ok.has h.ok.width hy hx wy yx,
    Hom.comp_assoc,z.cut_vy h.ok.has hy hx yx,Hom.comp_id]
theorem cancel_epi {G: Scale} {κC: HX.Sig G} {C: HX G κC} {X Y Z: C.Obj} {g g' : Hom Y Z}
    {f: Hom X Y} (h: f.Surjective) (e: g.comp f=g'.comp f) : g=g' := by
  apply Hom.ext;intro y
  obtain ⟨x,rfl⟩ := h y
  rw [←Hom.comp_apply,e,Hom.comp_apply]
private theorem shutter_eq (h: r.Fits z s) {x} (hx: z.Width x)
    (hw: AlmostLE z.sharp.v (s.t*r.p.log) (x)) : r.shutter z s=atWidth h hx hw:= by
  apply cancel_epi (z.ey_surj h.live h.ok.has h.wide (AlmostLE.refl _))
  rw [shutter,dite_eq_left h,atWidth_ey,atWidth_narrow h hx hw h.wide h.ww hw]
theorem Fits.shutter_ey (h: r.Fits z s) {x} (hx: z.Width x) (hw: AlmostLE z.sharp.v (r.w) (x)) :
    (r.shutter z s).comp (z.ey s r.p x)=(r.panel z).comp (z.cut r.p x r.w) := by
  let y:= max x (s.t*r.p.log)
  have hy:z.Width y:=⟨hx.1.trans (le_max_left ..),hx.2.max h.wide.2⟩
  have b: AlmostLE z.sharp.v (s.t*r.p.log) (y) := AlmostLE.of_le (le_max_right ..)
  rw [shutter_eq h hy b,atWidth_narrow h hy b hx hw (AlmostLE.of_le (le_max_left ..))]
theorem Fits.shutter_ker (h: r.Fits z s) {e: (fixed ℕ)} (he: AlmostEq z.sharp.v (r.w) (z.fare r.p e)) :
    (r.shutter z s).ker =
      (z.powY s r.p .canon e).range ⊔ (z.Y s r.p .canon).rollIm (r.depth z) := by
  have heye:= z.ey_surj h.live h.ok.has h.wide (AlmostLE.refl _)
  rw [←heye.image_preimage ((r.shutter z s).ker),
      ←Hom.preimage_bot,←Hom.preimage_comp,h.shutter_ey h.wide h.ww,
      Hom.preimage_bot,←h.preimage h.wide h.ww he,heye.image_preimage]
theorem Fits.shutter_roll (h: r.Fits z s) :
    (z.Y s r.p .canon).rollIm (r.depth z)≤(r.shutter z s).ker:= by
  rw [h.shutter_ker h.ok.step]
  exact le_sup_right
theorem epi_outer {G: Scale} {κC: HX.Sig G} {C: HX G κC} {X Y Z: C.Obj} {g: Hom Y Z}
    {f: Hom X Y} (h: (g.comp f).Surjective) : g.Surjective:= by
  intro i z; obtain ⟨x,rfl⟩ := h z; exact ⟨f x,by simp⟩
theorem cut_surj {p x y} (hp: z.Has p) (hx: z.Width x)
    (hy: z.Width y) (le: AlmostLE z.sharp.v (x) (y)) : (z.cut p y x).Surjective:= by
  apply epi_outer (f:= z.vy p x y 1)
  rw [z.cut_vy hp hx hy le]
  intro i a; exact ⟨a,by simp⟩
theorem cut_self {p x} (hp: z.Has p) (hx: z.Width x) :
    z.cut p x x=Hom.id _:= by
  apply cancel_epi (cut_surj hp hx hx (AlmostLE.refl _))
  rw [Hom.id_comp,z.cut_comp hp hx hx hx (AlmostLE.refl _) (AlmostLE.refl _)]
theorem Fits.shutter_ey_self (h: r.Fits z s) :
    (r.shutter z s).comp (z.ey s r.p r.w)=r.panel z:= by
  rw [h.shutter_ey h.ok.width (AlmostLE.refl _),cut_self h.ok.has h.ok.width,Hom.comp_id]
theorem Fits.shutter_surj (h: r.Fits z s) : (r.shutter z s).Surjective :=
  epi_outer (f:= z.ey s r.p r.w) (h.shutter_ey_self.symm ▸ r.panel_surj z)
theorem Fits.shutter_resY (h: r.Fits z s) {t: Slot} (ht: r.Fits z t) (le: t≤ s) :
    (r.shutter z t).comp (z.resY s t r.p .canon)=r.shutter z s:= by
  apply cancel_epi (z.ey_surj h.live h.ok.has h.wide (AlmostLE.refl _))
  rw [Hom.comp_assoc,z.resY_ey h.live le h.ok.has h.wide,
    h.shutter_ey h.wide h.ww,ht.shutter_ey h.wide h.ww]
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
