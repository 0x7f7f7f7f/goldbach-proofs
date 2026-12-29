import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B007
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- OAI.NumberTheory.EllipticRank.HX.Shine
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {G: Scale} {x y: (fixed ℝ)} {a b: G.R}
def Shine (x: (fixed ℝ)) (a: G.R) := OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq G.v x a.val
namespace Shine
theorem mod (hx: Shine x a) : G.Mod x:= AlmostEq.bounded hx a.mod
theorem res_eq (hx: Shine x a) : G.res x=a:= Scale.res_eq hx
theorem of_mod (hx: G.Mod x) : Shine x (G.res x) := Scale.res_approx hx
theorem val (a: G.R) : Shine a.val a:= AlmostEq.refl _
theorem zero: Shine 0 (0: G.R) := val _
theorem one: Shine 1 (1: G.R) := val _
theorem two: Shine 2 (2: G.R) := val _
theorem neg (hx: Shine x a) : Shine (-x) (-a) := AlmostEq.neg hx
theorem add (hx: Shine x a) (hy: Shine y b) : Shine (x+y) (a+b) := AlmostEq.add hx hy
theorem sub (hx: Shine x a) (hy: Shine y b) : Shine (x-y) (a-b) := AlmostEq.sub hx hy
theorem mul (hx: Shine x a) (hy: Shine y b) : Shine (x*y) (a*b) := by
  exact AlmostEq.mul hx hy hx.mod hy.mod
theorem div (hx: Shine x a) (hy: Shine y b) (hb: b ≠ 0) : Shine (x/y) (a/b) := by
  have h : ¬G.Tiny y := by
    intro t
    apply hb
    rw [← hy.res_eq,← G.res_zero]
    apply (G.res_eq_iff hy.mod G.mod_zero).mpr
    change Growth.Much G.v (y-0) 1
    rwa [sub_zero]
  rw [←hx.res_eq,←hy.res_eq,←Scale.res_div hx.mod hy.mod h]
  apply of_mod
  rw [div_eq_mul_inv]
  exact hx.mod.mul (Scale.mod_inv_of_nontiny h)
end Shine
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.EllipticRank.Low.Cable
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
def stdPair: GermKit.D.{1} × GermKit.D.{1} ≃ GermKit.D.{1} := by
  have: Infinite GermKit.D.{1} := Infinite.of_injective
    (fun x: ULift.{1} ℕ => GermKit.D.mk _ x)
    GermKit.dyn_inj
  exact Classical.choice <| Cardinal.eq.mp <|
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk GermKit.D.{1})
def zip (x y: Dyn.{1}) : Dyn.{1} :=
  (hmap₂ (fun x y => stdPair (x,y)) x y)
private theorem zip_internal {P: Probe} {x y: P → Dyn.{1}} :
    IsInternal (fun p => zip (x p) (y p)) ↔ IsInternal x ∧ IsInternal y:= by
  have pair (u v : Dyn.{1}) : zip u v = Lift.map₂ (fun x y => stdPair (x,y)) u v := by
    obtain ⟨j,a,b,h,k⟩ := pair_rep_hy u v
    exact (P743Read.mapRep₂ (fun x y => stdPair (x,y)) h k).unique
      (Lift.rep_map₂ (fun x y => stdPair (x,y)) h k)
  have left (u v : Dyn.{1}) : Lift.map (fun x => (stdPair.symm x).1) (zip u v) = u := by
    obtain ⟨j,a,b,h,k⟩ := pair_rep_hy u v
    apply ((Lift.rep_map (fun x => (stdPair.symm x).1)
      (P743Read.mapRep₂ (fun x y => stdPair (x,y)) h k)).eq_iff h).mpr
    exact .of_forall fun _ => by simp
  have right (u v : Dyn.{1}) : Lift.map (fun x => (stdPair.symm x).2) (zip u v) = v := by
    obtain ⟨j,a,b,h,k⟩ := pair_rep_hy u v
    apply ((Lift.rep_map (fun x => (stdPair.symm x).2)
      (P743Read.mapRep₂ (fun x y => stdPair (x,y)) h k)).eq_iff k).mpr
    exact .of_forall fun _ => by simp
  rw [← plot_internal,← plot_internal,← plot_internal]
  constructor
  · intro h
    exact ⟨by simpa only [left] using Lift.plot_map (fun x => (stdPair.symm x).1) h,
      by simpa only [right] using Lift.plot_map (fun x => (stdPair.symm x).2) h⟩
  rintro ⟨u,v⟩
  simp_rw [pair]
  exact Lift.plot_map₂ (fun x y => stdPair (x,y)) u v
structure Reel where
  G: Scale
  L: Scale
  le: L≤G
  K: Sig G
  C: HX G K
  tape: C.Obj
variable {r: Reel}
scoped instance (priority:= low) reelSmall {I: NSA.Obj} [h: r.L.Small I] : r.G.Small I:= h.mono r.le
structure Cable (r: Reel) where
  w: r.K.Wire
  J: NSA.Obj.{0}
  plug: r.K.Arr (Knobs.pi (fun _: J => r.tape.wire)) w
  [small: r.L.Small J]
namespace Cable
instance (c: Cable r) : r.L.Small c.J:= c.small
instance: Law (Cable r) (internalSpace Dyn.{1}) :=
  ⟨fun a => zip (Law.code a.w) <| zip (Law.code a.J) <|
    ibox (A:= Dyn.{0}) (Law.code a.plug)⟩
theorem plot_iff {P: Probe} (a: P → Cable r) :
    Plot a ↔ Plot (fun p => (a p).w) ∧ Plot (fun p => (a p).J) ∧
      Plot (fun p => (a p).plug) :=
  zip_internal.trans <| and_congr_right fun _ =>
  zip_internal.trans <| and_congr_right fun _ =>
  plot_internal (A:= Dyn.{0}) _
instance: AllLegal (Cable r) :=
  ⟨fun _ P => isInternal_const P (B:= Dyn.{1}) _⟩
theorem legal_w: Legal (@w r) := legal_fun fun _ _ h => ((plot_iff _).mp h).1
theorem legal_J: Legal (@J r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.1
theorem legal_plug: Legal (@plug r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.2
theorem legal_mk: Legal (@mk r) := by
  (apply legal_fun; intro T w hw; apply plot_fun; intro wdI2 wdR2 J hJ; have hw:= hw.reindex wdR2; let w:= fun i => w (wdR2 i); apply plot_fun; intro wdI4 wdR4 p hp; have hw:= hw.reindex wdR4; let w:= fun i => w (wdR4 i); have hJ:= hJ.reindex wdR4; let J:= fun i => J (wdR4 i); apply plot_fun; intro wdI6 wdR6 _s _hs; have hw:= hw.reindex wdR6; let w:= fun i => w (wdR6 i); have hJ:= hJ.reindex wdR6; let J:= fun i => J (wdR6 i); have hp:= hp.reindex wdR6; let p:= fun i => p (wdR6 i))
  rw [plot_iff]
  constructor
  · assumption
  constructor <;> assumption
def edge (a: Cable r) (Z: r.C.Zone r.tape.wire) : r.C.Zone a.w :=
  (Zone.pi (fun _: a.J => Z)).image a.plug
theorem legal_edge: Legal (@edge r) := by
  refine legal_fun fun _ a ha => plot_fun fun P s Z h => ?_
  have j := legal_J.map (ha.reindex s)
  have w := legal_w.map (ha.reindex s)
  have e := legal_plug.map (ha.reindex s)
  have q : Plot (fun i : P => fun _ : (a (s i)).J => r.tape.wire) :=
    plot_fun fun _ _ _ _ => (legal_auto r.tape.wire).plot
  have u := ((Knobs.Coherent.legal_pi.map j).app
    (plot_proof fun i => r.K.arity (I := (a (s i)).J))).app q
  have z : Plot (fun i : P => fun _ : (a (s i)).J => Z i) :=
    plot_fun fun _ k _ _ => h.reindex k
  have v := (((Zone.legal_pi.map j).app
    (plot_proof fun i => ((a (s i)).small).mono r.le)).app q).app z
  exact ((((Zone.legal_image.map u).app w).app v).app e)
theorem edge_mono (a: Cable r) {U V} (h: U≤V) : a.edge U≤a.edge V :=
  Zone.image_mono _ (Zone.pi_mono (fun _ => h)
    (legal_fun fun _ _ _ => (legal_auto _).plot) (legal_fun fun _ _ _ => (legal_auto _).plot))
def tin (r: Reel) : Cable r where
  w:= r.tape.wire
  J:= fixed Unit
  plug:= Knobs.eval _ (std ())
@[simp] theorem tin_edge (Z) : (tin r).edge Z=Z:= by
  change (Zone.pi (fun _: fixed Unit => Z)).image (Knobs.eval _ (std ()))=_
  apply Zone.ext; intro x
  simp (disch:= exact legal_fun fun _ _ _ => (legal_auto _).plot) only [Zone.mem_image,Zone.mem_pi,Pin.act_eval]
  refine ⟨?_,?_⟩
  · rintro ⟨y,hy,rfl⟩; exact hy _
  · exact fun hx => ⟨Pin.pi (fun _ => x),by simp (disch:= exact legal_fun fun _ _ _ => (legal_auto _).plot) [hx],
      by simp (disch:= exact legal_fun fun _ _ _ => (legal_auto _).plot)⟩
end Cable
end OAI.NumberTheory.EllipticRank.Low
end
end
-- OAI.NumberTheory.EllipticRank.Low.SplicePi
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
theorem topSmall {G: Scale} {I: NSA.Obj} [h: G.Small I] : (⊤ : Obs G).q.Small I:= h
local instance {G: Scale} {I: NSA.Obj} [h: G.Small I] : (⊤ : Obs G).q.Small I:= topSmall
namespace Cable
variable {r: Reel}
def force (a: Cable r) (w: r.K.Wire) (e: a.w=w) : Cable r :=
  ⟨w,a.J,e ▸ a.plug⟩
theorem force_eq (a: Cable r) (w) (e: a.w=w) : a.force w e=a:= by
  subst w; rfl
theorem legal_force: Legal (@force r) := by
  (apply legal_fun; intro P a ha; apply plot_fun; intro wdI2 wdR2 w hw; have ha:= ha.reindex wdR2; let a:= fun i => a (wdR2 i); apply plot_fun; intro wdI4 wdR4 e he; have ha:= ha.reindex wdR4; let a:= fun i => a (wdR4 i); have hw:= hw.reindex wdR4; let w:= fun i => w (wdR4 i))
  simpa only [force_eq] using ha
def icast (A B: NSA.Obj.{0}) (e: A=B) (x: A) : B :=
  (e ▸ x)
theorem icast_back {A B: NSA.Obj.{0}} (e: A=B) (x: A) :
    icast B A e.symm (icast A B e x)=x:= by
  subst B; rfl
variable {I: NSA.Obj.{0}} (a: I → Cable r)
section Valid
variable [r.L.Small I]
abbrev strips: NSA.Arr I (fixed (Type)) :=
  opack (fun i => (a i).J)
theorem strips_eq (ha: Legal a) (i: I) : strips a i=(a i).J :=
  by
    letI := Scale.Small.testable r.L I
    exact opack_apply (f:=fun j => (a j).J) (legal_fun fun _ _ v => legal_J.map (ha.map v)) i
def fabric (_ha: Legal a) : NSA.Obj.{0} := ISigma (strips a)
instance fabric_small (ha: Legal a) : r.L.Small (fabric a ha) := by
  have (i: I) : r.L.Small (strips a i) := strips_eq a ha i ▸ (a i).small
  unfold fabric
  infer_instance
open NSA.Transfer.Prog
private theorem strips_plot {P : Probe} {D : P → NSA.Obj.{0}} (sm : ∀ i, r.L.Small (D i))
    {b : ∀ i, D i → Cable r} (d : Plot D) (g : Plot b) :
    Plot (fun i => strips (b i)) := by
  letI : ∀ i, Testable (D i) := fun i => @Scale.Small.testable r.L (D i) (sm i)
  exact plot_opack d (legal_auto (fixed Type) P)
    (plot_fun fun _ e _ v => legal_J.map ((g.reindex e).app v))
theorem legal_fabric :
    Legal (fun I [r.L.Small I] => @fabric r I) := by
  refine legal_fun fun _ _ v => plot_fun fun _ s h _ =>
    plot_fun fun _ t _ a => plot_fun fun P u _ _ => ?_
  have z := ((v.reindex s).reindex t).reindex u
  have w := strips_plot (fun i => h (t (u i))) z (a.reindex u)
  unfold fabric ISigma
  exact plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) z) w)
private theorem cast_plot {P : Probe} {A B : P → NSA.Obj.{0}}
    (e : ∀ i, A i = B i) {x : ∀ i, A i} (h : Plot x) :
    Plot (fun i => icast _ _ (e i) (x i)) := by
  obtain rfl := funext e
  exact h
def locate (ha: Legal a) (i: I) (j: (a i).J) : fabric a ha :=
  ISigma.mk i (icast _ _ (strips_eq a ha i).symm j)
set_option maxHeartbeats 800000 in
theorem legal_locate: Legal (@locate r) := by
  refine legal_fun fun _ _ v => plot_fun fun _ s a b =>
    plot_fun fun _ t h _ => plot_fun fun _ u l _ =>
    plot_fun fun _ w i hi => plot_fun fun P d j hj => ?_
  have z := ((((v.reindex s).reindex t).reindex u).reindex w).reindex d
  have y := strips_plot (fun q => h (u (w (d q)))) z ((((b.reindex t).reindex u).reindex w).reindex d)
  have g := cast_plot (fun q => (@strips_eq r _ (a (t (u (w (d q))))) (h (u (w (d q))))
    (l (w (d q))) (i (d q))).symm) hj
  unfold locate ISigma.mk
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty P) z) y) (hi.reindex d)) g)
def comb (ha: Legal a) (i: I) :
    r.K.Arr (Knobs.pi fun _: fabric a ha => r.tape.wire)
      (Knobs.pi fun _: (a i).J => r.tape.wire) :=
  Knobs.tuple fun j => Knobs.eval _ (locate a ha i j)
private theorem tapeP {P : Probe} (r : Reel) {D : P → NSA.Obj.{0}} :
    Plot (fun i => fun _ : D i => r.tape.wire) :=
  plot_fun fun _ _ _ _ => (legal_auto r.tape.wire).plot
private theorem tapePi {P : Probe} (r : Reel) {D : P → NSA.Obj.{0}}
    (sm : ∀ i, r.L.Small (D i)) (v : Plot D) :
    Plot (fun i => Knobs.pi (fun _ : D i => r.tape.wire)) :=
  ((Knobs.Coherent.legal_pi.map v).app
    (plot_proof fun i => @Sig.arity _ r.K (D i) ((sm i).mono r.le))).app (tapeP r)
private theorem tapeEval {P : Probe} (r : Reel) {D : P → NSA.Obj.{0}}
    (sm : ∀ i, r.L.Small (D i)) (v : Plot D) :
    Plot (fun i => Knobs.eval (fun _ : D i => r.tape.wire)) :=
  ((Knobs.Coherent.legal_eval.map v).app
    (plot_proof fun i => @Sig.arity _ r.K (D i) ((sm i).mono r.le))).app (tapeP r)
set_option maxHeartbeats 800000 in
theorem legal_comb: Legal (@comb r) := by
  refine legal_fun fun _ _ v => plot_fun fun _ s a b =>
    plot_fun fun _ t h z => plot_fun fun P u l o => ?_
  have d := ((v.reindex s).reindex t).reindex u
  have c := (b.reindex t).reindex u
  have f := (((legal_fabric.map d).app (z.reindex u)).app c).app o
  have g (i : P) := @fabric_small r _ (a (t (u i))) (h (u i)) (l i)
  have p := tapePi r g f
  have e := tapeEval r g f
  have w := (((legal_locate.map d).app c).app (z.reindex u)).app o
  refine plot_fun fun _ k ix i => ?_
  have j := (c.reindex k).app i
  unfold comb
  exact ((((Knobs.Coherent.legal_tuple.map (p.reindex k)).app (legal_J.map j)).app
    (plot_proof fun q => r.K.arity (I:=(a (t (u (k q))) (ix q)).J))).app
      (tapeP r)).app (plot_fun fun _ m _ y =>
        ((e.reindex k).reindex m).app ((((w.reindex k).app i).reindex m).app y))
def stitched (ha: Legal a) : Cable r :=
  ⟨Knobs.pi (fun i => (a i).w),fabric a ha,
    Knobs.tuple fun i => (a i).plug.comp (comb a ha i)⟩
set_option maxHeartbeats 1000000 in
theorem legal_stitched: Legal (@stitched r) := by
  refine legal_fun fun _ _ v => plot_fun fun _ s a b =>
    plot_fun fun _ t h z => plot_fun fun P u l o => ?_
  have d := ((v.reindex s).reindex t).reindex u
  have c := (b.reindex t).reindex u
  have e := z.reindex u
  have f := (((legal_fabric.map d).app e).app c).app o
  have g (i : P) := @fabric_small r _ (a (t (u i))) (h (u i)) (l i)
  have p := tapePi r g f
  have w : Plot (fun i : P => fun j => (a (t (u i)) j).w) :=
    plot_fun fun _ k _ i => legal_w.map ((c.reindex k).app i)
  have ar := plot_proof (fun i : P => @Sig.arity _ r.K _ ((h (u i)).mono r.le))
  have m := (((legal_comb.map d).app c).app e).app o
  unfold stitched
  refine (plot_iff _).mpr ⟨((Knobs.Coherent.legal_pi.map d).app ar).app w,f,?_⟩
  refine ((((Knobs.Coherent.legal_tuple.map p).app d).app ar).app w).app ?_
  refine plot_fun fun _ k ix i => ?_
  have j := (c.reindex k).app i
  have y := tapePi r (fun q => (a (t (u (k q))) (ix q)).small) (legal_J.map j)
  exact ((((Knobs.Coherent.legal_comp.map (p.reindex k)).app y).app (legal_w.map j)).app
    (legal_plug.map j)).app ((m.reindex k).app i)
private theorem tapeL (r : Reel) (J : NSA.Obj.{0}) :
    Legal (fun _ : J => r.tape.wire) := legal_fun fun _ _ _ => (legal_auto _).plot
private theorem combL (ha:Legal a) (i:I) :
    Legal (fun j => Knobs.eval (fun _ : fabric a ha => r.tape.wire) (locate a ha i j)) := by
  have l := ((((legal_locate.app (legal_auto I)).app ha).app (legal_auto
    (inferInstance : r.L.Small I))).app (legal_auto ha)).app (legal_auto i)
  have e := ((Knobs.Coherent.legal_eval.app (legal_auto (fabric a ha))).app
    (legal_auto (r.K.arity (I:=fabric a ha)))).app (tapeL r _)
  exact legal_fun fun _ _ h => e.map (l.map h)
set_option maxHeartbeats 1500000 in
theorem stitched_edge (ha: Legal a) (Z) :
    (stitched a ha).edge Z=Zone.pi (fun i => (a i).edge Z) := by
  letI := Scale.Small.testable r.L I
  have w : Legal (fun i => (a i).w) := legal_fun fun _ _ h => legal_w.map (ha.map h)
  have ez : Legal (fun i => (a i).edge Z) :=
    legal_fun fun _ _ h => (legal_edge.map (ha.map h)).app (legal_auto Z).plot
  have f : Legal (fun i => (a i).plug.comp (comb a ha i)) := by
    have m := (((legal_comb.app (legal_auto I)).app ha).app
      (legal_auto (inferInstance : r.L.Small I))).app (legal_auto ha)
    refine legal_fun fun _ ix i => ?_
    have j := ha.map i
    have y := tapePi r (fun q => (a (ix q)).small) (legal_J.map j)
    exact ((((Knobs.Coherent.legal_comp.map (legal_auto
      (Knobs.pi (fun _ : fabric a ha => r.tape.wire))).plot).app y).app
      (legal_w.map j)).app (legal_plug.map j)).app (m.map i)
  have zL (J : NSA.Obj.{0}) : Legal (fun _ : J => Z) :=
    legal_fun fun _ _ _ => (legal_auto _).plot
  dsimp only [edge,stitched]
  apply Zone.ext; intro y
  unfold edge at ez
  rw [Zone.mem_image,Zone.mem_pi w ez]
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    rw [Pin.eval_act_tuple w f,HX.act_comp,Zone.mem_image]
    refine ⟨_,?_,rfl⟩
    rw [Zone.mem_pi (tapeL r _) (zL _)]
    intro j
    rw [comb,Pin.eval_act_tuple (tapeL r _) (combL a ha i),Pin.act_eval]
    exact Zone.eval_mem hx _
  · intro h
    obtain ⟨x,hx,b⟩ := Zone.lift_image (fun i => Zone.pi (fun _ => Z))
      (fun i => (a i).plug) y.eval h
      (legal_fun fun _ ix i => tapePi r (fun q => (a (ix q)).small) (legal_J.map (ha.map i))) w
      (by
        refine legal_fun fun _ ix i => ?_
        exact (((Zone.legal_pi.map (legal_J.map (ha.map i))).app
          (plot_proof fun q => (a (ix q)).small.mono r.le)).app (tapeP r)).app
          (plot_fun fun _ _ _ _ => (legal_auto Z).plot))
      (legal_fun fun _ _ h => legal_plug.map (ha.map h))
      ((((Pin.legal_eval.app (legal_auto I)).app (legal_auto (r.K.arity (I:=I)))).app w).app
        (legal_auto y))
    let read i j:= (x i).eval (icast _ _ (strips_eq a ha i) j)
    let z (p: fabric a ha) := read (ISigma.fst p) (ISigma.snd p)
    have hz: Legal z:= by
      refine legal_fun fun P p hp => ?_
      have u : Plot (fun i => ISigma.fst (p i)) := by
        unfold ISigma.fst
        exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
          (plot_push _ _ (legal_auto empty P) (legal_auto I P)) (legal_auto (strips a) P)) hp)
      have v : Plot (fun i => ISigma.snd (p i)) := by
        unfold ISigma.snd
        exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
          (plot_push _ _ (legal_auto empty P) (legal_auto I P)) (legal_auto (strips a) P)) hp)
      have j := legal_J.map (ha.map u)
      have ar := plot_proof (fun i => r.K.arity (I:=(a (ISigma.fst (p i))).J))
      exact ((((Pin.legal_eval.map j).app ar).app (tapeP r)).app (hx.map u)).app
        (cast_plot (fun i => strips_eq a ha (ISigma.fst (p i))) v)
    refine ⟨Pin.pi z,?_,?_⟩
    · rw [Zone.mem_pi (tapeL r _) (zL _)]
      intro k
      rw [Pin.eval_pi _ (tapeL r _) hz]
      exact Zone.eval_mem (b (ISigma.fst k)).1 _
    · refine Pin.pi_ext ?_ w
      intro i
      rw [Pin.eval_act_tuple w f,HX.act_comp,← (b i).2]
      congr 1
      refine Pin.pi_ext ?_ (tapeL r _)
      intro j
      rw [comb,Pin.eval_act_tuple (tapeL r _) (combL a ha i),Pin.act_eval,Pin.eval_pi _ (tapeL r _) hz]
      unfold z locate
      rw [ISigma.apply_mk read]
      exact congrArg (x i).eval (icast_back (strips_eq a ha i).symm _)
end Valid
open Classical in
def draft: Cable r :=
  if h: r.L.Small I ∧ Legal a then
    letI:= h.1
    stitched a h.2
  else ⟨Knobs.pi (fun i => (a i).w),fixed Unit,0⟩
theorem draft_w: (draft a).w=Knobs.pi (fun i => (a i).w) := by
  unfold draft; split <;> rfl
def pi: Cable r :=
  (draft a).force _ (draft_w a)
theorem pi_eq [r.L.Small I] (ha: Legal a) :
    pi a=stitched a ha:= by
  rw [pi,force_eq,draft,dite_eq_left ⟨inferInstance,ha⟩]
set_option maxHeartbeats 650000 in
theorem legal_pi: Legal (fun I [r.L.Small I] => @pi r I) := by
  refine legal_fun fun _ I v => plot_fun fun _ s h z => plot_fun fun _ t a c => ?_
  letI : ∀ i, r.L.Small (I (s (t i))) := fun i => h (t i)
  simp only [pi_eq _ (c.legal _)]
  exact (((legal_stitched.map ((v.reindex s).reindex t)).app c).app
    (z.reindex t)).app (plot_proof fun i => c.legal i)
theorem edge_congr (x y: Cable r) (e: x=y) (Z) :
    HEq (x.edge Z) (y.edge Z) := by cases e; rfl
theorem pi_edge [r.L.Small I] (ha: Legal a) (Z) :
    (pi a).edge Z=Zone.pi (fun i => (a i).edge Z) :=
  (eq_of_heq (edge_congr _ _ (pi_eq a ha) Z)).trans (stitched_edge a ha Z)
end Cable
end OAI.NumberTheory.EllipticRank.Low
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.HW.Lap
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW
open Window MeasureTheory Set Filter
open scoped Topology
def test (f: ℝ → ℝ) (s: ℂ) (x: ℝ) : ℂ:= Complex.exp (-s*x)*f x
def xlap (f: ℝ → ℝ) (s: ℂ) : ℂ:= ∫ x in Ioi (0: ℝ),test f s x
lemma xlap_real (f: ℝ → ℝ) (s: ℝ) : xlap f s=lap f s:= by
  unfold xlap test lap
  rw [← integral_complex_ofReal]
  simp
lemma test_cont {f: ℝ → ℝ} (hf: Continuous f) (s: ℂ) : Continuous (test f s) := by
  unfold test; fun_prop
lemma test_norm (f: ℝ → ℝ) (s: ℂ) (x: ℝ) :
    ‖test f s x‖ = Real.exp (-s.re*x) * |f x| := by simp [test,Complex.norm_exp]
variable {f: ℝ → ℝ} {s: ℂ}
lemma sub_exp (hg: polyBound f) {a: ℝ} (ha: 0<a) :
    ∃ B,0<B ∧ ∀ x,0≤x → |f x| ≤ B*Real.exp (a*x) := by
  obtain ⟨C,n,hC,h⟩ := hg
  refine ⟨C*(n.factorial / a^n*Real.exp a),by positivity,fun x hx => (h x hx).trans ?_⟩
  rw [mul_assoc,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,← mul_pow,
    ← div_le_iff₀' (by positivity),show a+a*x=a*(1+x) by ring]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _
lemma test_integrable (hf: Continuous f) (hg: polyBound f) (hs: 0<s.re) :
    IntegrableOn (test f s) (Ioi (0: ℝ)) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hs
  obtain ⟨B,-,hB⟩ := sub_exp hg ha
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr ha') 0).const_mul B).mono'
    (test_cont hf s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [test_norm,show (a-s.re)*x = -s.re*x+a*x by ring,Real.exp_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hB x (le_of_lt hx)) (Real.exp_pos _).le
lemma xlap_diff (hf: Continuous f) (hg: polyBound f) (hs: 0<s.re) :
    DifferentiableAt ℂ (xlap f) s:= by
  obtain ⟨a,ha,ha'⟩ := exists_between hs
  let g:= fun x => -x*f x
  have hc: Continuous g:= continuous_id.neg.mul hf
  have hpg: polyBound g:= by
    obtain ⟨C,n,hC,h⟩ := hg
    refine ⟨C,n+1,hC,fun x hx => ?_⟩
    rw [pow_succ,← mul_assoc,mul_comm (C*_)]
    rw [show g x = -x*f x from rfl,abs_mul,abs_neg,abs_of_nonneg hx]
    exact mul_le_mul (by linarith) (h x hx) (abs_nonneg _) (by positivity)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:= test f) ((DirSeries.half_open a).mem_nhds ha')
    (.of_forall fun _ => (test_cont hf _).aestronglyMeasurable)
    (test_integrable hf hg hs) (F' := test g) (test_cont hc _).aestronglyMeasurable ?_
    (test_integrable hc hpg (s:= (a: ℂ)) ha).norm ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    rw [test_norm,test_norm,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hz)) (le_of_lt hx))) (abs_nonneg _)
  · refine .of_forall fun x z _ => ?_
    unfold test
    refine (((hasDerivAt_id' z).neg.mul_const _).cexp.mul_const _).congr_deriv ?_
    simp [g]; ring
def boxR (a: ℝ) : ℝ:= ∫ x in (0: ℝ)..width,Real.exp (a*x)
def boxC (s: ℂ) : ℂ:= ∫ x in (0: ℝ)..width,Complex.exp (s*x)
def momentR (a: ℝ) := boxR a*boxR (-a)
def moment (s: ℂ) := boxC s*boxC (-s)
lemma tentMoment_eq: tentMoment=momentR (1/2) := by
  simp [tentMoment,momentR,boxR,intervalIntegral.integral_of_le width_pos.le,
    div_eq_mul_inv,mul_comm]
lemma moment_real (a: ℝ) : moment a=momentR a:= by
  unfold moment momentR boxC boxR
  rw [Complex.ofReal_mul,← intervalIntegral.integral_ofReal,← intervalIntegral.integral_ofReal]
  simp
lemma momentR_zero: momentR 0=width^2:= by simp [momentR,boxR,sq]
lemma momentR_cont: Continuous momentR:= by
  have: Continuous boxR :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  exact this.mul (this.comp continuous_id.neg)
lemma moment_cont: Continuous moment:= by
  have: Continuous boxC :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  exact this.mul (this.comp continuous_id.neg)
lemma boxC_eq (hs: s ≠ 0) : boxC s=(Complex.exp (s*width) - 1) / s:= by
  simp [boxC,integral_exp_mul_complex hs]
lemma boxC_regular (hs: s.re ≠ 0) : boxC s ≠ 0 ∧ DifferentiableAt ℂ boxC s:= by
  have hne: s ≠ 0:= by contrapose! hs; simp [hs]
  constructor
  · rw [boxC_eq hne]
    refine div_ne_zero (sub_ne_zero.mpr (fun e => ?_)) hne
    have h:= congrArg norm e
    simp [Complex.norm_exp,Real.exp_eq_one_iff,hs,width_pos.ne'] at h
  · have he: boxC =ᶠ[𝓝 s] fun z => (Complex.exp (z*width) - 1) / z :=
      (eventually_ne_nhds hne).mono fun z => boxC_eq
    exact (show DifferentiableAt ℂ (fun z => (Complex.exp (z*width) - 1) / z) s by fun_prop)
      |>.congr_of_eventuallyEq he
lemma moment_regular (hs: 0<s.re) : moment s ≠ 0 ∧ DifferentiableAt ℂ moment s :=
  let h:= boxC_regular hs.ne'
  let h' := boxC_regular (s:= -s) (by simp [hs.ne'])
  ⟨mul_ne_zero h.1 h'.1,h.2.mul (h'.2.comp s differentiableAt_id.neg)⟩
def slice {E: Type*} [Zero E] (x y: ℝ) (c: E) (u: ℝ) : E :=
  if x+u - width<y ∧ y≤x+u then c else 0
section
variable {E: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y: ℝ) (c: E)
omit [NormedSpace ℝ E] in
lemma slice_eq: slice x y c=(Ico (y-x) (y-x+width)).indicator (fun _ => c) := by
  ext u
  unfold slice indicator
  split_ifs with h k k
  · rfl
  · exact (k (show u ∈ Ico (y-x) (y-x+width) from ⟨by linarith [h.2],by linarith [h.1]⟩)).elim
  · exact (h ⟨by linarith [k.2],by linarith [k.1]⟩).elim
  · rfl
omit [NormedSpace ℝ E] in
lemma slice_integrable: IntegrableOn (slice x y c) (Ico 0 width) := by
  rw [slice_eq]
  exact (integrable_const _).indicator measurableSet_Ico
lemma slice_integral [CompleteSpace E] :
    ∫ u in Ico 0 width,slice x y c u=tent (x-y) • c:= by
  rw [slice_eq,setIntegral_indicator measurableSet_Ico,Ico_inter_Ico,setIntegral_const,
    Real.volume_real_Ico]
  congr 1
  unfold tent
  rcases le_total x y with h|h
  · rw [max_eq_right (by linarith: 0≤y-x),min_eq_left (by linarith: width≤y-x+width),
      abs_of_nonpos (by linarith: x-y≤0)]
    ring_nf
  · rw [max_eq_left (by linarith: y-x≤0),min_eq_right (by linarith: y-x+width≤width),
      abs_of_nonneg (by linarith: 0≤x-y)]
    ring_nf
end
private theorem int_slice {y u: ℝ} (hy: width<y) (hu: u ∈ Ico 0 width) :
    ∫ x in Ioi (0:ℝ),slice x y (Complex.exp (-s*x)) u =
      Complex.exp (-s*y)*boxC (-s)*Complex.exp (s*u) := by
  have e (x: ℝ) : slice x y (Complex.exp (-s*x)) u =
      (Ico (y-u) (y-u+width)).indicator (fun z: ℝ => Complex.exp (-s*z)) x:= by
    have: slice x y (Complex.exp (-s*x)) u=slice u y (Complex.exp (-s*x)) x:= by
      simp [slice,add_comm]
    rw [this,slice_eq]
    rfl
  have hsub: Ico (y-u) (y-u+width) ⊆ Ioi 0:= fun x hx =>
    show 0<x by linarith [hx.1,hu.2]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right hsub,
    integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right width_pos.le)]
  nth_rw 1 [← zero_add (y-u)]
  rw [add_comm (y-u) width,← intervalIntegral.integral_comp_add_right,boxC,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma tent_lap (hs: 0<s.re) {y: ℝ} (hy: width<y) :
    xlap (fun x => tent (x-y)) s=Complex.exp (-s*y)*moment s:= by
  have e (x: ℝ) : test (fun x => tent (x-y)) s x =
      ∫ u in Ico 0 width,slice x y (Complex.exp (-s*x)) u:= by
    rw [slice_integral,Complex.real_smul,test,mul_comm]
  unfold xlap
  simp_rw [e]
  rw [integral_integral_swap]
  · rw [setIntegral_congr_fun measurableSet_Ico (fun u hu => int_slice hy hu),
      integral_const_mul,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le width_pos.le]
    change Complex.exp _*boxC (-s)*boxC s=_
    unfold moment
    ring
  · have hi:= integrableOn_exp_mul_complex_Ioi (a:= -s) (by simp [hs]) 0
    rw [show Function.uncurry (fun x => slice x y (Complex.exp (-s*x))) =
      ({p: ℝ × ℝ | p.1+p.2-width<y ∧ y≤p.1+p.2}.indicator
        (fun p => Complex.exp (-s*p.1))) by ext p; simp [Function.uncurry,slice,indicator]]
    apply (hi.comp_fst _).indicator
    rw [Set.ofPred_and]
    exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))
lemma tent_test_int (hs: 0<s.re) (y: ℝ) :
    IntegrableOn (test (fun x => tent (x-y)) s) (Ioi 0) :=
  test_integrable (by unfold tent; fun_prop)
    ⟨width,0,width_pos,fun x _ => by simp [abs_of_nonneg (tent_nonneg _),tent_le]⟩ hs
lemma tent_test_norm (hs: 0<s.re) {y: ℝ} (hy: width<y) :
    (∫ x in Ioi 0,‖test (fun x => tent (x-y)) s x‖)=Real.exp (-s.re*y)*momentR s.re:= by
  simp_rw [test_norm,abs_of_nonneg (tent_nonneg _)]
  have h:= tent_lap (s:= (s.re:ℂ)) hs hy
  rw [xlap_real,moment_real] at h
  apply Complex.ofReal_injective
  push_cast
  exact h
end OAI.NumberTheory.RankCircuits.HW
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW
open Filter
open scoped Topology
variable {E: WeierstrassCurve ℚ} {L L' Λ: ℂ → ℂ}
structure Continued (E: WeierstrassCurve ℚ) (L: ℂ → ℂ) : Prop where
  euler: Euler E L
  diff: ∀ {s: ℂ},1<s.re → DifferentiableAt ℂ L s
def Estimate (L: ℂ → ℂ) (r: ℕ) : Prop :=
  ∀ c: ℝ,c<r → ∀ᶠ x: ℝ in 𝓝[>] 0,c<x*(logDeriv L (1+x)).re
theorem IsLFunction.continued (h: IsLFunction E L) : Continued E L :=
  ⟨h.2,fun _ => h.1 _⟩
private theorem logDeriv_congr {z: ℂ} (h: L =ᶠ[𝓝 z] L') : logDeriv L z=logDeriv L' z:= by
  simp [logDeriv,h.deriv_eq,h.self_of_nhds]
theorem halfOpen (c: ℝ) : IsOpen {s: ℂ | c<s.re} :=
  isOpen_lt continuous_const Complex.continuous_re
theorem halfConvex (c: ℝ) : Convex ℝ {s: ℂ | c<s.re} :=
  convex_halfSpace_gt Complex.reCLM.isLinear c
theorem Continued.analytic (h: Continued E L) : AnalyticOnNhd ℂ L {s | 1<s.re} :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (h.diff hs).differentiableWithinAt) (halfOpen _)
theorem Euler.eq_near (h: Euler E L) (h' : Euler E L') : L =ᶠ[𝓝 2] L' := by
  filter_upwards [(halfOpen (3 / 2)).mem_nhds (by norm_num)] with z hz using
    (h z hz).unique (h' z hz)
theorem Continued.eq (h: Continued E L) (h' : Continued E L') {s: ℂ} (hs: 1<s.re) :
    L s=L' s :=
  h.analytic.eqOn_of_preconnected_of_eventuallyEq h'.analytic (halfConvex _).isPreconnected
    (by norm_num) (h.euler.eq_near h'.euler) hs
theorem IsLFunction.unique (h: IsLFunction E L) (h' : IsLFunction E L') : L=L' :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h.1.analyticAt z) (fun z _ => h'.1.analyticAt z)
    (h.2.eq_near h'.2)
theorem Estimate.transfer {r} (h: Estimate L r) (h₁: Continued E L) (h₂: Continued E L') :
    Estimate L' r:= by
  intro c hc
  filter_upwards [h c hc,self_mem_nhdsWithin] with x hx hpos
  have hr: 1<(1+(x: ℂ)).re:= by simpa using (show 0<x from hpos)
  rwa [logDeriv_congr (show L' =ᶠ[𝓝 (1+(x:ℂ))] L from
    ((halfOpen 1).eventually_mem hr).mono fun y hy => h₂.eq h₁ hy)]
theorem estimate_iff {r a: ℕ} (h: IsLFunction E L) (ha: analyticOrderAt L 1=a) :
    Estimate L r ↔ r≤a:= by
  obtain ⟨g,hg,hne,he⟩ := (h.1.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
  have ht: Tendsto (fun x: ℝ => 1+(x: ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((show ContinuousAt (fun x: ℝ => 1+(x: ℂ)) 0 by fun_prop).tendsto)
  have ht' : Tendsto (fun x: ℝ => (a: ℂ)+x*logDeriv g (1+x)) (𝓝[>] 0) (𝓝 (a: ℂ)) := by
    simpa [logDeriv] using tendsto_const_nhds (x:= (a:ℂ)) |>.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 0)).mul
       ((hg.deriv.div hg hne).continuousAt.tendsto.comp ht))
  have hmain: Tendsto (fun x: ℝ => (x: ℂ)*logDeriv L (1+x)) (𝓝[>] 0) (𝓝 (a: ℂ)) := by
    refine ht'.congr' ?_
    filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_eventually_nhds.mpr he),
      ht.eventually hg.eventually_analyticAt,ht.eventually (hg.continuousAt.eventually_ne hne)]
      with x hx e d n
    have hx0: (x:ℂ) ≠ 0:= by exact_mod_cast (show 0<x from hx).ne'
    have hpow: ((1+(x:ℂ))-1) ^ a ≠ 0:= by simpa using pow_ne_zero a hx0
    simp only [smul_eq_mul] at e
    rw [logDeriv_congr e,logDeriv_fun_mul (f:= fun z: ℂ => (z-1)^a) _ hpow n (by fun_prop) d.differentiableAt,
      logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv]
    field_simp
  have hr: Tendsto (fun x: ℝ => x*(logDeriv L (1+x)).re) (𝓝[>] 0) (𝓝 (a: ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hmain
  constructor
  · intro hL
    have: (r: ℝ)≤a:= le_of_forall_lt_imp_le_of_dense
      (fun c hc => ge_of_tendsto hr (hL c hc |>.mono fun _ hx => hx.le))
    exact_mod_cast this
  · intro hra c hc
    exact hr.eventually (lt_mem_nhds (hc.trans_le (by exact_mod_cast hra)))
theorem radial_iff_separate: Radial E ↔
    ∀ r: ℕ,(r: Cardinal)≤pointRank E →
      ∃ L,Continued E L ∧ (∀ s: ℂ,1<s.re → L s ≠ 0) ∧ Estimate L r:= by
  constructor
  · rintro ⟨L,hL,h,he⟩ r hr
    refine ⟨L,⟨hL,fun hs => (h _ hs).1⟩,fun s hs => (h s hs).2,?_⟩
    simpa [Estimate,logDeriv] using he r hr
  · intro h
    obtain ⟨L,hL,hn,-⟩ := h 0 (by simp)
    refine ⟨L,hL.euler,fun s hs => ⟨hL.diff hs,hn s hs⟩,fun r hr => ?_⟩
    obtain ⟨L',hL',-,he⟩ := h r hr
    simpa [Estimate,logDeriv] using he.transfer hL' hL
theorem Radial.nonzero (h: Radial E) (hL: Continued E L) {s: ℂ} (hs: 1<s.re) :
    L s ≠ 0:= by
  obtain ⟨L',hL',hn,-⟩ := radial_iff_separate.mp h 0 (by simp)
  rw [hL.eq hL' hs]
  exact hn s hs
theorem Radial.rankBound (h: Radial E) : RankBound E:= by
  intro L hL
  have htop: analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    have e: L=fun _ => 0:= AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hL.1.analyticAt z)
      (fun _ _ => analyticAt_const) (analyticOrderAt_eq_top.mp ht)
    exact h.nonzero hL.continued (s:= 2) (by norm_num) (by rw [e])
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp htop
  refine ⟨a,ha.symm,?_⟩
  by_contra! hlt
  obtain ⟨L',hL',-,he⟩ := radial_iff_separate.mp h (a+1) (by
    simpa [Cardinal.succ_natCast] using Order.succ_le_of_lt hlt)
  exact (Nat.not_succ_le_self _) ((estimate_iff hL ha.symm).mp (he.transfer hL' hL.continued))
theorem IsCompletion.zero_iff (h: IsCompletion E L Λ) {s: ℂ} (hs: 0<s.re) :
    Λ s=0 ↔ L s=0:= by
  obtain ⟨N,hN,e⟩ := h.2.2.1
  rw [e s hs,mul_eq_zero,or_iff_right]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero_of_re_pos hs)
theorem Radial.ellipticRH (h: Radial E) : EllipticRH E:= by
  intro L Λ hcomp s hs
  have hnot {z: ℂ} (hz: 1<z.re) : Λ z ≠ 0:= fun he =>
    h.nonzero hcomp.1.continued hz ((hcomp.zero_iff (by linarith)).mp he)
  rcases lt_trichotomy s.re 1 with hlt|he|hgt
  · obtain ⟨w,-,e⟩ := hcomp.2.2.2
    exact False.elim (hnot (z:= 2-s) (by simp; linarith) (by rw [e,hs,mul_zero]))
  · exact he
  · exact (hnot hgt hs).elim
theorem IsCompletion.radial_iff (h: IsCompletion E L Λ) :
    Radial E ↔
      (∃ a: ℕ,analyticOrderAt L 1=a ∧ pointRank E≤a) ∧
      ∀ s: ℂ,Λ s=0 → s.re=1:= by
  refine ⟨fun hr => ⟨hr.rankBound L h.1,hr.ellipticRH L Λ h⟩,?_⟩
  rintro ⟨⟨a,ha,hle⟩,hz⟩
  rw [radial_iff_separate]
  intro r hr
  refine ⟨L,h.1.continued,fun s hs he =>
    hs.ne' (hz s ((h.zero_iff (by linarith)).mpr he)),(estimate_iff h.1 ha).mpr ?_⟩
  exact_mod_cast hr.trans hle
end OAI.NumberTheory.RankCircuits.HW
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction
noncomputable section
namespace OAI_S2Pin.NumberTheory.RankCircuits.HW.VC
open OAI.NumberTheory.RankCircuits.HW.VC (good_of_iso bij_point)
open WeierstrassCurve
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable {R: Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K: Type*} [Field K] [Algebra R K] [IsFractionRing R K]
lemma iso_lift (h₂: IsUnit (2: R)) (h₃: IsUnit (3: R))
    (V W: WeierstrassCurve R) [V.IsElliptic] [W.IsElliptic] (c: VariableChange K)
    (h: c • V.map (algebraMap R K)=W.map (algebraMap R K)) : ∃ C: VariableChange R,C • V=W:= by
  have hval (v: IsDedekindDomain.HeightOneSpectrum R) : valuation K v c.u=1:= by
    have hunit (U: WeierstrassCurve R) [U.IsElliptic] :
        valuation K v (U.map (algebraMap R K)).Δ=1:= by
      rw [map_Δ,valuation_eq_one_iff_notMem]
      exact fun he => v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem he U.isUnit_Δ)
    have hw:= hunit W
    rw [← h,variableChange_Δ,Units.val_inv_eq_inv_val,map_mul,hunit,mul_one,
      map_pow,map_inv₀,pow_eq_one_iff_of_nonneg zero_le (by decide),inv_eq_one] at hw
    exact hw
  obtain ⟨u₀,hu₀⟩ := mem_integers_of_valuation_le_one K _ (fun v => (hval v).le)
  have hu: IsUnit u₀:= IsLocalRing.notMem_maximalIdeal.mp
    ((valuation_eq_one_iff_notMem (maximalIdeal R)).mp (hu₀.symm ▸ hval _))
  let u:= hu.unit
  have eu: (algebraMap R K) u=c.u:= hu₀
  have dv {x: R} (hx: IsUnit x) (y: R) {z: K} (e: (algebraMap R K) x*z=(algebraMap R K) y) :
      ∃ t: R,(algebraMap R K) t=z:= by
    refine ⟨↑hx.unit⁻¹*y,?_⟩
    rw [map_mul,← e,← mul_assoc,← map_mul,hx.val_inv_mul,map_one,one_mul]
  obtain ⟨s,es⟩ := dv h₂ (u*W.a₁ - V.a₁) (z:= c.s) (by
    simp only [map_ofNat,map_sub,map_mul,eu]
    rw [← map_a₁,← h,variableChange_a₁,Units.val_inv_eq_inv_val,map_a₁]
    field_simp
    ring)
  obtain ⟨r,er⟩ := dv h₃ (u^2*W.a₂ - V.a₂+s*V.a₁+s^2) (z:= c.r) (by
    simp only [map_ofNat,map_sub,map_add,map_mul,map_pow,eu,es]
    rw [← map_a₂,← h,variableChange_a₂,Units.val_inv_eq_inv_val,map_a₂,map_a₁]
    field_simp
    ring)
  obtain ⟨t,et⟩ := dv h₂ (u^3*W.a₃ - V.a₃ - r*V.a₁) (z:= c.t) (by
    simp only [map_ofNat,map_sub,map_mul,map_pow,eu,er]
    rw [← map_a₃,← h,variableChange_a₃,Units.val_inv_eq_inv_val,map_a₃,map_a₁]
    field_simp
    ring)
  let C: VariableChange R:= ⟨u,r,s,t⟩
  have e: C.map (algebraMap R K)=c:= by ext <;> assumption
  refine ⟨C,map_injective (IsFractionRing.injective R K) ?_⟩
  simp only [← map_variableChange,e,h]
theorem reduction_card (h₂: IsUnit (2: R)) (h₃: IsUnit (3: R))
    (W: WeierstrassCurve R) [W.IsElliptic] (E: WeierstrassCurve K) (c: VariableChange K)
    (h: c • E=W.map (algebraMap R K)) :
    HasGoodReduction R (E.minimal R) ∧
      Nat.card ((E.minimal R).reduction R).toAffine.Point =
        Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point:= by
  let M:= E.minimal R
  let c' := c*(E.exists_isMinimal R).choose⁻¹
  have h' : c' • M=W.map (algebraMap R K) := by
    unfold c' M minimal
    rw [mul_smul,inv_smul_smul,h]
  have hg:= good_of_iso W _ c' h'
  let V:= M.integralModel R
  have eV: V.map (algebraMap R K)=M:= M.baseChange_integralModel_eq R
  have: V.IsElliptic:= by
    rw [isElliptic_iff,← IsLocalRing.notMem_maximalIdeal]
    exact (valuation_eq_one_iff_notMem (K:= K) (maximalIdeal R)).mp (by
      rw [← map_Δ,eV]; exact hg.goodReduction)
  obtain ⟨C,e⟩ := iso_lift h₂ h₃ V W c' (by rwa [eV])
  refine ⟨hg,?_⟩
  rw [← e,← map_variableChange]
  exact (Nat.card_congr (Equiv.ofBijective _ (bij_point (V.map _) _))).symm
end OAI_S2Pin.NumberTheory.RankCircuits.HW.VC
end
-- OAI.NumberTheory.RankCircuits.Assembly.Mixing
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open MeasureTheory Window CompactlySupported
structure Span (I: Type*) where
  eval: (I → ℝ) →ₗ[ℝ] ℝ
  pos (f) (C: ℝ) : (∀ i,0≤f i ∧ f i≤C) → 0≤eval f
namespace Span
variable {I: Type*} (M: Span I)
def mass:= M.eval (fun _ => 1)
lemma le (f g: I → ℝ) {C: ℝ} (h: ∀ i,f i≤g i ∧ g i - f i≤C) : M.eval f≤M.eval g:= by
  have a:= M.pos (g-f) C (fun i => ⟨sub_nonneg.mpr (h i).1,(h i).2⟩)
  rwa [map_sub,sub_nonneg] at a
lemma const (c: ℝ) : M.eval (fun _ => c)=c*M.mass:= by
  rw [mass,← smul_eq_mul,← map_smul]
  congr 1
  ext
  simp
lemma bound {f: I → ℝ} {c: ℝ} (h: ∀ i,|f i| ≤ c) :
    |M.eval f| ≤ c*M.mass:= by
  apply abs_le.mpr
  rw [← neg_mul,← M.const,← M.const]
  constructor
  · exact M.le _ _ (C:=2*c) fun i => by have:= abs_le.mp (h i); constructor <;> linarith
  · exact M.le _ _ (C:=2*c) fun i => by have:= abs_le.mp (h i); constructor <;> linarith
variable {E: Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ: I → Measure E) [∀ i,IsProbabilityMeasure (μ i)]
private def func: C_c(E,ℝ) →ₚ[ℝ] ℝ where
  toFun f:= M.eval fun i => ∫ z,f z ∂μ i
  map_add' f g:= by
    rw [← map_add]
    congr 1; ext i
    exact integral_add f.integrable g.integrable
  map_smul' c f:= by
    rw [RingHom.id_apply,← map_smul]
    congr 1; ext i
    exact integral_const_mul c f
  monotone' := by
    intro f g h
    refine M.le _ _ (C:=‖(g-f).toBoundedContinuousFunction‖) fun i =>
      ⟨integral_mono f.integrable g.integrable h,?_⟩
    rw [← integral_sub g.integrable f.integrable]
    apply le_of_abs_le
    exact abs_int_le (fun z => by simpa using (g-f).toBoundedContinuousFunction.norm_coe_le_norm z)
private def mix:= RealRMK.rieszMeasure (M.func μ)
private theorem finiteMix: IsFiniteMeasure (M.mix μ) := by
  constructor
  unfold mix
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=M.mass))
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hk => ?_
  obtain ⟨f,hf,-,hc,h⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty (by simp)
  apply (RealRMK.rieszMeasure_le_of_eq_one _ (f:=⟨f,hc⟩) (fun z => (h z).1) hk hf).trans
  apply ENNReal.ofReal_le_ofReal
  rw [← one_mul M.mass]
  apply le_of_abs_le
  exact M.bound (fun _ => abs_int_le (fun z => by
    simpa [abs_of_nonneg (h z).1] using (h z).2))
theorem mixture {K: ℝ} (hi: ∀ i,Integrable (‖·‖) (μ i))
    (hk: ∀ i,∫ z,‖z‖ ∂μ i≤K) :
    ∃ ν: Measure E,IsFiniteMeasure ν ∧
      ∀ (f: E → ℝ),Continuous f → ∀ {C: ℝ},(∀ z,|f z| ≤ C) →
        ∫ z,f z ∂ν=M.eval (fun i => ∫ z,f z ∂μ i) := by
  let:= M.finiteMix μ
  refine ⟨M.mix μ,inferInstance,?_⟩
  intro f hf C hc
  have hC: 0≤C:= (abs_nonneg _).trans (hc 0)
  let g (n: ℕ) : C_c(E,ℝ) :=
    ⟨⟨fun z => f z*max 0 (1 - ‖z‖/(n+1)),by fun_prop⟩,by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (n+1:ℝ))
      intro z (hz: f z*max 0 (1 - ‖z‖/(n+1)) ≠ 0)
      rw [Metric.mem_closedBall,dist_zero_right]
      by_contra! h
      have hcut: 1 - ‖z‖ / (n+1)≤0:= sub_nonpos.mpr ((one_le_div (by positivity: (0:ℝ)<n+1)).mpr h.le)
      rw [max_eq_left hcut,mul_zero] at hz
      contradiction⟩
  have zero (c: ℝ) : Tendsto (fun n: ℕ => c/(n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht: Tendsto (fun n => ∫ z,g n z ∂M.mix μ) atTop (𝓝 (∫ z,f z ∂M.mix μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun _ => (g _).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · refine fun n => Eventually.of_forall fun z => ?_
      change ‖f z*max 0 (1 - ‖z‖/(n+1))‖ ≤ _
      rw [norm_eq_abs]
      rw [abs_mul,abs_of_nonneg (le_max_left _ _: (0:ℝ) ≤ max 0 (1 - ‖z‖/(n+1)))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one (sub_le_self _ (by positivity)))).trans (hc z)
    · refine Eventually.of_forall fun z => ?_
      simpa using! ((tendsto_const_nhds (x:=(0:ℝ))).max
        ((zero ‖z‖).const_sub 1)).const_mul (f z)
  have ha:= (ht.sub_const (M.eval (fun i => ∫ z,f z ∂μ i))).abs
  have b:= ((zero C).mul_const K).mul_const M.mass
  rw [zero_mul,zero_mul] at b
  suffices h: (|(∫ z,f z ∂M.mix μ) - M.eval (fun i => ∫ z,f z ∂μ i)|)≤0 by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  refine le_of_tendsto_of_tendsto' ha b fun n => ?_
  rw [mix,RealRMK.integral_rieszMeasure]
  change |M.eval _ - M.eval _| ≤ _
  rw [← map_sub]
  refine M.bound fun i => ?_
  rw [Pi.sub_apply,← integral_sub (g n).integrable (intable_c hf.aestronglyMeasurable C hc)]
  apply abs_int_bound (fun z => C/(n+1)*‖z‖) ((hi i).const_mul _)
  · intro z
    change |f z*max 0 (1 - ‖z‖/(n+1)) - f z| ≤ _
    let u:= ‖z‖/((n:ℝ)+1)
    have hu: 0≤u:= by unfold u; positivity
    have ht: |max 0 (1-u) - 1| ≤ u:= by
      rw [abs_le]; constructor <;> linarith [le_max_right (0:ℝ) (1-u),max_le zero_le_one (sub_le_self 1 hu)]
    rw [← mul_sub_one,abs_mul]
    exact (mul_le_mul (hc z) ht (abs_nonneg _) hC).trans (by unfold u; exact le_of_eq (by ring))
  · rw [integral_const_mul]; gcongr; exact hk i
end Span
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Prism.Matrix
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Pas Matrix
def binCell (m: ℕ) (g: ℤ) : Matrix (Twin m) (Twin m) ℤ :=
  (binM (2*m) (twinZ (m:= m) g)).submatrix id (twinEquiv m)
def decoder (m k: ℕ) (g: ℤ) : Matrix (Fin (2*m)) (Twin m) ℤ :=
  Classical.epsilon fun B =>
    binM (2*m) (twinZ (m:= m) g)*B=denom k • 1 ∧ B*binM (2*m) (twinZ (m:= m) g)=denom k • 1
lemma decoder_spec {m k} {g: ℤ} (h: m≤g.natAbs ∧ g.natAbs+2*m≤k) :
    binM (2*m) (twinZ (m:= m) g)*decoder m k g=denom k • 1 ∧
      decoder m k g*binM (2*m) (twinZ (m:= m) g)=denom k • 1 :=
  Classical.epsilon_spec (twin_inverse (offsets g) (by simpa using h.1) (by simpa using h.2))
def decCell (m k: ℕ) (g: ℤ) : Matrix (Twin m) (Twin m) ℤ :=
  (decoder m k g).submatrix (twinEquiv m) id
lemma decCell_right {m k} {g: ℤ} (h: m≤g.natAbs ∧ g.natAbs+2*m≤k) :
    binCell m g*decCell m k g=denom k • 1:= by
  rw [binCell,decCell,submatrix_mul_equiv,submatrix_id_id,(decoder_spec h).1]
private lemma vary_scalar_one {S A: Type*} (p: Port S A) [DecidableEq S] [DecidableEq A]
    (c: ℤ) :
    p.vary (fun _ => c • (1: Matrix A A ℤ))=c • 1:= by
  ext s t
  by_cases h: p.Fiber s t
  · rw [p.vary_of_fiber _ h]
    simp only [Matrix.smul_apply,Matrix.one_apply,
      show p.get s=p.get t ↔ s=t from ⟨h.eq,by rintro rfl; rfl⟩]
  · rw [p.vary_of_not _ h]
    have: s ≠ t:= by rintro rfl; exact h (p.fiber_refl _)
    simp [Matrix.one_apply,this]
namespace Rail
variable {S: Type*} {m: ℕ} (R: Rail S m)
def encode: Matrix S S ℤ:= R.strip.vary (fun s => binCell m (R.gap s))
def decode (k: ℕ) : Matrix S S ℤ:= R.strip.vary (fun s => decCell m k (R.gap s))
lemma encode_eq {s t} (h: R.strip.Fiber s t) :
    R.encode s t=Ring.choose (R.node s) (R.index t) :=
  R.strip.vary_of_fiber _ h
lemma encode_fiber {s t} (h: R.encode s t ≠ 0) : R.strip.Fiber s t :=
  R.strip.fiber_of_vary_ne _ h
variable [Fintype S] [DecidableEq S]
lemma encode_decode {k} (hk: R.Fits k) : R.encode*R.decode k=denom k • 1:= by
  rw [encode,decode,← R.strip.vary_mul _ _ (R.stable.map _)]
  simp_rw [decCell_right (hk _)]
  exact vary_scalar_one ..
lemma decode_encode {k} (hk: R.Fits k) : R.decode k*R.encode=denom k • 1 :=
  reverse_scaled_inverse (Equiv.refl _) (denom_pos _).ne' (R.encode_decode hk)
end Rail
private def triangular {m k: ℕ} (g: ℤ) (r: Route) (U B: Matrix (Twin m) (Twin m) ℤ) : Prop :=
  (∀ i j,U i j ≠ 0 → twinEquiv m i≤r.pos j) ∧
  (∀ i j,(binCell m g*U) i j ≠ 0 → r.pos j≤r.pos i) ∧
  (binCell m g*U)*B=denom k • 1
private lemma triangular_exists (m k: ℕ) (g: ℤ) (r: Route)
    (h: m≤g.natAbs ∧ g.natAbs+2*m≤k) :
    ∃ U B,triangular (m:= m) (k:= k) g r U B:= by
  obtain ⟨D⟩ := twin_newton (m:= m) (k:= k) (offsets g)
    (by simpa using h.1) (by simpa using h.2) r.first r.rev
  have mul: binCell m g*D.U.submatrix (twinEquiv m) r.pos =
      D.N.submatrix id r.pos:= by
    rw [binCell,twinZ,submatrix_mul_equiv,D.factor]
  refine ⟨D.U.submatrix (twinEquiv m) r.pos,D.B.submatrix r.pos id,?_⟩
  unfold triangular
  rw [mul]
  refine ⟨?_,?_,?_⟩
  · intro i j
    contrapose!
    exact D.upper _ _
  · intro i j
    contrapose!
    intro hij
    simpa [Route.pos] using D.lower _ _ hij
  · rw [submatrix_mul_equiv,submatrix_id_id,D.right]
namespace Rail
variable {S: Type*} {m: ℕ} (R: Rail S m)
lemma factor [Fintype S] [DecidableEq S] {k} (hk: R.Fits k) {r} (hr: R.strip.Free r) :
    ∃ U N B: Matrix S S ℤ,
      R.encode*U=N ∧
      (∀ s t,U s t ≠ 0 → R.index s≤R.pos r t) ∧
      (∀ s t,N s t ≠ 0 → R.strip.Fiber s t ∧ R.pos r t≤R.pos r s) ∧
      N*B=denom k • 1:= by
  choose! U B h using triangular_exists m k
  refine ⟨R.strip.vary (fun s => U (R.gap s) (r s)),
    R.strip.vary (fun s => binCell m (R.gap s)*U (R.gap s) (r s)),
    R.strip.vary (fun s => B (R.gap s) (r s)),?_,?_,?_,?_⟩
  · rw [encode,← R.strip.vary_mul _ _ (R.stable.map₂ hr U)]
  · intro s t v
    have f:= R.strip.fiber_of_vary_ne _ v
    rw [R.strip.vary_of_fiber _ f] at v
    rw [pos,hr.fiber f]
    exact (h _ _ (hk s)).1 _ _ v
  · intro s t v
    have f:= R.strip.fiber_of_vary_ne _ v
    rw [R.strip.vary_of_fiber _ f] at v
    rw [pos,hr.fiber f]
    exact ⟨f,(h _ _ (hk s)).2.1 _ _ v⟩
  · rw [← R.strip.vary_mul _ _ (R.stable.map₂ hr B)]
    simp_rw [(h _ _ (hk _)).2.2]
    exact vary_scalar_one ..
lemma encode_bound {w: ℝ} (hw: 0≤w) (hgap: ∀ s,|(R.gap s: ℝ)| ≤ m*Real.exp w) (s t) :
    |(R.encode s t: ℝ)| ≤ Real.exp (2*m*(2+w)) := by
  by_cases h: R.encode s t=0
  · simpa [h] using (Real.exp_pos (2*m*(2+w))).le
  rw [R.encode_eq (R.encode_fiber h)]
  have n: |(R.node s: ℝ)| ≤ ↑(2*m)*Real.exp w:= by
    rw [R.node_eq]
    push_cast
    rw [two_mul,add_mul]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [abs_of_nonneg (by positivity)]
      apply le_trans (b:= (m: ℝ))
      · exact_mod_cast (R.page.get s).isLt.le
      · exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hw)
    · split
      · exact hgap s
      · rw [abs_zero]
        positivity
  simpa using abs_bin_le hw n (R.index t).isLt.le
end Rail
end OAI.NumberTheory.RankCircuits.Prism
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Prism.Teeth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
def Teeth (m r: ℕ) : Prop:= 0 < m ∧ r ∣ m
def toll (r j: ℕ) : ℝ:= (j+1/2) / r
def tooth (m r i: ℕ) : ℕ:= i / (m/r)
def center (m r i: ℕ) : ℝ:= toll r (tooth m r i)
def jitter {m: ℕ} (r: ℕ) (i: Fin m) : ℝ:= 2*center m r i - 1
namespace Teeth
variable {m r: ℕ}
lemma pos (h: Teeth m r) : 0<r:= Nat.pos_of_dvd_of_pos h.2 h.1
lemma step (h: Teeth m r) : 0 < m/r :=
  Nat.div_pos (Nat.le_of_dvd h.1 h.2) h.pos
lemma mult (h: Teeth m r) : r*(m/r)=m:= Nat.mul_div_cancel' h.2
lemma limit (h: Teeth m r) {i k: ℕ} (l: i<k*m) :
    tooth m r i<k*r:= by
  rw [tooth,Nat.div_lt_iff_lt_mul h.step,mul_assoc,h.mult]
  exact l
lemma tooth_lt (h: Teeth m r) {i} (l: i < m) : tooth m r i<r:= by
  simpa using h.limit (k:= 1) (by simpa using l)
lemma bounds (h: Teeth m r) (i: ℕ) :
    tooth m r i*(m/r) ≤ i ∧ i<(tooth m r i+1)*(m/r) :=
  ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul h.step).mp (Nat.lt_succ_self _)⟩
lemma tooth_flip (h: Teeth m r) {i j k} (p: i+j+1=k*m) :
    tooth m r i+tooth m r j+1=k*r:= by
  obtain ⟨a,b⟩ := h.bounds i
  obtain ⟨c,d⟩ := h.bounds j
  have left: tooth m r i+tooth m r j<k*r:= by
    rw [← Nat.mul_lt_mul_right h.step,mul_assoc k,h.mult,add_mul]
    omega
  have right: k*r<(tooth m r i+1)+(tooth m r j+1) := by
    rw [← Nat.mul_lt_mul_right h.step,mul_assoc k,h.mult,add_mul]
    omega
  omega
lemma tooth_add (h: Teeth m r) (i) : tooth m r (m+i)=r+tooth m r i:= by
  unfold tooth
  nth_rw 1 [← h.mult]
  rw [mul_comm r,Nat.mul_add_div h.step]
lemma center_flip (h: Teeth m r) {i j k} (p: i+j+1=k*m) :
    center m r i+center m r j=k:= by
  have q:= congrArg (fun t: ℕ => (t: ℝ)) (h.tooth_flip p)
  push_cast at q
  unfold center toll
  rw [← add_div,div_eq_iff (by exact_mod_cast h.pos.ne')]
  linarith
lemma center_add (h: Teeth m r) (i) : center m r (m+i)=1+center m r i:= by
  unfold center toll
  rw [h.tooth_add,Nat.cast_add,add_assoc,add_div,div_self (by exact_mod_cast h.pos.ne')]
lemma center_nonneg (m r i: ℕ) : 0≤center m r i:= by
  unfold center toll; positivity
lemma center_le (h: Teeth m r) {i k} (l: i<k*m) : center m r i≤k:= by
  have p: (tooth m r i: ℝ)+1≤(k:ℝ)*r:= by exact_mod_cast h.limit l
  rw [center,toll,div_le_iff₀ (by exact_mod_cast h.pos)]
  linarith
lemma center_mono (m r: ℕ) : Monotone (center m r) := by
  intro i j h
  have: i/(m/r)≤j/(m/r) := Nat.div_le_div_right h
  unfold center toll tooth
  exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast this) le_rfl) (by positivity)
lemma center_error (h: Teeth m r) (i) :
    |center m r i - i/m| ≤ 1/2 / r:= by
  have r0: 0<(r:ℝ) := by exact_mod_cast h.pos
  have s0: 0<((m/r: ℕ):ℝ) := by exact_mod_cast h.step
  rw [le_div_iff₀ r0,← abs_of_pos r0,← abs_mul,sub_mul,center,toll,
    div_mul_cancel₀ _ r0.ne',div_mul_eq_mul_div,← div_div_eq_mul_div,
    show (m:ℝ) / r=((m/r: ℕ):ℝ) by
      rw [div_eq_iff r0.ne',mul_comm]; exact_mod_cast h.mult.symm]
  have a: (tooth m r i: ℝ) ≤ i / ((m/r: ℕ):ℝ) := by
    rw [le_div_iff₀ s0]
    exact_mod_cast (h.bounds i).1
  have b: (i: ℝ) / ((m/r: ℕ):ℝ)≤(tooth m r i: ℝ)+1:= by
    rw [div_le_iff₀ s0]
    exact_mod_cast (h.bounds i).2.le
  rw [abs_le]
  constructor <;> linarith
lemma jitter_abs (h: Teeth m r) (i: Fin m) : |jitter r i| ≤ 1:= by
  have p:= h.center_le (i:= i) (k:= 1) (by simp)
  norm_num at p
  rw [jitter,abs_le]
  constructor <;> linarith [center_nonneg m r i]
lemma jitter_mono (m r: ℕ) : Monotone (jitter (m:= m) r) := by
  intro i j l
  unfold jitter
  linarith [center_mono m r (show i.val≤j.val from l)]
lemma jitter_rev (h: Teeth m r) (i: Fin m) : jitter r i.rev = - jitter r i:= by
  have e:= h.center_flip (i:= i.rev) (j:= i) (k:= 1) (by rw [Fin.val_rev]; omega)
  rw [Nat.cast_one] at e
  unfold jitter
  linarith
lemma jitter_sum (h: Teeth m r) : ∑ i: Fin m,jitter r i=0:= by
  have e:= Equiv.sum_comp (Fin.revPerm (n:= m)) (jitter r)
  change ∑ i: Fin m,jitter r i.rev=_ at e
  simp only [h.jitter_rev,Finset.sum_neg_distrib] at e
  linarith
end Teeth
def coarsen {n m: ℕ} (p: m ∣ n) : Fin n ≃ Fin m × Fin (n/m) :=
  (finCongr (Nat.mul_div_cancel' p).symm).trans finProdFinEquiv.symm
lemma coarsen_fst {n m: ℕ} (p: m ∣ n) (i: Fin n) :
    (coarsen p i).1.val=i.val / (n/m) := rfl
lemma flatten {n m} (p: m ∣ n) (i j) :
    ((coarsen p).symm (i,j)).val=j.val+(n/m)*i.val:= rfl
lemma Teeth.jitter_coarsen {n m r} (h: Teeth m r) (p: m ∣ n) (i: Fin n) :
    jitter r (coarsen p i).1=jitter r i:= by
  have e: n/m*(m/r)=n/r:= by
    rw [← Nat.mul_div_assoc _ h.2,Nat.div_mul_cancel p]
  unfold jitter center tooth
  rw [coarsen_fst,Nat.div_div_eq_div_mul,e]
private lemma moments (r: ℕ) (p: 0<r) :
    ∑ i: Fin r,jitter r i ^ 2=r*((1 - (1/(r:ℝ))^2) / 3) := by
  let F: ℕ → ℝ:= fun i => (2*i - r)^3 - 2*i
  have f (i: Fin r) : F (i+1) - F i=6*(r:ℝ)^2*(jitter r i)^2:= by
    have jr: (r:ℝ)*jitter r i=2*i.val+1-r:= by
      unfold jitter center toll tooth
      rw [Nat.div_self p,Nat.div_one,mul_sub,mul_one,mul_left_comm,
        mul_div_cancel₀ _ (by positivity: (r:ℝ) ≠ 0)]
      ring
    rw [mul_assoc,← mul_pow,jr]
    unfold F
    push_cast
    ring
  have e:= Finset.sum_range_sub F r
  rw [← Fin.sum_univ_eq_sum_range] at e
  simp_rw [f,← Finset.mul_sum] at e
  apply mul_left_cancel₀ (by positivity: 6*(r:ℝ)^2 ≠ 0)
  rw [e]
  unfold F
  push_cast
  field_simp
  ring
lemma Teeth.jitter_sq {m r} (h: Teeth m r) :
    ∑ i: Fin m,jitter r i ^ 2=m*((1 - (1/(r:ℝ))^2) / 3) := by
  have hr: Teeth r r:= ⟨h.pos,dvd_refl _⟩
  have e:= (coarsen h.2).sum_comp (fun x : Fin r × Fin (m/r) => jitter r x.1 ^ 2)
  simp_rw [hr.jitter_coarsen,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,moments r h.pos] at e
  rw [e,← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel h.2]
end OAI.NumberTheory.RankCircuits.Prism
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Sticky.Soft
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sticky
open Window Filter
open scoped Topology
def soft (t v: ℝ) := v - clip t v
lemma soft_neg (t v: ℝ) : soft t (-v) = -soft t v:= by unfold soft; rw [clip_neg]; ring
lemma soft_eq {t v} (ht: |v| ≤ t) : soft t v=0:= sub_eq_zero.mpr (clip_of_abs_le ht).symm
lemma soft_ge {t v} (ht: 0≤t) (hv: t≤v) : soft t v=v - t:= by
  unfold soft
  rw [clip_eq_min_max ht,min_eq_left (hv.trans (le_max_right _ _))]
lemma soft_nonneg {t v} (hv: 0≤v) : 0 ≤ soft t v:= by
  apply sub_nonneg.mpr
  exact (le_abs_self _).trans <| (clip_le _ _).trans (abs_of_nonneg hv).le
lemma abs_soft' {t} (ht: 0≤t) {v} (hv: 0≤v) :
    |soft t v| = max (|v|-t) 0:= by
  rw [abs_of_nonneg (soft_nonneg hv)]
  rcases le_total |v| t with h|h
  · rw [soft_eq h,max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rw [abs_of_nonneg hv] at h ⊢
    exact soft_ge ht h
lemma abs_soft {t} (ht: 0≤t) (v) : |soft t v| = max (|v|-t) 0:= by
  rcases le_total 0 v with h|h
  · exact abs_soft' ht h
  · simpa only [soft_neg,abs_neg] using abs_soft' ht (neg_nonneg.mpr h)
lemma abs_soft_mono {t t' v v'} (ht: 0≤t) (ht' : t≤t') (hv: |v'| ≤ |v|) :
    |soft t' v'| ≤ |soft t v| := by
  rw [abs_soft ht,abs_soft (ht.trans ht')]
  exact max_le_max (sub_le_sub hv ht') le_rfl
lemma soft_sub_left (t t' v: ℝ) : |soft t v - soft t' v| ≤ |t-t'| := by
  unfold soft
  rw [← abs_neg,show -(v-clip t v - (v-clip t' v))=clip t v - clip t' v by ring]
  exact clip_sub_left_le ..
lemma soft_sub (t v w: ℝ) : |soft t v - soft t w| ≤ 2*|v-w| := by
  rw [soft,soft,sub_sub_sub_comm,two_mul]
  exact (abs_sub ..).trans <| add_le_add le_rfl (clip_sub_le ..)
def aim (s t v: ℝ) : ℝ:= if t<v then 1 else if t < -v then -1 else s
lemma aim_sign {s} (hs: IsSign s) (t v) : IsSign (aim s t v) := by
  unfold aim
  split
  · left; rfl
  split
  · right; rfl
  · exact hs
lemma aim_eq (s) {t v} (hv: |v| ≤ t) : aim s t v=s:= by
  rw [aim,ite_eq_right (not_lt.mpr (abs_le.mp hv).2)]
  exact ite_eq_right (not_lt.mpr (neg_le.mpr (abs_le.mp hv).1))
lemma aim_v {t} (ht: 0≤t) {v} (hv: t < |v|) (s) : aim s t v*v = |v| := by
  rcases lt_abs.mp hv with h|h
  · rw [aim,ite_eq_left h,one_mul,abs_of_pos (ht.trans_lt h)]
  · rw [aim,ite_eq_right (by linarith),ite_eq_left h,neg_one_mul,abs_of_neg (by linarith)]
lemma aim_soft {t} (ht: 0≤t) {t'} (ht' : t≤t') (s v) :
    aim s t v*soft t' v = |soft t' v| := by
  rcases le_or_gt |v| t with h|h
  · rw [soft_eq (h.trans ht'),mul_zero,abs_zero]
  rcases lt_abs.mp h with u|u
  · rw [aim,ite_eq_left u,one_mul,abs_of_nonneg (soft_nonneg (ht.trans u.le))]
  · have q: 0 ≤ soft t' (-v) := soft_nonneg (ht.trans u.le)
    rw [soft_neg,neg_nonneg] at q
    rw [aim,ite_eq_right (by linarith),ite_eq_left u,neg_one_mul,abs_of_nonpos q]
lemma eventually_walk {f g: ℝ → ℝ} (hf: Continuous f) (hg: Continuous g)
    (h: f 0<g 0) : ∀ᶠ t in 𝓝[>] (0:ℝ),f t≤g t :=
  (Tendsto.eventually_lt (hf.continuousWithinAt) (hg.continuousWithinAt) h).mono fun _ => le_of_lt
lemma aim_slope {t} (ht: 0≤t) (v) {s} (hs: IsSign s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),h≤aim s t v*(soft t v+s*h) := by
  rcases le_or_gt |v| t with u|u
  · filter_upwards with h
    rw [aim_eq s u,soft_eq u,zero_add,← mul_assoc,← pow_two,hs.square,one_mul]
  · apply eventually_walk
    · fun_prop
    · fun_prop
    · rw [mul_zero,add_zero,aim_soft ht le_rfl,abs_soft ht]
      exact lt_max_of_lt_left (sub_pos.mpr u)
lemma aim_tick {t} (ht: 0≤t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),soft (t+h) v =
      soft t v - h*(aim 1 t v+aim (-1) t v)/2:= by
  rcases le_or_gt |v| t with u|u
  · filter_upwards [self_mem_nhdsWithin] with h (hp: 0<h)
    rw [aim_eq 1 u,aim_eq (-1) u,soft_eq u,soft_eq (u.trans (by linarith))]
    ring
  rcases lt_abs.mp u with w|w
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr w)] with h ⟨hp,tick⟩
    rw [aim,ite_eq_left w,aim,ite_eq_left w,soft_ge ht w.le,
      soft_ge (by linarith) (by linarith)]
    ring
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr w)] with h ⟨hp,tick⟩
    rw [aim,ite_eq_right (by linarith),ite_eq_left w,aim,ite_eq_right (by linarith),ite_eq_left w]
    have p:= soft_ge ht w.le
    have q: soft (t+h) (-v) = -v-(t+h) := soft_ge (by linarith) (by linarith)
    rw [soft_neg] at p q
    linarith
end OAI.NumberTheory.RankCircuits.Sticky
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Velocity.Flat
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
lemma ray_linear {f: ℝ → ℝ} (z: f 0=0)
    (conc: ∀ x y t,UnitSeg t → (1-t)*f x+t*f y≤f ((1-t)*x+t*y))
    (sync: ∀ x,0≤f x+f (-x)) (t: ℝ) :
    f t=t*f 1:= by
  have odd x: f (-x) = -f x:= by
    have h:= conc x (-x) (1/2) half
    rw [show (1-1/2)*x+1/2*(-x)=0 by ring,z] at h
    linarith only [h,sync x]
  have small {s} (hs: UnitSeg s) x: f (s*x)=s*f x:= by
    have k y: s*f y≤f (s*y) := by simpa [z] using conc 0 y s hs
    have h:= k (-x)
    rw [mul_neg s x,odd (s*x),odd] at h
    exact le_antisymm (by linarith only [h]) (k x)
  have pos s (hs: 0 ≤ s) : f s=s*f 1:= by
    rcases le_total s 1 with he|he
    · simpa using small ⟨hs,he⟩ 1
    · have p: 0<s:= lt_of_lt_of_le zero_lt_one he
      have h:= small (s:= s⁻¹) ⟨by positivity,inv_le_one_of_one_le₀ he⟩ s
      rw [inv_mul_cancel₀ p.ne'] at h
      rw [h,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  rcases le_total 0 t with ht|ht
  · exact pos t ht
  · have h:= pos (-t) (neg_nonneg.mpr ht)
    rwa [odd,neg_mul,neg_inj] at h
variable {P: Type*} [Lattice P] [Zero P] [Kit P] {V: Type} [AddCommGroup V]
structure Rigid (F: V → P) : Prop where
  base: F 0=0
  move (x y d: V) : D (F (x+d)) (F (y+d))=D (F x) (F y)
variable {F: V → P}
lemma Rigid.sync (h: Rigid F) (x y: V) :
    0≤pair (F x) (F y)+pair (F (-x)) (F y) := by
  have q:= D_quad (F x) (F y) (F 0) (F (x+y))
  have e:= h.move (-x) y x
  have e1:= h.move 0 y x
  have e2:= h.move (-x) 0 (x+y)
  rw [neg_add_cancel,add_comm y x] at e
  rw [zero_add,add_comm y x] at e1
  rw [← add_assoc,neg_add_cancel,zero_add,zero_add] at e2
  rw [e,e1,e2,h.base,D_sym 0] at q
  unfold pair
  linear_combination q/2
variable [Module ℝ V]
def Speed (F: V → P) (x: V) : Prop :=
  ∀ t: ℝ,D (F (t • x)) 0=t^2*D (F x) 0
structure Flat (F: V → P) : Prop extends Rigid F where
  speed (x: V) : Speed F x
lemma Rigid.runs (h: Rigid F) {x: V} (hx: Speed F x) :
    Runs (fun t => F (t • x)) (D (F x) 0) := by
  intro s t
  dsimp
  rw [← h.move _ _ (-(t • x)),add_neg_cancel,← sub_eq_add_neg,← sub_smul,h.base,hx]
lemma Rigid.pair_scale (h: Rigid F) {x: V} (hx: Speed F x) (s: ℝ) (y: V) :
    pair (F (s • x)) (F y)=s*pair (F x) (F y) := by
  conv => rhs; rw [← one_smul ℝ x]
  refine ray_linear (f:= fun t => pair (F (t • x)) (F y)) (by simp [h.base]) ?_ ?_ _
  · intro a b t ht
    unfold pair
    rw [hx a,hx b,hx]
    have q:= cat (F (a • x)) (F (b • x)) (F y) ht
    rw [(h.runs hx).seg_eq a b ht,h.runs hx a b] at q
    linear_combination q/2
  · intro t; simpa only [neg_smul] using h.sync (t • x) y
lemma Rigid.speed_add (h: Rigid F) {x y: V} (hx: Speed F x) (hy: Speed F y) :
    Speed F (x+y) := by
  have c (t: ℝ) :
      D (F (t • (x+y))) 0 =
      t^2*(D (F x) 0+D (F y) 0+2*pair (F y) (F x)) := by
    have p:= h.pair_scale hx t ((-t) • y)
    rw [pair_sym (F x),h.pair_scale hy] at p
    unfold pair at p ⊢
    have m:= h.move (t • x) ((-t) • y) (t • y)
    rw [← smul_add,neg_smul,neg_add_cancel,h.base] at m
    rw [hx,hy,neg_smul,← m] at p
    linear_combination -2*p
  have e:= c 1
  rw [one_smul,one_pow,one_mul] at e
  intro t; rw [c,e]
namespace Flat
lemma pair_smul (h: Flat F) (t: ℝ) (x z: V) :
    pair (F (t • x)) (F z)=t*pair (F x) (F z) :=
  h.toRigid.pair_scale (h.speed x) t z
lemma chord (h: Flat F) (x y z: V) (t: ℝ) :
    D (F ((1-t) • x+t • y)) (F z) =
      (1-t)*D (F x) (F z)+t*D (F y) (F z) - t*(1-t)*D (F x) (F y) := by
  rw [← h.move _ z (-x),← h.move x z (-x),← h.move y z (-x),← h.move x y (-x),add_neg_cancel,h.base,D_sym 0,D_sym 0,
    show (1-t) • x+t • y + -x=t • (y + -x) by module]
  have p:= h.pair_smul t (y + -x) (z + -x)
  unfold pair at p
  rw [h.speed] at p
  linear_combination -2*p
lemma pair_chord (h: Flat F) (x y z: V) (t: ℝ) :
    pair (F ((1-t) • x+t • y)) (F z) =
      (1-t)*pair (F x) (F z)+t*pair (F y) (F z) := by
  unfold pair
  have c:= h.chord x y 0 t
  rw [h.base] at c
  rw [c,h.chord x y z]
  ring
lemma seg_eq (h: Flat F) (x y: V) {t} (ht: UnitSeg t) :
    seg (F x) (F y) t=F ((1-t) • x+t • y) := by
  apply eq_of_D
  refine le_trans (cat _ _ _ ht) ?_
  rw [← h.chord,D_self]
lemma line (h: Flat F) (x v: V) :
    Runs (fun t => F (x+t • v)) (D (F v) 0) := by
  intro s t
  dsimp only
  rw [add_comm x,add_comm x,h.move]
  exact h.toRigid.runs (h.speed v) s t
end Flat
lemma Runs.flat {g: ℝ → P} {k} (h: Runs g k) (hg: g 0=0) :
    Flat g where
  base:= hg
  move:= by
    intro x y d
    rw [h,h x y]
    ring
  speed:= by
    intro x t
    rw [← hg,h,h x,smul_eq_mul]
    ring
lemma Flat.grid {G: V × ℝ → P} (h: Flat F)
    (base: ∀ x,G (x,0)=F x) {k}
    (vert: ∀ x,Runs (fun t => G (x,t)) k)
    (sync: ∀ x y,∃ M,∀ t,D (G (x,t)) (G (y,t))≤M) :
    Flat G:= by
  have v x s t: D (G (x,s)) (G (x,t))=(s-t)^2*k:= vert x s t
  have fixed x y t: D (G (x,t)) (G (y,t))=D (F x) (F y) := by
    rw [← base,← base]
    obtain ⟨_,he⟩ := sync x y
    exact (vert x).parallel (vert y) he t 0
  have horiz x d t: Runs (fun s => G (x+s • d,t)) (D (F d) 0) := by
    intro a b
    dsimp only
    rw [fixed]
    exact h.line x d a b
  have slide x y d t u :
      D (G (x+d,t)) (G (y+d,u))=D (G (x,t)) (G (y,u)) := by
    have hp:= (horiz x d t).parallel (horiz y d u)
      (M:= 2*(D (F x) (F y)+(t-u)^2*k))
      (fun s => by
        refine le_trans (D_triangle _ (G (y+s • d,t)) _) ?_
        rw [fixed,v,h.move]) 1 0
    simpa only [zero_smul,one_smul,add_zero] using hp
  have hr: Rigid G:= by
    refine ⟨(base 0).trans h.base,?_⟩
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨d,c⟩
    change D (G (x+d,a+c)) (G (y+d,b+c))=_
    rw [slide]
    obtain ⟨_,he⟩ := sync x y
    exact (vert x).parallel_shift (vert y) he a b c
  refine ⟨hr,?_⟩
  rintro ⟨x,t⟩
  rw [show (x,t)=(x,0)+(0,t) by simp]
  apply hr.speed_add
  · intro s
    rw [Prod.smul_mk,smul_zero,base,base,h.speed]
  · intro s
    rw [Prod.smul_mk,smul_zero,smul_eq_mul,← show G (0,0)=0 from hr.base,v,v]
    ring
lemma Flat.unit (h: Flat F) :
    Flat (fun p: V × ℝ => shift (F p.1) p.2) := by
  refine h.grid (fun _ => shift_zero _) (fun x => runs_shift (F x)) ?_
  intro x y
  refine ⟨D (F x) (F y),?_⟩
  exact fun t => by simp [D_shift₂]
def band (F: V → P) (v: V) (p: V × ℝ) : P :=
  fold p.2 (F (p.1+p.2 • v)) (F (p.1+(-p.2) • v))
omit [Zero P] [Kit P] in
lemma band_zero (F: V → P) (v x: V) : band F v (x,0)=F x:= by simp [band]
lemma Flat.band_flat (h: Flat F) (v: V) : Flat (band F v) := by
  refine h.grid (band_zero F v) (fun x => (h.line x v).folded) ?_
  intro x y
  exact ⟨D (F x) (F y)+D (F x) (F y),fun t =>
    le_trans (D_fold ..) (by rw [h.move,h.move])⟩
omit [Zero P] [Kit P] in
lemma band_join (F: V → P) (x y: V) (t: ℝ) :
    band F ((1/2: ℝ) • (x-y)) (t • ((1/2: ℝ) • (x+y),(1:ℝ))) =
      fold t (F (t • x)) (F (t • y)) := by
  simp only [band,Prod.smul_mk,smul_eq_mul,mul_one]
  congr 2 <;> module
end OAI.NumberTheory.RankCircuits.Velo
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Velocity.Tangent
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
open Arena Growth NSA St
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → PMuch
variable {g: Scale} {A: Arena g} {V: A.Obj}
structure Focus (V: A.Obj) where
  center: V.Pt
  mass: V.mass=1
namespace Focus
section
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y a b:K}
private lemma leG (p:0≤ x) (q:x≤ y):Grow 2 x y:=
 Grow.of_abs_le (by rw [abs_of_nonneg p];exact q.trans (le_abs_self _))
private lemma tinyTimes (h:Grow 2 x 1) (k:Much 2 y 1):Much 2 (x*y) 1:=by
 have e:=h.mul (Grow.refl y)
 rw [one_mul] at e
 exact e.trans_much k
private lemma tinySq (h:Much 2 x 1):Much 2 (x^2) 1:=by
 rw [sq];exact tinyTimes h.grow h
private lemma tinyRoot (m:Much 2 y 1) (h:x^2≤ y):Much 2 x 1:=by
 intro b
 have e:Grow 2 1 (x^2):=by simpa only [one_pow] using b.pow 2
 exact m (e.trans (leG (sq_nonneg _) h))
private lemma tinySort (h:Much 2 a 1) (k:Much 2 b 1) (q:x^2+y^2≤ a^2+b^2):
  Much 2 x 1∧Much 2 y 1:=
 let r:=(tinySq h).add (tinySq k)
 ⟨tinyRoot r ((le_add_of_nonneg_right (sq_nonneg _)).trans q),
  tinyRoot r ((le_add_of_nonneg_left (sq_nonneg _)).trans q)⟩
private lemma tinyZero : Much 2 (0:K) 1 := fun h => one_ne_zero h.eq_zero
private lemma tinyAbs (p:|x|≤y) (h:PMuch 2 y 1) : PMuch 2 x 1 :=
  (Grow.of_abs_le (p.trans (le_abs_self _))).trans_much h
private lemma tinyCongr (p:PMuch 2 (x-y) 1) : PMuch 2 x 1 ↔ PMuch 2 y 1 := by
  constructor
  · intro h
    have w : PMuch 2 (y-x+x) 1 := Much.add (AlmostEq.symm (x:=x) (y:=y) p) h
    rw [sub_add_cancel] at w
    exact w
  · intro h
    have w := p.add h
    rw [sub_add_cancel] at w
    exact w
end
private lemma massRoot (C:Focus V) : Grow 2 V.mass.sqrt 1 := by
  have e:=V.mass.sqrt_props
  rw [C.mass,max_eq_left zero_le_one] at e
  rw [C.mass,(sq_eq_one_iff.mp e.2).resolve_right (by linarith [e.1])]
  exact Grow.refl _
structure Tang (C: Focus V) where
  Seen: V.Pt → Prop
  exists_seen: ∃ X,Seen X
  ui {X} : Seen X → X.UI C.center
  seen_iff {X Y} : Seen X → (Seen Y ↔ PMuch 2 (Y.d X) 1)
variable {C: Focus V} {X Y: V.Pt}
theorem Tang.ext {u v: C.Tang} (e0: u.Seen=v.Seen) : u=v:= by
  cases u
  cases v
  rw [Tang.mk.injEq]
  exact e0
def proj (C: Focus V) (X: V.Pt) (h: X.UI C.center) : C.Tang where
  Seen Y:= PMuch 2 (Y.d X) 1
  exists_seen:= ⟨X,by rw [X.d_self]; exact tinyZero⟩
  ui k:= (Pt.UI.of_tiny k).trans h
  seen_iff {U W} k:= by
    apply tinyCongr
    have p := W.abs_d_sub_pair W U X
    rw [W.d_self,zero_add] at p
    exact tinyAbs (by rw [abs_sub_comm]; exact p) k
lemma seen_proj (C: Focus V) {X: V.Pt} (h: X.UI C.center) : (C.proj X h).Seen X:= by
  change PMuch 2 (X.d X) 1
  rw [X.d_self]
  exact tinyZero
namespace Tang
def out (x: C.Tang) : V.Pt:= x.exists_seen.choose
lemma rep (x: C.Tang) : x.Seen x.out:= x.exists_seen.choose_spec
lemma out_ui (x: C.Tang) : x.out.UI C.center:= x.ui x.rep
instance: Zero C.Tang:= ⟨C.proj C.center (.refl _)⟩
lemma seen_zero (C: Focus V) : (0:C.Tang).Seen C.center:= C.seen_proj _
namespace Seen
variable {x y: C.Tang}
lemma unique (h: x.Seen X) (k: y.Seen X) : x=y:= by
  apply Tang.ext
  funext Y
  exact propext ((x.seen_iff h).trans (y.seen_iff k).symm)
lemma eq (h: x.Seen X) (k: y.Seen Y) : x=y ↔ PMuch 2 (X.d Y) 1 :=
  ⟨fun e => (y.seen_iff k).mp (e ▸ h),fun d => h.unique ((y.seen_iff k).mpr d)⟩
lemma of_tiny (h: x.Seen X) (e: PMuch 2 (Y.d X) 1) : x.Seen Y:= (x.seen_iff h).mpr e
lemma tiny (h: x.Seen X) (k: x.Seen Y) : PMuch 2 (X.d Y) 1:= (h.eq k).mp rfl
lemma to_out (h: x.Seen X) : PMuch 2 (X.d x.out) 1:= h.tiny x.rep
lemma from_out (h: x.Seen X) : PMuch 2 (x.out.d X) 1:= x.rep.tiny h
lemma ui (h: x.Seen X) : X.UI C.center:= x.ui h
lemma ui₂ (h: x.Seen X) (k: y.Seen Y) : X.UI Y:= h.ui.trans k.ui.symm
lemma bdd (h: x.Seen X) (k: y.Seen Y) : Grow 2 (X.d Y) 1:=
  (h.ui₂ k).bdd (by rw [C.mass]; exact Grow.refl _)
end Seen
variable {x y: C.Tang}
instance: LE C.Tang:= ⟨fun x y => PMuch 2 (x.out.tail y.out 0) 1⟩
lemma Seen.le (h: x.Seen X) (k: y.Seen Y) : x≤y ↔ PMuch 2 (X.tail Y 0) 1:= by
  change PMuch 2 (x.out.tail y.out 0) 1 ↔ _
  apply tinyCongr
  exact tinyAbs (by rw [abs_sub_comm]; exact X.abs_tail_sub Y x.out y.out 0)
    (h.to_out.add k.to_out)
lemma Seen.mono (h: x.Seen X) (k: y.Seen Y) (l: X≤Y) : x≤y:= by
  rw [h.le k,(X.tail_eq_zero Y 0).mpr (by simpa)]
  exact tinyZero
instance: PartialOrder C.Tang where
  le_refl x:= x.rep.mono x.rep le_rfl
  le_trans x y z:= by
    rw [x.rep.le y.rep,y.rep.le z.rep,x.rep.le z.rep]
    have t:= x.out.tail_triangle y.out z.out 0 0
    rw [add_zero] at t
    exact fun a b => (leG (x.out.tail_nonneg z.out 0) t).trans_much (a.add b)
  le_antisymm x y:= by
    rw [x.rep.le y.rep,y.rep.le x.rep,x.rep.eq y.rep]
    have t:= x.out.tail_sum y.out 0
    rw [neg_zero,Pt.shift_zero] at t
    exact fun a b => tinyRoot ((tinySq a).add (tinySq b)) t.ge
instance: Max C.Tang:= ⟨fun x y =>
  C.proj (x.out ⊔ y.out) (by simpa using x.out_ui.sup y.out_ui)⟩
lemma Seen.sup (h: x.Seen X) (k: y.Seen Y) : (x ⊔ y).Seen (X ⊔ Y) := by
  change PMuch 2 ((X ⊔ Y).d (x.out ⊔ y.out)) 1
  exact (tinySort h.to_out k.to_out (X.d_sort Y x.out y.out)).2
instance: Min C.Tang:= ⟨fun x y =>
  C.proj (x.out ⊓ y.out) (by simpa using x.out_ui.inf y.out_ui)⟩
lemma Seen.inf (h: x.Seen X) (k: y.Seen Y) : (x ⊓ y).Seen (X ⊓ Y) := by
  change PMuch 2 ((X ⊓ Y).d (x.out ⊓ y.out)) 1
  exact (tinySort h.to_out k.to_out (X.d_sort Y x.out y.out)).1
instance: Lattice C.Tang where
  sup:= (· ⊔ ·)
  inf:= (· ⊓ ·)
  le_sup_left x y:= x.rep.mono (x.rep.sup y.rep) le_sup_left
  le_sup_right x y:= y.rep.mono (x.rep.sup y.rep) le_sup_right
  inf_le_left x y:= (x.rep.inf y.rep).mono x.rep inf_le_left
  inf_le_right x y:= (x.rep.inf y.rep).mono y.rep inf_le_right
  sup_le x y z:= by
    rw [x.rep.le z.rep,y.rep.le z.rep,(x.rep.sup y.rep).le z.rep]
    have h:= x.out.tail_sort y.out z.out z.out 0
    rw [sup_idem,inf_idem] at h
    exact fun a b => (tinySort a b h).2
  le_inf x y z:= by
    rw [x.rep.le y.rep,x.rep.le z.rep,x.rep.le (y.rep.inf z.rep)]
    have h:= x.out.tail_sort x.out y.out z.out 0
    rw [sup_idem,inf_idem] at h
    exact fun a b => (tinySort a b h).1
lemma reps_le (l: x≤y) : ∃ X Y,x.Seen X ∧ y.Seen Y ∧ X≤Y :=
  ⟨_,_,x.rep,sup_eq_right.mpr l ▸ (x.rep.sup y.rep),le_sup_left⟩
def segment (x y: C.Tang) (t: ℝ) : C.Tang :=
  C.proj (x.out.seg y.out (g.ofReal t)) (by simpa using x.out_ui.seg y.out_ui (g.ofReal t))
lemma Seen.segment (h: x.Seen X) (k: y.Seen Y) (t: ℝ) :
    (x.segment y t).Seen (X.seg Y (g.ofReal t)) := by
  suffices ∀ a: g.R,PMuch 2 ((X.seg Y a).d (x.out.seg y.out a)) 1 from this _
  intro a
  let b:= min (max a 0) 1
  have bp: 0≤b:= le_min (le_max_right ..) zero_le_one
  have bu: b≤1:= min_le_right ..
  have e (U W: V.Pt) : U.seg W a=U.seg W b:= (U.seg_eq W bp bu).symm
  rw [e,e x.out]
  apply (leG (Pt.d_nonneg ..) (X.d_seg_diag Y x.out y.out bp bu)).trans_much
  exact (tinyTimes (leG (sub_nonneg.mpr bu) (sub_le_self _ bp)) h.to_out).add
    (tinyTimes (leG bp bu) k.to_out)
def translate (x: C.Tang) (c: ℝ) : C.Tang :=
  C.proj (x.out.shift (g.ofReal c)) ((Pt.UI.shift x.out (HasSt.ofReal g c).bdd).trans x.out_ui)
lemma Seen.translate (h: x.Seen X) (c: ℝ) :
    (x.translate c).Seen (X.shift (g.ofReal c)) := by
  change PMuch 2 ((X.shift _).d (x.out.shift (g.ofReal c))) 1
  rw [Pt.d_shift_shift]
  exact h.to_out
def delta (x y: C.Tang) := sts (x.out.d y.out)
def square (x y: C.Tang) := (x.delta y)^2
def trace (x: C.Tang) := sts (x.out.tr - C.center.tr)
namespace Seen
lemma delta (h: x.Seen X) (k: y.Seen Y) : HasSt (X.d Y) (x.delta y) := by
  apply (has_sts (x.rep.bdd y.rep)).of_approx
  exact tinyAbs (X.abs_d_sub_pair x.out Y y.out) (h.to_out.add k.to_out)
lemma sq (h: x.Seen X) (k: y.Seen Y) : HasSt (X.d Y ^ 2) (x.square y) :=
  (h.delta k).pow 2
lemma trace (h: x.Seen X) : HasSt (X.tr - C.center.tr) x.trace:= by
  have m := massRoot C
  have w : Grow 2 (x.out.tr-C.center.tr) 1 := by
    apply (Grow.of_abs_le ((x.out.abs_tr_sub C.center).trans (le_abs_self _))).trans
    simpa only [one_mul] using (x.rep.bdd (seen_zero C)).mul m
  apply (has_sts w).of_approx
  change Much 2 (X.tr - C.center.tr - (x.out.tr - C.center.tr)) 1
  rw [sub_sub_sub_cancel_right]
  exact tinyAbs (X.abs_tr_sub x.out) (Much.mul_bounded h.to_out m)
lemma diff (h: x.Seen X) (k: y.Seen Y) :
    HasSt (X.tr - Y.tr) (x.trace - y.trace) := by simpa using h.trace.sub k.trace
lemma le_owe (h: x.Seen X) (k: y.Seen Y) :
    x≤y ↔ PMuch 2 (X.owe Y 0) 1:= by
  rw [h.le k]
  constructor
  · intro e
    exact (leG (X.owe_nonneg Y _) (X.owe_le_tail Y 0)).trans_much
      (Much.mul_bounded e (massRoot C))
  · exact (h.ui₂ k).pos.tiny
end Seen
end Tang
end Focus
end OAI.NumberTheory.RankCircuits.Velo
end
end
-- OAI.NumberTheory.RankCircuits.Window.Cell.Palette
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
abbrev Style:= ℝ × ℝ
structure Palette where
  n: ℕ
  np: 0<n
  c: ℝ → ℝ
  meas: Measurable c
  cap: ℝ
  mem: ∀ x,c x ∈ Set.Ioc 0 cap
  base: Measure ℝ
  prob: IsProbabilityMeasure base
instance (p: Palette) : IsProbabilityMeasure p.base:= p.prob
namespace Palette
open Set
variable (P: Palette)
lemma cap_pos: 0<P.cap:= (P.mem 0).1.trans_le (P.mem 0).2
def period:= width / (P.n: ℝ)
lemma n_real: 1≤(P.n: ℝ) := by exact_mod_cast P.np
lemma period_pos: 0<P.period:= div_pos width_pos (by exact_mod_cast P.np)
lemma period_le: P.period≤width:= div_le_self width_pos.le P.n_real
def wrap:= toIocMod P.period_pos 0
lemma wrap_mem (x: ℝ) : P.wrap x ∈ Ioc 0 P.period:= by
  simpa [wrap] using toIocMod_mem_Ioc P.period_pos 0 x
lemma wrap_self {x: ℝ} (h: x ∈ Ioc 0 P.period) : P.wrap x=x :=
  (toIocMod_eq_self _).mpr (by simpa)
lemma wrap_wrap (x: ℝ) : P.wrap (P.wrap x)=P.wrap x:= P.wrap_self (P.wrap_mem x)
lemma measurable_wrap: Measurable P.wrap:= by
  unfold wrap
  simp_rw [show toIocMod P.period_pos 0=(fun x => _) from
    funext (toIocMod_eq_sub_fract_mul P.period_pos 0)]
  fun_prop
def unif: Measure ℝ :=
  (ENNReal.ofReal P.period)⁻¹ • volume.restrict (Ioc 0 P.period)
instance: IsProbabilityMeasure P.unif:= by
  constructor
  simp [unif]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr P.period_pos).ne'
    ENNReal.ofReal_ne_top
lemma int_unif (f: ℝ → ℝ) :
    ∫ x,f x ∂P.unif=P.period⁻¹ * ∫ x in (0:ℝ)..P.period,f x:= by
  rw [unif,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal P.period_pos.le,smul_eq_mul,
    intervalIntegral.integral_of_le P.period_pos.le]
lemma int_rotate (t: ℝ) (f: ℝ → ℝ) :
    ∫ x,f (P.wrap (t+x)) ∂P.unif = ∫ x,f x ∂P.unif:= by
  have hp: Function.Periodic (fun x => f (P.wrap x)) P.period :=
    fun x => congrArg f (toIocMod_periodic P.period_pos 0 x)
  rw [int_unif,int_unif,intervalIntegral.integral_comp_add_left (fun x => f (P.wrap x)),add_zero,hp.intervalIntegral_add_eq _ 0,zero_add,
    intervalIntegral.integral_of_le P.period_pos.le,
    intervalIntegral.integral_of_le P.period_pos.le]
  exact congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioc
    (fun _ hx => congrArg f (P.wrap_self hx)))
def law: Measure Style:= P.unif.prod P.base
instance: IsProbabilityMeasure P.law:= by unfold law; infer_instance
def atStyle (t: ℝ) (a: Style) : Style:= (P.wrap (t+a.1),a.2)
lemma meas_atStyle: Measurable (Function.uncurry P.atStyle) := by
  unfold Function.uncurry atStyle; have hw:= P.measurable_wrap; fun_prop
lemma at_mp (t: ℝ) : MeasurePreserving (P.atStyle t) P.law P.law:= by
  suffices h: MeasurePreserving (fun x => P.wrap (t+x)) P.unif P.unif from
    h.prod (MeasurePreserving.id _)
  have hm: Measurable (fun x => P.wrap (t+x)) := by have hw:= P.measurable_wrap; fun_prop
  refine ⟨hm,?_⟩
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,← integral_indicator_one hs,
    ← integral_indicator_one hs,integral_map hm.aemeasurable,int_rotate]
  exact aestronglyMeasurable_const.indicator hs
def z (x: ℝ) : ℝ:= exp (P.wrap x / 2)
def C (a: Style) : ℝ:= P.z a.1*P.c a.2
def norm: ℝ:= ∫ x,exp (-P.wrap x) ∂P.unif
def f (x: ℝ) : ℝ:= exp (-P.wrap x) / P.norm
lemma meas_z: Measurable P.z:= by unfold z; have hw:= P.measurable_wrap; fun_prop
lemma meas_C: Measurable P.C:= by unfold C; have hz:= P.meas_z; have hc:= P.meas; fun_prop
lemma meas_f: Measurable P.f:= by unfold f; have hw:= P.measurable_wrap; fun_prop
lemma z_lower (x: ℝ) : 1≤P.z x:= one_le_exp (half_pos (P.wrap_mem x).1).le
lemma z_upper (x: ℝ) : P.z x≤1+P.period:= by
  unfold z
  apply le_trans (b:= exp (P.period / 2))
  · gcongr; exact (P.wrap_mem x).2
  have hp:= P.period_pos
  have hu:= P.period_le.trans_lt width_lt_half
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith
lemma z_le (x: ℝ) : P.z x≤2 :=
  (P.z_upper _).trans (by linarith [P.period_le,width_lt_half])
lemma C_pos (a: Style) : 0<P.C a :=
  mul_pos (zero_lt_one.trans_le (P.z_lower _)) (P.mem _).1
lemma C_le (a: Style) : P.C a≤2*P.cap :=
  mul_le_mul (P.z_le _) (P.mem _).2 (P.mem _).1.le (by norm_num)
lemma C_sub (a: Style) : |P.C a - P.c a.2| ≤ P.period*P.cap:= by
  rw [C,← sub_one_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (P.z_lower _)),abs_of_pos (P.mem _).1]
  exact mul_le_mul (by linarith [P.z_upper a.1]) (P.mem _).2 (P.mem _).1.le P.period_pos.le
lemma expWrap_le (x: ℝ) : exp (-P.wrap x)≤1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (P.wrap_mem _).1.le)
lemma norm_ge: 1/2≤P.norm:= calc
  _ = ∫ _x,(1/2:ℝ) ∂P.unif:= by simp
  _≤_:= by
    unfold norm
    refine integral_mono (integrable_const _) (intable_c (by have hw:= P.measurable_wrap; fun_prop) 1
      (fun x => by rw [abs_of_pos (exp_pos _)]; exact P.expWrap_le x)) ?_
    intro x
    linarith [add_one_le_exp (-P.wrap x),(P.wrap_mem x).2,P.period_le,width_lt_half]
lemma norm_pos: 0<P.norm:= (by norm_num: (0:ℝ)<1/2).trans_le P.norm_ge
lemma f_pos (x: ℝ) : 0<P.f x:= div_pos (exp_pos _) P.norm_pos
lemma f_le (x: ℝ) : P.f x≤2 :=
  (div_le_iff₀ P.norm_pos).mpr (by linarith [P.expWrap_le x,P.norm_ge])
lemma int_f: ∫ x,P.f x ∂P.unif=1:= by
  unfold f
  rw [integral_div]
  exact div_self P.norm_pos.ne'
lemma intable_f: Integrable P.f P.unif :=
  intable_c P.meas_f.aestronglyMeasurable 2 (fun x => by rw [abs_of_pos (P.f_pos _)]; exact P.f_le x)
lemma law_f: ∫ a,P.f a.1 ∂P.law=1 :=
  (int_map measurePreserving_fst P.f P.meas_f.aestronglyMeasurable).trans P.int_f
end Palette
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.RankCircuits.Window.Echo.Angle
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
structure TraceAngle (p: Nat.Primes) (θ: ℝ) : Prop where
  large: 4<p.val
  mem: θ ∈ Set.Icc 0 π
  integral: ∃ a: ℤ,2 * √(p.val: ℝ)*cos θ=a
lemma TraceAngle.irrational {p: Nat.Primes} {θ: ℝ}
    (h: TraceAngle p θ) (hn: θ ≠ π/2) : Irrational (θ / π) := by
  rintro ⟨q,hq⟩
  have hi:= (isIntegral_two_mul_cos_rat_mul_pi q).pow 2
  rw [hq,div_mul_cancel₀ _ pi_ne_zero] at hi
  have hp: (4:ℝ)<p.val:= by exact_mod_cast h.large
  have hp' : (0:ℝ)<p.val:= by linarith
  obtain ⟨a,ha⟩ := h.integral
  have heq: (2*cos θ)^2*p.val=(a:ℝ)^2:= by
    rw [← ha,mul_pow,mul_pow,mul_pow,sq_sqrt hp'.le]
    ring
  obtain ⟨k,hk⟩ := hi.mem_range_ratCast_iff.mp ⟨(a:ℚ)^2 / p.val,by
    push_cast; exact ((eq_div_iff hp'.ne').mpr heq).symm⟩
  rw [← hk,mul_comm] at heq
  have hd: (p.val: ℤ) ∣ a :=
    (Nat.prime_iff_prime_int.mp p.property).dvd_of_dvd_pow (n:= 2)
      ⟨k,by exact_mod_cast heq.symm⟩
  have hb: |(a:ℝ)| < p.val :=
    calc
      _≤2 * √(p.val: ℝ) := by
        rw [← ha,abs_mul,abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      _<_:= by nlinarith [sq_sqrt hp'.le]
  have hd' : (p.val: ℤ) ∣ |a| := by
    rcases abs_cases a with h|h <;> simp [h.1,hd]
  have: a=0:= abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg a) (by exact_mod_cast hb) hd')
  rw [this,Int.cast_zero] at ha
  apply hn
  apply injOn_cos h.mem ⟨by positivity,by linarith [pi_pos]⟩
  rw [cos_pi_div_two]
  exact (mul_eq_zero.mp ha).resolve_left (by positivity)
lemma TraceAngle.even_of_relation {p: Nat.Primes} {θ: ℝ}
    (h: TraceAngle p θ) {j k: ℤ} (he: j+k*(θ / π)=0) : Even k:= by
  by_cases hk: k=0
  · simp [hk]
  have: θ=π/2:= by
    by_contra hn
    refine h.irrational hn ⟨-(j:ℚ) / k,?_⟩
    push_cast
    exact (div_eq_iff (by exact_mod_cast hk)).mpr (by linarith)
  rw [this,show π/2/π=1/2 by field_simp] at he
  exact ⟨-j,by exact_mod_cast (show (k:ℝ) = -j + -j by linarith)⟩
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.RankCircuits.Window.Heat.Gauss
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
open ProbabilityTheory
abbrev gauss: Measure ℝ:= gaussianReal 0 2
lemma gauss_neg: MeasurePreserving (fun x => -x) gauss gauss :=
  ⟨by fun_prop,by rw [gauss,gaussianReal_map_neg,neg_zero]⟩
lemma gauss_mean: ∫ x,x ∂gauss=0 :=
  integral_id_gaussianReal
lemma gauss_sq: ∫ x,x^2 ∂gauss=2:= by
  rw [← variance_of_integral_eq_zero (by fun_prop) gauss_mean,
    gauss,variance_fun_id_gaussianReal]
  norm_num
lemma gauss_intable_sq: Integrable (fun x => x^2) gauss:= by
  by_contra h
  have:= gauss_sq
  rw [integral_undef h] at this
  norm_num at this
lemma gauss_intable: Integrable (fun x => x) gauss :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
lemma gauss_abs: ∫ x,|x| ∂gauss≤2:= calc
  _ ≤ ∫ x,1+x^2/2 ∂gauss :=
    integral_mono gauss_intable.abs ((integrable_const _).add (gauss_intable_sq.div_const _))
      (fun x => abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩)
  _≤2:= by
    rw [integral_add (integrable_const _) (gauss_intable_sq.div_const _),
      integral_div,gauss_sq]
    norm_num
lemma gauss_exp: ∫ x,exp (x^2/8) ∂gauss = √2:= by
  rw [gauss,integral_gaussianReal_eq_integral_smul (by norm_num)]
  have heq (x: ℝ) : gaussianPDFReal 0 2 x • exp (x^2/8) =
      (√(2*π*2))⁻¹*exp (-(1/8)*x^2) := by
    rw [gaussianPDFReal_def,smul_eq_mul,mul_assoc,← exp_add]
    push_cast
    ring_nf
  simp_rw [heq]
  rw [integral_const_mul,integral_gaussian,← sqrt_inv,← sqrt_mul (by positivity)]
  congr 1
  field_simp; ring
lemma gauss_intable_exp: Integrable (fun x => exp (x^2/8)) gauss:= by
  by_contra h
  have:= gauss_exp.symm.trans (integral_undef h)
  exact (by positivity: √(2:ℝ) ≠ 0) this
lemma sqrt_two_le: √(2:ℝ)≤2:= by
  rw [sqrt_le_iff]
  norm_num
lemma gauss_split {f: ℝ → ℝ} {s M ε: ℝ}
    (hs: 0 ≤ s) (he: 0≤ε)
    (h: ∀ x,|f x| ≤ M) (h' : ∀ x,|x| ≤ s → |f x| ≤ ε) :
    |∫ x,f x ∂gauss| ≤ ε+M*exp (-(s^2/8))*2:= by
  have hM: 0≤M:= (abs_nonneg _).trans (h 0)
  apply abs_int_bound (fun x => ε+M*exp (-(s^2/8))*exp (x^2/8))
    ((integrable_const _).add (gauss_intable_exp.const_mul _))
  · intro x
    by_cases hx: |x| ≤ s
    · exact (h' x hx).trans (le_add_of_nonneg_right (by positivity))
    · rw [mul_assoc,← exp_add]
      exact (h x).trans (le_add_of_nonneg_of_le he (le_mul_of_one_le_right hM
        (one_le_exp_iff.mpr (by nlinarith [not_le.mp hx,sq_abs x]))))
  · rw [integral_add (integrable_const _) (gauss_intable_exp.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,gauss_exp]
    gcongr
    exact sqrt_two_le
section
variable {α: Type*} [MeasurableSpace α] {μ: Measure α} {X Y: α → ℝ}
lemma gauss_product_tail
    (hx: MeasurePreserving X μ gauss) (hy: MeasurePreserving Y μ gauss)
    {a: ℝ} (ha: 0≤a) {f: α → ℝ}
    (h: ∀ w,|f w| ≤ 2*(|X w| * |Y w|))
    (h' : ∀ w,|X w| ≤ a → f w=0) :
    |∫ w,f w ∂μ| ≤ 128*exp (-(a^2/16)) := by
  have ix: Integrable (fun w => exp (X w ^ 2 / 8)) μ :=
    hx.integrable_comp_of_integrable gauss_intable_exp
  have iy: Integrable (fun w => exp (Y w ^ 2 / 8)) μ :=
    hy.integrable_comp_of_integrable gauss_intable_exp
  apply abs_int_bound
    (fun w => 32*exp (-(a^2/16))*(exp (X w ^ 2 / 8)+exp (Y w ^ 2 / 8)))
    ((ix.add iy).const_mul _)
  · intro w
    by_cases hw: |X w| ≤ a
    · rw [h' w hw,abs_zero]; positivity
    let z:= max (X w ^ 2) (Y w ^ 2)
    have ha' : a^2≤z :=
      le_max_of_le_left (by nlinarith [not_le.mp hw,sq_abs (X w)])
    calc
      _≤2*z:= by
        apply (h w).trans
        have hx' : X w ^ 2≤z:= le_max_left ..
        have hy' : Y w ^ 2≤z:= le_max_right ..
        linarith only [sq_nonneg (|X w| - |Y w|),sq_abs (X w),sq_abs (Y w),hx',hy']
      _≤32*exp (-(a^2/16))*exp (z/8) := by
        rw [mul_assoc,← exp_add]
        linarith only [ha',add_one_le_exp (-(a^2/16)+z/8)]
      _≤_:= by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold z
        rcases max_choice (X w ^ 2) (Y w ^ 2) with h|h
        · rw [h]; exact le_add_of_nonneg_right (by positivity)
        · rw [h]; exact le_add_of_nonneg_left (by positivity)
  · rw [integral_const_mul,integral_add ix iy,
      int_map hx (fun x => exp (x^2/8)) (by fun_prop),
      int_map hy (fun x => exp (x^2/8)) (by fun_prop),gauss_exp]
    calc
      _≤32*exp (-(a^2/16))*(2+2) := by gcongr <;> exact sqrt_two_le
      _=_:= by ring
end
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.RankCircuits.Window.Lap.Exponential
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
namespace Lap
open Set
def expo (t: ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x =>
    ENNReal.ofReal (t⁻¹*exp (-t⁻¹*x))
lemma ae_expo (t: ℝ) : ∀ᵐ x ∂expo t,0<x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
variable {s t: ℝ}
lemma int_expo (ht: 0<t) (f: ℝ → ℝ) :
    ∫ x,f x ∂expo t=t⁻¹*lap f t⁻¹:= by
  rw [expo,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (by positivity: 0≤t⁻¹*exp _),smul_eq_mul,
    mul_assoc,integral_const_mul]
  rfl
lemma mgf (ht: 0<t) {a: ℝ} (ha: a<t⁻¹) :
    ∫ x,exp (a*x) ∂expo t=1 / (1-a*t) := by
  rw [int_expo ht,lap]
  simp_rw [← exp_add,← add_mul]
  rw [integral_exp_mul_Ioi (by linarith),mul_zero,exp_zero]
  rw [show -t⁻¹+a = -(t⁻¹*(1-a*t)) by field_simp; ring,neg_div_neg_eq]
  rw [div_mul_eq_div_div,← mul_div_assoc,← mul_div_assoc,
    mul_one,div_self (by positivity)]
lemma prob (ht: 0<t) : IsProbabilityMeasure (expo t) := by
  have h: (expo t Set.univ).toReal=1:= by
    simpa [measureReal_def] using mgf ht (show 0<t⁻¹ by positivity)
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩
lemma int_memory (ht: 0<t) (f g: ℝ → ℝ) {y: ℝ} (hy: 0≤y)
    (h₁: ∀ x,y<x → g x=f (x-y))
    (h₂: ∀ x,x<y → g x=0) :
    ∫ x,g x ∂expo t=exp (-t⁻¹*y) * ∫ x,f x ∂expo t:= by
  rw [int_expo ht,int_expo ht,mul_left_comm _ t⁻¹]
  congr 1
  calc
    lap g t⁻¹ =
        ∫ x in Ioi (0:ℝ),(Ioi y).indicator (fun x => exp (-t⁻¹*x)*f (x-y)) x:= by
      apply integral_congr_ae
      have hn: ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))),x ≠ y:= by rw [ae_iff]; simp
      filter_upwards [hn] with x hx
      rcases hx.lt_or_gt with hx|hx
      · rw [h₂ x hx,mul_zero,indicator_of_notMem (show x ∉ Ioi y from not_lt.mpr hx.le)]
      · rw [h₁ x hx,indicator_of_mem (mem_Ioi.mpr hx)]
    _=_:= by
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi hy),
        ← (measurePreserving_add_left volume y).setIntegral_preimage_emb
          (MeasurableEquiv.addLeft y).measurableEmbedding,
        show (fun x => y+x) ⁻¹' Ioi y=Ioi 0 by ext; simp]
      simp [mul_add,exp_add,mul_assoc,integral_const_mul,lap]
private lemma memory₂ (hs: 0<s) (ht: 0<t) (f: ℝ → ℝ) (g: ℝ → ℝ → ℝ)
    (h₁: ∀ y x,y<x → g y x=f (x-y))
    (h₂: ∀ y x,x<y → g y x=0) :
    ∫ y,∫ x,g y x ∂expo s ∂expo t=s/(s+t) * ∫ x,f x ∂expo s:= by
  have he: ∫ y,exp (-s⁻¹*y) ∂expo t=s/(s+t) := by
    rw [mgf ht (by exact (neg_neg_of_pos (by positivity)).trans (by positivity)),neg_mul,
      sub_neg_eq_add]
    field_simp
  rw [← he,← integral_mul_const]
  exact integral_congr_ae ((ae_expo t).mono
    (fun y hy => int_memory hs _ _ hy.le (h₁ y) (h₂ y)))
lemma int_distance (hs: 0<s) (ht: 0<t) (f: ℝ → ℝ)
    (hi: Integrable (fun z => f |z.1-z.2|) ((expo s).prod (expo t))) :
    ∫ z,f |z.1-z.2| ∂(expo s).prod (expo t) =
      s/(s+t)*(∫ x,f x ∂expo s)+t/(t+s) * ∫ y,f y ∂expo t:= by
  have:= prob hs
  have:= prob ht
  let A:= {z: ℝ × ℝ | z.2<z.1}
  have hm: MeasurableSet A:= measurableSet_lt measurable_snd measurable_fst
  rw [← integral_add_compl hm hi,← integral_indicator hm,← integral_indicator hm.compl,
    integral_prod_symm _ (hi.indicator hm),integral_prod _ (hi.indicator hm.compl)]
  refine congrArg₂ (· + ·) (memory₂ hs ht f _ ?_ ?_) (memory₂ ht hs f _ ?_ ?_)
  · intro y x h
    simp [A,h,abs_of_pos (sub_pos.mpr h)]
  · intro y x h
    simp [A,not_lt.mpr h.le]
  · intro x y h
    simp [A,h.le,abs_sub_comm x y,abs_of_pos (sub_pos.mpr h)]
  · intro x y h
    simp [A,h]
end Lap
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.RankCircuits.Window.Random
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter MeasureTheory Real
open scoped Topology
variable {ι: Type*} [Fintype ι]
  {Ω: ι → Type*} [∀ i,MeasurableSpace (Ω i)]
  (μ: ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)]
lemma mp_eval_pair {i j: ι} (h: i ≠ j) :
    MeasurePreserving (fun x => (x i,x j)) (Measure.pi μ) ((μ i).prod (μ j)) := by
  classical
  suffices ∀ P: ι → Prop,P i → ¬ P j →
      MeasurePreserving (fun x => (x i,x j)) (Measure.pi μ) ((μ i).prod (μ j))
    from this (i = ·) rfl h
  intro P hi hj
  exact ((measurePreserving_eval (fun k: {k // P k} => μ k) ⟨i,hi⟩).prod
    (measurePreserving_eval (fun k: {k // ¬ P k} => μ k) ⟨j,hj⟩)).comp
    (measurePreserving_piEquivPiSubtypeProd μ P)
lemma random_pairs {α: Type*} (s: Finset α) (i j: α → ι)
    (hne: ∀ a ∈ s,i a ≠ j a)
    (F: (a: α) → Ω (i a) × Ω (j a) → ℝ)
    (hf: ∀ a ∈ s,Integrable (F a) ((μ (i a)).prod (μ (j a))))
    {C: ℝ} (h: ∀ x: ∀ k,Ω k,∑ a ∈ s,F a (x (i a),x (j a))≤C) :
    ∑ a ∈ s,∫ z,F a z ∂((μ (i a)).prod (μ (j a)))≤C:= by
  have hi: ∀ a ∈ s,Integrable (fun x => F a (x (i a),x (j a))) (Measure.pi μ) :=
    fun a ha => (mp_eval_pair μ (hne a ha)).integrable_comp_of_integrable (hf a ha)
  calc
    _ = ∑ a ∈ s,∫ x,F a (x (i a),x (j a)) ∂Measure.pi μ :=
      Finset.sum_congr rfl fun a ha =>
        (int_map (mp_eval_pair μ (hne a ha)) _ (hf a ha).aestronglyMeasurable).symm
    _ ≤ ∫ _,C ∂Measure.pi μ:= by
      rw [← integral_finsetSum s hi]
      exact integral_mono (integrable_finsetSum _ hi) (integrable_const _) h
    _=C:= by simp
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.RankCircuits.Window.Thin.Collapse
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Finset
variable {ι: Type*}
def off (s: Finset ι) (m: ι → ℝ) (F: ι → ι → ℝ) : ℝ :=
  ∑ p ∈ s.offDiag,m p.1*m p.2*F p.1 p.2
lemma off_add_diag (s: Finset ι) (m: ι → ℝ) (F: ι → ι → ℝ) :
    off s m F + ∑ i ∈ s,m i ^ 2*F i i =
      ∑ i ∈ s,∑ j ∈ s,m i*m j*F i j:= by
  classical
  rw [← sum_product',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),
    sum_diag,add_comm]
  simp only [off,sq]
lemma off_congr {s: Finset ι} {m: ι → ℝ} {F G: ι → ι → ℝ}
    (h: ∀ i ∈ s,∀ j ∈ s,i ≠ j → F i j=G i j) : off s m F=off s m G:= by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hp
  rw [h _ hi _ hj hne]
namespace Thin
variable (F: ι → ι → ℝ)
private def energy (s: Finset ι) (m: ι → ℝ) : ℝ :=
  ∑ i ∈ s,∑ j ∈ s,m i*m j*F i j
private def row (s: Finset ι) (m: ι → ℝ) (i: ι) : ℝ :=
  ∑ j ∈ s,m j*(F i j+F j i)
private lemma energy_insert [DecidableEq ι] {s: Finset ι} {i: ι} (hi: i ∉ s)
    {m n: ι → ℝ} (hm: ∀ j ∈ s,n j=m j) :
    energy F (insert i s) n =
      energy F s m+n i*row F s m i+n i ^ 2*F i i:= by
  unfold energy row
  simp_rw [sum_insert hi]
  rw [sum_add_distrib,mul_sum]
  have h₁ :
      (∑ j ∈ s,n i*n j*F i j)+(∑ j ∈ s,n j*n i*F j i) =
      ∑ j ∈ s,n i*(m j*(F i j+F j i)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hm j hj]; ring
  have h₂: (∑ j ∈ s,∑ k ∈ s,n j*n k*F j k) =
      ∑ j ∈ s,∑ k ∈ s,m j*m k*F j k :=
    sum_congr rfl fun j hj => sum_congr rfl fun k hk => by rw [hm j hj,hm k hk]
  rw [h₂,← h₁]
  ring
private lemma energy_nonpos_iff (D: ℝ) (hd: ∀ i,F i i = -D) (s: Finset ι) (m: ι → ℝ) :
    energy F s m≤0 ↔ off s m F≤D * ∑ i ∈ s,m i ^ 2:= by
  rw [energy,← off_add_diag]
  simp_rw [hd]
  rw [← sum_mul,mul_neg,← sub_eq_add_neg,sub_nonpos,mul_comm]
lemma collapse (R: ι → ι → Prop) (D: ℝ)
    (hd: ∀ i,F i i = -D)
    (hedge: ∀ i j,¬ R i j → F i j = -D ∧ F j i = -D)
    (h: ∀ (s: Finset ι),(∀ i ∈ s,∀ j ∈ s,i ≠ j → R i j) →
      ∀ m: ι → ℝ,(∀ i,0 < m i) → off s m F≤D * ∑ i ∈ s,m i ^ 2)
    (s: Finset ι) (m: ι → ℝ) (hm: ∀ i,0 < m i) :
    off s m F≤D * ∑ i ∈ s,m i ^ 2:= by
  classical
  rw [← energy_nonpos_iff F D hd]
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases hc: ∀ i ∈ s,∀ j ∈ s,i ≠ j → R i j
    · exact (energy_nonpos_iff F D hd ..).mpr (h s hc m hm)
    push Not at hc
    obtain ⟨i,hi,j,hj,hne,hbad⟩ := hc
    obtain ⟨h₁,h₂⟩ := hedge i j hbad
    let t:= s \ {i,j}
    have ht₁: i ∉ t:= by simp [t]
    have ht₂: j ∉ t:= by simp [t]
    have hs: s=insert i (insert j t) := by
      ext; simp [t]; grind
    have hni: i ∉ insert j t:= by simp [hne,ht₁]
    have hnj: j ∉ insert i t:= by simp [hne.symm,ht₂]
    have key (k: ι) (hk: k ∉ t) (hks: insert k t ⊂ s) :
        energy F t m+(m i+m j)*row F t m k+(m i+m j)^2*(-D)≤0:= by
      let n (l: ι) := if k=l then m i+m j else m l
      have hmn (l) (hl: l ∈ t) : n l=m l:= ite_eq_right (by rintro rfl; contradiction)
      have hn (l) : 0<n l:= by
        unfold n; split
        · exact add_pos (hm _) (hm _)
        · exact hm _
      have:= ih _ hks n hn
      rw [energy_insert F hk hmn,show n k=_ by exact ite_eq_left rfl,hd] at this
      exact this
    have hj' := key j ht₂ (by rw [hs]; exact ssubset_insert hni)
    have hi' := key i ht₁ (by rw [hs,insert_comm i j]; exact ssubset_insert hnj)
    have he: row F (insert j t) m i=m j*(-D + -D)+row F t m i:= by
      rw [row,sum_insert ht₂,h₁,h₂]; rfl
    rw [hs,energy_insert F hni (m:= m) (fun _ _ => rfl),
      energy_insert F ht₂ (m:= m) (fun _ _ => rfl),he,hd,hd]
    rcases le_total (row F t m i) (row F t m j) with hle|hle
    · linarith only [hj',mul_le_mul_of_nonneg_left hle (hm i).le]
    · linarith only [hi',mul_le_mul_of_nonneg_left hle (hm j).le]
end Thin
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.RankCircuits.Window.Thin.Offset
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter Real
open scoped Topology
namespace Thin
abbrev Pattern:= Set.Icc (1:ℤ) 8 × Set.Icc (-20:ℤ) 20 × ZMod 30
def offset (f: Pattern) (x: ℝ) : ℤ :=
  f.1.val * ⌊x⌋ + if (⌊x⌋ : ZMod 30)=f.2.2 then f.2.1.val else 0
def hash (p: ℕ) (f: Pattern) (x: ℝ) : ZMod p:= offset f x
private lemma small_zero {e: ℤ} {p: ℕ} (h: (e: ZMod p)=0)
    (hs: |e| < (p:ℤ)) : e=0:= by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rcases abs_cases e with ⟨he,he'⟩|⟨he,he'⟩ <;> rw [he] at hs
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt he' hs h
  · exact neg_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) hs (by simpa))
private lemma offset_close (f: Pattern) (x: ℝ) :
    |(offset f x:ℝ) - f.1.val*x| ≤ 28:= by
  have hc: (f.1.val:ℝ) ∈ Set.Icc (1:ℝ) 8 :=
    ⟨by exact_mod_cast f.1.property.1,by exact_mod_cast f.1.property.2⟩
  have hc0:= zero_le_one.trans hc.1
  have he₁: (-20:ℝ)≤f.2.1.val:= by exact_mod_cast f.2.1.property.1
  have he₂: (f.2.1.val:ℝ)≤20:= by exact_mod_cast f.2.1.property.2
  rw [offset,abs_le]
  have h₁:= mul_le_mul_of_nonneg_left (Int.floor_le x) hc0
  have h₂:= mul_le_mul_of_nonneg_left (Int.lt_floor_add_one x).le hc0
  split <;> push_cast <;> constructor <;> linarith [hc.2]
lemma hash_ne {p: ℕ} {U x y: ℝ} (hp: 8*U+56<p) (f: Pattern)
    (hx: x ∈ Set.Icc 0 U) (hy: y ∈ Set.Icc 0 U) (hd: 100 < |x-y|) :
    hash p f x ≠ hash p f y:= by
  intro h
  have hc: (1:ℝ)≤f.1.val:= by exact_mod_cast f.1.property.1
  have hc' : (f.1.val:ℝ)≤8:= by exact_mod_cast f.1.property.2
  have he: offset f x=offset f y:= by
    rw [← sub_eq_zero]
    apply small_zero (p:= p)
    · rw [Int.cast_sub]
      exact sub_eq_zero.mpr h
    · have hxy: |f.1.val*(x-y)| ≤ 8*U:= by
        rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hc)]
        gcongr
        rw [abs_le]; constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
      have: |(offset f x:ℝ) - offset f y| < p:= by
        rw [abs_lt]
        constructor <;> linarith only [abs_le.mp hxy,hp,
          abs_le.mp (offset_close f x),abs_le.mp (offset_close f y)]
      exact_mod_cast this
  have hx' := offset_close f x
  rw [he] at hx'
  have: |f.1.val*(x-y)| ≤ 56:= by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hx',abs_le.mp (offset_close f y)]
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hc)] at this
  linarith only [this,hd,le_mul_of_one_le_left (abs_nonneg (x-y)) hc]
private lemma exists_offset {x y z: ℝ} {a b: ℤ}
    (ha: 0<a) (hb: 0<b) (hab: a+b≤8)
    (h: |a*x+b*y - ((a:ℝ)+b)*z| ≤ 10) :
    ∃ f,a*offset f x+b*offset f y=(a+b)*offset f z:= by
  let e:= a*⌊x⌋ + b*⌊y⌋ - (a+b)*⌊z⌋
  have he: -20≤e ∧ e≤20:= by
    have aux (t: ℝ) {c: ℝ} (hc: 0<c) :
        c*t - c≤c * ⌊t⌋ ∧ c * ⌊t⌋ ≤ c*t :=
      ⟨by linarith only [mul_lt_mul_of_pos_left (Int.lt_floor_add_one t) hc],
       mul_le_mul_of_nonneg_left (Int.floor_le t) hc.le⟩
    have ha' : (0:ℝ)<a:= by exact_mod_cast ha
    have hb' : (0:ℝ)<b:= by exact_mod_cast hb
    have hab' : (a:ℝ)+b≤8:= by exact_mod_cast hab
    have: (-20:ℝ)≤e ∧ (e:ℝ)≤20:= by
      unfold e
      push_cast
      constructor <;> linarith only [aux x ha',aux y hb',aux z (add_pos ha' hb'),
        hab',abs_le.mp h]
    exact_mod_cast this
  by_cases hx: (⌊x⌋ : ZMod 30) = ⌊z⌋
  · by_cases hy: (⌊y⌋ : ZMod 30) = ⌊z⌋
    · have: e=0:= by
        apply small_zero (p:= 30) _ (by rw [abs_lt]; omega)
        unfold e
        push_cast
        rw [hx,hy]; ring
      refine ⟨(⟨1,by constructor <;> omega⟩,⟨e,he⟩,⌊z⌋),?_⟩
      simpa [offset,this] using sub_eq_zero.mp this
    · refine ⟨(⟨b,by constructor <;> omega⟩,⟨e,he⟩,⌊z⌋),?_⟩
      simp [offset,hx,hy]; unfold e; ring
  · by_cases hy: (⌊y⌋ : ZMod 30) = ⌊z⌋
    · refine ⟨(⟨a,by constructor <;> omega⟩,⟨e,he⟩,⌊z⌋),?_⟩
      simp [offset,hx,hy]; unfold e; ring
    · refine ⟨(⟨a+b,by constructor <;> omega⟩,⟨e,he⟩,⌊z⌋),?_⟩
      simp [offset,hx,hy]; unfold e; ring
lemma hash_detect (p: ℕ) {x y z: ℝ} {a b: ℕ}
    (ha: 0<a) (hb: 0<b) (hab: a+b≤8)
    (h: |a*x+b*y - ((a:ℝ)+b)*z| ≤ 10) :
    ∃ f,(a: ZMod p)*hash p f x+b*hash p f y=(a+b)*hash p f z:= by
  obtain ⟨f,hf⟩ := exists_offset (a:= a) (b:= b) (x:= x) (y:= y) (z:= z)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hab) (by push_cast; exact h)
  have:= congrArg (fun i: ℤ => (i: ZMod p)) hf
  push_cast at this
  exact ⟨f,this⟩
end Thin
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.EllipticRank.Low.SpliceProd
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G: Scale} {I: NSA.Obj} [h: G.Small I] : (⊤ : Obs G).q.Small I:= topSmall
namespace Cable
variable {r: Reel}
def send (a: Cable r) {w} (f: r.K.Arr a.w w) : Cable r :=
  ⟨_,_,f.comp a.plug⟩
theorem legal_send: Legal (@send r) := by
  refine legal_fun fun _ x h => plot_fun fun _ s _ w => plot_fun fun _ t _ p => ?_
  have a := (h.reindex s).reindex t
  have j := legal_J.map a
  unfold send
  refine (plot_iff _).mpr ⟨w.reindex t,j,?_⟩
  exact ((((Knobs.Coherent.legal_comp.map (tapePi r (fun i => (x (s (t i))).small) j)).app
    (legal_w.map a)).app (w.reindex t)).app p).app (legal_plug.map a)
theorem send_edge (a: Cable r) {w} (f: r.K.Arr a.w w) (Z) :
    (send a f).edge Z=(a.edge Z).image f:= by
  dsimp only [send,edge]
  apply Zone.ext
  intro x
  simp [Zone.mem_image,HX.act_comp]
abbrev Two:= fixed Bool
abbrev west: Two:= std false
abbrev east: Two:= std true
theorem west_ne_east: west ≠ east:= fun e => Bool.false_ne_true (std_inj.mp e)
theorem cases_two (i: Two) : i=west ∨ i=east:= by
  obtain ⟨j,v,h⟩ := exists_rep_hy i
  apply (tr_or _ _ _ _ (h.eq_iff (rep_std j false)) (h.eq_iff (rep_std j true))).mpr
  exact .of_forall fun k => by cases v k <;> simp
def both (c: Two → Cable r) : Cable r :=
  (pi c).send
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east))
theorem legal_both: Legal (@both r) := by
  refine legal_fun fun P c h => ?_
  have w : Plot (fun i => fun j => (c i j).w) :=
    plot_fun fun _ t _ v => legal_w.map ((h.reindex t).app v)
  have u := legal_auto Two P
  have ar := legal_auto (r.K.arity (I:=Two)) P
  have x := ((Knobs.Coherent.legal_pi.map u).app ar).app w
  have e := ((Knobs.Coherent.legal_eval.map u).app ar).app w
  have a := legal_auto west P
  have b := legal_auto east P
  have q := ((legal_pi.map u).app (legal_auto (inferInstance : r.L.Small Two) P)).app h
  have m := ((((Knobs.Coherent.legal_pair.map (w.app a)).app (w.app b)).app x).app
    (e.app a)).app (e.app b)
  exact ((legal_send.map q).app ((Knobs.Coherent.legal_prod.map (w.app a)).app (w.app b))).app m
theorem both_edge {c: Two → Cable r} (hc: Legal c) (Z) :
    (both c).edge Z=((c west).edge Z).prod ((c east).edge Z) := by
  apply (send_edge (pi c)
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east)) Z).trans
  simp only [pi_edge _ hc]
  change (Zone.pi (fun i => (c i).edge Z)).image
    ((Knobs.eval _ west).pair (Knobs.eval _ east))=_
  have w : Legal (fun i => (c i).w) := legal_fun fun _ _ h => legal_w.map (hc.map h)
  have e : Legal (fun i => (c i).edge Z) :=
    legal_fun fun _ _ h => (legal_edge.map (hc.map h)).app (legal_auto Z).plot
  apply Zone.ext
  intro y
  rw [Zone.mem_image,Zone.mem_prod]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Zone.mem_pi w e] at hx
    simpa [HX.act_pair] using And.intro (hx west) (hx east)
  · rintro ⟨h,k⟩
    refine ⟨r.C.act (Knobs.single _ west) y.fst+r.C.act (Knobs.single _ east) y.snd,
      (Zone.mem_pi w e).mpr (fun i => ?_),?_⟩
    · rcases cases_two i with rfl|rfl
      <;> simp (disch:= first | exact west_ne_east | exact west_ne_east.symm | exact w) [h,k]
    · apply Pin.ext <;> simp (disch:= first | exact west_ne_east | exact west_ne_east.symm | exact w)
open Classical
def laid (a b: Cable r) (i: Two) : Cable r:= if i=west then a else b
theorem legal_laid: Legal (@laid r) := by
  refine legal_fun fun _ _ a => plot_fun fun _ s _ b => plot_fun fun _ t _ i => ?_
  exact plot_ite (((legal_internal_eq.map (legal_auto Two).plot).app i).app (legal_auto west).plot) ((a.reindex s).reindex t) (b.reindex t)
theorem laid_w (a b: Cable r) : laid a b west=a:= by simp [laid]
theorem laid_e (a b: Cable r) : laid a b east=b:= by simp [laid,Ne.symm west_ne_east]
def prod (a b: Cable r) : Cable r :=
  (both (laid a b)).force (Knobs.prod a.w b.w) (by
    change Knobs.prod (laid a b west).w (laid a b east).w=_
    rw [laid_w,laid_e])
theorem legal_prod: Legal (@prod r) := by
  refine legal_fun fun _ _ u => plot_fun fun _ s _ v => ?_
  have a := u.reindex s
  unfold prod
  exact ((legal_force.map (legal_both.map ((legal_laid.map a).app v))).app
    ((Knobs.Coherent.legal_prod.map (legal_w.map a)).app (legal_w.map v))).app (plot_proof _)
theorem prod_edge (a b: Cable r) (Z) :
    (prod a b).edge Z=(a.edge Z).prod (b.edge Z) := by
  refine eq_of_heq ((edge_congr _ (both <| laid a b) (force_eq ..) Z).trans ?_)
  refine (heq_of_eq (both_edge (c:= laid a b) ((legal_laid.app (legal_auto a)).app (legal_auto b)) Z)).trans ?_
  suffices ∀ a' b' : Cable r,a' = a → b' = b →
      HEq ((a'.edge Z).prod (b'.edge Z)) ((a.edge Z).prod (b.edge Z)) from
    this _ _ (laid_w a b) (laid_e a b)
  rintro _ _ rfl rfl; rfl
end Cable
end OAI.NumberTheory.EllipticRank.Low
end
end
-- OAI.NumberTheory.EllipticRank.Low.SpliceArr
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance {G: Scale} {I: NSA.Obj} [h: G.Small I] : (⊤ : Obs G).q.Small I:= topSmall
section
variable {I: NSA.Obj.{0}} {G: Scale} [G.Small I]
open IPred
def restrictPredicate (q p: IPred I) : IPred I :=
  (ipack (fun i => hmap₂ And (q i) (p i)))
private theorem restrictEq (q p:IPred I) :
    restrictPredicate q p = ppred (fun i => i ∈ q ∧ i ∈ p) := by
  have k (u v:Hy Prop) : hmap₂ And u v = std (Truth u ∧ Truth v) := by
    rw [← P743Read.mapStd₂ And, std_truth, std_truth]
    rfl
  unfold restrictPredicate ppred
  exact congrArg ipack (funext fun i => k (q i) (p i))
include G in
private theorem restrictMem (q p:IPred I) (i:I) : i ∈ restrictPredicate q p ↔ i ∈ q ∧ i ∈ p := by
  letI := Scale.Small.testable G I
  rw [restrictEq]
  exact mem_ppred (legal_fun fun _ _ u =>
    (legal_and.map (legal_truth.map ((legal_ieval_const q).map u))).app
      (legal_truth.map ((legal_ieval_const p).map u))) i
theorem telescope_to (q: IPred I) (μ: IPred I → G.R)
    (h: ∀ p i,i ∉ p → μ (plus i p)≤μ p)
    (hm: Legal μ:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    μ q≤μ emptyP:= by
  letI := Scale.Small.testable G I
  have l : Legal (restrictPredicate q) := by
    refine legal_fun fun P p hp => ?_
    simp only [restrictEq]
    letI : ∀ _ : P, Testable I := fun _ => inferInstance
    refine plot_ppred (A:=fun _ : P => I) (legal_auto I P) ?_
    refine plot_fun fun J r _ u => ?_
    have m := (((legal_ieval.map (legal_auto I J)).app
      (legal_auto (fixed Prop) J)).app (hp.reindex r)).app u
    exact (legal_and.map (legal_truth.map ((legal_ieval_const q).map u))).app (legal_truth.map m)
  have left:restrictPredicate q fullP=q:=ipred_ext fun i=>by simp [restrictMem (G:=G)]
  have right:restrictPredicate q emptyP=emptyP:=ipred_ext fun i=>by simp [restrictMem (G:=G)]
  conv_lhs => rw [← left]
  rw [← right]
  refine ipred_telescope (fun p => μ (restrictPredicate q p)) ?_
    (legal_fun fun _ _ u => hm.map (l.map u))
  intro p i hi
  by_cases s:i∈q
  · have e : restrictPredicate q (plus i p) = plus i (restrictPredicate q p) := by
      apply ipred_ext
      intro j
      simp only [restrictMem (G:=G),mem_plus]
      by_cases eq:j=i
      · subst j; simp [s]
      · simp [eq]
    rw [e]
    exact h _ _ fun v => hi ((restrictMem (G:=G) q p i).mp v).2
  · have e : restrictPredicate q (plus i p) = restrictPredicate q p := by
      apply ipred_ext
      intro j
      simp only [restrictMem (G:=G),mem_plus]
      by_cases eq:j=i
      · subst j; simp [s]
      · simp [eq]
    exact (congrArg μ e).le
open Zone
theorem image_subtotal_le {K: Sig G} {C: HX G K} {A: K.Wire} (U: C.Zone A)
    (q: IPred I) :
    (pi (fun _: I => U)).image (Knobs.subtotal A q)≤U:= by
  letI := G.small_hFinite I
  letI := Scale.Small.testable G I
  let P:= pi (fun _: I => U)
  let Z (p: IPred I) := U ⊔ P.image (Knobs.subtotal A p)
  have step (p: IPred I) (i: I) (hi: i ∉ p) : Z (IPred.plus i p)≤Z p:= by
    apply sup_le le_sup_left
    rw [image_le_iff]
    intro x hx
    rw [Knobs.Coherent.subtotal_plus A hi,act_add_map,Pin.act_eval]
    exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
  have bot: Z IPred.emptyP≤U:= by
    apply sup_le le_rfl
    rw [image_le_iff]
    simp [Knobs.Coherent.subtotal_empty]
  have l : Legal (fun p => (Z p).dim) := by
    refine legal_fun fun T _ v => ?_
    have a := legal_auto A T
    have s := (((Knobs.Coherent.legal_subtotal.map (legal_auto I T)).app
      (legal_auto (K.arity (I:=I)) T)).app a).app v
    have y := (((Zone.legal_image.map (legal_auto (Knobs.pi (fun _ : I => A)) T)).app a).app
      (legal_auto P T)).app s
    exact (Zone.legal_dim.map a).app (((Zone.legal_sup.map a).app (legal_auto U T)).app y)
  have eq: U=Z q:= by
    apply eq_of_le_of_dim_ge le_sup_left
    exact (telescope_to q (fun p => (Z p).dim)
      (fun p i hi => dim_mono (step p i hi)) l).trans (dim_mono bot)
  exact le_trans (b:= Z q) le_sup_right eq.ge
end
namespace Cable
variable {r: Reel} {a b c: Cable r} {I: NSA.Obj.{0}}
def Takes (a b: Cable r) (f: r.K.Arr a.w b.w) : Prop :=
  ∀ Z: r.C.Zone r.tape.wire,Z=r.tape.num ∨ Z=r.tape.den →
    ∀ x: r.C.Pin ⊤ a.w,((a.edge Z).contains x) → ((b.edge Z).contains (r.C.act f x))
def taking (a b: Cable r) : AddSubgroup (r.K.Arr a.w b.w) := {
  carrier:= { f | Takes a b f }
  zero_mem' := by intro Z h x hx; simp,add_mem' {f g} hf hg Z h x hx:= by
    rw [HX.act_add_map]
    exact Zone.add_mem _ (hf Z h x hx) (hg Z h x hx)
  neg_mem' {f} hf Z h x hx:= by
    simpa using (hf Z h x hx) }
abbrev Link (a b: Cable r) : Type:= taking a b
def baseMap (f: Link a b) : r.K.Arr a.w b.w:= f.1
theorem baseTakes (f: Link a b) : Takes a b (baseMap f) := f.2
theorem byBase {f g: Link a b} (e: baseMap f=baseMap g) :
    f=g:= Subtype.ext e
theorem legal_base: Legal (@baseMap r) := legal_fun fun _ _ _ =>
  plot_fun fun _ _ _ _ => plot_fun fun _ _ _ h => h
theorem plotLink {P: Probe} {a b: P → Cable r} {f: ∀ p,Link (a p) (b p)}
    (h: Plot (fun p => baseMap (f p))) : Plot f:= h
def clasp (a b: Cable r) (f: r.K.Arr a.w b.w) (h: Takes a b f) : Link a b:= ⟨f,h⟩
theorem legal_clasp: Legal (@clasp r) := legal_fun fun _ _ _ =>
  plot_fun fun _ _ _ _ => plot_fun fun _ _ _ h => plot_fun fun _ t _ _ => h.reindex t
def id (a: Cable r) : Link a a :=
  clasp _ _ (Knobs.id _) (by intro Z h x hx; simpa)
def comp (g: Link b c) (f: Link a b) : Link a c :=
  clasp _ _ ((baseMap g).comp (baseMap f)) (by
    intro Z h x hx; rw [HX.act_comp]; exact baseTakes g Z h _ (baseTakes f Z h x hx))
theorem prod_w (a b: Cable r) : (prod a b).w=Knobs.prod a.w b.w:= rfl
theorem pi_w (c: I → Cable r) : (pi c).w=Knobs.pi (fun i => (c i).w) := rfl
def pair (f: Link c a) (g: Link c b) : Link c (prod a b) :=
  clasp _ _ ((baseMap f).pair (baseMap g)) (by
    intro Z h x hx
    rw [prod_edge]
    dsimp only [prod_w]
    simpa using And.intro (baseTakes f Z h x hx) (baseTakes g Z h x hx))
def fst (a b: Cable r) : Link (prod a b) a :=
  clasp _ _ (Knobs.fst a.w b.w) (by intro Z h x hx; rw [prod_edge] at hx; exact (Zone.mem_prod.mp hx).1)
def snd (a b: Cable r) : Link (prod a b) b :=
  clasp _ _ (Knobs.snd a.w b.w) (by intro Z h x hx; rw [prod_edge] at hx; exact (Zone.mem_prod.mp hx).2)
def inl (a b: Cable r) : Link a (prod a b) :=
  clasp _ _ (Knobs.inl a.w b.w) (by intro Z h x hx; rw [prod_edge]; dsimp only [prod_w]; simpa)
def inr (a b: Cable r) : Link b (prod a b) :=
  clasp _ _ (Knobs.inr a.w b.w) (by intro Z h x hx; rw [prod_edge]; dsimp only [prod_w]; simpa)
open Classical in
def touch (a b: Cable r) (f: r.K.Arr a.w b.w) : Link a b :=
  if h: Takes a b f then clasp a b f h else 0
theorem touch_map {f} (h: Takes a b f) : baseMap (touch a b f)=f:= by
  rw [touch,dite_eq_left h]; rfl
variable {A: I → Cable r}
def tuple (f: ∀ i,Link a (A i)) : Link a (pi A) :=
  touch _ _ (Knobs.tuple (fun i => baseMap (f i)))
def eval (A: I → Cable r) (i: I) : Link (pi A) (A i) :=
  touch _ _ (Knobs.eval (fun i => (A i).w) i)
def single (A: I → Cable r) (i: I) : Link (A i) (pi A) :=
  touch _ _ (Knobs.single (fun i => (A i).w) i)
def diag (I: NSA.Obj.{0}) (a: Cable r) : Link a (pi (fun _: I => a)) :=
  touch _ _ (Knobs.diag I _)
def subtotal (a: Cable r) (p: IPred I) : Link (pi (fun _: I => a)) a :=
  touch _ _ (Knobs.subtotal a.w p)
variable [r.L.Small I]
theorem tuple_map {f: ∀ i,Link a (A i)} (hA: Legal A) (hf: Legal f) :
    baseMap (tuple f)=Knobs.tuple (fun i => baseMap (f i)) := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA]
  dsimp only [pi_w]
  have w : Legal (fun i => (A i).w) := legal_fun fun _ _ u => legal_w.map (hA.map u)
  have z : Legal (fun i => (A i).edge Z) :=
    legal_fun fun _ _ u => (legal_edge.map (hA.map u)).app (legal_auto Z).plot
  have t : Legal (fun i => baseMap (f i)) :=
    legal_fun fun _ _ u => ((legal_base.map (legal_auto a).plot).app (hA.map u)).app (hf.map u)
  rw [Zone.mem_pi w z]
  intro i
  rw [Pin.eval_act_tuple w t]
  exact baseTakes (f i) Z h x hx
theorem eval_map (hA: Legal A) (i: I) :
    baseMap (eval A i)=Knobs.eval (fun i => (A i).w) i:= by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA] at hx
  exact Zone.eval_mem hx i
theorem single_map (hA: Legal A) (i: I) :
    baseMap (single A i)=Knobs.single (fun i => (A i).w) i:= by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA]
  dsimp only [pi_w]
  have w : Legal (fun i => (A i).w) := legal_fun fun _ _ u => legal_w.map (hA.map u)
  have z : Legal (fun i => (A i).edge Z) :=
    legal_fun fun _ _ u => (legal_edge.map (hA.map u)).app (legal_auto Z).plot
  rw [Zone.mem_pi w z]
  intro j
  by_cases e: j=i
  · subst j
    rw [Pin.eval_act_single_self w]
    exact hx
  · rw [Pin.eval_act_single_of_ne e w]
    simp
private theorem edgeSame (I:NSA.Obj.{0}) [r.L.Small I] (a:Cable r) (Z:r.C.Zone r.tape.wire) :
    (pi (fun _:I => a)).edge Z=Zone.pi (fun _:I => a.edge Z) := by
  have h : Legal (fun _ : I => a) := legal_fun fun _ _ _ => (legal_auto a).plot
  exact pi_edge (fun _ : I => a) h Z
theorem diag_map: baseMap (diag I a)=Knobs.diag I a.w:= by
  refine touch_map (a:=a) (b:=pi (fun _:I => a)) (f:=Knobs.diag I a.w) ?_
  intro Z h x hx
  rw [edgeSame I a Z]
  have w : Legal (fun _ : I => a.w) := legal_fun fun _ _ _ => (legal_auto a.w).plot
  have z : Legal (fun _ : I => a.edge Z) := legal_fun fun _ _ _ => (legal_auto (a.edge Z)).plot
  refine (Zone.mem_pi w z).mpr fun i => ?_
  change (a.edge Z).contains (r.C.act (Knobs.eval (fun _:I => a.w) i)
    (r.C.act (Knobs.diag I a.w) x))
  rw [← r.C.act_comp,Knobs.Coherent.eval_diag,r.C.act_id]
  exact hx
theorem subtotal_map (p: IPred I) :
    baseMap (subtotal a p)=Knobs.subtotal a.w p:= by
  refine touch_map (a:=pi (fun _:I => a)) (b:=a) (f:=Knobs.subtotal a.w p) ?_
  intro Z h x hx
  rw [edgeSame I a Z] at hx
  exact image_subtotal_le (a.edge Z) p (Zone.act_mem_image (Knobs.subtotal a.w p) hx)
end Cable
end OAI.NumberTheory.EllipticRank.Low
end
end
