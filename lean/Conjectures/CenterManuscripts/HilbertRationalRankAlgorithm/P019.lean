import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Initial_Area_Path
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Jets_Rank
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Dense
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Tensor_Lex
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Alphabet
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_PNT
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Pas_Mahler_Core
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Arch_Stripe
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Bundle_Relax
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Edge_Moment
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Pad_Transport
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Tensor_Grids
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_ShaFiniteness_Tape_Slope
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_ShaFiniteness_Tensor_Exposure
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_ShaFiniteness_Bundle_ScoreDiagonal
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_ShaFiniteness_Tape_History
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P005
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P018
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.Frobenius
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UnitInterval
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {κ₁: HX.Sig G} {D: HX G κ₁} {V: C.Obj}
variable {W: D.Obj}
section
variable (X: V.Flag) (Y: W.Flag) (h: V.Sub→W.Sub→G.R)
def diff (t):= h (X.cut t) (Y.cut t) - h ((0: V.Flag).cut t) ((0: W.Flag).cut t)
lemma legal_diff: Legal (@diff G κ C κ₁ D):= by
  refine legal_fun fun _ v₀ hv₀=>plot_fun fun _ R1 w₀ hw₀ =>
    plot_fun fun _ R2 x₀ hx₀=>plot_fun fun _ R3 y₀ hy₀ =>
    plot_fun fun _ R4 f₀ hf₀=>plot_fun fun P R5 z₀ hz₀ => ?_
  have hv:= (((((hv₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5)
  have hw:= ((((hw₀.reindex R2).reindex R3).reindex R4).reindex R5)
  have hx:= (((hx₀.reindex R3).reindex R4).reindex R5)
  have hy:= ((hy₀.reindex R4).reindex R5)
  have hf:= (hf₀.reindex R5)
  have hz:= hz₀
  have a:= legal_cut.map hv
  have b:= legal_cut.map hw
  exact (Scale.legal_sub.map ((hf.app ((a.app hx).app hz)).app ((b.app hy).app hz))).app
    ((hf.app ((a.app (legal_zero.map hv)).app hz)).app ((b.app (legal_zero.map hw)).app hz))
lemma diff_on {a b} (hx: X.Within a b) (hy: Y.Within a b)
    (l: a≤0) (r: 0≤b): VanishesOutside (X.diff Y h) a b:= by
  intro t k
  unfold diff
  rcases le_or_gt t a with e | e
  · simp [hx.low e,hy.low e,e.trans l]
  · have g: b<t:= not_le.mp fun f=>k ⟨e,f⟩
    simp [hx.high g,hy.high g,not_le.mpr (r.trans_lt g)]
def crossDensity (lh: Legal h): Piece G :=
  ⟨_,((((legal_diff.app (legal_auto V)).app (legal_auto W)).app (legal_auto X)).app
    (legal_auto Y)).app lh,
    let ⟨_,m,p,x⟩:= X.exists_box
    let ⟨_,n,q,y⟩:= Y.exists_box
    ⟨_,m.max n,diff_on X Y h (x.mono (le_max_left ..)) (y.mono (le_max_right ..))
      (neg_nonpos.mpr (p.trans (le_max_left ..))) (q.trans (le_max_right ..))⟩⟩
lemma legal_crossDensity: Legal (@crossDensity G κ C κ₁ D):= by
  refine legal_fun fun _ v₀ hv₀=>plot_fun fun _ R1 w₀ hw₀ =>
    plot_fun fun _ R2 x₀ hx₀=>plot_fun fun _ R3 y₀ hy₀ =>
    plot_fun fun _ R4 f₀ hf₀=>plot_fun fun I R5 l₀ hl₀ => ?_
  have hv:= (((((hv₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5)
  have hw:= ((((hw₀.reindex R2).reindex R3).reindex R4).reindex R5)
  have hx:= (((hx₀.reindex R3).reindex R4).reindex R5)
  have hy:= ((hy₀.reindex R4).reindex R5)
  have hf:= (hf₀.reindex R5)
  obtain ⟨_,m,p,s⟩:= boxes hx.asLegal
  obtain ⟨_,n,q,r⟩:= boxes hy.asLegal
  rw [plot_iff_legal,Piece.legal_iff (I:= I)]
  exact ⟨(((((legal_diff.map hv).app hw).app hx).app hy).app hf).asLegal,_,m.max n,fun i =>
    diff_on _ _ _ ((s i).mono (le_max_left ..)) ((r i).mono (le_max_right ..))
      (neg_nonpos.mpr (p.trans (le_max_left ..))) (q.trans (le_max_right ..))⟩
lemma crossDensity_val (lh t): X.crossDensity Y h lh t =
    h (X.cut t) (Y.cut t) - h ((0: V.Flag).cut t) ((0: W.Flag).cut t):= rfl
open Classical in
def cross:= if l: Legal h then (X.crossDensity Y h l).integral else 0
lemma cross_layer (l: Legal h) :
    X.cross Y h=(X.crossDensity Y h l).integral:= dite_eq_left l
lemma legal_cross: Legal (@cross G κ C κ₁ D):= by
  refine legal_fun fun _ v₀ hv₀=>plot_fun fun _ R1 w₀ hw₀ =>
    plot_fun fun _ R2 x₀ hx₀=>plot_fun fun _ R3 y₀ hy₀ =>
    plot_fun fun I R4 f₀ hf₀ => ?_
  have hv:= ((((hv₀.reindex R1).reindex R2).reindex R3).reindex R4)
  have hw:= (((hw₀.reindex R2).reindex R3).reindex R4)
  have hx:= ((hx₀.reindex R3).reindex R4)
  have hy:= (hy₀.reindex R4)
  have hf:= hf₀
  rw [funext fun i=>cross_layer _ _ _ (hf.legal i)]
  exact Piece.legal_integral.map ((((((legal_crossDensity.map hv).app hw).app hx).app hy).app
    hf).app (plot_proof _))
end
variable (X: V.Flag) (h: V.Sub→G.R)
def lift:= X.cross X (fun x _=>h x)
lemma legal_lift: Legal (@lift G κ C):= by
  refine legal_fun fun _ v₀ hv₀=>plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun I R2 f₀ hf₀ => ?_
  have hv:= ((hv₀.reindex R1).reindex R2)
  have hx:= (hx₀.reindex R2)
  let f:= fun j: I=>f₀ j
  have hf:= hf₀
  exact ((((legal_cross.map hv).app hv).app hx).app hx).app
    (plot_fun fun _ r _ k=>plot_fun fun _ q _ _ =>
      ((hf.reindex r).reindex q).app (k.reindex q))
def density (lh: Legal h):= X.crossDensity X (fun x _=>h x) (legal_fun fun _ _ a=>plot_fun fun _ r _ _=>lh.map (a.reindex r))
lemma legal_density: Legal (@density G κ C):= by
  refine legal_fun fun _ v₀ hv₀=>plot_fun fun _ R1 x₀ hx₀ =>
    plot_fun fun _ R2 f₀ hf₀=>plot_fun fun I R3 l₀ hl₀ => ?_
  have hv:= (((hv₀.reindex R1).reindex R2).reindex R3)
  have hx:= ((hx₀.reindex R2).reindex R3)
  let f:= fun j: I=>f₀ (R3 j)
  have hf:= (hf₀.reindex R3)
  let l:= fun j: I=>l₀ j
  have k: Plot (fun i:I=>fun a (_: (v₀ (R1 (R2 (R3 i)))).Sub)=>f i a) :=
    plot_fun fun _ r _ k=>plot_fun fun _ q _ _ =>
      ((hf.reindex r).reindex q).app (k.reindex q)
  unfold density
  exact (((((legal_crossDensity.map hv).app hv).app hx).app hx).app k).app (plot_proof _)
lemma lift_layer (lh: Legal h) :
    X.lift h=(X.density h lh).integral :=
  cross_layer ..
lemma density_val (lh t) :
    X.density h lh t=h (X.cut t) - h ((0: V.Flag).cut t):= rfl
lemma lift_const (a ma) (lh: Legal h:= by assumption) :
    (V.const a ma).lift h=G.res a*(h ⊤ - h ⊥):= by
  rw [← Piece.integral_stair _ ma]
  rw [lift_layer _ _ lh]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  rw [density_val,Piece.stair_val,cut_const,cut_zero]
  split_ifs <;> ring
@[simp] theorem lift_zero: (0: V.Flag).lift h=0:= by
  rw [lift,cross];split
  · rw [← Piece.integral_zero]
    apply congrArg Piece.integral;apply Piece.ext;intro t
    rw [crossDensity_val,Piece.zero_val,sub_self]
  · rfl
lemma lift_add (k) (lh: Legal h:= by assumption) (lk: Legal k:= by assumption) :
    X.lift (fun x=>h x+k x)=X.lift h+X.lift k:= by
  have l: Legal (fun x=>h x+k x):= legal_fun fun _ _ a=>(Scale.legal_add.map (lh.map a)).app (lk.map a)
  rw [lift_layer _ _ l,lift_layer _ _ lh,lift_layer _ _ lk,← Piece.integral_add]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  simp only [Piece.add_val,density_val]
  ring
lemma lift_neg (lh: Legal h:= by assumption) :
    X.lift (fun x => -h x) = -X.lift h:= by
  have l: Legal (fun x => -h x):= legal_fun fun _ _ a=>Scale.legal_neg.map (lh.map a)
  rw [lift_layer _ _ l,lift_layer _ _ lh,← Piece.integral_neg]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  simp only [Piece.neg_val,density_val]
  ring
lemma lift_sub (k) (lh: Legal h:= by assumption) (lk: Legal k:= by assumption) :
    X.lift (fun x=>h x - k x)=X.lift h - X.lift k:= by
  have l: Legal (fun x=>h x - k x):= legal_fun fun _ _ a=>(Scale.legal_sub.map (lh.map a)).app (lk.map a)
  rw [lift_layer _ _ l,lift_layer _ _ lh,lift_layer _ _ lk,← Piece.integral_sub]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  simp only [Piece.sub_val,density_val]
  ring
lemma lift_mul (c: G.R) (lh: Legal h:= by assumption) :
    X.lift (fun x=>c*h x)=c*X.lift h:= by
  have l: Legal (fun x=>c*h x):= legal_fun fun _ _ a=>(Scale.legal_mul.map (legal_auto c _)).app (lh.map a)
  rw [lift_layer _ _ l,lift_layer _ _ lh,← Piece.integral_smul]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  simp only [Piece.smul_val,density_val]
  ring
lemma lift_div (c: G.R) (lh: Legal h:= by assumption) :
    X.lift (fun x=>h x/c)=X.lift h/c:= by
  have l: Legal (fun x=>h x/c):= legal_fun fun _ _ a=>(Scale.legal_div_const c).map (lh.map a)
  rw [lift_layer _ _ l,lift_layer _ _ lh,← Piece.integral_div]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  simp only [Piece.div_val,density_val]
  ring
lemma lift_mix {I: NSA.Obj.{0}} (μ: HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (f: I→V.Sub→G.R) (lf: Legal f:= by assumption) :
    X.lift (fun x=>reval μ (fun i=>f i x)) =
      reval μ (fun i=>X.lift (f i)):= by
  have l: Legal (fun x=>reval μ (fun i=>f i x)) :=
    legal_fun fun _ _ z=>plot_reval (legal_auto I _) (legal_auto μ _)
      (plot_fun fun _ r _ a=>(lf.map a).app (z.reindex r))
  have k (i: I):= (lf.app (legal_auto i))
  have d: Legal (fun i=>X.density (f i) (k i)) :=
    legal_fun fun _ _ a=>(((legal_density.map (legal_auto V _)).app
      (legal_auto X _)).app (lf.map a)).app (plot_proof _)
  rw [lift_layer _ _ l,funext (fun i=>lift_layer X (f i) (k i)),← Piece.integral_mix _ _ d]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  simp only [density_val,Piece.Layer.mix_val]
  exact (reval_sub μ (legal_fun fun _ _ a=>(lf.map a).app (legal_auto _ _))
    (legal_fun fun _ _ a=>(lf.map a).app (legal_auto _ _))).symm
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
namespace OAI.NumberTheory.RankCircuits.NSA
variable {G: Scale} {κ: HX.Sig G}
def Piece.window (a b: (fixed ℝ)) (ma: G.Mod a) (mb: G.Mod b)
    (f: (fixed ℝ)→G.R) (l: Legal f) :=
  Piece.make (fun t=>if a<t∧t≤b then f t else 0)
    (legal_fun fun _ _ z=>plot_ite (Piece.bandPlot (legal_auto a _) (legal_auto b _) z)
      (l.map z) (legal_auto _ _))
    a b ma mb (fun _ h=>ite_eq_right h)
lemma Piece.legal_window: Legal (@window G):= by
  refine legal_fun fun _ a₀ ha₀=>plot_fun fun _ R1 b₀ hb₀ =>
    plot_fun fun _ R2 m₀ hm₀=>plot_fun fun _ R3 n₀ hn₀ =>
    plot_fun fun _ R4 f₀ hf₀=>plot_fun fun I R5 l₀ hl₀ => ?_
  let a:= fun j: I=>a₀ (R1 (R2 (R3 (R4 (R5 j)))))
  have ha:= (((((ha₀.reindex R1).reindex R2).reindex R3).reindex R4).reindex R5)
  let b:= fun j: I=>b₀ (R2 (R3 (R4 (R5 j))))
  have hb:= ((((hb₀.reindex R2).reindex R3).reindex R4).reindex R5)
  have hm:= (((hm₀.reindex R3).reindex R4).reindex R5)
  have hn:= ((hn₀.reindex R4).reindex R5)
  let f:= fun j: I=>f₀ (R5 j)
  have hf:= (hf₀.reindex R5)
  have z: Plot (fun i:I=>fun t=>if a i<t∧t≤b i then f i t else 0) :=
    plot_fun fun _ r _ k=>plot_ite (Piece.bandPlot (ha.reindex r) (hb.reindex r) k)
      ((hf.reindex r).app k) (legal_auto _ _)
  unfold Piece.window
  exact ((((((Piece.legal_make.map z).app (plot_proof _)).app ha).app hb).app hm).app hn).app (plot_proof _)
lemma Piece.window_val (a b ma mb) (f: (fixed ℝ)→G.R) (l t) :
    Piece.window a b ma mb f l t=if a<t∧t≤b then f t else 0:= rfl
def lineInt (a b: (fixed ℝ)) (f: (fixed ℝ)→G.R)
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) :=
  reval (G.line a b ma mb) f
lemma legal_lineInt: Legal (@lineInt G):= by
  refine legal_fun fun _ a₀ ha₀=>plot_fun fun _ R1 b₀ hb₀ =>
    plot_fun fun _ R2 f₀ hf₀=>plot_fun fun _ R3 m₀ hm₀ =>
    plot_fun fun I R4 n₀ hn₀ => ?_
  have ha:= ((((ha₀.reindex R1).reindex R2).reindex R3).reindex R4)
  have hb:= (((hb₀.reindex R2).reindex R3).reindex R4)
  have hf:= ((hf₀.reindex R3).reindex R4)
  have hm:= (hm₀.reindex R4)
  have hn:= hn₀
  exact plot_reval (legal_auto (fixed ℝ) I)
    ((((Scale.legal_line.map ha).app hb).app hm).app hn) hf
open Tally in
lemma lineInt_layer (a b) (f: (fixed ℝ)→G.R) (ma mb) (l: Legal f) :
    lineInt a b f ma mb=(Piece.window a b ma mb f l).integral:= by
  rw [lineInt,Piece.integral_eq ma mb (fun _ h=>ite_eq_right h)]
  refine reval_congr _ l (Piece.window a b ma mb f l).lv ?_
  intro t ht;exact (ite_eq_left (Scale.line_supp ht)).symm
open Growth in
lemma lineInt_const {a b: (fixed ℝ)} (h: a≤b) (x: G.R) {ma mb} :
    lineInt a b (fun _=>x) ma mb=(G.res b - G.res a)*x:= by
  rw [lineInt,Scale.reval_line_const,max_eq_left (sub_nonneg.mpr (Piece.resMonoSand ma mb h))]
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {κ₁: HX.Sig G} {D: HX G κ₁} {V: C.Obj} {W: D.Obj}
variable {X: V.Flag} {Y: W.Flag} {a b: (fixed ℝ)}
lemma Within.cross (hx: X.Within a b) (hy: Y.Within a b) (e: a≤b)
    (h: V.Sub→W.Sub→G.R)
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _)
    (l: Legal h:= by assumption) :
    X.cross Y h =
      G.res a*h ⊤ ⊤ - G.res b*h ⊥ ⊥ +
      lineInt a b (fun t=>h (X.cut t) (Y.cut t)) ma mb:= by
  rw [← Piece.integral_stair _ ma, ← Piece.integral_stair _ mb]
  have k: Legal (fun t=>h (X.cut t) (Y.cut t)) :=
    legal_fun fun _ _ a=>(l.map (X.legal.map a)).app (Y.legal.map a)
  rw [cross_layer _ _ _ l,lineInt_layer a b _ ma mb k,← Piece.integral_sub,← Piece.integral_add]
  apply congrArg Piece.integral;apply Piece.ext;intro t
  simp only [crossDensity_val,Piece.add_val,Piece.sub_val,Piece.stair_val,Piece.window_val,cut_zero]
  rcases le_or_gt t a with lo | lo
  · rw [hx.low lo,hy.low lo,ite_eq_left lo,ite_eq_left (lo.trans e),
      ite_eq_right (mt And.left (not_lt.mpr lo))]
    split <;> ring
  rw [ite_eq_right (not_le.mpr lo)]
  rcases le_or_gt t b with hi | hi
  · rw [ite_eq_left hi,ite_eq_left (And.intro lo hi)];split <;> ring
  · rw [hx.high hi,hy.high hi,ite_eq_right (not_le.mpr hi),
      ite_eq_right (mt And.right (not_le.mpr hi))]
    split <;> ring
lemma Within.lift (hx: X.Within a b) (e: a≤b) (h: V.Sub→G.R)
    (ma: G.Mod a:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _) (mb: G.Mod b:= by first | assumption | exact Scale.mod_zero _ | exact Scale.mod_one _)
    (l: Legal h:= by assumption) :
    X.lift h=G.res a*h ⊤ - G.res b*h ⊥ + lineInt a b (fun t=>h (X.cut t)) ma mb :=
  hx.cross hx e (fun x _=>h x) ma mb
    (legal_fun fun _ _ z=>plot_fun fun _ r _ _=>l.map (z.reindex r))
lemma lift_comm (X: V.Flag) (Y: W.Flag) (h: V.Sub→W.Sub→G.R)
    (l: Legal h:= by assumption) :
    X.lift (fun x=>Y.lift (fun y=>h x y)) =
      Y.lift (fun y=>X.lift (fun x=>h x y)):= by
  obtain ⟨r,m,e,hx⟩:= X.exists_box
  have w: X.Within (-r) r:= hx
  have z: -r≤r:= neg_le_self e
  have a: Legal (fun x=>Y.lift (fun y=>h x y)) :=
    legal_fun fun _ _ k=>((legal_lift.map (legal_auto W _)).app (legal_auto Y _)).app (l.map k)
  have b (y): Legal (fun x=>h x y) :=
    legal_fun fun _ _ k=>(l.map k).app (legal_auto y _)
  have c: Legal (fun t y=>h (X.cut t) y):= legal_fun fun _ _ k=>l.map (X.legal.map k)
  rw [w.lift z _ m.neg m a,funext fun y=>w.lift z (fun x=>h x y) m.neg m (b y)]
  unfold lineInt
  have l₀:= l.app (legal_auto (⊤: V.Sub))
  have l₁:= l.app (legal_auto (⊥: V.Sub))
  have l₂: Legal (fun y=>G.res (-r)*h ⊤ y) :=
    legal_fun fun _ _ p=>(Scale.legal_mul.map (legal_auto _ _)).app (l₀.map p)
  have l₃: Legal (fun y=>G.res r*h ⊥ y) :=
    legal_fun fun _ _ p=>(Scale.legal_mul.map (legal_auto _ _)).app (l₁.map p)
  have l₄: Legal (fun y=>G.res (-r)*h ⊤ y - G.res r*h ⊥ y) :=
    legal_fun fun _ _ p=>(Scale.legal_sub.map (l₂.map p)).app (l₃.map p)
  have l₅: Legal (fun y=>reval (G.line (-r) r m.neg m) (fun t=>h (X.cut t) y)) :=
    legal_fun fun _ _ p=>plot_reval (legal_auto (fixed ℝ) _) (legal_auto (G.line (-r) r m.neg m) _)
      (plot_fun fun _ q _ t=>(c.map t).app (p.reindex q))
  rw [Y.lift_add _ _ l₄ l₅,Y.lift_sub _ _ l₂ l₃,Y.lift_mul _ _ l₀,Y.lift_mul _ _ l₁,
    Y.lift_mix _ (fun t y=>h (X.cut t) y) c]
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {W U:C.Obj} (X Y:V.Flag)
namespace Flag
def tr:=X.lift Sub.dim
lemma legal_tr:Legal (@tr G κ C):=by
  exact legal_fun fun _ _ v=>plot_fun fun _ r _ p =>
    ((legal_lift.map (v.reindex r)).app p).app (Sub.legal_dim.map (v.reindex r))
end Flag
def Flag.over:=X.cross Y Sub.leak
namespace Flag
def d₁:=X.over Y+Y.over X
def leak (X:V.Flag) (f:(Hom V W)) (Y:W.Flag) :=
  X.cross Y fun x y=>(f.image x).leak y
lemma legal_over:Legal (@Flag.over G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ p=>plot_fun fun _ q _ h => ?_
  have u:=(v.reindex r).reindex q
  exact ((((legal_cross.map u).app u).app (p.reindex q)).app h).app (Sub.legal_leak.map u)
lemma legal_d₁:Legal (@d₁ G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ p=>plot_fun fun _ q _ h => ?_
  have a:=legal_over.map ((v.reindex r).reindex q)
  exact (Scale.legal_add.map ((a.app (p.reindex q)).app h)).app ((a.app h).app (p.reindex q))
lemma legal_leak:Legal (@leak G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f=>plot_fun fun _ t _ h => ?_
  have a:=(((v.reindex r).reindex q).reindex s).reindex t
  have b:=((w.reindex q).reindex s).reindex t
  have m:=((Hom.legal_image.map a).app b).app (f.reindex t)
  exact ((((legal_cross.map a).app b).app ((p.reindex s).reindex t)).app h).app
    (plot_fun fun _ z _ e=>(Sub.legal_leak.map (b.reindex z)).app ((m.reindex z).app e))
def overDensity:=X.crossDensity Y Sub.leak (Sub.legal_leak.app (legal_auto V))
lemma legal_overDensity:Legal (@overDensity G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ p=>plot_fun fun _ q _ h => ?_
  have u:=(v.reindex r).reindex q
  unfold overDensity
  exact (((((legal_crossDensity.map u).app u).app (p.reindex q)).app h).app
    (Sub.legal_leak.map u)).app (plot_proof _)
lemma overDensity_val (t) :
    X.overDensity Y t=(X.cut t).leak (Y.cut t):=by
  rw [overDensity,crossDensity_val,Sub.leak_self,sub_zero]
lemma over_layer:X.over Y=(X.overDensity Y).integral :=
  cross_layer ..
def leakDensity (X:V.Flag) (f:(Hom V W)) (Y:W.Flag) :=
  X.crossDensity Y (fun x y=>(f.image x).leak y)
    (legal_fun fun P _ e=>(Sub.legal_leak.map (legal_auto W P)).app
      ((((Hom.legal_image.map (legal_auto V P)).app (legal_auto W P)).app (legal_auto f P)).app e))
lemma legal_leakDensity:Legal (@leakDensity G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f=>plot_fun fun _ t _ h => ?_
  have a:=(((v.reindex r).reindex q).reindex s).reindex t
  have b:=((w.reindex q).reindex s).reindex t
  have m:=((Hom.legal_image.map a).app b).app (f.reindex t)
  unfold leakDensity
  exact (((((legal_crossDensity.map a).app b).app ((p.reindex s).reindex t)).app h).app
    (plot_fun fun _ z _ e=>(Sub.legal_leak.map (b.reindex z)).app
      ((m.reindex z).app e))).app (plot_proof _)
lemma leakDensity_val (f:(Hom V W)) (Z:W.Flag) (t) :
    X.leakDensity f Z t=(f.image (X.cut t)).leak (Z.cut t):=by
  rw [leakDensity,crossDensity_val,cut_zero,cut_zero]
  split <;> simp
lemma leak_layer (f:(Hom V W)) (Z:W.Flag) :
    X.leak f Z=(X.leakDensity f Z).integral:=cross_layer ..
@[simp] theorem tr_zero:(0:V.Flag).tr=0:=lift_zero _
@[simp] theorem tr_const (a ma):(V.const a ma).tr=G.res a*V.dim:=by
  rw [tr,lift_const _ _ _ (Sub.legal_dim.app (legal_auto V))];simp
lemma tr_layer (P:V.Flag) :
    P.tr=(P.density Sub.dim (Sub.legal_dim.app (legal_auto V))).integral :=
  P.lift_layer _ _
lemma tr_sort:(X⊓Y).tr+(X⊔Y).tr=X.tr+Y.tr:=by
  simp only [tr_layer,← Piece.integral_add]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [Piece.add_val,density_val,cut_inf,cut_sup]
  linarith [Sub.dim_inf_add_sup (X.cut t) (Y.cut t)]
lemma over_eq:X.over Y=(X⊔Y).tr - Y.tr:=by
  rw [over_layer,tr_layer,tr_layer,← Piece.integral_sub]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [overDensity_val,Piece.sub_val,density_val,density_val,cut_sup,Sub.leak_eq]
  ring
lemma over_eq':X.over Y=X.tr - (X⊓Y).tr:=by
  rw [over_eq];linarith [X.tr_sort Y]
lemma over_nonneg:0≤X.over Y:=by
  rw [over_layer,← Piece.integral_zero]
  apply Piece.integral_le
  intro t
  simp only [Piece.zero_val,overDensity_val]
  exact Sub.leak_nonneg ..
lemma over_triangle (Z:V.Flag):X.over Z≤X.over Y+Y.over Z :=
  by
  rw [over_layer,over_layer,over_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,overDensity_val]
  exact Sub.leak_triangle ..
@[simp] theorem over_self:X.over X=0:=by rw [over_eq,sup_idem,sub_self]
lemma d₁_nonneg:0≤X.d₁ Y:=add_nonneg (over_nonneg ..) (over_nonneg ..)
lemma d₁_comm:X.d₁ Y=Y.d₁ X:=add_comm ..
@[simp] theorem d₁_self:X.d₁ X=0:=by simp [d₁]
lemma d₁_triangle (Z:V.Flag):X.d₁ Z≤X.d₁ Y+Y.d₁ Z:=by
  unfold d₁;linarith [X.over_triangle Y Z,Z.over_triangle Y X]
lemma over_le_d₁:X.over Y≤X.d₁ Y:=le_add_of_nonneg_right (over_nonneg ..)
lemma tr_sub_le_over:X.tr - Y.tr≤X.over Y:=by
  rw [over_eq]
  refine sub_le_sub ?_ le_rfl
  rw [tr_layer,tr_layer]
  apply Piece.integral_le
  intro t
  rw [density_val,density_val,cut_sup]
  exact sub_le_sub (Sub.dim_mono le_sup_left) le_rfl
variable {X Y}
lemma tr_mono (h:X≤Y):X.tr≤Y.tr :=
  by
  rw [tr_layer,tr_layer]
  apply Piece.integral_le
  intro t
  simp only [density_val]
  exact sub_le_sub (Sub.dim_mono (h t)) le_rfl
lemma over_of_le (h:X≤Y):X.over Y=0:=by rw [over_eq,sup_eq_right.mpr h,sub_self]
lemma over_mono_left (h:X≤Y) (Z):X.over Z≤Y.over Z :=
  by
  rw [over_layer,over_layer]
  apply Piece.integral_le
  intro t
  simp only [overDensity_val]
  exact Sub.leak_mono_left (h t) _
lemma over_anti_right (Z:V.Flag) (h:X≤Y):Z.over Y≤Z.over X :=
  by
  rw [over_layer,over_layer]
  apply Piece.integral_le
  intro t
  simp only [overDensity_val]
  exact Sub.leak_anti_right _ (h t)
lemma d₁_of_le (h:X≤Y):X.d₁ Y=Y.tr - X.tr:=by
  rw [d₁,over_of_le h,zero_add,over_eq,sup_eq_left.mpr h]
lemma dim_sort (x y z w:V.Sub) :
    (x⊓y).dim+(z⊓w).dim ≤
      (x⊓z⊓(y⊓w)).dim+((x⊔z)⊓(y⊔w)).dim:=by
  rw [← Sub.dim_inf_add_sup,inf_inf_inf_comm]
  exact add_le_add le_rfl (Sub.dim_mono (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right)))
lemma cut_leak_sort (x y z w:V.Sub) :
    (x⊓z).leak (y⊓w)+(x⊔z).leak (y⊔w)≤x.leak y+z.leak w:=by
  unfold Sub.leak;linarith [dim_sort x y z w,x.dim_inf_add_sup z]
lemma cut_image_leak_sort (f:(Hom V W)) (x z:V.Sub) (y w:W.Sub) :
    (f.image (x⊓z)).leak (y⊓w)+(f.image (x⊔z)).leak (y⊔w) ≤
      (f.image x).leak y+(f.image z).leak w:=by
  rw [Hom.image_sup]
  exact le_trans (add_le_add (Sub.leak_mono_left
    (le_inf (f.image_mono inf_le_left) (f.image_mono inf_le_right)) _) le_rfl)
    (cut_leak_sort ..)
lemma cut_image_leak_comp (f:(Hom V W)) (g:(Hom W U))
    (x:V.Sub) (y:W.Sub) (z:U.Sub) :
    ((g.comp f).image x).leak z≤(f.image x).leak y+(g.image y).leak z:=by
  rw [Hom.image_comp]
  exact (Sub.leak_triangle _ (g.image y) _).trans (add_le_add (g.leak_image_le ..) le_rfl)
lemma cut_image_leak_add (f g:(Hom V W)) (x:V.Sub) (y:W.Sub) :
    ((f+g).image x).leak y≤(f.image x).leak y+(g.image x).leak y:=by
  have h:(f+g).image x≤f.image x⊔g.image x:=Hom.image_le_iff.mpr fun _ p=>by
    rw [Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem p,_,g.mem_image_of_mem p,rfl⟩
  exact (Sub.leak_mono_left h y).trans (by simpa using Sub.leak_sup_le (f.image x) (g.image x) y y)
lemma over_sort (X Y Z T:V.Flag) :
    (X⊓Z).over (Y⊓T)+(X⊔Z).over (Y⊔T)≤X.over Y+Z.over T:=by
  rw [over_layer,over_layer,over_layer,over_layer,← Piece.integral_add,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,overDensity_val,cut_inf,cut_sup]
  exact cut_leak_sort ..
lemma leak_sort (f:(Hom V W)) (X Z:V.Flag) (Y T:W.Flag) :
    (X⊓Z).leak f (Y⊓T)+(X⊔Z).leak f (Y⊔T)≤X.leak f Y+Z.leak f T:=by
  rw [leak_layer,leak_layer,leak_layer,leak_layer,← Piece.integral_add,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val,cut_inf,cut_sup]
  exact cut_image_leak_sort ..
@[simp] theorem leak_id:X.leak (Hom.id V) Y=X.over Y:=by
  rw [leak_layer,over_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val,overDensity_val]
  have e:(Hom.id V).image (X.cut t)=X.cut t:=by apply Sub.ext;intro;simp [Hom.mem_image]
  rw [e]
variable (X) (f:(Hom V W)) (Z:W.Flag)
lemma leak_nonneg:0≤X.leak f Z:=by
  rw [leak_layer,← Piece.integral_zero]
  apply Piece.integral_le
  intro t
  simp only [Piece.zero_val,leakDensity_val]
  exact Sub.leak_nonneg ..
@[simp] theorem leak_zero:X.leak 0 Z=0:=by
  rw [leak_layer,← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val,Piece.zero_val]
  rw [Sub.leak_eq_zero,Hom.image_le_iff]
  simp
@[simp] theorem leak_neg:X.leak (-f) Z=X.leak f Z:=by
  rw [leak_layer,leak_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val]
  have e:(-f).preimage (Z.cut t)=f.preimage (Z.cut t):=by apply Sub.ext;intro;simp
  rw [Hom.leak_image,Hom.leak_image,e]
lemma leak_add (g:(Hom V W)):X.leak (f+g) Z≤X.leak f Z+X.leak g Z :=
  by
  rw [leak_layer,leak_layer,leak_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val]
  exact cut_image_leak_add ..
lemma leak_comp (g:(Hom W U)) (T:U.Flag):X.leak (g.comp f) T≤X.leak f Z+Z.leak g T :=
  by
  rw [leak_layer,leak_layer,leak_layer,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val]
  exact cut_image_leak_comp ..
lemma leak_triangle (Y:V.Flag) (T:W.Flag):X.leak f Z≤X.over Y+Y.leak f T+T.over Z :=
  by
  rw [leak_layer,over_layer,leak_layer,over_layer,← Piece.integral_add,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,leakDensity_val,overDensity_val]
  refine (Sub.leak_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  exact (Sub.leak_triangle _ _ _).trans (add_le_add (f.leak_image_le ..) le_rfl)
lemma leak_eq_zero (h:∀ t,f.image (X.cut t)≤Z.cut t):X.leak f Z=0 :=
  by
  rw [leak_layer,← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [leakDensity_val,Piece.zero_val]
  exact Sub.leak_eq_zero.mpr (h t)
variable {X Z} {a b:(fixed Real)}
lemma Within.leak_le_rank (hx:X.Within a b) (hz:Z.Within a b)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption) :
    X.leak f Z ≤ max (G.res b - G.res a) 0*f.rank:=by
  rw [← Piece.integral_pulse _ _ ma mb]
  rw [leak_layer]
  apply Piece.integral_le
  intro t
  simp only [leakDensity_val,Piece.pulse_val]
  split
  · exact (Sub.leak_le_dim ..).trans (Sub.dim_mono (f.image_le_range _))
  · next h =>
      rcases le_or_gt t a with e|e
      · simp [hz.low e]
      · simp [hx.high (not_le.mp (mt (And.intro e) h))]
lemma Within.over_le_dim (hx:X.Within a b) (hy:Y.Within a b)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption) :
    X.over Y ≤ max (G.res b - G.res a) 0*V.dim :=
  calc
    _=X.leak (Hom.id _) Y:=leak_id.symm
    _≤_:=(hx.leak_le_rank _ hy ma mb).trans (mul_le_mul_of_nonneg_left
      ((Hom.id _).rank_le_left) (le_max_right ..))
lemma lift_sub_le (X Y:V.Flag) (h:V.Sub→G.R) (k:G.R)
    (slope:∀ x y,x≤y → |h y - h x| ≤ k*(y.dim - x.dim))
    (l:Legal h:=by assumption) :
    X.lift h - Y.lift h≤k*X.d₁ Y:=by
  rw [lift_layer X h l,lift_layer Y h l,d₁,over_layer,over_layer,← Piece.integral_sub,← Piece.integral_add,← Piece.integral_smul]
  apply Piece.integral_le
  intro t
  simp only [Piece.sub_val,Piece.smul_val,Piece.add_val,density_val,overDensity_val]
  unfold Sub.leak
  rw [inf_comm (Y.cut t)]
  have l₁:=(abs_le.mp (slope (X.cut t⊓Y.cut t) _ inf_le_left)).2
  have l₂:=(abs_le.mp (slope (X.cut t⊓Y.cut t) _ inf_le_right)).1
  rw [mul_add]
  linarith only [l₁,l₂]
end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {W U:C.Obj} (u:(Iso V W)) (X Y:V.Flag)
namespace Iso
def cutMap:CutMap V W :=
  ⟨u.image,fun _ _=>u.hom.image_mono,by simp,u.surjective.range,
    ((Hom.legal_image.app (legal_auto V)).app (legal_auto W)).app (legal_auto u.hom)⟩
def move:=u.cutMap.map X
lemma legal_cutMap:Legal (@cutMap G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ q _ i => ?_
  have a:=(v.reindex r).reindex q
  have b:=w.reindex q
  exact ((Hom.legal_image.map a).app b).app (((legal_hom.map a).app b).app i)
lemma legal_move:Legal (@move G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ w=>plot_fun fun _ q _ i =>
    plot_fun fun _ z _ h => ?_
  have a:=((v.reindex r).reindex q).reindex z
  have b:=(w.reindex q).reindex z
  exact (((CutMap.legal_map.map a).app b).app
    (((legal_cutMap.map a).app b).app (i.reindex z))).app h
@[simp] theorem cut_move (t):(u.move X).cut t=u.image (X.cut t):=rfl
lemma lift_move (h:W.Sub→G.R) (l:Legal h:=by assumption) :
    (u.move X).lift h=X.lift (fun a=>h (u.image a)):=by
  have k:Legal (fun a=>h (u.image a)) :=
    legal_fun fun _ _ e=>l.map (u.cutMap.legal.map e)
  rw [Flag.lift_layer _ _ l,Flag.lift_layer _ _ k]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Flag.density_val,cut_move,Flag.cut_zero,Flag.cut_zero]
  split
  · rw [show u.image ⊤ = ⊤ from u.surjective.range]
  · simp
@[simp] theorem move_refl:(refl V).move X=X:=by apply Flag.ext;intro t;simp
@[simp] theorem move_trans (v:(Iso W U)):(u.trans v).move X=v.move (u.move X) :=
  by apply Flag.ext;intro t;simp
@[simp] theorem symm_move_move:u.symm.move (u.move X)=X:=by rw [← move_trans];simp
@[simp] theorem move_symm_move (Z):u.move (u.symm.move Z)=Z:=by rw [← move_trans];simp
lemma move_mono:Monotone u.move:=u.cutMap.map_mono
@[simp] theorem move_le_move:u.move X≤u.move Y↔X≤Y :=
  forall_congr' fun _=>u.image_le_image
@[simp] theorem move_inj:u.move X=u.move Y↔X=Y:=by
  simp only [le_antisymm_iff,move_le_move]
@[simp] theorem move_inf:u.move (X⊓Y)=u.move X⊓u.move Y:=by apply Flag.ext;intro t;simp [image_inf]
@[simp] theorem move_sup:u.move (X⊔Y)=u.move X⊔u.move Y:=by apply Flag.ext;intro t;simp [Hom.image_sup]
@[simp] theorem move_zero:u.move 0=0:=u.cutMap.map_zero
@[simp] theorem move_const (a ma):u.move (V.const a ma)=W.const a ma:=u.cutMap.map_const ..
@[simp] theorem move_shift (a ma):u.move (X.shift a ma)=(u.move X).shift a ma :=
  u.cutMap.map_shift ..
@[simp] theorem move_scale (a ma):u.move (X.scale a ma)=(u.move X).scale a ma :=
  u.cutMap.map_scale ..
@[simp] theorem tr_move:(u.move X).tr=X.tr:=by rw [Flag.tr,u.lift_move X _ (Sub.legal_dim.app (legal_auto W)),Flag.tr];simp
@[simp] theorem over_move:(u.move X).over (u.move Y)=X.over Y:=by rw [Flag.over_eq,Flag.over_eq,← move_sup,tr_move,tr_move]
@[simp] theorem d₁_move:(u.move X).d₁ (u.move Y)=X.d₁ Y:=by simp [Flag.d₁]
lemma leak_eq_over (Z):X.leak u.hom Z=(u.move X).over Z:=by
  rw [Flag.leak_layer,Flag.over_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.leakDensity_val,Flag.overDensity_val]
  rfl
lemma leak_move (f:(Hom W U)) (Z):(u.move X).leak f Z=X.leak (f.comp u.hom) Z :=
  by
  rw [Flag.leak_layer,Flag.leak_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.leakDensity_val,Flag.leakDensity_val,cut_move]
  simp [Hom.image_comp]
lemma leak_move_right (f:(Hom U W)) (Z:U.Flag) :
    Z.leak f (u.move X)=Z.leak (u.symm.hom.comp f) X:=by
  rw [Flag.leak_layer,Flag.leak_layer]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.leakDensity_val,Flag.leakDensity_val,cut_move]
  rw [← u.symm.leak_image];simp [Hom.image_comp]
@[simp] theorem move_add:u.move (X+Y)=u.move X+u.move Y:=by
  apply Flag.ext;intro t;apply eq_of_forall_ge_iff
  intro a;simp only [cut_move,Hom.image_le,Flag.cut_add_le,← image_inf]
@[simp] theorem move_seg (t):u.move (X.seg Y t)=(u.move X).seg (u.move Y) t:=by
  simp [Flag.seg]
variable (a b:V.Aut)
@[simp] theorem move_one:(1:V.Aut).move X=X:=move_refl X
@[simp] theorem move_mul:(a*b).move X=a.move (b.move X):=move_trans ..
@[simp] theorem move_inv_move:a⁻¹.move (a.move X)=X:=symm_move_move ..
@[simp] theorem move_move_inv:a.move (a⁻¹.move X)=X:=move_symm_move ..
end Iso
namespace Flag
lemma On.move {X:V.Flag} {s} (h:X.On s):(u.move X).On s:=h.map u.cutMap
lemma Within.move {X:V.Flag} {a b} (h:X.Within a b):(u.move X).Within a b :=
  h.map u.cutMap
instance:MulAction V.Aut V.Flag where
  smul:=Iso.move
  one_smul:=Iso.move_one
  mul_smul _ _ _:=Iso.move_mul ..
lemma smul_eq (a:V.Aut):a•X=a.move X:=rfl
lemma legal_smul:Legal (fun (V:C.Obj) (a:V.Aut) (X:V.Flag)=>a•X):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ h=>plot_fun fun _ q _ x => ?_
  have a:=(v.reindex r).reindex q
  exact (((Iso.legal_move.map a).app a).app (h.reindex q)).app x
end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Frame (V:C.Obj) where
  index:NSA.Obj.{0}
  [small:G.Small index]
  pre:index→V.Sub
  post:index→V.Sub
  low:index→V.Sub
  high:index→V.Sub
  legal_pre:Legal pre
  legal_post:Legal post
  legal_low:Legal low
  legal_high:Legal high
  join i:pre i⊔low i=post i
  meet i:post i⊓high i=pre i
  telescope (h:V.Sub→G.R) (lh:Legal h) :
    Scale.sum (fun i=>h (post i) - h (pre i))=h ⊤ - h ⊥
namespace Frame
open Tally
instance (F:Frame V):G.Small F.index:=F.small
def gap (h:V.Sub→G.R) (a b:V.Sub):=h (a⊓b)+h (a⊔b) - h a - h b
lemma legal_gap:Legal (@gap G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ h=>plot_fun fun _ q _ a =>
    plot_fun fun _ s _ b => ?_
  have u:=((v.reindex r).reindex q).reindex s
  have k:=(h.reindex q).reindex s
  have y:=a.reindex s
  have i:=k.app (((Sub.legal_inf.map u).app y).app b)
  have j:=k.app (((Sub.legal_sup.map u).app y).app b)
  exact (Scale.legal_sub.map ((Scale.legal_sub.map
    ((Scale.legal_add.map i).app j)).app (k.app y))).app (k.app b)
lemma gap_of_le (h:V.Sub→G.R) {a b} (k:a≤b):gap h a b=0:=by
  rw [gap,inf_of_le_left k,sup_of_le_right k];ring
lemma gap_of_ge (h:V.Sub→G.R) {a b} (k:b≤a):gap h a b=0:=by
  rw [gap,inf_of_le_right k,sup_of_le_left k];ring
variable (F:V.Frame)
def step (h:V.Sub→G.R) (i:F.index):=h (F.post i) - h (F.pre i)
def mass:=F.step Sub.dim
def defect (h:V.Sub→G.R) (a:V.Sub) :=
  Scale.sum (fun i=>gap h (F.pre i) (F.post i⊓a))
lemma legal_step:Legal F.step:=by
  exact legal_fun fun _ _ h=>plot_fun fun _ r _ i =>
    (Scale.legal_sub.map ((h.reindex r).app (F.legal_post.map i))).app
      ((h.reindex r).app (F.legal_pre.map i))
lemma legal_mass:Legal F.mass:=F.legal_step.app (Sub.legal_dim.app (legal_auto V))
lemma legal_defect:Legal F.defect:=by
  refine legal_fun fun _ _ h=>plot_fun fun P r _ b => ?_
  refine ((Scale.legal_sum.map (legal_auto F.index P)).app
    (plot_proof fun _=>F.small)).app ?_
  exact plot_fun fun W q _ i =>
    (((legal_gap.map (legal_auto V W)).app ((h.reindex r).reindex q)).app
      (F.legal_pre.map i)).app (((Sub.legal_inf.map (legal_auto V W)).app
        (F.legal_post.map i)).app (b.reindex q))
lemma pre_le_post (i):F.pre i≤F.post i:=by rw [← F.join];exact le_sup_left
lemma low_le_post (i):F.low i≤F.post i:=by rw [← F.join];exact le_sup_right
lemma pre_le_high (i):F.pre i≤F.high i:=by rw [← F.meet];exact inf_le_right
lemma sum_step (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    Scale.sum (F.step h)=h ⊤ - h ⊥ := F.telescope h l
@[simp] theorem sum_mass:Scale.sum F.mass=V.dim:=by rw [mass,F.sum_step _ (Sub.legal_dim.app (legal_auto V))];simp
lemma mass_nonneg (i):0≤F.mass i :=
  sub_nonneg.mpr (Sub.dim_mono (F.pre_le_post i))
lemma post_eq_pre {i} (z:F.mass i=0):F.post i=F.pre i:=by
  exact (Sub.eq_of_le_of_dim_ge (F.pre_le_post i) (sub_eq_zero.mp z).le).symm
lemma step_zero {i} (z:F.mass i=0) (h):F.step h i=0:=by simp [step,F.post_eq_pre z]
lemma cross_zero {i} (h:F.low i≤F.high i):F.mass i=0:=by
  have k:F.post i≤F.high i:=by rw [← F.join];exact sup_le (F.pre_le_high i) h
  rw [mass,step,← F.meet,inf_of_le_left k,sub_self]
lemma in_step {a:V.Sub} {i} (h:F.low i≤a) :
    F.pre i⊔(F.post i⊓a)=F.post i :=
  le_antisymm (sup_le (F.pre_le_post i) inf_le_left)
    ((F.join i).symm.le.trans (sup_le_sup le_rfl (le_inf (F.low_le_post i) h)))
lemma outside {a:V.Sub} {i} (h:a≤F.high i):F.post i⊓a≤F.pre i:=by
  rw [← F.meet];exact inf_le_inf le_rfl h
lemma defect_bot (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    F.defect h ⊥ = 0:=by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  apply gap_of_ge;simp
lemma defect_top (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    F.defect h ⊤ = 0:=by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  exact gap_of_le _ (le_inf (F.pre_le_post i) le_top)
@[simp] theorem defect_dim (a):F.defect Sub.dim a=0:=by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  rw [gap,Sub.dim_inf_add_sup];ring
structure Marks (a:V.Sub) (p:F.index→Prop):Prop where
  legal:Legal p
  yes {i}:p i→F.low i≤a
  no {i}:¬p i→a≤F.high i
lemma marks_top:F.Marks ⊤ (fun _=>True):=⟨legalK _,fun _=>le_top,by simp⟩
lemma marks_bot:F.Marks ⊥ (fun _=>False):=⟨legalK _,by simp,fun _=>bot_le⟩
variable {F} {a b:V.Sub} {p q:F.index→Prop}
lemma Marks.congr (h:F.Marks a p) (e:∀ i,p i↔q i):F.Marks a q :=
  (funext fun i=>propext (e i)) ▸ h
lemma Marks.inf (h:F.Marks a p) (k:F.Marks b q) :
    F.Marks (a⊓b) (fun i=>p i∧q i) where
  legal:=legal_bin legal_and h.legal k.legal
  yes e:=le_inf (h.yes e.1) (k.yes e.2)
  no e:=(not_and_or.mp e).elim (fun x=>inf_le_left.trans (h.no x))
    (fun x=>inf_le_right.trans (k.no x))
lemma Marks.sup (h:F.Marks a p) (k:F.Marks b q) :
    F.Marks (a⊔b) (fun i=>p i∨q i) where
  legal:=legal_bin legal_or h.legal k.legal
  yes e:=e.elim (fun x=>(h.yes x).trans le_sup_left) (fun x=>(k.yes x).trans le_sup_right)
  no e:=sup_le (h.no (not_or.mp e).1) (k.no (not_or.mp e).2)
lemma Marks.formula [DecidablePred p] (m:F.Marks a p)
    (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    h a - h ⊥ + F.defect h a=Scale.sum (fun i=>if p i then F.step h i else 0):=by
  have lp:Legal p:=m.legal
  have k:Legal (fun u=>h (u⊓a)) :=
    legal_fun fun P _ u=>l.map (((Sub.legal_inf.map (legal_auto V P)).app u).app (legal_auto a P))
  have e:=F.telescope (fun u=>h (u⊓a)) k
  rw [top_inf_eq,bot_inf_eq] at e
  have z:Legal (fun i=>gap h (F.pre i) (F.post i⊓a)) :=
    legal_fun fun P _ i =>
      (((legal_gap.map (legal_auto V P)).app (l P)).app
        (F.legal_pre.map i)).app (((Sub.legal_inf.map (legal_auto V P)).app
          (F.legal_post.map i)).app (legal_auto a P))
  have d:Legal (fun i=>h (F.post i⊓a) - h (F.pre i⊓a)):=F.legal_step.app k
  rw [← e,defect,← Scale.sum_add d z]
  apply congrArg Scale.sum
  funext i
  rw [gap, ← inf_assoc,inf_of_le_left (F.pre_le_post i)]
  split
  · next k=>rw [F.in_step (m.yes k),step];ring
  · next k=>rw [sup_of_le_left (F.outside (m.no k))];ring
lemma Marks.dim [DecidablePred p] (m:F.Marks a p) :
    a.dim=Scale.sum (fun i=>if p i then F.mass i else 0):=by
  simpa [mass] using m.formula Sub.dim (Sub.legal_dim.app (legal_auto V))
lemma Marks.le_iff (ma:F.Marks a p) (mb:F.Marks b q) :
    a≤b ↔ ∀ i,0<F.mass i→p i→q i:=by
  classical
  refine ⟨fun h i w k=>by_contra fun n =>
    w.ne' (F.cross_zero ((ma.yes k).trans (h.trans (mb.no n)))), ?_⟩
  intro h
  apply inf_eq_left.mp
  refine Sub.eq_of_le_of_dim_ge inf_le_left ?_
  have lp:Legal p:=ma.legal;have lq:Legal q:=mb.legal
  rw [ma.dim,(ma.inf mb).dim]
  apply le_of_eq
  apply congrArg Scale.sum
  funext i
  rcases (F.mass_nonneg i).eq_or_lt with z|z
  · simp [← z]
  by_cases t:p i
  · simp [t,h i z t]
  · simp [t]
end Frame
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Frame
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Code (F:V.Frame) (X:V.Flag) where
  val:F.index→(fixed Real)
  mod (i):G.Mod (val i)
  legal_val:Legal val
  low (i):F.low i≤X.cut (val i)
  high {i t}:val i<t→X.cut t≤F.high i
namespace Code
variable {F:V.Frame} {X Y:V.Flag} (x:F.Code X) (y:F.Code Y)
def res (i):=G.res' (x.val i) (x.mod i)
lemma legal_res:Legal x.res:=Scale.legal_res_of_mod x.legal_val x.mod
lemma marks (t):F.Marks (X.cut t) (fun i=>t≤x.val i) :=
  ⟨legal_fun fun W _ h=>legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b)
    (legal_auto t W) (x.legal_val.map h)),fun h=>(x.low _).trans (X.antitone h),fun h=>x.high (not_le.mp h)⟩
lemma le_iff:X≤Y ↔ ∀ i,0<F.mass i→x.val i≤y.val i :=
  ⟨fun h i w=>((x.marks _).le_iff (y.marks _)).mp (h (x.val i)) i w le_rfl,
   fun h t=>((x.marks t).le_iff (y.marks t)).mpr (fun i w k=>le_trans k (h i w))⟩
lemma eq_iff:X=Y ↔ ∀ i,0<F.mass i→x.val i=y.val i:=by
  rw [le_antisymm_iff,x.le_iff y,y.le_iff x]
  simp only [le_antisymm_iff,forall_and]
lemma within_iff (a b) :
    X.Within a b ↔ ∀ i,0<F.mass i→a≤x.val i∧x.val i≤b:=by
  constructor
  · intro h i w
    refine ⟨(F.marks_top.le_iff (x.marks a)).mp (h.low le_rfl).ge i w trivial, ?_⟩
    exact le_of_not_gt fun k =>
      ((x.marks _).le_iff F.marks_bot).mp (h.high k).le i w le_rfl
  · intro h
    constructor
    · intro t ht
      exact top_unique ((F.marks_top.le_iff (x.marks t)).mpr fun i w _=>ht.trans (h i w).1)
    · intro t ht
      exact bot_unique (((x.marks t).le_iff F.marks_bot).mpr fun i w =>
        not_le.mpr ((h i w).2.trans_lt ht))
lemma box_iff (b):X.box b ↔ ∀ i,0<F.mass i → |x.val i| ≤ b:=by
  simp only [Flag.box,x.within_iff,abs_le]
def Ordered:=∀ i,F.post i≤X.cut (x.val i)
end Code
def const (F:V.Frame) (a) (ma:G.Mod a:=by assumption):F.Code (V.const a ma) where
  val _:=a
  mod _:=ma
  legal_val:=legalK _
  low _:=by simp
  high k:=by simp [not_le.mpr k]
def zero (F:V.Frame):F.Code 0:=F.const 0 G.mod_zero
namespace Code
variable {F:V.Frame} {X Y:V.Flag} (x:F.Code X) (y:F.Code Y)
def inf:F.Code (X⊓Y) where
  val i:=min (x.val i) (y.val i)
  mod i:=(x.mod i).min (y.mod i)
  legal_val:=legal_fun fun _ _ h=>Lift.plot_map₂
    (fun a b:ℝ=>min a b) (x.legal_val.map h) (y.legal_val.map h)
  low i:=((x.marks _).inf (y.marks _)).yes ⟨min_le_left ..,min_le_right ..⟩
  high k:=((x.marks _).inf (y.marks _)).no (mt le_min_iff.mpr (not_le.mpr k))
def sup:F.Code (X⊔Y) where
  val i:=max (x.val i) (y.val i)
  mod i:=(x.mod i).max (y.mod i)
  legal_val:=legal_fun fun _ _ h=>Lift.plot_map₂
    (fun a b:ℝ=>max a b) (x.legal_val.map h) (y.legal_val.map h)
  low i:=((x.marks _).sup (y.marks _)).yes (le_max_iff.mp le_rfl)
  high k:=((x.marks _).sup (y.marks _)).no (mt le_max_iff.mpr (not_le.mpr k))
def combine (f) (h:Flag.CanCombine G f):F.Code (X.combine Y f h) where
  val i:=f (x.val i) (y.val i)
  mod i:=h.mod (x.mod i) (y.mod i)
  legal_val:=legal_bin h.legal x.legal_val y.legal_val
  low i:=(le_inf (x.low i) (y.low i)).trans (Flag.le_cut_combine le_rfl)
  high k:=Flag.cut_combine_le.mpr fun a b w =>
    ((x.marks a).inf (y.marks b)).no fun ⟨e,d⟩=>not_le.mpr k (w.trans (h.mono e d))
def rescore (f m b) (l:Legal f:=by assumption):F.Code (X.rescore f m b l) :=
  x.combine x _ _
def add:F.Code (X+Y):=x.combine y _ _
def shift (a) (ma:G.Mod a:=by assumption):F.Code (X.shift a ma) :=
  x.rescore _ _ _ _
def scale (a) (ma:G.Mod a:=by assumption):F.Code (X.scale a ma) :=
  x.rescore _ _ _ _
def seg (t):F.Code (X.seg Y t) :=
  (x.scale _ _).add (y.scale _ _)
def clamp (a b) (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption) :
    F.Code (X.clamp a b ma mb) :=
  (x.sup (F.const a ma)).inf (F.const b mb)
def clip (b) (mb:G.Mod b:=by assumption):F.Code (X.clip b mb) :=
  x.clamp _ _ _ _
@[simp] theorem val_seg (t i):(x.seg y t).val i =
    (1 - min (max t 0) 1)*x.val i+min (max t 0) 1*y.val i:=by
  let s:=min (max t 0) 1
  change max (1-s) 0*_+max s 0*_=_
  rw [max_eq_left (sub_nonneg.mpr (min_le_right ..):0≤1-s),max_eq_left (le_min (le_max_right ..) zero_le_one:0 ≤ s)]
lemma res_eq (i):x.res i=G.res (x.val i):=rfl
@[simp] theorem val_zero (i):(F.zero).val i=0:=rfl
@[simp] theorem val_const (a ma i):(F.const a ma).val i=a:=rfl
@[simp] theorem val_inf (i):(x.inf y).val i=min (x.val i) (y.val i):=rfl
@[simp] theorem val_sup (i):(x.sup y).val i=max (x.val i) (y.val i):=rfl
@[simp] theorem val_add (i):(x.add y).val i=x.val i+y.val i:=rfl
@[simp] theorem val_shift (a ma i):(x.shift a ma).val i=x.val i+a:=rfl
@[simp] theorem val_scale (a ma i):(x.scale a ma).val i=max a 0*x.val i:=rfl
@[simp] theorem val_clamp (a b ma mb i):(x.clamp a b ma mb).val i=min (max (x.val i) a) b :=
  rfl
@[simp] theorem val_clip (b mb i):(x.clip b mb).val i=min (max (x.val i) (-b)) b:=rfl
@[simp] theorem val_combine (f h i):(x.combine y f h).val i=f (x.val i) (y.val i):=rfl
@[simp] theorem val_rescore (f m b l i):(x.rescore f m b l).val i=f (x.val i):=rfl
@[simp] theorem res_zero (i):(F.zero).res i=0:=Scale.res_zero
@[simp] theorem res_const (a ma i):(F.const a ma).res i=(G.res a):=rfl
@[simp] theorem res_inf (i):(x.inf y).res i=min (x.res i) (y.res i) :=
  Scale.res_min (x.mod i) (y.mod i)
@[simp] theorem res_sup (i):(x.sup y).res i=max (x.res i) (y.res i) :=
  Scale.res_max (x.mod i) (y.mod i)
@[simp] theorem res_add (i):(x.add y).res i=x.res i+y.res i :=
  Scale.res_add (x.mod i) (y.mod i)
@[simp] theorem res_shift (a ma i):(x.shift a ma).res i=x.res i+(G.res a) :=
  Scale.res_add (x.mod i) ma
@[simp] theorem res_scale (a ma i):(x.scale a ma).res i=max (G.res a) 0*x.res i:=by
  rw [res_eq,val_scale,Scale.res_mul (ma.max G.mod_zero) (x.mod i),
    Scale.res_max ma G.mod_zero,Scale.res_zero,res_eq]
@[simp] theorem res_clamp (a b ma mb i) :
    (x.clamp a b ma mb).res i=min (max (x.res i) (G.res a)) (G.res b):=by
  simp [clamp,Flag.clamp]
@[simp] theorem res_clip (b mb i) :
    (x.clip b mb).res i=min (max (x.res i) (-G.res b)) (G.res b):=by
  simp [clip,Flag.clip,Scale.res_neg]
@[simp] theorem res_seg (t i):(x.seg y t).res i =
    (1 - G.res (min (max t 0) 1))*x.res i+G.res (min (max t 0) 1)*y.res i:=by
  let s:=min (max t 0) 1
  have m:G.Mod s:=Flag.factorMod G t
  simp only [res_eq,val_seg]
  rw [Scale.res_add ((G.mod_one.sub m).mul (x.mod i)) (m.mul (y.mod i)),
    Scale.res_mul (G.mod_one.sub m) (x.mod i),Scale.res_mul m (y.mod i),
    Scale.res_sub G.mod_one m,Scale.res_one]
variable {x}
lemma Ordered.rescore (o:x.Ordered) (f m b l):(x.rescore f m b l).Ordered :=
  fun i=>(o i).trans (Flag.le_cut_rescore le_rfl)
lemma Ordered.scale (o:x.Ordered) (a) (ma:G.Mod a:=by assumption) :
    (x.scale a ma).Ordered:=o.rescore _ _ _ _
lemma Ordered.shift (o:x.Ordered) (a) (ma:G.Mod a:=by assumption) :
    (x.shift a ma).Ordered:=o.rescore _ _ _ _
open Tally
lemma Ordered.defect_zero (o:x.Ordered) (h:V.Sub→G.R) (t)
    (l:Legal h:=by assumption):F.defect h (X.cut t)=0:=by
  unfold defect
  rw [← mul_zero (G.res (hcard F.index)),← Scale.sum_const]
  apply congrArg Scale.sum
  funext i
  rcases le_or_gt t (x.val i) with e|e
  · rw [inf_of_le_left ((o i).trans (X.antitone e))]
    exact gap_of_le _ (F.pre_le_post i)
  · exact gap_of_ge _ (F.outside (x.high e))
variable (x)
lemma lift_eq (h:V.Sub→G.R) (w:F.index→G.R)
    (e:∀ {a p} [DecidablePred p],F.Marks a p →
      h a - h ⊥ = Scale.sum (fun i=>if p i then w i else 0))
    (lh:Legal h:=by assumption) (lw:Legal w:=by assumption) :
    X.lift h=Scale.sum (fun i=>x.res i*w i):=by
  have eq:(fun i=>x.res i*w i) =
      fun i=>(Piece.stair (x.val i) (x.mod i) (w i)).integral :=
    funext fun i=>(Piece.integral_stair ..).symm
  have L:Legal (fun i=>Piece.stair (x.val i) (x.mod i) (w i)) :=
    legal_fun fun _ _ k=>((Piece.legal_stair.map (x.legal_val.map k)).app
      (plot_proof _)).app (lw.map k)
  have:=G.small_hFinite F.index
  let μ:=HMeasure.count (HFinset.univ F.index)
  have m:HMeasure.SlimSupport μ:=G.count_slim _
  rw [eq,Flag.lift_layer _ _ lh]
  refine Eq.trans ?_ (Piece.integral_mix μ _ L)
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Piece.Layer.mix_val]
  change h (X.cut t) - h ((0:V.Flag).cut t) =
    Scale.sum (fun i=>Piece.stair (x.val i) (x.mod i) (w i) t)
  rw [← sub_sub_sub_cancel_right _ _ (h ⊥),e (x.marks t),e (F.zero.marks t)]
  have:Testable F.index:=Scale.Small.testable G _
  have a:=legal_switch (x.marks t).legal lw (legalK (0:G.R))
  have b:=legal_switch (F.zero.marks t).legal lw (legalK (0:G.R))
  rw [← Scale.sum_sub a b]
  apply congrArg Scale.sum
  funext i
  exact (Piece.stair_val ..).symm
lemma lift_defect (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    X.lift h+X.lift (F.defect h)=Scale.sum (fun i=>x.res i*F.step h i):=by
  have d:=F.legal_defect.app l
  rw [← Flag.lift_add _ _ _ l d]
  refine x.lift_eq _ _ ?_ (legal_fun fun _ _ p=>(Scale.legal_add.map (l.map p)).app (d.map p)) (F.legal_step.app l)
  intro a p _ m
  rw [← m.formula h l,F.defect_bot h l]
  ring
lemma Ordered.lift {x:F.Code X} (o:x.Ordered)
    (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    X.lift h=Scale.sum (fun i=>x.res i*F.step h i):=by
  rw [← x.lift_defect h l,left_eq_add,Flag.lift_layer _ _ (F.legal_defect.app l),
    ← Piece.integral_zero]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Piece.zero_val,o.defect_zero h t l,Flag.cut_zero]
  split <;> simp [F.defect_bot h l,F.defect_top h l]
lemma lift_add (o:(x.add y).Ordered)
    (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    (X+Y).lift h =
      (X.lift h+X.lift (F.defect h))+(Y.lift h+Y.lift (F.defect h)):=by
  have d:=F.legal_step.app l
  rw [o.lift h l,x.lift_defect h l,y.lift_defect h l,
    ← Scale.sum_add (legal_bin Scale.legal_mul x.legal_res d) (legal_bin Scale.legal_mul y.legal_res d)]
  apply congrArg Scale.sum
  funext i
  rw [res_add,add_mul]
lemma tr:X.tr=Scale.sum (fun i=>x.res i*F.mass i):=by
  refine x.lift_eq Sub.dim F.mass ?_ (Sub.legal_dim.app (legal_auto V)) F.legal_mass
  intro _ _ _ m
  rw [Sub.dim_bot,sub_zero,m.dim]
end Code
end OAI.NumberTheory.RankCircuits.HX.Obj.Frame
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {X Y:V.Flag} {s r:Grain G} {t:(fixed Real)}
def aboveStd (p:Finset ℝ) (t:ℝ):ℝ :=
  let z:=p.filter (t < ·)
  if h:z.Nonempty then z.min' h else t+1
lemma std_spec (s:Finset ℝ) (t:ℝ) :
    t<aboveStd s t ∧ ∀ a∈s,t<a→aboveStd s t≤a:=by
  unfold aboveStd
  dsimp only
  split
  · exact ⟨(Finset.mem_filter.mp (Finset.min'_mem ..)).2,fun a m l =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨m,l⟩)⟩
  · next h =>
      exact ⟨lt_add_one _,fun a m l=>(h ⟨a,Finset.mem_filter.mpr ⟨m,l⟩⟩).elim⟩
def above (s:Grain G) (t:Hy ℝ):Hy ℝ:=Lift.map₂ aboveStd s.pointSet t
lemma legal_above:Legal (@above G) :=
  legal_fun fun _ _ h=>plot_fun fun _ r _ k =>
    Lift.plot_map₂ aboveStd (Grain.legal_pointSet.map (h.reindex r)) k
open NSA.ShelfModel NSA.Transfer Filter in
lemma above_spec (s:Grain G) (t) :
    t<above s t ∧ ∀ a∈s,t<a→above s t≤a:=by
  obtain ⟨j,S,w⟩:=(rep_hFinset (rep_std .first ℝ)).exists_rep s.points
  obtain ⟨r,T,z⟩:=(rep_std j.stage ℝ).exists_rep t
  have h:=w.reidx r
  have d:=Lift.rep_map₂ aboveStd (s.point_rep h) z
  refine ⟨(plt z d).mpr (Eventually.of_forall fun i=>(std_spec _ _).1),?_⟩
  intro a e b
  obtain ⟨q,A,f⟩:=(rep_std r.stage ℝ).exists_rep a
  apply (ple (d.reidx q) f).mpr
  exact (((HFinset.rep_mem (rep_std _ ℝ) (h.reidx q) f).mp e).and
    ((plt (z.reidx q) f).mp b)).mono fun i g=>(std_spec _ _).2 _ g.1 g.2
def after (X:V.Flag) (t:(fixed Real)):=X.cut (above X.grain.choose t)
lemma after_is_cut (X:V.Flag) (t):∃ a,t<a∧X.after t=X.cut a :=
  ⟨_,(above_spec ..).1,rfl⟩
lemma On.le_cut_above (hx:X.On s) {a} (h:t<a):X.cut a≤X.cut (above s t) :=
  hx.le fun b m l=>(above_spec s t).2 b m (h.trans_le l)
lemma le_after {a} (h:t<a):X.cut a≤X.after t :=
  X.grain.choose_spec.le_cut_above h
lemma after_le {u}:X.after t≤u ↔ ∀ a,t<a→X.cut a≤u :=
  ⟨fun k _ h=>(le_after h).trans k,fun k=>k _ (above_spec ..).1⟩
lemma after_le_cut:X.after t≤X.cut t:=after_le.mpr fun _ h=>X.antitone h.le
lemma On.after (hx:X.On s) (t):X.after t=X.cut (above s t) :=
  le_antisymm (after_le.mpr fun _=>hx.le_cut_above) (le_after (above_spec ..).1)
lemma legal_after:Legal (@after G κ C):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ q _ h=>plot_fun fun W r t z => ?_
  obtain ⟨a,l,k⟩:=grains (h.reindex r).asLegal
  rw [funext fun i=>(k i).after (t i)]
  exact ((legal_cut.map ((v.reindex q).reindex r)).app (h.reindex r)).app
    ((legal_above.map (plot_iff_legal.mpr l)).app z)
namespace Rect
open IPred
def high (X Y:V.Flag) (p:grid s r):=X.after (x p)⊔Y.after (y p)
def total (p:grid s r):=x p+y p
def before (p:grid s r):IPred (grid s r) :=
  opack (fun q=>truthData (total p<total q∨(total p=total q∧x p<x q)))
variable {p q:grid s r}
lemma plot_order {P:Probe} {a b:P→Grain G} {p q:∀ i,grid (a i) (b i)}
    (u:Plot a) (v:Plot b) (h:Plot p) (k:Plot q) :
    Plot (fun i=>total (p i)<total (q i) ∨
      (total (p i)=total (q i)∧x (p i)<x (q i))):=by
  have l:=plot_x u v h
  have m:=plot_x u v k
  have d:Plot (fun i=>total (p i)) :=
    Lift.plot_map₂ (fun x y:ℝ=>x+y) l (plot_y u v h)
  have e:Plot (fun i=>total (q i)) :=
    Lift.plot_map₂ (fun x y:ℝ=>x+y) m (plot_y u v k)
  simp only [le_antisymm_iff]
  have c:=(legal_and.map (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) d e))).app
    (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) e d))
  exact (legal_or.map (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y) d e))).app
    ((legal_and.map c).app (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y) l m)))
lemma plot_before {P:Probe} {a b:P→Grain G} {p:∀ i,grid (a i) (b i)}
    (u:Plot a) (v:Plot b) (h:Plot p):Plot (fun i=>before (p i)):=by
  have:∀ i,Testable (grid (a i) (b i)):=fun _=>Scale.Small.testable G _
  exact plot_opack (plot_grid u v) (legal_auto (fixed Prop) P)
    (plot_fun fun _ z _ w=>legal_truthData.map
      (plot_order (u.reindex z) (v.reindex z) (h.reindex z) w))
lemma before_iff:p∈before q ↔
    x q+y q<x p+y p∨(x q+y q=x p+y p∧x q<x p):=by
  have d:Testable (grid s r):=Scale.Small.testable G _
  have l:Legal (fun i:grid s r=>truthData (total q<total i ∨
      (total q=total i∧x q<x i))):=by
    refine legal_fun fun P _ h=>legal_truthData.map ?_
    exact plot_order (legal_auto s P) (legal_auto r P) (legal_auto q P) h
  change Truth (ieval (before q) p)↔_
  unfold before
  rw [opack_apply l]
  exact truth_std _
lemma ext (a:x p=x q) (b:y p=y q):p=q:=by
  have l:ifst p=ifst q:=ival_inj a
  have u:isnd p=isnd q:=ival_inj b
  exact (ipair_eta p).symm.trans ((congrArg₂ ipair l u).trans (ipair_eta q))
open Classical in
def span (X Y:V.Flag) (u:IPred (grid s r)) :=
  Sub.join (fun i=>if i∈u then lo X Y i else ⊥)
def pre (X Y:V.Flag) (p:grid s r):=span X Y (before p)
def post (X Y:V.Flag) (p:grid s r):=span X Y (plus p (before p))
lemma legal_high:Legal (@high G κ C):=by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a:=(((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b:=((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c:=(((hr.reindex r3).reindex r4).reindex r5)
  have f:=((hxx.reindex r4).reindex r5)
  have g:=(hyy.reindex r5)
  exact ((Sub.legal_sup.map a).app (((legal_after.map a).app f).app
    (plot_x b c hi))).app (((legal_after.map a).app g).app (plot_y b c hi))
lemma legal_span:Legal (@span G κ C):=by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a:=(((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b:=((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c:=(((hr.reindex r3).reindex r4).reindex r5)
  have f:=((hxx.reindex r4).reindex r5)
  have g:=(hyy.reindex r5)
  classical
  have d:=plot_grid b c
  have k:=((((legal_lo.map a).app b).app c).app f).app g
  unfold span
  refine (((Sub.legal_join.map d).app (plot_proof _)).app a).app ?_
  exact plot_fun fun W z _ e=>plot_ite
    (legal_truth.map ((((legal_ieval.map (d.reindex z)).app
      (legal_auto (fixed Prop) W)).app (hi.reindex z)).app e))
    ((k.reindex z).app e) (Sub.legal_bot.map (a.reindex z))
lemma legal_pre:Legal (@pre G κ C):=by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a:=(((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b:=((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c:=(((hr.reindex r3).reindex r4).reindex r5)
  have f:=((hxx.reindex r4).reindex r5)
  have g:=(hyy.reindex r5)
  exact (((((legal_span.map a).app b).app c).app f).app g).app (plot_before b c hi)
open NSA.Transfer NSA.Transfer.Prog in
lemma plot_plus {P:Probe} {A:P→NSA.Obj.{0}}
    {k:∀ i,A i} {s:∀ i,IPred (A i)}
    (a:Plot A) (b:Plot k) (c:Plot s) :
    Plot (fun i=>IPred.plus (k i) (s i)) :=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) a) b) c)
lemma legal_post:Legal (@post G κ C):=by
  refine legal_fun fun _ v hv =>
    plot_fun fun _ r1 s hs =>
    plot_fun fun _ r2 r hr =>
    plot_fun fun _ r3 xx hxx =>
    plot_fun fun _ r4 yy hyy =>
    plot_fun fun P r5 i hi => ?_
  have a:=(((((hv.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b:=((((hs.reindex r2).reindex r3).reindex r4).reindex r5)
  have c:=(((hr.reindex r3).reindex r4).reindex r5)
  have f:=((hxx.reindex r4).reindex r5)
  have g:=(hyy.reindex r5)
  exact (((((legal_span.map a).app b).app c).app f).app g).app (plot_plus (plot_grid b c) hi (plot_before b c hi))
lemma span_le {u:IPred (grid s r)} {a} :
    span X Y u≤a ↔ ∀ i,i∈u→lo X Y i≤a:=by
  classical
  have k:Legal (fun i:grid s r=>if i∈u then lo X Y i else ⊥) :=
    legal_fun fun W _ h=>plot_ite (legal_truth.map ((legal_ieval_const u).map h))
      ((((((legal_lo.map (legal_auto V W)).app (legal_auto s W)).app (legal_auto r W)).app
        (legal_auto X W)).app (legal_auto Y W)).app h) (legal_auto _ W)
  rw [span,Sub.join_le_iff k]
  refine forall_congr' fun i => ?_
  split <;> simp_all
lemma span_full (hx:X.On s) (hy:Y.On r) :
    span X Y (fullP:IPred (grid s r)) = ⊤ := by
  simp only [span,mem_fullP,↓reduceIte,join_lo hx hy]
@[simp] theorem span_empty:span X Y (emptyP:IPred (grid s r)) = ⊥ := by
  rw [eq_bot_iff,span_le];simp
lemma step (X Y:V.Flag) (p:grid s r) :
    pre X Y p⊔lo X Y p=post X Y p:=by
  apply eq_of_forall_ge_iff
  intro a
  simp only [pre,post,sup_le_iff,span_le,mem_plus]
  exact ⟨fun ⟨h,k⟩ i=>Or.rec (fun e=>e ▸ k) (h i),
    fun h=>⟨fun i e=>h i (.inr e),h p (.inl rfl)⟩⟩
lemma post_le_add:post X Y p≤(X+Y).cut (x p+y p):=by
  refine span_le.mpr fun i h=>le_cut_add ?_
  rcases mem_plus.mp h with rfl | h
  · exact le_rfl
  · exact (before_iff.mp h).elim LT.lt.le (fun e=>e.1.le)
lemma pre_le_high:pre X Y p≤high X Y p:=by
  refine span_le.mpr fun i h => ?_
  have k:x p<x i∨y p<y i:=by
    rcases before_iff.mp h with e | e
    · by_contra! w
      exact e.not_ge (add_le_add w.1 w.2)
    · exact Or.inl e.2
  rcases k with k | k
  · exact inf_le_left.trans ((le_after k).trans le_sup_left)
  · exact inf_le_right.trans ((le_after k).trans le_sup_right)
lemma lt_le_pre (hx:X.On s) (hy:Y.On r) {a b} (h:x p+y p<a+b) :
    X.cut a⊓Y.cut b≤pre X Y p:=by
  rcases le_or_gt a s.hi with e | e
  · rcases le_or_gt b r.hi with d | d
    · rw [← hx.ceil e,← hy.ceil d]
      obtain ⟨i,m,n⟩:=exists_xy (Grain.ceil_mem e) (Grain.ceil_mem d)
      rw [← m,← n]
      refine span_le.mp le_rfl i (before_iff.mpr (.inl ?_))
      rw [m,n]
      exact h.trans_le (add_le_add (Grain.le_ceil e) (Grain.le_ceil d))
    · simp [hy.high d]
  · simp [hx.high e]
lemma corner {a b u v:V.Sub} (l:u≤a) (k:v≤b) :
    (a⊓b)⊓(u⊔v)=(u⊓b)⊔(a⊓v):=by
  rw [inf_assoc,inf_comm b,sup_comm u v,
    sup_inf_assoc_of_le _ k, ← inf_sup_assoc_of_le _ (inf_le_left.trans l),sup_comm]
lemma meet (hx:X.On s) (hy:Y.On r) :
    post X Y p⊓high X Y p=pre X Y p:=by
  rw [← step,sup_inf_assoc_of_le _ pre_le_high,sup_eq_left,lo,high,
    corner after_le_cut after_le_cut]
  obtain ⟨a,ha,e⟩:=X.after_is_cut (x p)
  obtain ⟨b,hb,d⟩:=Y.after_is_cut (y p)
  rw [e,d]
  exact sup_le (lt_le_pre hx hy (add_lt_add_of_lt_of_le ha le_rfl))
    (lt_le_pre hx hy (add_lt_add_of_le_of_lt le_rfl hb))
lemma telescope (hx:X.On s) (hy:Y.On r) (h:V.Sub→G.R) (l:Legal h:=by assumption) :
    Scale.sum (fun p:grid s r=>h (post X Y p) - h (pre X Y p))=h ⊤ - h ⊥ := by
  rw [← span_full hx hy,← span_empty (s:=s) (r:=r) (X:=X) (Y:=Y)]
  have u:Legal (fun p:grid s r=>before p) :=
    legal_fun fun W _ k=>plot_before (legal_auto s W) (legal_auto r W) k
  have v:Legal (fun z:IPred (grid s r)=>h (span X Y z)) :=
    legal_fun fun W _ k=>l.map ((((((legal_span.map (legal_auto V W)).app
      (legal_auto s W)).app (legal_auto r W)).app (legal_auto X W)).app (legal_auto Y W)).app k)
  refine sum_chain before ?_ ?_ ?_ (fun z=>h (span X Y z)) u v
  · simp [before_iff]
  · intro i j k
    simp only [before_iff]
    rintro (a|⟨a,p⟩) (b|⟨b,q⟩)
    · exact Or.inl (b.trans a)
    · exact Or.inl (b.trans_lt a)
    · exact Or.inl (b.trans_eq a)
    · exact Or.inr ⟨b.trans a,q.trans p⟩
  · intro i j
    simp only [before_iff]
    intro a b
    have u:=(not_or.mp a).1
    have v:=(not_or.mp b).1
    have c:=le_antisymm (not_lt.mp u) (not_lt.mp v)
    have d:=le_antisymm (not_lt.mp fun z=>a (.inr ⟨c.symm,z⟩))
      (not_lt.mp fun z=>b (.inr ⟨c,z⟩))
    exact ext d (by rw [d] at c;exact add_left_cancel c)
variable (hx:X.On s) (hy:Y.On r)
def frame:V.Frame where
  index:=grid s r
  pre:=pre X Y
  post:=post X Y
  low:=lo X Y
  high:=high X Y
  legal_pre:=((((legal_pre.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  legal_post:=((((legal_post.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  legal_low:=((((legal_lo.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  legal_high:=((((legal_high.app (legal_auto V)).app (legal_auto s)).app
    (legal_auto r)).app (legal_auto X)).app (legal_auto Y)
  join:=step X Y
  meet _:=meet hx hy
  telescope h l:=telescope hx hy h l
def left:(frame hx hy).Code X where
  val:=x
  mod:=x_mod
  legal_val:=legal_fun fun P _ e=>plot_x (legal_auto s P) (legal_auto r P) e
  low _:=inf_le_left
  high k:=(le_after k).trans le_sup_left
def right:(frame hx hy).Code Y where
  val:=y
  mod:=y_mod
  legal_val:=legal_fun fun P _ e=>plot_y (legal_auto s P) (legal_auto r P) e
  low _:=inf_le_right
  high k:=(le_after k).trans le_sup_right
lemma ordered:((left hx hy).add (right hx hy)).Ordered :=
  fun _=>post_le_add
end Rect
lemma On.frame (hx:X.On s) (hy:Y.On r) :
    ∃ (F:V.Frame) (x:F.Code X) (y:F.Code Y),
    (x.add y).Ordered ∧
    (∀ i,x.val i∈s)∧(∀ i,y.val i∈r) ∧
    hcard F.index=s.card*r.card :=
  ⟨Rect.frame hx hy,Rect.left hx hy,Rect.right hx hy,Rect.ordered hx hy,Rect.x_mem,Rect.y_mem,by
    change hcard (Rect.grid s r)=_
    exact hcard_prod s.index r.index⟩
lemma frame (X Y:V.Flag) :
    ∃ (F:V.Frame) (x:F.Code X) (y:F.Code Y),(x.add y).Ordered:=by
  obtain ⟨_,hx⟩:=X.grain
  obtain ⟨_,hy⟩:=Y.grain
  exact ⟨Rect.frame hx hy,Rect.left hx hy,Rect.right hx hy,Rect.ordered hx hy⟩
@[simp] theorem plus_zero (X:V.Flag):X+0=X:=by
  obtain ⟨F,x,_,_⟩:=X.frame X
  simp [(x.add F.zero).eq_iff x]
lemma ordered_frame (X:V.Flag):∃ (F:V.Frame) (x:F.Code X),x.Ordered:=by
  rw [← X.plus_zero]
  obtain ⟨F,x,y,o⟩:=X.frame 0
  exact ⟨F,x.add y,o⟩
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open HX NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
def Supermodular {α β:Type*} [Lattice α] [Add β] [LE β] (h:α→β):Prop :=
  ∀ a b,h a+h b≤h (a⊓b)+h (a⊔b)
def Submodular {α β:Type*} [Lattice α] [Add β] [LE β] (h:α→β):Prop :=
  ∀ a b,h (a⊓b)+h (a⊔b)≤h a+h b
namespace HX.Obj.Flag
variable (X Y:V.Flag) (h:V.Sub→G.R)
lemma lift_nonneg (k:∀ a,0≤h a) (bot:h ⊥ = 0) (top:h ⊤ = 0)
    (l:Legal h:=by assumption):0≤X.lift h:=by
  rw [lift_layer _ _ l,← Piece.integral_zero]
  apply Piece.integral_le
  intro t
  rw [Piece.zero_val,density_val,cut_zero];split <;> simpa [bot,top] using k (X.cut t)
lemma lift_scale (a) (ma:G.Mod a:=by assumption) (l:Legal h:=by assumption) :
    (X.scale a ma).lift h=max (G.res a) 0*X.lift h:=by
  obtain ⟨F,x,o⟩:=X.ordered_frame
  rw [(o.scale a ma).lift h l,o.lift h l,← Scale.sum_mul _
    (legal_bin Scale.legal_mul x.legal_res (F.legal_step.app l))]
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_scale,mul_assoc]
lemma lift_shift (a) (ma:G.Mod a:=by assumption) (l:Legal h:=by assumption) :
    (X.shift a ma).lift h=X.lift h+G.res a*(h ⊤ - h ⊥):=by
  obtain ⟨F,x,o⟩:=X.ordered_frame
  have k:=F.legal_step.app l
  rw [(o.shift a ma).lift h l,o.lift h l,← F.sum_step h l,← Scale.sum_mul _ k,
    ← Scale.sum_add (legal_bin Scale.legal_mul x.legal_res k)
      (legal_bin Scale.legal_mul (legalK _) k)]
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_shift,add_mul]
@[simp] theorem tr_shift (a ma) :
    (X.shift a ma).tr=X.tr+G.res a*V.dim:=by
  rw [tr,X.lift_shift Sub.dim a ma (Sub.legal_dim.app (legal_auto V)),Sub.dim_bot,sub_zero]
  rfl
@[simp] theorem tr_scale (a ma):(X.scale a ma).tr=max (G.res a) 0*X.tr :=
  X.lift_scale Sub.dim a ma (Sub.legal_dim.app (legal_auto V))
@[simp] theorem tr_add:(X+Y).tr=X.tr+Y.tr:=by
  obtain ⟨F,x,y,_⟩:=X.frame Y
  rw [(x.add y).tr,x.tr,y.tr,← Scale.sum_add
    (legal_bin Scale.legal_mul x.legal_res F.legal_mass)
    (legal_bin Scale.legal_mul y.legal_res F.legal_mass)]
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_add,add_mul]
end HX.Obj.Flag
variable {h:V.Sub→G.R}
lemma Submodular.neg (s:Submodular h):Supermodular (fun a => -h a) :=
  fun a b=>by linarith [s a b]
lemma Supermodular.neg (s:Supermodular h):Submodular (fun a => -h a) :=
  fun a b=>by linarith [s a b]
lemma Supermodular.lift (s:Supermodular h) (l:Legal h:=by assumption) :
    Supermodular (fun X:V.Flag=>X.lift h):=by
  intro X Y
  simp only [Obj.Flag.lift_layer _ h l,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,Obj.Flag.density_val,Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]
lemma Submodular.lift (s:Submodular h) (l:Legal h:=by assumption) :
    Submodular (fun X:V.Flag=>X.lift h):=by
  intro X Y
  simp only [Obj.Flag.lift_layer _ h l,← Piece.integral_add]
  apply Piece.integral_le
  intro t
  simp only [Piece.add_val,Obj.Flag.density_val,Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]
lemma Supermodular.defect (s:Supermodular h) (F:V.Frame) (a)
    (l:Legal h:=by assumption):0≤F.defect h a:=by
  unfold Obj.Frame.defect
  refine Scale.sum_nonneg ?_ ?_
  · exact legal_fun fun P _ i =>
      (((Obj.Frame.legal_gap.map (legal_auto V P)).app (l P)).app
        (F.legal_pre.map i)).app (((Obj.Sub.legal_inf.map (legal_auto V P)).app
          (F.legal_post.map i)).app (legal_auto a P))
  intro i;unfold Obj.Frame.gap
  linarith [s (F.pre i) (F.post i⊓a)]
lemma Supermodular.lift_add (s:Supermodular h) (X Y:V.Flag)
    (l:Legal h:=by assumption) :
    X.lift h+Y.lift h≤(X+Y).lift h:=by
  obtain ⟨F,x,y,o⟩:=X.frame Y
  have p (Z:V.Flag):0≤Z.lift (F.defect h) :=
    Z.lift_nonneg _ (fun a=>s.defect F a l) (F.defect_bot h l) (F.defect_top h l) (F.legal_defect.app l)
  rw [x.lift_add y o h l];linarith [p X,p Y]
lemma Submodular.lift_add (s:Submodular h) (X Y:V.Flag)
    (l:Legal h:=by assumption) :
    (X+Y).lift h≤X.lift h+Y.lift h:=by
  simpa only [Obj.Flag.lift_neg _ _ l,← neg_add,neg_le_neg_iff] using s.neg.lift_add X Y
    (legal_fun fun _ _ p=>Scale.legal_neg.map (l.map p))
lemma Supermodular.lift_seg (s:Supermodular h) (X Y:V.Flag) {t:(fixed Real)}
    (lo:0≤t) (hi:t≤1) (l:Legal h:=by assumption) :
    (1 - G.res t)*X.lift h+G.res t*Y.lift h≤(X.seg Y t).lift h:=by
  unfold Obj.Flag.seg
  have m:G.Mod t:=Scale.Mod.of_between G.mod_one lo hi
  have u:0≤G.res t:=by
    simpa only [Scale.res_zero] using Piece.resMonoSand G.mod_zero m lo
  have v:G.res t≤1:=by
    simpa only [Scale.res_one] using Piece.resMonoSand m G.mod_one hi
  refine le_trans ?_ (s.lift_add _ _ l)
  rw [X.lift_scale h _ _ l,Y.lift_scale h _ _ l,max_eq_left lo,min_eq_left hi,
    Scale.res_sub G.mod_one m,Scale.res_one,max_eq_left (sub_nonneg.mpr v),max_eq_left u]
lemma Submodular.lift_seg (s:Submodular h) (X Y:V.Flag) {t:(fixed Real)}
    (lo:0≤t) (hi:t≤1) (l:Legal h:=by assumption) :
    (X.seg Y t).lift h≤(1 - G.res t)*X.lift h+G.res t*Y.lift h:=by
  simpa only [Obj.Flag.lift_neg _ _ l,mul_neg,← neg_add,neg_le_neg_iff]
    using s.neg.lift_seg X Y lo hi (legal_fun fun _ _ p=>Scale.legal_neg.map (l.map p))
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open NumberField Real
variable {K:Type} [Field K]
def Half (x:K):Prop :=
  ∃ n:ℕ, ∃ y:𝓞 K,(2:K)^n*x=y
inductive Zoom (K:Type) [Field K] where
  | wide
  | focus (σ:Arch K)
namespace Zoom
def integral (z:Zoom K) (x:K):Prop :=
  match z with
  | wide=>∃ y:𝓞 K,x=y
  | focus _=>Half x
def active (z:Zoom K) (τ:Arch K):Prop :=
  match z with
  | wide=>True
  | focus σ=>τ=σ
structure Bound (z:Zoom K) (w:ℝ) (x:K):Prop where
  integral:z.integral x
  norm (σ:Arch K):z.active σ → ‖σ x‖ ≤ exp w
end Zoom
structure Digits (z:Zoom K) (H D w:ℝ) (s:Finset K) where
  I:Type
  [finite:Fintype I]
  bit:I→K→ℤ
  bits i x:bit i x=0∨bit i x=1
  coeff:I→K
  integral i:z.integral (coeff i)
  repr x:x∈s→z.Bound w x → ∑ i,coeff i*bit i x=x
  cost:I→ℝ
  nonneg i:0≤cost i
  total : ∑ i,exp (-cost i)≤1
  weighted σ:z.active σ→(∑ i, ‖σ (coeff i)‖ * exp (H*cost i))≤exp (D+w)
instance rinsta433bcfc:rankInstanceType (@Digits.finite) := @Digits.finite
def Digitizes (z:Zoom K) (H D:ℝ):Prop :=
  ∀ w s,Nonempty (Digits z H D w s)
def DigitSupply:Prop :=
  ∀ H:ℝ,1≤H → ∃ D:ℝ,1≤D ∧
    ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K],
    (∀ σ:Arch K,Digitizes (.focus σ) H D) ∧
    (∃ D':ℝ,1≤D'∧Digitizes (.wide (K:=K)) H D')
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def Supplies (soft:Bool) (a g:ℝ) (b:Band) (u:ℝ) (c:Band):Prop :=
  ∀ w:ℝ,0<w → |log w - log u| ≤ exp (-4*g) →
    (b.scale w).Inside c ∧
    (soft=true→w*(a*c.mu)≤a*b.mu+exp (-g))
def tokError (m:ℕ) (A t:ℝ) (thin:Bool):ℝ :=
  if thin then m*exp (-t) - t else A*m*t
def tint (ϖ:𝓞 K) (m:ℕ) {L:ℕ} (j:Fin L):𝓞 K :=
  if j.val < m then 1 else ϖ
structure Address (K:Type) [Field K] where
  focus:Arch K
  t:ℝ
  thin:Bool
  pool:Finset K
abbrev Responses (K:Type) [Field K]:=Address K→Finset K
structure Layout (L:ℕ) (d:Design K) where
  k:ℕ
  p:Fin L→d.M→𝓞 K
  z:ℝ
  r:d.M→𝓞 K
  T:Type
  [finite:Fintype T]
  atTok:T→Address K
  bit:T→d.M→ℤ
  coeff:T→K
instance rinst2e0b00fa:rankInstanceType (@Layout.finite) := @Layout.finite
def Admissible (d:Design K) (i:d.I) (x:𝓞 K):Prop :=
  ∀ σ:Arch K, ‖σ x‖ ≤ exp (d.w i+d.prec i σ)
variable [NumberField K]
structure Feed (d:Design K) (A:ℝ) (addr:Address K)
    (bit:d.M→ℤ) (i:d.I) (c:K):Prop where
  half:Half c
  center s:c*d.center i s=bit s
  normal x:Admissible d i x →
    c*x∈addr.pool ∧
      ‖addr.focus (c*x)‖ ≤ exp (if addr.thin then -A*addr.t^2 else 100*addr.t)
  special s :
    let y:=c*(d.goal - d.center) i s
    y∈addr.pool ∧ ‖addr.focus y‖ ≤ exp (-A*addr.t^2)
namespace Layout
variable {m L:ℕ} {d:Design K}
def answer (l:Layout L d) (x:𝓞 K) (s:d.M) (e:l.T→K):K :=
  x+2^(l.k*L)*(l.r s + ∑ j,l.coeff j*e j)
structure Valid (l:Layout L d) (ϖ:𝓞 K) (soft:Bool) (m:ℕ)
    (a:ℝ) (b:Band) (g A B C:ℝ) (R:Responses K):Prop where
  bits j s:l.bit j s=0∨l.bit j s=1
  repr s : ∑ j,l.coeff j*l.bit j s=(l.r s:K)
  injective:Injective (fun s↦(l.r s,(fun i↦l.p i s),fun i↦(d.goal - d.center) i s))
  gap i s :
    (d.goal - d.center) i s=0 ∨
      i∈d.pad∧(d.goal - d.center) i s=1
  divisible i:i∈d.pad → ∀ s,(ϖ ∣ d.center i s∨(2:𝓞 K) ∣ d.center i s)
  lift j s s':(2:𝓞 K)^l.k ∣ l.p j s - l.p j s'→l.p j s=l.p j s'
  nonneg:0≤l.z
  size j s (σ:Arch K) : ‖σ (l.p j s)‖ ≤ exp l.z
  pre j:∃ i:d.I,
    Supplies soft a g b 1 (d.band i) ∧
    (∀ s,d.center i s=tint ϖ m j*l.p j s) ∧
    (∀ s x,Admissible d i x → ∀ σ:Arch K, ‖σ ↑(d.center i s+x)‖ ≤ exp l.z)
  tokens j:g≤(l.atTok j).t
  budget :
    ∑ j,exp (-(l.atTok j).t)≤finrank ℚ K*L*exp (-g)/2
  booster j u:1/A≤u→u≤A →
    ∃ i:d.I,Supplies soft a g b u (d.band i) ∧
      ∃ c,Feed d A (l.atTok j) (l.bit j) i c
  output (x:𝓞 K)
      (hx:∀ σ:Arch K, ‖σ x‖ ≤ exp (L*l.z+B*L*(g+log L)))
      (s:d.M) (special:Bool)
      (e:l.T→K)
      (he:∀ j,e j∈R (l.atTok j)∧Half (e j))
      (he':∀ j, ‖(l.atTok j).focus (e j)‖ ≤
        exp (tokError m A (l.atTok j).t (special || (l.atTok j).thin))) :
    ∃ y:𝓞 K,(y:K)=l.answer x s e ∧
      Cube (d.v+L*if soft && !special then C*g else exp (-g)) y
end Layout
def Layouts:Prop :=
  ∀ A:ℝ,1≤A → ∃ C:ℝ,A≤C ∧
    ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (ϖ:𝓞 K) (B:ℝ),1≤B →
      ∃ D:ℝ,B≤D ∧
        ∀ (soft:Bool) (m L:ℕ) (a:ℝ),Scale m L a →
          ∀ g:ℝ,C≤g → ∀ R:Responses K,
            ∃ U:ℝ,1≤U ∧
              ∀ w₀:ℝ, ∀ᶠ v in atTop,
                ∀ b:Band,Fit a b →
                  ∃ d:Design K,
                    d.Good soft m L a b g C D U ∧
                    v≤d.v∧d.v≤v+1∧(∀ i,w₀≤d.w i) ∧
                    ∃ l:Layout L d,l.Valid ϖ soft m a b g A B C R
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW
open WeierstrassCurve Filter
private lemma clear_denom (x y:ℚ) :
    ∃ (u:ℚˣ) (a b:ℤ),u^4*x=a∧u^6*y=b:=by
  refine ⟨Units.mk0 (x.den*(y.den:ℚ)) (by positivity),
    x.den^3*y.den^4*x.num,x.den^6*y.den^5*y.num, ?_, ?_⟩
  all_goals
    rw [Units.val_mk0]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
lemma exists_short (E:WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W:WeierstrassCurve ℤ),EC.Admissible W ∧
      ∃ c:VariableChange ℚ,c•E=W.map (Int.castRingHom ℚ):=by
  let:Invertible (2:ℚ):=invertibleOfNonzero (by norm_num)
  let:Invertible (3:ℚ):=invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩:=E.exists_variableChange_isShortNF
  obtain ⟨u,a,b,ha,hb⟩:=clear_denom (c•E).a₄ (c•E).a₆
  let s:VariableChange ℚ:=⟨u⁻¹,0,0,0⟩
  let W:=EC.shortCurve a b
  have e:(s*c)•E=W.map (Int.castRingHom ℚ):=by
    rw [mul_smul]
    generalize h:c•E=F at *
    ext <;> simp [variableChange_def,W,EC.shortCurve,s,
      a₂_of_isShortNF,ha,hb]
  refine ⟨W,⟨rfl,rfl,rfl,fun h => ?_⟩,_,e⟩
  exact ((s*c)•E).isUnit_Δ.ne_zero (by rw [e,map_Δ,h,map_zero])
end OAI.NumberTheory.RankCircuits.HW
end
section
namespace OAI.NumberTheory.RFS
export OAI.NumberTheory.ShaFiniteness (Amb AutC alg Fixes VPlace AllVPlace scale scale_pos scale_add IsFee Relax ScoreScale Pad padRes padMap padQ padContact localDiffAt localDiff Move History padApprox exists_coe_padicAlgCl cp_isometry cp_transport apply_padMap padMap_mem fixes_padQ padMap_eq padQ_eq padAlg mem_padAlg padQ_le alg_le_padAlg)
end OAI.NumberTheory.RFS
end
section
namespace OAI.NumberTheory.RFS.Area
export OAI.NumberTheory.ShaFiniteness.Area (advance path_iff)
end OAI.NumberTheory.RFS.Area
end
section
namespace OAI.NumberTheory.RFS.Jets
export OAI.NumberTheory.ShaFiniteness.Jets (rank_add rank_sum rank_scalar rank_map rank_rows rank_same_rows)
end OAI.NumberTheory.RFS.Jets
end
section
namespace OAI.NumberTheory.RFS.VPlace
export OAI.NumberTheory.ShaFiniteness.VPlace (mk rep mk_rep mk_eq_mk weight weight_pos sum_weight_mul sum_weight)
end OAI.NumberTheory.RFS.VPlace
end
section
namespace OAI.NumberTheory.RFS.IsFee
export OAI.NumberTheory.ShaFiniteness.IsFee (nonneg proj const add const_mul mul_const div_const sum)
end OAI.NumberTheory.RFS.IsFee
end
section
namespace OAI.NumberTheory.RFS.Tensor
export OAI.NumberTheory.ShaFiniteness.Tensor (exists_lex_max ultra ultra_le optimize Exposure exists_exposure)
end OAI.NumberTheory.RFS.Tensor
end
section
namespace OAI.NumberTheory.RFS.Arch
export OAI.NumberTheory.ShaFiniteness.Arch (Stripe)
end OAI.NumberTheory.RFS.Arch
end
section
namespace OAI.NumberTheory.RFS.Arch.Stripe
export OAI.NumberTheory.ShaFiniteness.Arch.Stripe (stripe pos walk low mem_low card_low walk_zero walk_add walk_cancel forward backward nowrap together)
end OAI.NumberTheory.RFS.Arch.Stripe
end
section
namespace OAI.NumberTheory.RFS.Relax
export OAI.NumberTheory.ShaFiniteness.Relax (bound two usc bias deg deg_bot relax_deg)
end OAI.NumberTheory.RFS.Relax
end
section
namespace OAI.NumberTheory.RFS.ScoreScale
export OAI.NumberTheory.ShaFiniteness.ScoreScale (Free nonneg total Reads Bound score filter eventually tendsto_round total_mono total_eventually_mono total_zero total_add total_neg total_sub total_const_mul total_nonneg reads_zero bound_zero seq total_seq reads_seq filter_seq single reads_single' reads_single bound_single score_single diagonal)
end OAI.NumberTheory.RFS.ScoreScale
end
section
namespace OAI.NumberTheory.RFS.ScoreScale.Reads
export OAI.NumberTheory.ShaFiniteness.ScoreScale.Reads (tendsto unique score le' le nonneg congr' congr add neg sub const_mul mul_const sum bound)
end OAI.NumberTheory.RFS.ScoreScale.Reads
end
section
namespace OAI.NumberTheory.RFS.ScoreScale.Bound
export OAI.NumberTheory.ShaFiniteness.ScoreScale.Bound (reads add neg sub const_mul mul_const sum congr' congr between' between mono)
end OAI.NumberTheory.RFS.ScoreScale.Bound
end
section
namespace OAI.NumberTheory.RFS.Edge
export OAI.NumberTheory.ShaFiniteness.Edge (Bill Moment)
end OAI.NumberTheory.RFS.Edge
end
section
namespace OAI.NumberTheory.RFS.Edge.Bill
export OAI.NumberTheory.ShaFiniteness.Edge.Bill (weaken add scale scale_iff mono sum swap swap_iff)
end OAI.NumberTheory.RFS.Edge.Bill
end
section
namespace OAI.NumberTheory.RFS.Edge.Moment
export OAI.NumberTheory.ShaFiniteness.Edge.Moment (weaken conv gaussian spread)
end OAI.NumberTheory.RFS.Edge.Moment
end
section
namespace OAI.NumberTheory.RFS.Tape
export OAI.NumberTheory.ShaFiniteness.Tape (Slope)
end OAI.NumberTheory.RFS.Tape
end
section
namespace OAI.NumberTheory.RFS.Tape.Slope
export OAI.NumberTheory.ShaFiniteness.Tape.Slope (tendsto le neg linear affine shift lower upper exists_superadditive)
end OAI.NumberTheory.RFS.Tape.Slope
end
section
namespace OAI.NumberTheory.RFS.Move
export OAI.NumberTheory.ShaFiniteness.Move (cost cost_nonneg map map_v map_d map_X cost_map)
end OAI.NumberTheory.RFS.Move
end
section
namespace OAI.NumberTheory.RFS.History
export OAI.NumberTheory.ShaFiniteness.History (instCut instCut_nil instCut_cons instCut_append instCut_id instCut_instCut On on_nil on_cons on_append on_and on_instCut At at_nil at_cons at_append at_and at_instCut avoids cost cost_nil cost_cons cost_append cost_instCut cost_nonneg)
end OAI.NumberTheory.RFS.History
end
section
namespace OAI.NumberTheory.RFS.History.On
export OAI.NumberTheory.ShaFiniteness.History.On (imp head tail cons)
end OAI.NumberTheory.RFS.History.On
end
section
namespace OAI.NumberTheory.RFS.History.At
export OAI.NumberTheory.ShaFiniteness.History.At (imp head tail cons)
end OAI.NumberTheory.RFS.History.At
end
section
namespace OAI.NumberTheory.RFS.Tensor.Grids
export OAI.NumberTheory.ShaFiniteness.Tensor.Grids (count point pos avg avg_apply const mono fee tendsto_translate)
end OAI.NumberTheory.RFS.Tensor.Grids
end
section
namespace OAI.NumberTheory.RFS.Tensor.Simons
export OAI.NumberTheory.ShaFiniteness.Tensor.Simons (Problem)
end OAI.NumberTheory.RFS.Tensor.Simons
end
section
namespace OAI.NumberTheory.RFS.Tensor.Simons.Problem
export OAI.NumberTheory.ShaFiniteness.Tensor.Simons.Problem (Cand candidate low low_le le_low weight weight_pos weight_succ err step step_fee exists_opt K pick recK cand K_fee mono F floor monoF opt increment tail bdd exposure)
end OAI.NumberTheory.RFS.Tensor.Simons.Problem
end
section
namespace OAI.NumberTheory.RFS.Tensor.Simons.Problem.Cand
export OAI.NumberTheory.ShaFiniteness.Tensor.Simons.Problem.Cand (mix)
end OAI.NumberTheory.RFS.Tensor.Simons.Problem.Cand
end
section
namespace OAI.NumberTheory.RFS.Pad
export OAI.NumberTheory.ShaFiniteness.Pad (absTransport fixes_of_norm_eq)
end OAI.NumberTheory.RFS.Pad
end
section
namespace OAI.NumberTheory.RFS.Fixes
export OAI.NumberTheory.ShaFiniteness.Fixes (cp_conj map_mem_padAlg pad_norm)
end OAI.NumberTheory.RFS.Fixes
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open Filter
open scoped unitInterval Topology NNReal
class Space (X:Type*) [MetricSpace X]:Prop where
  segment (a b:X) (t:I):∃ c:X, ∀ z:X,
    dist z c^2≤(1 - (t:ℝ))*dist z a^2+t*dist z b^2 -
      (1 - (t:ℝ))*t*dist a b^2
variable {X Y:Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]
def chord (a b:X) (t:I):X :=
  (Space.segment a b t).choose
lemma cn (a b:X) (t:I) (z:X) :
    dist z (chord a b t)^2 ≤
      (1 - (t:ℝ))*dist z a^2+t*dist z b^2 -
      (1 - (t:ℝ))*t*dist a b^2 :=
  (Space.segment a b t).choose_spec z
variable {a b z:X} {t:I}
lemma eq_chord (ha:dist z a≤t*dist a b)
    (hb:dist z b≤(1 - (t:ℝ))*dist a b):z=chord a b t:=by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  have ha':=pow_le_pow_left₀ dist_nonneg ha 2
  have hb':=pow_le_pow_left₀ dist_nonneg hb 2
  have h0:0≤(t:ℝ):=t.2.1
  have h1:0≤1 - (t:ℝ):=sub_nonneg.mpr t.2.2
  linear_combination (1 - (t:ℝ))*ha'+(t:ℝ)*hb'
@[simp] theorem chord_zero (a b:X):chord a b 0=a:=by
  symm
  exact eq_chord (by simp) (by simp)
@[simp] theorem chord_one (a b:X):chord a b 1=b:=by
  symm
  exact eq_chord (by simp [dist_comm]) (by simp)
@[simp] theorem chord_same (a:X) (t:I):chord a a t=a:=by
  symm
  exact eq_chord (by simp) (by simp)
private lemma chord_endpoints (a b:X) (t:I) :
    dist (chord a b t) a=t*dist a b ∧
    dist (chord a b t) b=(1 - (t:ℝ))*dist a b:=by
  have h0:0≤(t:ℝ):=t.2.1
  have h1:0≤1 - (t:ℝ):=sub_nonneg.mpr t.2.2
  have ha:dist (chord a b t) a≤t*dist a b:=by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self]
    exact le_of_eq (by ring)
  have hb:dist (chord a b t) b≤(1 - (t:ℝ))*dist a b:=by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self,dist_comm b a]
    exact le_of_eq (by ring)
  constructor
  · linarith [dist_triangle_left a b (chord a b t)]
  · linarith [dist_triangle_left a b (chord a b t)]
@[simp] theorem dist_chord_left (a b:X) (t:I) :
    dist (chord a b t) a=t*dist a b:=(chord_endpoints a b t).1
@[simp] theorem dist_chord_right (a b:X) (t:I) :
    dist (chord a b t) b=(1 - (t:ℝ))*dist a b:=(chord_endpoints a b t).2
@[simp] theorem chord_symm (a b:X) (t:I) :
    chord a b (σ t)=chord b a t:=by
  apply eq_chord
  · rw [dist_chord_right,unitInterval.coe_symm_eq,sub_sub_cancel,dist_comm a b]
  · rw [dist_chord_left,unitInterval.coe_symm_eq,dist_comm a b]
lemma map_chord {f:X→Y} (hf:Isometry f) (a b:X) (t:I) :
    f (chord a b t)=chord (f a) (f b) t:=by
  apply eq_chord <;> simp [hf.dist_eq]
@[simp] theorem dist_chord_time (a b:X) (s t:I) :
    dist (chord a b s) (chord a b t)=dist s t*dist a b:=by
  rw [Subtype.dist_eq,Real.dist_eq]
  apply le_antisymm
  · refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_chord_left,dist_chord_right,mul_pow |(s:ℝ) - t|, sq_abs]
    exact le_of_eq (by ring)
  · have h:=abs_dist_sub_le (chord a b s) (chord a b t) a
    rwa [dist_chord_left,dist_chord_left, ← sub_mul,abs_mul,
      abs_of_nonneg (dist_nonneg (x:=a) (y:=b))] at h
lemma dist_chord_tip (a b c:X) (t:I) :
    dist (chord a b t) (chord a c t)≤t*dist b c:=by
  have h0:0≤(t:ℝ):=t.2.1
  have h1:0≤1 - (t:ℝ):=sub_nonneg.mpr t.2.2
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_chord_left,dist_comm _ c]
  have h:=cn a b t c
  rw [dist_comm c a,dist_comm c b] at h
  linear_combination (t:ℝ)*h
lemma dist_chord_le (a b c d:X) (t:I) :
    dist (chord a b t) (chord c d t)≤(1 - (t:ℝ))*dist a c+t*dist b d:=by
  refine (dist_triangle _ (chord c b t) _).trans (add_le_add ?_ (dist_chord_tip c b d t))
  simpa only [chord_symm,unitInterval.coe_symm_eq] using dist_chord_tip b a c (σ t)
lemma chord_convexComb (a b:X) (r s t:I) :
    chord a b (Set.Icc.convexComb r s t) =
    chord (chord a b r) (chord a b s) t:=by
  symm
  apply eq_chord
  · have h:=dist_chord_le (chord a b r) (chord a b s) a a t
    rw [chord_same,dist_chord_left,dist_chord_left] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h
  · have h:=dist_chord_le (chord a b r) (chord a b s) b b t
    rw [chord_same,dist_chord_right,dist_chord_right] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h
lemma chord_chord_tip (a b:X) (s t:I) :
    chord a (chord a b s) t=chord a b (s*t):=by
  have h:=(chord_convexComb a b 0 s t).symm
  rw [chord_zero] at h
  rw [h]
  congr 1
  ext
  simp [mul_comm]
lemma tendsto_chord {α:Type*} {l:Filter α}
    {f g:α→X} {r:α→I}
    (hf:Tendsto f l (𝓝 a)) (hg:Tendsto g l (𝓝 b)) (hr:Tendsto r l (𝓝 t)) :
    Tendsto (fun i=>chord (f i) (g i) (r i)) l (𝓝 (chord a b t)):=by
  rw [tendsto_iff_dist_tendsto_zero]
  have h :
      Tendsto (fun i=>((1 - (r i:ℝ))*dist (f i) a+r i*dist (g i) b) +
        dist (r i) t*dist a b) l (𝓝 0):=by
    have hr':=(continuous_subtype_val.tendsto t).comp hr
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub hr').mul
      (tendsto_iff_dist_tendsto_zero.mp hf) |>.add
      (hr'.mul (tendsto_iff_dist_tendsto_zero.mp hg))).add
      ((tendsto_iff_dist_tendsto_zero.mp hr).mul_const (dist a b))
  refine squeeze_zero (fun _=>dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (chord a b (r i)) _).trans
    (add_le_add (dist_chord_le _ _ _ _ _) (dist_chord_time a b (r i) t).le)
lemma continuous_chord {α:Type*} [TopologicalSpace α]
    {f g:α→X} {r:α→I}
    (hf:Continuous f) (hg:Continuous g) (hr:Continuous r) :
    Continuous (fun i=>chord (f i) (g i) (r i)) :=
  continuous_iff_continuousAt.mpr fun x=>tendsto_chord (hf.tendsto x) (hg.tendsto x) (hr.tendsto x)
def halfTime:I:=⟨1/2,by constructor <;> norm_num⟩
@[simp] theorem coe_halfTime:(halfTime:ℝ)=1/2:=rfl
@[simp] theorem symm_halfTime:σ halfTime=halfTime:=by ext;simp;norm_num
lemma chord_halfTime_symm (a b:X):chord a b halfTime=chord b a halfTime:=by
  simpa only [symm_halfTime] using chord_symm a b halfTime
def Geoconvex (s:Set X):Prop :=
  ∀ ⦃a:X⦄, a∈s → ∀ ⦃b:X⦄, b∈s → ∀ t,chord a b t∈s
namespace Geoconvex
variable {s u:Set X}
lemma univ:Geoconvex (Set.univ:Set X) :=
  fun _ _ _ _ _=>Set.mem_univ _
lemma inter (hs:Geoconvex s) (hu:Geoconvex u):Geoconvex (s ∩ u) :=
  fun _ ha _ hb t=>⟨hs ha.1 hb.1 t,hu ha.2 hb.2 t⟩
lemma iInter {ι:Sort*} {S:ι→Set X} (h:∀ i,Geoconvex (S i)) :
    Geoconvex (⋂ i,S i):=by
  intro a ha b hb t
  simp only [Set.mem_iInter] at *
  exact fun i=>h i (ha i) (hb i) t
lemma closure (hs:Geoconvex s):Geoconvex (closure s):=by
  intro a ha b hb t
  refine map_mem_closure₂ (f:=fun x y=>chord x y t) ?_ ha hb (fun _ hx _ hy=>hs hx hy t)
  unfold Function.uncurry
  exact continuous_chord continuous_fst continuous_snd continuous_const
lemma of_range {Z:Type*} [MetricSpace Z] {f:Z→X}
    (h:Geoconvex (Set.range f)) (hf:Isometry f):Space Z where
  segment a b t:=by
    obtain ⟨c,hc⟩:=h (Set.mem_range_self a) (Set.mem_range_self b) t
    refine ⟨c,fun z => ?_⟩
    simpa only [← hc,hf.dist_eq] using cn (f a) (f b) t (f z)
lemma space (hs:Geoconvex s):Space s :=
  of_range (by simpa) isometry_subtype_coe
lemma range_iso {f:Y→X} (hf:Isometry f) :
    Geoconvex (Set.range f):=by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ t
  exact ⟨_,map_chord hf a b t⟩
lemma closedBall (x:X) (r:ℝ):Geoconvex (Metric.closedBall x r):=by
  intro a ha b hb t
  rw [Metric.mem_closedBall] at *
  have h:=dist_chord_le a b x x t
  rw [chord_same] at h
  have h0:=unitInterval.nonneg t
  have h1:=unitInterval.one_minus_nonneg t
  linear_combination h+(1 - (t:ℝ))*ha+(t:ℝ)*hb
lemma equalizer {f g:X→Y} (hf:Isometry f) (hg:LipschitzWith 1 g) :
    Geoconvex {x | f x=g x}:=by
  intro a ha b hb t
  simp only [Set.mem_ofPred_eq] at *
  rw [map_chord hf]
  symm
  apply eq_chord
  · rw [hf.dist_eq,ha]
    simpa using hg.dist_le_mul (chord a b t) a
  · rw [hf.dist_eq,hb]
    simpa using hg.dist_le_mul (chord a b t) b
lemma fixed {f:X→X} (hf:LipschitzWith 1 f) :
    Geoconvex {x | f x=x}:=by
  simpa [eq_comm] using equalizer isometry_id hf
end Geoconvex
lemma val_chord {s:Set X} [Space s] (a b:s) (t:I) :
    ((chord a b t:s):X)=chord (a:X) b t :=
  map_chord isometry_subtype_coe a b t
def cross (a b c d:X):ℝ :=
  (dist a d^2+dist b c^2 - dist a c^2 - dist b d^2)/2
omit [Space X] in
lemma cross_symm (a b c d:X):cross a b c d=cross c d a b:=by
  simp only [cross]
  rw [dist_comm a d,dist_comm b c,dist_comm a c,dist_comm b d]
  ring
omit [Space X] in
lemma cross_neg (a b c d:X):cross a b d c = -cross a b c d:=by
  simp only [cross];ring
omit [Space X] in
@[simp] theorem cross_self (a b:X):cross a b a b=dist a b^2:=by
  simp only [cross,dist_self,dist_comm b a]
  ring
omit [Space X] in
lemma cross_add (a b c d m:X) :
    cross a b c d=cross a b c m+cross a b m d:=by
  simp only [cross];ring
lemma cn_joint (a b c d:X) (t:I) :
    dist (chord a c t) (chord b d t)^2 ≤
    (1 - (t:ℝ))^2*dist a b^2+(t:ℝ)^2*dist c d^2 +
      2*(1 - (t:ℝ))*t*cross a b c d:=by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b,dist_comm _ d]
  have hb:=cn a c t b
  have hd:=cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a,dist_comm d c] at hd
  unfold cross
  have h0:=unitInterval.nonneg t
  have h1:=unitInterval.one_minus_nonneg t
  linear_combination (1 - (t:ℝ))*hb+(t:ℝ)*hd
private lemma polar {A B c:ℝ} (a:0<A) (b:0<B)
    (h:∀ t:I,0≤(1 - (t:ℝ))^2*A^2+(t:ℝ)^2*B^2 +
      2*(1 - (t:ℝ))*t * -c):c≤A*B:=by
  let t:I:=⟨A/(A+B),unitInterval.div_mem a.le (by positivity) (by linarith)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0<2*A*B by positivity)
  linear_combination h
lemma cross_le (a b c d:X):cross a b c d≤dist a b*dist c d:=by
  by_cases hab:a=b
  · subst b;simp only [cross,dist_self];exact le_of_eq (by ring)
  by_cases hcd:c=d
  · subst d;simp only [cross,dist_self];exact le_of_eq (by ring)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) ?_
  intro t
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)
lemma abs_cross_le (a b c d:X) : |cross a b c d| ≤ dist a b*dist c d:=by
  refine abs_le.mpr ⟨neg_le.mp ?_,cross_le _ _ _ _⟩
  rw [← cross_neg,dist_comm c d]
  exact cross_le _ _ _ _
def Quad (s:Set X) (f:X→ℝ):Prop :=
  ∀ ⦃a⦄, a∈s → ∀ ⦃b⦄, b∈s → ∀ t:I,
    f (chord a b t)≤(1 - (t:ℝ))*f a+t*f b -
      (1 - (t:ℝ))*t*dist a b^2
variable {s:Set X} {f:X→ℝ}
lemma quad_dist (s:Set X) (z:X):Quad s (fun a=>dist z a^2) :=
  fun a _ b _ t=>cn a b t z
lemma Quad.variance (hf:Quad s f) (hs:Geoconvex s)
    (ha:a∈s) (h:IsMinOn f s a) (hb:b∈s) :
    f a+dist a b^2≤f b:=by
  suffices f a+(1 - 0)*dist a b^2≤f b by simpa using this
  refine le_of_tendsto (show Tendsto (fun t:ℝ=>f a+(1 - t)*dist a b^2)
    (𝓝[>] 0) (𝓝 (f a+(1 - 0)*dist a b^2)) from
    (Continuous.continuousWithinAt (by fun_prop))) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with t ht ht'
  let t':I:=⟨t,(show 0<t from ht).le,ht'⟩
  have hh:=(h (hs ha hb t')).trans (hf ha hb t')
  apply le_of_mul_le_mul_left _ (show 0<t from ht)
  dsimp [t'] at hh
  linear_combination hh
lemma Quad.exists_min (hf:Quad s f) (hs:Geoconvex s)
    (hc:IsComplete s) (hne:s.Nonempty)
    (hb:BddBelow (f '' s)) (hclosed:∀ r,IsClosed {x∈s | f x≤r}) :
    ∃ a∈s,IsMinOn f s a:=by
  let l:=sInf (f '' s)
  have hl {x} (hx:x∈s):l≤f x:=csInf_le hb ⟨x,hx,rfl⟩
  obtain ⟨r, -, hr,hr'⟩:=exists_seq_tendsto_sInf (hne.image f) hb
  choose x hx heq using hr'
  have hx':Tendsto (fun n=>f (x n)) atTop (𝓝 l):=by simpa only [heq]
  have hcau:CauchySeq x:=by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩:=eventually_atTop.mp (hx'.eventually
      (gt_mem_nhds (show l<l+ε^2/4 from lt_add_of_pos_right _ (by positivity))))
    change ∀ n≥N,f (x n)<_ at hN
    refine ⟨N,fun m hm n hn=>lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h:=(hl (hs (hx m) (hx n) halfTime)).trans (hf (hx m) (hx n) halfTime)
    rw [coe_halfTime] at h
    linarith only [h,hN m hm,hN n hn]
  obtain ⟨a,ha,hxa⟩:=hc _ hcau (le_principal_iff.mpr (show ∀ᶠ n in atTop,x n∈s
    from Eventually.of_forall hx))
  have ha':f a≤l:=by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    refine ((hclosed b).mem_of_tendsto (show Tendsto x atTop (𝓝 a) from hxa) ?_).2
    filter_upwards [hx'.eventually (ge_mem_nhds hb)] with n hn
    exact ⟨hx n,hn⟩
  exact ⟨a,ha,isMinOn_iff.mpr fun y hy=>ha'.trans (hl hy)⟩
lemma Quad.unique (hf:Quad s f) (hs:Geoconvex s)
    (ha:a∈s) (h:IsMinOn f s a) (hb:b∈s) (hle:f b≤f a):b=a:=by
  symm
  apply dist_le_zero.mp
  nlinarith [hf.variance hs ha h hb]
structure Projects (s:Set X) (x p:X):Prop where
  mem:p∈s
  sq_le:∀ ⦃y⦄, y∈s→dist x p^2+dist p y^2≤dist x y^2
omit [Space X] in
lemma Projects.dist_le {x p y:X} (h:Projects s x p) (hy:y∈s) :
    dist x p≤dist x y :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.sq_le hy)) dist_nonneg
omit [Space X] in
lemma Projects.unique {x p y:X} (h:Projects s x p) (hy:y∈s)
    (hle:dist x y≤dist x p):y=p:=by
  symm
  apply dist_le_zero.mp
  nlinarith [h.sq_le hy,dist_nonneg (x:=x) (y:=y)]
lemma Projects.contract {x p y q:X} (h:Projects s x p) (h':Projects s y q) :
    dist p q≤dist x y:=by
  have ha:=h.sq_le h'.mem
  have hb:=h'.sq_le h.mem
  rw [dist_comm q p] at hb
  have hc:=cross_le x y p q
  unfold cross at hc
  nlinarith [dist_nonneg (x:=x) (y:=y)]
def project (s:Set X) (x:X):X:=by
  classical
  exact if h:∃ p,Projects s x p then h.choose else x
lemma Geoconvex.projects (hs:Geoconvex s)
    (hc:IsComplete s) (hne:s.Nonempty) (x:X):Projects s x (project s x):=by
  have hex:∃ p,Projects s x p:=by
    have hb:BddBelow ((fun y=>dist x y^2) '' s):=by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, -, rfl⟩
      exact sq_nonneg _
    obtain ⟨p,hp,h⟩:=(quad_dist s x).exists_min hs hc hne hb (fun r =>
      hc.isClosed.inter (isClosed_le (show Continuous (fun y=>dist x y^2) by fun_prop)
        (continuous_const (y:=r))))
    exact ⟨p,hp,fun _ hy=>(quad_dist s x).variance hs hp h hy⟩
  rw [project,dite_eq_left hex]
  exact hex.choose_spec
omit [Space X] in
lemma project_self {x:X} (h:x∈s):project s x=x:=by
  unfold project
  split
  · rename_i hp
    exact (hp.choose_spec.unique h (by simp)).symm
  · rfl
lemma Geoconvex.lipschitz_project (hs:Geoconvex s)
    (hc:IsComplete s) (hne:s.Nonempty):LipschitzWith 1 (project s):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using (hs.projects hc hne x).contract (hs.projects hc hne y)
end OAI.NumberTheory.Transcendence.Schanuel.CAT
namespace Isometry
export OAI.NumberTheory.Transcendence.Schanuel.CAT (map_chord)
end Isometry
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Growth Transfer Transfer.Prog Filter ShelfModel Lift
variable {G:Scale} (s:Grain G) {x t:(fixed ℝ)}
def upperPred (x:Hy ℝ) (p:IPred (fixed ℝ)):IPred (ISub p) :=
  Prog.read ((_:((_:PUnit.{1})×(ℝ)))×(ℝ→Prop)) (fun ρ=>Subtype ρ.2→Prop) (fun ρ=>fun a:Subtype ρ.2=>ρ.1.2<a.val) (push _ _ (IPred (fixed ℝ)) (push _ _ (fixed Real) empty x) p) (IPred (ISub p)) (by
    obtain ⟨j,ax,hx⟩:=exists_rep_hy x
    obtain ⟨r1,ap,hp⟩:=(rep_arr (rep_std j ℝ) (rep_std j Prop)).exists_rep p
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r1.stage)) (hx.reidx r1)) hp) (rep_arr (rep_isubtype (rep_std r1.stage ℝ) hp) (rep_std r1.stage Prop)))
lemma rep_upperPred {j:Stage}
    {x:Hy Real} {ax:(i:Sample)→ℝ} (hx:Rep j x ax)
    {p:IPred (fixed ℝ)} {ap:(i:Sample)→ℝ→Prop} (hp:Rep j p ap) :
    Rep j (upperPred x p) (fun i=>fun a:Subtype (ap i)=>(ax i)<a.val) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) hx) hp)
def cellPred:IPred s.index:=upperPred s.lo (HFinset.pred s.points)
lemma mem_cellPred (i:s.index):i∈s.cellPred↔s.lo<s.weight i:=by
  obtain ⟨j,x,hx⟩:=exists_rep_hy s.lo
  obtain ⟨r,P,hp⟩:=(rep_arr (rep_std j ℝ) (rep_std j Prop)).exists_rep (HFinset.pred s.points)
  have hs:=rep_isubtype (rep_std _ ℝ) hp
  obtain ⟨q,I,hi⟩:=hs.exists_rep i
  have a:=(hx.reidx r).reidx q
  have b:=hp.reidx q
  exact (rep_truth (rep_ieval (hs.reidx q) (rep_std _ Prop) (rep_upperPred a b) hi)).trans
    (plt a (rep_ival (rep_std _ ℝ) b hi)).symm
def cell:= ISub s.cellPred
instance:G.Small s.cell:= by unfold cell;infer_instance
def right (i:s.cell):= s.weight (ival i)
def left (i:s.cell):(fixed ℝ) :=
  Lift.map₂ (fun (p:Finset ℝ) (r:ℝ)=>high (p.filter (· < r))) s.pointSet (s.right i)
variable (i:s.cell)
@[simp] theorem right_mem:s.right i∈s:= weight_mem _
lemma lo_lt_right:s.lo<s.right i:= (s.mem_cellPred _).mp (ival_mem i)
lemma left_spec:s.left i∈s∧s.left i<s.right i ∧
    ∀ y∈s,y<s.right i→y ≤ s.left i:= by
  obtain ⟨j,X,b⟩:=exists_rep_hy (s.right i)
  obtain ⟨r,S,k⟩:=(rep_hFinset (rep_std j ℝ)).exists_rep s.points
  have p:=b.reidx r
  let F (n:Sample):=(S n).filter (· < X (r n))
  have d:Rep r.stage (s.left i) (fun n=>high (F n)) :=
    rep_map₂ (fun (u:Finset ℝ) x=>high (u.filter (· < x))) (s.point_rep k) p
  have a:=rep_map low (s.point_rep k)
  have u:∀ᶠ n in base r.stage,high (F n)∈F n:=by
    filter_upwards [(plt a p).mp (s.lo_lt_right i),
      (HFinset.rep_mem (rep_std _ ℝ) k a).mp s.lo_mem] with n e h
    rw [high,dif_pos (show (F n).Nonempty from ⟨_,Finset.mem_filter.mpr ⟨h,e⟩⟩)]
    exact Finset.max'_mem ..
  refine ⟨(HFinset.rep_mem (rep_std _ ℝ) k d).mpr (u.mono fun _ e=>(Finset.mem_filter.mp e).1),
    (plt d p).mpr (u.mono fun _ e=>(Finset.mem_filter.mp e).2),?_⟩
  intro y hy le
  obtain ⟨o,Y,z⟩:=(rep_std r.stage ℝ).exists_rep y
  apply (ple z (d.reidx o)).mpr
  filter_upwards [(HFinset.rep_mem (rep_std _ ℝ) (k.reidx o) z).mp hy,
    (plt z (p.reidx o)).mp le] with n a c
  have e:Y n∈F (o n):=Finset.mem_filter.mpr ⟨a,c⟩
  rw [high,dif_pos ⟨_,e⟩]
  exact Finset.le_max' _ _ e
@[simp] theorem left_mem:s.left i∈s:= (s.left_spec i).1
lemma left_lt_right:s.left i<s.right i:= (s.left_spec i).2.1
lemma lo_le_left:s.lo ≤ s.left i:= lo_le (s.left_mem i)
lemma right_le_hi:s.right i ≤ s.hi:= le_hi (s.right_mem i)
lemma left_mod:G.Mod (s.left i):= s.mod (s.left_mem i)
lemma right_mod:G.Mod (s.right i):= s.mod (s.right_mem i)
lemma cell_bounds :
    s.lo ≤ s.left i∧s.left i<s.right i∧s.right i ≤ s.hi :=
  ⟨s.lo_le_left i,s.left_lt_right i,s.right_le_hi i⟩
lemma right_injective:Function.Injective s.right:= by
  intro a b h
  exact ival_inj (ival_inj h)
def width:= s.right i - s.left i
def mass:G.R:= G.res (s.right i) - G.res (s.left i)
lemma mass_nonneg:0 ≤ s.mass i:= by unfold mass;exact sub_nonneg.mpr (Piece.resMonoSand (s.left_mod i) (s.right_mod i) (s.left_lt_right i).le)
lemma mass_eq:s.mass i=G.res (s.width i):= by unfold mass;exact (Scale.res_sub (s.right_mod i) (s.left_mod i)).symm
lemma plot_cellPred {P:Probe} {s:P→Grain G} (h:Plot s):Plot (fun i=>(s i).cellPred):=by
  unfold cellPred upperPred
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_lo.map h))
    (plot_pred (legal_auto (fixed ℝ) P) (legal_points.map h)))
lemma plot_cell {P:Probe} {s:P→Grain G} (h:Plot s):Plot (fun i=>(s i).cell) :=
  plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (plot_index h)) (plot_cellPred h))
lemma plot_right {P:Probe} {s:P→Grain G} {i:∀ j,(s j).cell} (h:Plot s) (k:Plot i) :
    Plot (fun j=>(s j).right (i j)) :=
  plot_weight h (HMeasure.plot_ival (plot_index h) (plot_cellPred h) k)
lemma plot_left {P:Probe} {s:P→Grain G} {i:∀ j,(s j).cell} (h:Plot s) (k:Plot i) :
    Plot (fun j=>(s j).left (i j)) :=
  plot_map₂ (fun (u:Finset ℝ) x=>high (u.filter (· < x))) (legal_pointSet.map h) (plot_right h k)
lemma legal_mass:Legal (@mass G):= by
  change Legal (fun (r:Grain G) (j:r.cell) =>
    G.res' _ (r.right_mod j) - G.res' _ (r.left_mod j))
  refine legal_fun fun _ _ h=>plot_fun fun P r _ k => ?_
  have a:=h.reindex r
  exact (Scale.legal_sub.map ((G.legal_res'.map (plot_right a k)).app (plot_proof _))).app
    ((G.legal_res'.map (plot_left a k)).app (plot_proof _))
def Has (t:(fixed ℝ)):= s.left i<t∧t ≤ s.right i
def Inside (t:(fixed ℝ)):= s.lo<t∧t ≤ s.hi
@[simp] theorem has_right:s.Has i (s.right i):= ⟨s.left_lt_right i,le_rfl⟩
variable {s i}
lemma le_left (hx:x∈s) (h:x<s.right i):x ≤ s.left i :=
  (s.left_spec i).2.2 _ hx h
lemma right_le (hx:x∈s) (h:s.left i<x):s.right i≤x :=
  le_of_not_gt fun k=>not_le.mpr h (le_left hx k)
lemma Has.inside (h:s.Has i t):s.Inside t:= ⟨(s.lo_le_left i).trans_lt h.1,h.2.trans (s.right_le_hi i)⟩
lemma Has.ceil (h:s.Has i t):s.ceil t=s.right i :=
  le_antisymm (ceil_le (s.right_mem _) h.2)
    (right_le (ceil_mem h.inside.2) (h.1.trans_le (le_ceil h.inside.2)))
lemma Has.lt (h:s.Has i t) {j:s.cell} (k:s.Has j x)
    (l:s.right i<s.right j):t<x :=
  (h.2.trans (le_left (s.right_mem i) l)).trans_lt k.1
lemma Has.mono (h:s.Has i t) {j:s.cell} (k:s.Has j x) (l:t≤x) :
    s.right i ≤ s.right j:= le_of_not_gt fun r=>not_le.mpr (k.lt h r) l
lemma Has.unique (h:s.Has i t) {j:s.cell} (k:s.Has j t) :
    i=j:= s.right_injective (h.ceil.symm.trans k.ceil)
def cellAt (s:Grain G) (t) (h:s.Inside t):s.cell :=
  have w:= ceil_mem h.2
  have r:= h.1.trans_le (le_ceil h.2)
  isub (isub (s.ceil t) (HFinset.mem_pred.mpr w)) ((s.mem_cellPred _).mpr (by simpa [weight,ival_isub] using r))
lemma legal_cellAt:Legal (@cellAt G):= by
  refine legal_fun fun _ _ h=>plot_fun fun _ q _ k=>plot_fun fun P r _ _ => ?_
  have a:=(h.reindex q).reindex r
  unfold cellAt isub
  exact plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty P) (plot_index a)) (plot_cellPred a))
    (plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
      (legal_auto empty P) (legal_auto (fixed ℝ) P)) (plot_pred (legal_auto (fixed ℝ) P) (legal_points.map a)))
      ((legal_ceil.map a).app (k.reindex r)))))))
lemma right_cellAt (h:s.Inside t):s.right (s.cellAt t h)=s.ceil t:= by
  have b:=HFinset.mem_pred.mpr (ceil_mem h.2)
  have c:isub (s.ceil t) b∈s.cellPred:=(s.mem_cellPred _).mpr (by
    change s.lo < ival (isub (s.ceil t) b)
    rw [ival_isub]
    exact h.1.trans_le (le_ceil h.2))
  exact (congrArg s.weight (ival_isub _ c)).trans (ival_isub _ b)
lemma has_of_right (e:s.right i=s.ceil t) (h:s.Inside t):s.Has i t :=
  ⟨lt_of_not_ge fun r =>
    not_le.mpr (s.left_lt_right i) (e.trans_le (ceil_le (s.left_mem i) r)),
   (le_ceil h.2).trans e.ge⟩
@[simp] theorem has_cellAt (h:s.Inside t):s.Has (s.cellAt t h) t :=
  has_of_right (right_cellAt h) h
lemma Has.cellAt (h:s.Has i t):s.cellAt t h.inside=i :=
  (has_cellAt _).unique h
lemma Inside.exists_has (h:s.Inside t): ∃ i,s.Has i t:= ⟨_,has_cellAt h⟩
lemma cases (s:Grain G) (t:(fixed ℝ)) :
    t ≤ s.lo∨s.hi<t ∨ ∃ i,s.Has i t :=
  or_iff_not_imp_left.mpr fun h=>or_iff_not_imp_left.mpr fun k =>
    Inside.exists_has ⟨not_le.mp h,not_lt.mp k⟩
end OAI.NumberTheory.RankCircuits.NSA.Grain
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Transfer Growth Tally
variable {G:Scale} {κ:HX.Sig G}
namespace HX.Obj.Flag
variable {C:HX G κ} {κ₁:HX.Sig G} {D:HX G κ₁} {V:C.Obj} {W:D.Obj}
variable {s:Grain G} {X X': V.Flag} {Y:W.Flag}
lemma On.cell (hx:X.On s) {i:s.cell} {t} (h:s.Has i t) :
    X.cut t=X.cut (s.right i):= by
  rw [← h.ceil]
  exact (hx.ceil h.inside.2).symm
lemma On.ext (hx:X.On s) (hx': X'.On s)
    (e: ∀ i,X.cut (s.right i)=X'.cut (s.right i)):X=X':=by
  apply Flag.ext
  intro t
  rcases s.cases t with h | h | ⟨i,h⟩
  · rw [hx.low h,hx'.low h]
  · rw [hx.high h,hx'.high h]
  · rw [hx.cell h,hx'.cell h,e]
def Nested (v:s.cell→V.Sub):Prop :=
  ∀ i j,s.right i<s.right j→v j≤v i
variable (s) (v:s.cell→V.Sub)
open Classical in
def stepCuts (t:(fixed ℝ)):V.Sub :=
  if h:s.Inside t then v (s.cellAt t h) else if t ≤ s.lo then ⊤ else ⊥
lemma legal_stepCuts:Legal (@stepCuts G κ C):=by
  classical
  unfold stepCuts
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b =>
    plot_fun fun _ q _ c=>plot_fun fun P u _ d => ?_
  have w:=((a.reindex r).reindex q).reindex u
  have k:=(b.reindex q).reindex u
  have v':=c.reindex u
  have lo:=Grain.legal_lo.map k
  have hi:=Grain.legal_hi.map k
  have l:=legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y) lo d)
  have h:=legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) d hi)
  refine plot_dite ((legal_and.map l).app h) ?_ ?_
  · exact plot_fun fun _ e _ m=>(v'.reindex e).app
      ((((Grain.legal_cellAt.map k).app d).reindex e).app m)
  · exact plot_fun fun _ e _ _=>(plot_ite
      (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) d lo))
      (Sub.legal_top.map w) (Sub.legal_bot.map w)).reindex e
lemma stepCuts_cell {t i} (h:s.Has i t):stepCuts s v t=v i:= by
  rw [stepCuts,dite_eq_left h.inside,h.cellAt]
lemma stepCuts_low {t} (h:t ≤ s.lo):stepCuts s v t = ⊤ := by
  rw [stepCuts,dif_neg (fun k=>h.not_gt k.1),if_pos h]
lemma stepCuts_high {t} (h:s.hi<t):stepCuts s v t = ⊥ := by
  rw [stepCuts,dite_eq_right (fun k=>h.not_ge k.2),ite_eq_right (not_le.mpr (s.lo_le_hi.trans_lt h))]
lemma stepCuts_grained (m:Nested v):Grained (stepCuts s v) s where
  full h:= stepCuts_low s v (h _ s.lo_mem)
  empty h:= stepCuts_high s v (h _ s.hi_mem)
  le:= by
    intro t u k
    rcases s.cases t with lo|hi|⟨i,h⟩
    · rw [stepCuts_low _ _ (k _ s.lo_mem lo)];exact le_top
    · rw [stepCuts_high _ _ hi];exact bot_le
    · have e:= k _ (s.right_mem i) h.2
      rcases s.cases u with lo|hi|⟨j,g⟩
      · rw [stepCuts_low _ _ lo];exact le_top
      · exact False.elim (not_le.mpr hi (e.trans (s.right_le_hi i)))
      · rw [stepCuts_cell _ _ h,stepCuts_cell _ _ g]
        rcases (g.mono (s.has_right i) e).lt_or_eq with r|r
        · exact m j i r
        · rw [s.right_injective r]
def steps (m:Nested v) (l:Legal v:= by assumption) :=
  make s (stepCuts s v) (stepCuts_grained s v m) (((legal_stepCuts.app (legal_auto V)).app (legal_auto s)).app l)
lemma legal_steps:Legal (@steps G κ C):=by
  unfold steps
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ q _ c =>
    plot_fun fun _ u _ h=>plot_fun fun P e _ k => ?_
  have w:=(((a.reindex r).reindex q).reindex u).reindex e
  have g:=((b.reindex q).reindex u).reindex e
  have d:=(c.reindex u).reindex e
  exact ((((legal_make.map w).app g).app (((legal_stepCuts.map w).app g).app d)).app
    (plot_proof _)).app (plot_proof _)
lemma steps_on (m l):(steps s v m l).On s:= stepCuts_grained s v m
lemma steps_cell {t i m l} (h:s.Has i t):(steps s v m l).cut t=v i :=
  stepCuts_cell s v h
@[simp] theorem steps_cut_right {i m l}: (steps s v m l).cut (s.right i)=v i :=
  steps_cell s v (s.has_right i)
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Transfer Growth
variable {G:Scale} {κ:HX.Sig G}
namespace NSA.Grain
structure Pick (s:Grain G) where
  sample:s.cell→(fixed ℝ)
  legal:Legal sample
  has (i):s.Has i (sample i)
namespace Pick
variable {s:Grain G}
instance:Law s.Pick ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) :=
  Law.pull sample
instance:AllLegal s.Pick:= ⟨fun p=>p.legal⟩
lemma legal_mk:Legal (@Pick.mk G):= by
  exact legal_fun fun I s' hs=>plot_fun fun _ _ f hf=>plot_fun fun _ r _ _=>plot_fun fun _ u _ _=>(hf.reindex r).reindex u
lemma legal_sample:Legal (@sample G):= by
  exact legal_fun fun I s' hs=>plot_fun fun _ _ f hf=>hf
variable (p:s.Pick)
open Classical in
def snap (t:(fixed ℝ)):(fixed ℝ) :=
  if h:s.Inside t then p.sample (s.cellAt t h) else t
lemma legal_snap:Legal (@snap G):=by
  classical
  unfold snap
  refine legal_fun fun _ _ a=>plot_fun fun _ q _ c=>plot_fun fun P u _ d => ?_
  have k:=(a.reindex q).reindex u
  have lo:=Grain.legal_lo.map k
  have hi:=Grain.legal_hi.map k
  have l:=legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y) lo d)
  have h:=legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) d hi)
  refine plot_dite ((legal_and.map l).app h) ?_ ?_
  · exact plot_fun fun _ e _ m=>(((legal_sample.map k).app (c.reindex u)).reindex e).app
      ((((Grain.legal_cellAt.map k).app d).reindex e).app m)
  · exact plot_fun fun _ e _ _=>d.reindex e
lemma snap_cell {t i} (h:s.Has i t):p.snap t=p.sample i:= by
  rw [snap,dite_eq_left h.inside,h.cellAt]
def Minimizes (f:(fixed ℝ)→G.R):Prop :=
  ∀ i t,s.Has i t→f (p.sample i)≤f t
lemma Minimizes.snap {p:s.Pick} {f} (m:p.Minimizes f) (t) :
    f (p.snap t)≤f t:= by
  rw [Pick.snap];split
  · exact m _ _ (has_cellAt _)
  · exact le_rfl
end Pick
def ends (s:Grain G):s.Pick :=
  ⟨s.right,legal_fun (fun P _ k=>plot_right (legal_auto s P) k),s.has_right⟩
lemma legal_ends:Legal (@ends G) :=
  legal_fun fun _ _ h=>plot_fun fun _ r _ k=>plot_right (h.reindex r) k
instance {s:Grain G}:Inhabited s.Pick:= ⟨s.ends⟩
def Fine (s:Grain G) (d:(fixed ℝ)):Prop :=
  0≤d ∧ ∀ i,s.width i≤d
lemma Pick.snap_bounds {s:Grain G} (p:s.Pick) {d} (h:s.Fine d) (t) :
    t-d≤p.snap t∧p.snap t≤t+d:= by
  rw [snap];split
  · next e =>
      have k:= h.2 (s.cellAt t e)
      unfold width at k
      have a:= has_cellAt e
      have b:= p.has (s.cellAt t e)
      constructor <;> linarith [a.1,a.2,b.1,b.2]
  · constructor <;> linarith [h.1]
end NSA.Grain
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Transfer Growth
variable {G:Scale} {κ:HX.Sig G}
namespace HX.Obj.Flag
variable {C:HX G κ} {κ₁:HX.Sig G} {D:HX G κ₁} {V:C.Obj} {W:D.Obj}
variable {s:Grain G} (X:V.Flag) (p:s.Pick)
def round :=
  steps s (fun i=>X.cut (p.sample i))
    (fun i j h=>X.antitone ((p.has i).lt (p.has j) h).le)
    (legal_fun fun _ _ k=>X.legal.map (p.legal.map k))
lemma legal_round:Legal (@round G κ C):=by
  unfold round
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=>plot_fun fun P e _ h => ?_
  have v:=((a.reindex r).reindex u).reindex e
  have g:=(b.reindex u).reindex e
  have d:=(legal_cut.map v).app (c.reindex e)
  have t:=(Grain.Pick.legal_sample.map g).app h
  exact ((((legal_steps.map v).app g).app (plot_fun fun _ j _ i =>
    (d.reindex j).app ((t.reindex j).app i))).app (plot_proof _)).app (plot_proof _)
lemma round_on:(X.round p).On s:= steps_on ..
lemma round_cell {i t} (h:s.Has i t) :
    (X.round p).cut t=X.cut (p.sample i):= steps_cell _ _ h
@[simp] theorem round_cut_right (i) :
    (X.round p).cut (s.right i)=X.cut (p.sample i) :=
  X.round_cell p (s.has_right i)
variable {X} {Y:W.Flag}
lemma On.round (hx:X.On s):X.round p=X :=
  (round_on ..).ext hx fun i =>
    (round_cut_right ..).trans (hx.cell (p.has i))
lemma Within.cut_round (hx:X.Within s.lo s.hi) (t) :
    (X.round p).cut t=X.cut (p.snap t):= by
  rw [Grain.Pick.snap]
  split
  · exact X.round_cell p (Grain.has_cellAt _)
  · next h =>
      rcases le_or_gt t s.lo with lo | lo
      · rw [(X.round_on p).low lo,hx.low lo]
      · have hi:s.hi<t:= not_le.mp (mt (And.intro lo) h)
        rw [(X.round_on p).high hi,hx.high hi]
lemma Within.round_bounds (hx:X.Within s.lo s.hi)
    {d} (h:s.Fine d) (md:G.Mod d:= by first | assumption | solve_by_elim [Scale.mod_zero,Scale.mod_one,Scale.Mod.neg,Scale.Mod.add,Scale.Mod.max,Scale.Mod.min]) :
    X.shift (-d) md.neg≤X.round p∧X.round p≤X.shift d md:= by
  constructor <;> intro t <;> rw [cut_shift,hx.cut_round] <;>
    exact X.antitone (by linarith [(p.snap_bounds h t).1,(p.snap_bounds h t).2])
lemma round_mono {X': V.Flag} (h:X≤X'):X.round p≤X'.round p:= by
  intro t
  rcases s.cases t with k | k | ⟨i,k⟩
  · rw [(X'.round_on p).low k];exact le_top
  · rw [(X.round_on p).high k];exact bot_le
  · rw [X.round_cell p k,X'.round_cell p k];exact h _
lemma Within.round {a b} (hx:X.Within a b) (ha:a∈s) (hb:b∈s) :
    (X.round p).Within a b:= by
  have ma:= s.mod ha
  have mb:= s.mod hb
  obtain ⟨l,r⟩:=(within_iff X a b ma mb).mp hx
  exact (within_iff _ _ _ ma mb).mpr
    ⟨by simpa [(on_const (V:=V) (ma:=ma) ha).round] using round_mono p l,
     by simpa [(on_const (V:=V) (ma:=mb) hb).round] using round_mono p r⟩
lemma round_inf (X X': V.Flag) :
    (X⊓X').round p=X.round p⊓X'.round p :=
  (round_on ..).ext ((X.round_on p).inf (X'.round_on p)) fun i=>by simp
lemma round_sup (X X': V.Flag) :
    (X⊔X').round p=X.round p⊔X'.round p :=
  (round_on ..).ext ((X.round_on p).sup (X'.round_on p)) fun i=>by simp
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Transfer Transfer.Prog Filter ShelfModel Lift OAI.NumberTheory.RankCircuits.NSA.Pin21
variable {G:Scale}
structure HasMesh (s:Grain G) (a b d e:(fixed ℝ)):Prop where
  lo:s.lo= a
  hi:s.hi= b
  lower (i):d≤ s.width i
  fine:s.Fine e
lemma HasMesh.upper {s:Grain G} {a b d e} (h:s.HasMesh a b d e) (i) :
    s.width i≤ e:= h.fine.2 i
def linePoints (a r:Hy ℝ) (n:Hy ℕ):HFinset (fixed ℝ) :=
  Prog.read ((_:((_:((_:PUnit.{1})×(ℝ)))×(ℝ)))×(Nat)) (fun ρ=>Finset ℝ) (fun ρ=>(Finset.range (ρ.2+1)).image (fun k:ℕ=>ρ.1.1.2+k*ρ.1.2)) (push _ _ (fixed Nat) (push _ _ (fixed Real) (push _ _ (fixed Real) empty a) r) n) (HFinset (fixed ℝ)) (by
    obtain ⟨j,aa,ha⟩:=exists_rep_hy a
    obtain ⟨r1,ar,hr⟩:=(rep_std j Real).exists_rep r
    obtain ⟨r2,an,hn⟩:=(rep_std r1.stage Nat).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r2.stage)) ((ha.reidx r1).reidx r2)) (hr.reidx r2)) hn) (rep_hFinset (rep_std r2.stage ℝ)))
lemma rep_linePoints {j:Stage}
    {a:Hy Real} {aa:(i:Sample)→ℝ} (ha:Rep j a aa)
    {r:Hy Real} {ar:(i:Sample)→ℝ} (hr:Rep j r ar)
    {n:Hy Nat} {an:(i:Sample)→Nat} (hn:Rep j n an) :
    Rep j (linePoints a r n) (fun i=>(Finset.range ((an i)+1)).image (fun k:ℕ=>(aa i)+k*(ar i))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) ha) hr) hn)
lemma linePoints_mem {a r x n} :
    x∈linePoints a r n ↔ ∃ i:Hy ℕ,i≤n∧a+(i:Hy ℝ)*r=x:=by
  obtain ⟨j,A,R,ha,hr⟩:=pair_rep_hy a r
  obtain ⟨q,N,hn⟩:=(rep_std j ℕ).exists_rep n
  obtain ⟨z,X,hx⟩:=(rep_std q.stage ℝ).exists_rep x
  have a':=(ha.reidx q).reidx z
  have r':=(hr.reidx q).reidx z
  have n':=hn.reidx z
  refine Transfer.finish (j:=z.stage) _ (fun i =>
    X i∈(Finset.range (N (z i)+1)).image (fun k:ℕ=>A (q (z i))+k*R (q (z i))) ↔
    ∃ k:ℕ,k≤N (z i)∧A (q (z i))+k*R (q (z i))=X i) ?_ ?_
  · refine tr_iff _ _ _ _ (HFinset.rep_mem (rep_std _ ℝ) (rep_linePoints a' r' n') hx)
      (tr_ex (fixed ℕ) _ _ _ (rep_std _ ℕ) ?_)
    intro k u K h
    exact tr_and _ _ _ _ (ple h (n'.reidx u))
      ((pa (a'.reidx u) (pm (phnat (α:=ℝ) h) (r'.reidx u))).eq_iff (hx.reidx u))
  · intro i
    simp [Nat.lt_succ_iff]
lemma linePoints_card (a r:Hy ℝ) (n:Hy ℕ) :
    (HFinset.card (linePoints a r n):Hy ℝ)≤(n:Hy ℝ)+1:=by
  obtain ⟨j,A,R,ha,hr⟩:=pair_rep_hy a r
  obtain ⟨q,N,hn⟩:=(rep_std j ℕ).exists_rep n
  have m:=rep_linePoints (ha.reidx q) (hr.reidx q) hn
  apply (ple (phnat (α:=ℝ) (HFinset.rep_card (rep_std _ ℝ) m))
    (pa (phnat (α:=ℝ) hn) (po _))).mpr
  refine Eventually.of_forall fun i => ?_
  exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _))
def line (G:Scale) (a r:(fixed ℝ)) (n:(fixed ℕ))
    (ma:G.Mod a:=by assumption) (mr:G.Mod r:=by assumption)
    (mn:G.Mod n:=by assumption):Grain G where
  points:= linePoints a r n
  nonempty:= ⟨_,linePoints_mem.mpr ⟨n,le_rfl,rfl⟩⟩
  light:=⟨(mn.add G.mod_one).of_between (trop_hnatCast _) (linePoints_card a r n)⟩
  mod:=by
    intro x hx
    obtain ⟨i,h,rfl⟩:=linePoints_mem.mp hx
    exact ma.add ((mn.of_between (trop_hnatCast i) (hnatCast_le.mpr h)).mul mr)
lemma legal_line:Legal (@line G):=by
  refine legal_fun fun _ aa a=>plot_fun fun _ q rr r=>plot_fun fun P u nn n =>
    plot_fun fun _ x _ _=>plot_fun fun _ y _ _=>plot_fun fun _ z _ _ => ?_
  have h:Plot (fun j:P=>linePoints (aa (q (u j))) (rr (u j)) (nn j)):=by
    unfold linePoints
    exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P)
      ((a.reindex q).reindex u)) (r.reindex u)) n)
  exact ((h.reindex x).reindex y).reindex z
variable {s:Grain G} {a r:(fixed ℝ)} {n:(fixed ℕ)}
lemma line_mem {ma mr mn x} :
    x∈line G a r n ma mr mn ↔ ∃ i:(fixed ℕ),i≤ n∧a+(i:(fixed ℝ))*r= x :=
  linePoints_mem
lemma line_card {ma mr mn} :
    ((line G a r n ma mr mn).card:(fixed ℝ))≤ (n:(fixed ℝ))+1:=by
  rw [card,index,HFinset.hcard_sub];exact linePoints_card ..
lemma line_mesh {ma mr mn} (hr:0≤ r) :
    (line G a r n ma mr mn).HasMesh a (a+(n:(fixed ℝ))*r) r r:=by
  set s:= line G a r n ma mr mn
  have hw (c:s.cell):s.width c= r:=by
    obtain ⟨i,_,ei⟩:=line_mem.mp (s.left_mem c)
    obtain ⟨j,hj,ej⟩:=line_mem.mp (s.right_mem c)
    have t:0<((j:(fixed ℝ))-i)*r:=by
      rw [sub_mul,sub_pos]
      simpa using (ei.trans_lt (s.left_lt_right c)).trans_eq ej.symm
    have h:(i:(fixed ℝ))<j∧0<r:=by
      have p:= lt_of_le_of_ne hr (by rintro e;rw [← e,mul_zero] at t;exact t.false)
      exact ⟨sub_pos.mp (pos_of_mul_pos_left t p.le),p⟩
    have u:i+1≤ j:=by
      exact hnat_lt.mp ((hnatCast_lt (α:=ℝ)).mp h.1)
    have v:((i+1:(fixed ℕ)):(fixed ℝ))≤ j:=(hnatCast_le (α:=ℝ)).mpr u
    have w:a+((i+1:(fixed ℕ)):(fixed ℝ))*r∈s :=
      line_mem.mpr ⟨_,u.trans hj,rfl⟩
    rw [hnatCast_add,hnatCast_one] at v w
    have g:= right_le (i:=c) w (by nlinarith [h.2])
    unfold width
    nlinarith [mul_le_mul_of_nonneg_right v hr]
  refine ⟨?_,?_,fun c=>(hw c).ge,hr,fun c=>(hw c).le⟩
  · refine le_antisymm (lo_le (line_mem.mpr ⟨0,by exact (hnatCast_le (α:=ℝ)).mp (by simpa using trop_hnatCast n),by simp⟩)) ?_
    obtain ⟨i,_,ei⟩:=line_mem.mp s.lo_mem
    rw [← ei];exact le_add_of_nonneg_right (mul_nonneg (trop_hnatCast _) hr)
  · refine le_antisymm ?_ (le_hi (line_mem.mpr ⟨n,le_rfl,rfl⟩))
    obtain ⟨i,u,ei⟩:=line_mem.mp s.hi_mem
    have v:(i:(fixed ℝ))≤ n:=(hnatCast_le (α:=ℝ)).mpr u
    rw [← ei];exact add_le_add_right (mul_le_mul_of_nonneg_right v hr) _
def uniform (G:Scale) (a b:(fixed ℝ)) (n:(fixed ℕ))
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption)
    (mn:G.Mod n:=by assumption) :=
  line G a ((b-a)/n) n ma (by
    have u:G.Mod (n:(fixed ℝ))⁻¹:=by
      refine Scale.mod_iff.mpr ⟨0,?_⟩
      rw [pow_zero,abs_inv]
      by_cases h:n= 0
      · simp [h]
      have k:(1:(fixed ℝ))≤ n:=by
        have p:0<n:= lt_of_le_of_ne ((hnatCast_le (α:=ℝ)).mp (by simpa using trop_hnatCast n)) (Ne.symm h)
        simpa using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp p)
      exact inv_le_one_of_one_le₀ (k.trans (le_abs_self _))
    rw [div_eq_mul_inv];exact (mb.sub ma).mul u) mn
lemma legal_uniform:Legal (@uniform G):=by
  unfold uniform
  refine legal_fun fun _ a ha =>
    plot_fun fun _ r1 b hb =>
    plot_fun fun _ r2 n hn =>
    plot_fun fun _ r3 m hm =>
    plot_fun fun _ r4 v hv =>
    plot_fun fun P r5 u hu => ?_
  have a':=(((((ha.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
  have b':=((((hb.reindex r2).reindex r3).reindex r4).reindex r5)
  have n':=(((hn.reindex r3).reindex r4).reindex r5)
  have d:=plot_map₂ (fun x y:ℝ=>x/y) (plot_map₂ (fun x y:ℝ=>x-y) b' a')
    (plot_map (fun n:ℕ=>(n:ℝ)) n')
  exact (((((legal_line.map a').app d).app n').app ((hm.reindex r4).reindex r5)).app (plot_proof _)).app hu
lemma uniform_mesh {b ma mb mn} (ab:a≤ b) (hn:0<n) :
    (uniform G a b n ma mb mn).HasMesh a b ((b-a)/n) ((b-a)/n):=by
  unfold uniform
  have:0<(n:(fixed ℝ)):=by simpa using (hnatCast_lt (α:=ℝ)).mpr hn
  conv=>arg 3;rw [show b= a+n*((b-a)/n) by field_simp;ring]
  exact line_mesh (div_nonneg (sub_nonneg.mpr ab) this.le)
def meshCount (a b d:(fixed ℝ)):= max (hnceil ((b-a)/d)) 1
lemma meshCount_spec {b d:(fixed ℝ)} (ab:a≤b) (p:0<d) :
    0 < meshCount a b d ∧
    (meshCount a b d:(fixed ℝ))≤(b-a)/d+1 ∧
    min (b-a) (d/2)≤(b-a)/meshCount a b d ∧
    (b-a)/meshCount a b d≤d:=by
  (revert ab p;refine (ask (ad (ad (ad start a) b) d) _).use ?_;rintro ⟨⟨⟨_,a⟩,b⟩,d⟩ ab p)
  have e:0≤(b-a)/d:=div_nonneg (sub_nonneg.mpr ab) p.le
  have l:=Nat.le_ceil ((b-a)/d)
  have u:=Nat.ceil_lt_add_one e
  refine ⟨by omega,?_⟩
  rcases le_or_gt ⌈(b-a)/d⌉₊ 1 with h|h
  · rw [max_eq_right h];push_cast at *
    have:(⌈(b-a)/d⌉₊ : ℝ)≤1:=by exact_mod_cast h
    rw [div_one]
    exact ⟨by linarith,min_le_left ..,(div_le_one p).mp (l.trans this)⟩
  · have:(2:ℝ) ≤ ⌈(b-a)/d⌉₊ := by exact_mod_cast h
    rw [max_eq_left h.le];push_cast
    refine ⟨u.le,le_trans (min_le_right ..) ?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]
      have v:(⌈(b-a)/d⌉₊ : ℝ)/2≤(b-a)/d:=by linarith
      rw [le_div_iff₀ p] at v;linarith
    · rwa [div_le_iff₀ (by linarith),mul_comm, ← div_le_iff₀ p]
def mesh (G:Scale) (a b d:(fixed ℝ)) (ab:a≤ b) (p:0<d)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption)
    (md:G.Mod d⁻¹:=by assumption) :=
  uniform G a b (meshCount a b d) ma mb (by
    have h:= (meshCount_spec ab p).2.1
    have u:= ((mb.sub ma).mul md).add G.mod_one
    rw [← div_eq_mul_inv] at u
    apply Growth.Grow.trans _ u
    exact Growth.Grow.of_abs_le (by rw [abs_of_nonneg (trop_hnatCast _)];exact h.trans (le_abs_self _)))
lemma legal_mesh:Legal (@mesh G):=by
  unfold mesh
  refine legal_fun fun _ a ha =>
    plot_fun fun _ r1 b hb =>
    plot_fun fun _ r2 d hd =>
    plot_fun fun _ r3 e he =>
    plot_fun fun _ r4 w hw =>
    plot_fun fun _ r5 m hm =>
    plot_fun fun _ r6 v hv =>
    plot_fun fun P r7 u hu => ?_
  have a':=(((((((ha.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
  have b':=((((((hb.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
  have d':=(((((hd.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
  refine (((((legal_uniform.map a').app b').app ?_).app ((hm.reindex r6).reindex r7)).app (hv.reindex r7)).app (plot_proof _)
  unfold meshCount hnceil
  exact plot_map₂ (max:ℕ→ℕ→ℕ) (plot_read _ _ _ (plot_push _ _ (legal_auto empty P)
    (plot_map₂ (fun x y:ℝ=>x/y) (plot_map₂ (fun x y:ℝ=>x-y) b' a') d'))) (legal_auto (1:Hy ℕ) P)
lemma mesh_spec {b d ab p ma mb md} :
    (mesh G a b d ab p ma mb md).HasMesh a b (min (b-a) (d/2)) d:=by
  set s:= mesh G a b d ab p ma mb md
  obtain ⟨pos,_,l,r⟩:=meshCount_spec ab p
  have h:s.HasMesh a b ((b-a)/meshCount a b d) ((b-a)/meshCount a b d):=by
    unfold s mesh;exact uniform_mesh ab pos
  exact ⟨h.lo,h.hi,fun i=>l.trans (h.lower i),p.le,fun i=>(h.upper i).trans r⟩
lemma mesh_card {b d ab p ma mb md} :
    ((mesh G a b d ab p ma mb md).card:(fixed ℝ))≤ (b-a)/d+2 :=
  by
    unfold mesh uniform
    refine line_card.trans ?_
    linarith [(meshCount_spec ab p).2.1]
lemma exists_fine (G:Scale) (a b d:(fixed ℝ)) (ab:a≤ b) (p:0<d)
    (ma:G.Mod a:=by assumption) (mb:G.Mod b:=by assumption)
    (md:G.Mod d⁻¹:=by assumption) :
    ∃ s:Grain G,s.lo= a∧s.hi= b∧s.Fine d :=
  ⟨mesh G a b d ab p ma mb md,mesh_spec.lo,mesh_spec.hi,mesh_spec.fine⟩
end OAI.NumberTheory.RankCircuits.NSA.Grain
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems
variable {P:Palette}
def RichAt (E:P.Extra) (d:Coupon P.C P.roll):Prop :=
  ∃ S:ℝ, ∃ k:P.C.Key, ∃ i:(P.C.shape k).Iso d.src,
    P.accept {d with S} ∧
    ∀ m:P.Menu, ∀ p∈E m,
      S≤P.s.L*p.rkey (.seed k) - 2*P.s.L *
        d.ask P.C.offer p ((Bundle.single P.C.tokens (.seed k)).turn i)
        - P.cost (.key k)+P.s.dust
def Rich (E:P.Extra) (eligible:P.C.Key→Prop):Prop :=
  ∀ (src:Shape.Code P.g) (dst:P.roll.Ω→Shape.Code P.g) (n:ℕ) (ks:Fin n→P.C.Key),
    let l:=SlotList.ofFamily ks
    let fog:=l.bundle P.C
    src.shape.vol≤P.s.G→fog.vol≤P.s.G→(∀ t,(dst t).shape.vol≤P.s.G) →
    n≤P.s.G→(∀ i,eligible (ks i)) →
    ∀ test,RichAt E ⟨src.shape,fog,l.wrap P.C,fun t=>(dst t).shape,test,0⟩
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
