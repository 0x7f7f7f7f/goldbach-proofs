import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P06_C11Stage
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_03_Phase
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_04_Room
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.C07JointV5
import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/BSD/RADCOM/{Hub/Spine,C07/B/VMark/Calibration,C07/D/Primed,
   C09/Stage,C10/Actual/Service,C13/{Stage,Translation},Mix/Copies,Pencil/Ren/Defs}.
   Community interfaces use the single Tower, Coh, Rotation and Mix of the lower endpoint.
   Proof modules can be used by solvers independently of these definitions. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet Box)
open SeedC07 (QGroup Z Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular)
open RadcomC08Spine (HasTapes rotor Rotor PhasePriceTheory price)
open RadcomMegaC07C08 (Coords cohN PhaseV curveTr PriceTheory)
open MegaC14C15 (GaugeSpec HorizontalData Mix)
open MegaC14C15.Mix
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

section Calibration
open RadcomMegaC07C08
open scoped Quaternion

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W] {P : GoodSet}
  [RRegular W P] {G : QGroup} [EvalTheory]

/-- Keep the cone cutoff and the tape width independent. On the diagonal w = e,
    the mask uses exactly the projection v.proj A B e m on the vertical block. -/
def maskedCut (v : PhaseV T W P G) (j : ℕ) (B : Box) (e : ℝ) (m : Set (Z G))
    (D : SeedEcTower.HMat ℕ) : W.G.Cut :=
  (splitDP v.y {j}
    (fun A C => v.proj A B e m * (W.η.ob (CohExt.horiz W T.E C)).id) D).ker

theorem maskedCut_eq (v : PhaseV T W P G) (j : ℕ) (B : Box) (e : ℝ) (m : Set (Z G)) :
    maskedCut v j B e m = v.maskKer {j} B e m := rfl

/-- The Gram matrix is computed on the event quotient by the masked kernel.
    The horizontal test uses the neutral inclusion followed by the generic fibre.
    The event quotient lives on the verbatim product jointV5 = v.V.prodAct, so the
    pen is only constrained on split widths of the block domain (VMark/Joint). -/
def maskedGram (v : PhaseV T W P G) (Y : TowerUnified.Tests T (cohN W))
    (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G))
    (A : SeedEcTower.HMat ℕ) : SeedEcTower.HMat ℕ :=
  RadcomMegaC07C08.PenExt.gram
    (ProdActV5.eventQOnV5 v.toVMark {j} B w (Cones.Pairing.one i j)
      (Cones.Event.coneConst {i} e l) (maskedCut v j B w m))
    (fun S => (Y S).push (cohNuEta W)) SeedC03.Sheet.Ob.rk A

structure PhaseVPrimedFixed (v : PhaseV T W P G) (ys : Finset ℕ) (K : ℝ)
    (R : Rotation (W.evalBase P) G) (Y : TowerUnified.Tests T (cohN W)) : Prop
    extends PhaseVValidFixed v ys 1 K, v.Masks ys where
  ready : ∀ ⦃A : SeedEcTower.HMat ℕ⦄, hmatDP A ys → (v.phase A).Ready R
  cal_gram {B i j e l A m} (h : PhaseV.CalPair ys B i j e l A) (hm : MeasurableSet m)
      (w : ℝ) :
    maskedGram v Y B w i j e l m A i j =
      ((1 : ℝ) * ∏ k ∈ ys.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece m).hypo,
          Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ)) ∂v.intensity.μ

/-- The independent tape width, mask, and integrand agree with the original
    calibration at unit density, on jointV5. This comparison does not use its old rank field. -/
theorem PhaseVPrimedFixed.calibration {v : PhaseV T W P G} {ys : Finset ℕ} {K : ℝ}
    {R : Rotation (W.evalBase P) G} {Y : TowerUnified.Tests T (cohN W)}
    (h : PhaseVPrimedFixed v ys K R Y) : ProdActV5.CalibrationV5 v Y ys 1 where
  cross p hm w := h.cal_gram p hm w

structure FixedAllDet (Y : TowerUnified.Tests T (cohN W)) (K : ℝ)
    (R : Rotation (W.evalBase P) G) : Prop where
  good : TestsExt.Good Y
  primed ⦃ys : Finset ℕ⦄ : PhaseV.Axes ys →
    ∃ v : PhaseV T W P G, PhaseVPrimedFixed v ys K R Y

end Calibration

section
open RadcomMegaC07C08
open RadcomC06Faithful

class C07StageFixed [EvalTheory] : Prop where
  build {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : TowerUnified.Tests T (cohN W)} {K : ℝ}
    (h : C07InputFixed P Y K) :
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
      G.Full ∧ R.Haar ∧ R.Trace (curveTr T.E) ∧ F.Ready R ∧ F.fam.ρ = 1 ∧
      FixedAllDet Y K R
  push {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {P : GoodSet}
    {W : Coh} [Coords W] [RRegular W P] [W.Scaled] [W.TorComplete]
    {V : Coh} [Coords V] [RRegular V P] [V.Scaled] [V.TorComplete]
    {G : QGroup} {Y : TowerUnified.Tests T (cohN W)} {R : Rotation (W.evalBase P) G} {K : ℝ}
    (h : FixedAllDet Y K R) (primes : ∀ p ∈ P, CurveGood T.E p)
    (f : W.Strong V) [f.toMap.Here] [MapCoords f.toMap] :
    FixedAllDet (Y.push (strongN f)) K (R.push f)

end

/-- Two colours and a common cofinite set, independent of the analytic order. -/
def PhaseSupply : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge],
    ∃ (W : Coh) (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed) (_ : Monster W)
      (_ : W.TorComplete) (_ : W.Scaled) (P : GoodSet) (_ : RRegular W P)
      (Y : TowerUnified.Tests T (cohN W)) (K : ℝ),
      Book2Keep.Bookable2 W ∧ (∃ d, SeedC04.Sep.CatSep d (cohN W)) ∧ C07InputFixed P Y K

def RotorLaws [EvalTheory] : Prop :=
  ∀ {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    {R : Rotation (W.evalBase P) G}, R.Haar → (rotor R).Law

/-- C06 to C08. Foundational providers are conclusions, including the C07 push law. -/
def FrontTask : Prop :=
  ∃ (_ : EvalTheory) (_ : UPTheory),
    PhaseSupply ∧ C07StageFixed ∧ RotorLaws ∧ PhasePriceTheory ∧ PriceTheory

/-- Combined volume and actual-room service at an arbitrary positive analytic index.
    Neither a neutral surrogate nor an existing room is required. -/
def RoomLift [UPTheory] : Prop :=
  ∀ {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [Monster W] [W.Scaled] [W.TorComplete]
    {G : QGroup}, G.Full → ∀ (R : Rotor W G) [R.Law] [HasTapes R]
    {a : ℕ}, 0 < a → LowerWaveFV1.PacketBound a (price R).cost →
      ∃ r : C10.Room W G a, r.Φ = R.action ∧ r.Good

/-- C09 energy and C10 entry. The statement at universe one refers to the arithmetic base. -/
def RoomTask : Prop :=
  ∀ [EvalTheory] [UPTheory], Phase.CollisionThm ∧ Phase.EnergyStatement.{1} ∧ RoomLift

/-- Push the input width forward along f and transport the section by the same renaming. -/
def renamed {T : Tower} {C : SeedC03.Sheet} (F : TowerUnified.Pen T C)
    (s : Finset ℕ) (f : ℕ → ℕ) : TowerUnified.Pen T C where
  supp := s
  dom := {u | u.Width s ∧ u.ren f ∈ F.dom}
  obj u := F.obj (u.ren f)
  map u v x := F.map (u.ren f) (v.ren f) (T.ren f x)
  map_on u v x := F.map_on (u.ren f) (v.ren f) (T.ren f x)

def Copies {T : Tower} {D : Coh} {a : ℕ} (M : Mix T D a) : Prop :=
  ∀ ⦃l m : Lane a⦄, l.1 = m.1 → ∀ ⦃f : ℕ → ℕ⦄, (∀ j, f (mu l j) = mu m j) →
    ∃ e, (M.pen ⟨∅, {l}⟩).IsoOn (renamed (M.pen ⟨∅, {m}⟩) (muSupp {l}) f)
      e {u | u.Width (muSupp {l})}

def MixedCopies (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : MegaC14C15.Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : MegaC14C15.Coh.RRegular D P)
    (gs : GaugeSpec T.E) (hd : HorizontalData D T.E) (M : Mix T D a),
    Core M gs hd (canonical T) ∧ Energy M ∧ Transfer M gs ∧ Copies M ∧
    MegaC14C15.Coh.IsoSat D D.place ∧ Book2Keep.Bookable2 D ∧ Nonempty (D.Linear ℂ) ∧
    AdmissibleRules gs (canonical T) ∧ CenterBounds T a gs ∧ TestAdmissible a gs

def RoomDescent [EvalTheory] [UPTheory] : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
    ∀ (W : Coh) [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
      (P : GoodSet) [RRegular W P] (Y : TowerUnified.Tests T (cohN W)) (K : ℝ),
      Book2Keep.Bookable2 W → (∃ d, SeedC04.Sep.CatSep d (cohN W)) → C07InputFixed P Y K →
      ∀ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
        G.Full → R.Haar → R.Trace (curveTr T.E) → F.Ready R → F.fam.ρ = 1 →
        FixedAllDet Y K R → HasTapes (rotor R) →
        ∀ r : C10.Room W G a, r.Φ = (rotor R).action → r.Good → MixedCopies T P a

/-- C10 to C13. In particular the analytic order is never a rank oracle here. -/
def CalibrationTask : Prop := ∀ [EvalTheory] [UPTheory], RoomDescent

def Translate : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (bm : MegaC14C15.BaseMultSpec T) (M : Mix T W a) [Core M gs hd bm]
    [Energy M] [Transfer M gs], Copies M →
    (∀ p ∈ Ps, MegaC14C15.CurveGood T.E p) →
    MegaC14C15.Coh.IsoSat W W.place → Translates gs M Ps

end Conjectures.Bsd.SpineP677
end
