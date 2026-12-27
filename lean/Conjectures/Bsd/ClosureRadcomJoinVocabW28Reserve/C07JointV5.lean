import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.C07ProdActV5

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/BSD/RADCOM/C07/B/VMark/{Joint,Cuts,Calibration}.
   jointV5 is v.V.prodAct (nmarker z) (ract), as in VMark/Joint lines 27 to 28.
   The cut, event and calibration layer below is the verbatim VMark/Cuts and
   VMark/Calibration layer, rebound to jointV5. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.ProdActV5

open MeasureTheory
open scoped BigOperators Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

section VMarkV5
variable {T : SeedEcTower.Tower} [T.CoreBridge] {h : SeedEcTower.Color}
  {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]

/-- Together in the restriction category (VMark/Joint). The horizontal pen acts
    from the right, through the action of the neutral category. -/
def jointV5 (v : VMark T h W P) (z : Finset ℕ) : TowerUnified.Pen T (R W P) :=
  prodAct v.V (CohExt.nmarker W T z)

/-- Pen at a vertex (VMark/Joint). -/
abbrev vertexV5 (v : VMark T h W P) (z : Finset ℕ) (i : SlotV) : TowerUnified.Pen T W.C :=
  (jointV5 v z).push (CohExt.rVertexStrict W P i)

/-- The pen on the slot bundles (VMark/Joint). -/
abbrev slotV5 (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ) : TowerUnified.Pen T W.C :=
  vertexV5 v z (.slot B w)

theorem jointV5_supp (v : VMark T h W P) (z : Finset ℕ) :
    (jointV5 v z).supp = v.y ∪ z := rfl

theorem jointV5_dom (v : VMark T h W P) (z : Finset ℕ) :
    (jointV5 v z).dom = TowerUnified.Pen.hull (v.y ∪ z)
      (PenExt.boxDom v.V.dom (CohExt.nmarker W T z).dom) := rfl

theorem slotV5_supp (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ) :
    (slotV5 v z B w).supp = v.y ∪ z := rfl

/-- Close a cut on the generic slot from positive diagonal widths (VMark/Cuts). -/
def kerV5 (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (x : SeedEcTower.HMat ℕ → SeedEcTower.HMat ℕ → W.G.Cut) :
    SeedEcTower.HMat ℕ → W.G.Cut :=
  PenExt.closeCut ((slotV5 v z B w).push W.η) (PenExt.dpDom (v.y ∪ z)) (splitDP v.y z x)

def eventKerV5 (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event) :
    SeedEcTower.HMat ℕ → W.G.Cut :=
  kerV5 v z B w fun A C => ((v.loom A C).net B w).event B m e

/-- Slot pencil on the event tail (VMark/Cuts). -/
abbrev eventSlotV5 (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event) :
    TowerUnified.Pen T W.C :=
  PenExt.restrictDom (slotV5 v z B w) (e.tail (v.y ∪ z) B m)

/-- Event intersected with a further piece (VMark/Cuts). -/
abbrev eventQOnV5 (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event)
    (x : SeedEcTower.HMat ℕ → W.G.Cut) : TowerUnified.Pen T W.G :=
  PenExt.quot ((eventSlotV5 v z B w m e).push W.η) (fun D => eventKerV5 v z B w m e D ⊔ x D)

end VMarkV5

section PhaseVV5
variable {T : SeedEcTower.Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup}

/-- Quotient for calibration (VMark/Calibration), on jointV5. -/
abbrev calQV5 (v : PhaseV T W P G) (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G)) :
    TowerUnified.Pen T W.G :=
  eventQOnV5 v.toVMark {j} B w (Cones.Pairing.one i j) (Cones.Event.coneConst {i} e l)
    (v.maskKer {j} B w m)

/-- Its Gram, with the tests pushed to the generic category (VMark/Calibration). -/
abbrev calGramV5 (v : PhaseV T W P G) (Y : TowerUnified.Tests T (cohN W))
    (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G))
    (A : SeedEcTower.HMat ℕ) : SeedEcTower.HMat ℕ :=
  PenExt.gram (calQV5 v B w i j e l m) (fun S => (Y S).push (cohNuEta W)) Ob.rk A

/-- Calibration (VMark/Calibration), on jointV5. -/
structure CalibrationV5 (v : PhaseV T W P G) (Y : TowerUnified.Tests T (cohN W))
    (ys : Finset ℕ) (c : ℝ) : Prop where
  cross {B i j e l A m} (p : PhaseV.CalPair ys B i j e l A) (hm : MeasurableSet m) (w : ℝ) :
    calGramV5 v Y B w i j e l m A i j =
      (c * ∏ k ∈ ys.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece m).hypo,
          Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ)) ∂v.intensity.μ

end PhaseVV5

end Conjectures.Bsd.SpineP677.ProdActV5
end
