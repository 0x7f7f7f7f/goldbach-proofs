import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_73_PlaceAtClose

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Hub/Spine, RADCOM/Join and C15/StageProof.
   Public task vocabulary of pack p709 on the repaired fixed gauge spine.
   Six public tasks: FrontTask, RoomTask, CalibrationTask (C06 to C13) and the
   three grouped fixed gauge place leaves below (C13 to C15). TraceTask is the
   Stage 2 trace input. Every place leaf carries AdmissibleRules gs (canonical T),
   CenterBounds T a gs, TestAdmissible a gs and Copies M at the single gauge of the
   mixed realization; CenterBounds.definedOver already excludes the degenerate
   gauge with isOver identically false (see the inhabitation witness).
   V5: the calibration Gram inside FrontTask, RoomTask and CalibrationTask is the
   one of jointV5 = v.V.prodAct (nmarker z), the verbatim product along the right
   action of RADCOM/C07/B/VMark/Joint and Pencil/Action/Defs (see C07JointV5).
   Everything below is conditional on its displayed hypotheses. -/

noncomputable section
namespace Conjectures.Bsd.RadcomJoinW28

open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.RankLowerIndependentRational.PlaceAtClose
open Conjectures.Bsd.LowerDirectFasttrack (RankLowerIndependentRationalProp)

/-- Public place leaf: C14 signed supply at every good place and C14 price descent. -/
def SupplyPricesLeaf : Prop := SupplyLeaf ∧ PricesLeaf

/-- Public place leaf: C14 comparison beams and C15 prime tests. -/
def BeamsTestsLeaf : Prop := BeamsLeaf ∧ TestsLeaf

theorem leaves_of_tasks (translate : TranslateLeaf) (supplyPrices : SupplyPricesLeaf)
    (beamsTests : BeamsTestsLeaf) : PlaceLeaves :=
  ⟨translate, supplyPrices.1, supplyPrices.2, beamsTests.1, beamsTests.2⟩

theorem tasks_of_leaves (h : PlaceLeaves) :
    TranslateLeaf ∧ SupplyPricesLeaf ∧ BeamsTestsLeaf :=
  ⟨h.translate, ⟨h.supply, h.prices⟩, ⟨h.beams, h.tests⟩⟩

/-- Zero extra premise stitch: six public tasks and the Stage 2 trace input. -/
theorem lower_of_tasks (front : FrontTask) (trace : TraceTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (translate : TranslateLeaf)
    (supplyPrices : SupplyPricesLeaf) (beamsTests : BeamsTestsLeaf) :
    RankLowerIndependentRationalProp :=
  s3_lower_of_front_trace_rooms_leaves front trace rooms calibration
    (leaves_of_tasks translate supplyPrices beamsTests)

end Conjectures.Bsd.RadcomJoinW28
end
