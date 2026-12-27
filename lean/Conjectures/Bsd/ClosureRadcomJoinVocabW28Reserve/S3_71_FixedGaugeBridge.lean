import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_08_Root
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3V_69Spine

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Hub/Spine and C15/StageProof. Fixed gauge rewiring of the C10 to C15
   spine: the place task below is stated at the single gauge of the mixed
   realization (RestoresAt via S3V_69Spine), so the all gauge restoration class
   and the inconsistent horizontal class are not used anywhere in this file.
   Everything below is conditional on its displayed hypotheses. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.FixedGauge

open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower (Tower)
open Conjectures.Bsd.MegaC14C15 (GaugeSpec HorizontalData Mix)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.BridgeLowerMega (HasOrder)
open Conjectures.Bsd.LowerDirectFasttrack (RankLowerIndependentRationalProp)

/-- Fixed gauge C13 translation and C14/C15 local services at the gauge of the
    mixed realization produced by the calibration descent. -/
def PlaceTaskAt : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs],
    Copies M → Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a →
    AdmissibleRules gs (canonical T) → CenterBounds T a gs → TestAdmissible a gs →
    Conjectures.Bsd.LowerHorizEndFixV1.HasOver gs ∧ Translates gs M Ps ∧
      MixStage.Services gs M Ps

/-- Front, trace, rooms, calibration and the fixed gauge place task give the
    fixed gauge spine inputs at every positive analytic order. -/
theorem spineInputsOfTasks (front : FrontTask) (trace : TraceTask)
    (rooms : RoomTask) (calibration : CalibrationTask) (place : PlaceTaskAt) :
    ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      Conjectures.Bsd.BridgeLowerMega.HasOrder T.E.a T.E.b a → MixStage.SpineInputs T a := by
  obtain ⟨ev, up, supply, stage, law, bridgePrice, prices⟩ := front
  intro T laws levels bridge a ha ord
  have ramp := rampOfOrder trace (E := T.E) ord
  have data := realizeRoom law rooms ha ramp (prepare supply T)
  obtain ⟨W, coords, dense, trimmed, monster, tor, scaled, P, reg, Y, K, G, R, F, r,
    book, sep, input, full, haar, trc, ready, unit, fixed, tapes, same, good⟩ := data
  obtain ⟨D, dc, dt, ds, dr, gs, hd, M, core, en, transfer, copies, sat, keep,
    scalars, rules, center, test⟩ :=
    @calibration ev up T laws levels bridge a ha W coords dense trimmed monster tor scaled
      P reg Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  have cfg : Conjectures.Bsd.MegaC14C15.C15.Final T D P a :=
    ⟨ha, sat, keep, scalars, fun {p} hp => input.primes .E p hp,
      fun {p} hp => input.primes .M p hp⟩
  obtain ⟨hov, trn, services⟩ := place gs hd M copies cfg rules center test
  exact ⟨D, dc, dt, ds, P, dr, gs, hd, M, hov, core, en, transfer, trn, cfg, rules,
    center, test, services⟩

/-- Fixed gauge bridge to the frozen target: no all gauge restoration class. -/
theorem s3_lower_of_front_trace_rooms_at (front : FrontTask) (trace : TraceTask)
    (rooms : RoomTask) (calibration : CalibrationTask) (place : PlaceTaskAt) :
    RankLowerIndependentRationalProp :=
  MixStage.rankOfSpine (spineInputsOfTasks front trace rooms calibration place)

end Conjectures.Bsd.RankLowerIndependentRational.FixedGauge
end
