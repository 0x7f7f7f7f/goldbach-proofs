import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_71_FixedGaugeBridge

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Hub/Spine and C15/StageProof. Quantifier audit refinement of the
   fixed gauge place task. The gauge field condition HasOver gs is not implied
   by the hypotheses of PlaceTaskAt (CenterBounds only controls the halves), and
   the realization step never consumes it. The V2 spine below drops that dead
   conjunct, so the place task only has to supply translation and services.
   Everything below is conditional on its displayed hypotheses. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.FixedGaugeV2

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
open Conjectures.Bsd.RankLowerIndependentRational.MixStage (Services Realized)

/-- Fixed gauge spine inputs without the unused gauge field condition. -/
def SpineInputsV2 (T : Tower) [T.Bridge] (a : ℕ) : Prop :=
  ∃ (W : Coh) (_ : Conjectures.Bsd.MegaC14C15.Coh.Coords W) (_ : W.TorComplete)
    (_ : W.Scaled) (Ps : GoodSet) (_ : Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps)
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a),
    Core M gs hd (canonical T) ∧ Energy M ∧ Transfer M gs ∧
    Translates gs M Ps ∧ Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a ∧
    AdmissibleRules gs (canonical T) ∧ CenterBounds T a gs ∧ TestAdmissible a gs ∧
    Services gs M Ps

theorem spineV2_of_spine {T : Tower} [T.Bridge] {a : ℕ}
    (input : MixStage.SpineInputs T a) : SpineInputsV2 T a := by
  obtain ⟨W,coords,tor,scaled,Ps,reg,g,hd,N,_,core,en,tr,tt,cfg,ar,bounds,test,services⟩ :=
    input
  exact ⟨W,coords,tor,scaled,Ps,reg,g,hd,N,core,en,tr,tt,cfg,ar,bounds,test,services⟩

theorem realizeV2 {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {a : ℕ}
    (input : SpineInputsV2 T a) : Realized T a := by
  obtain ⟨W,coords,tor,scaled,Ps,reg,g,hd,N,core,en,tr,tt,cfg,ar,bounds,test,services⟩ :=
    input
  obtain ⟨p,hp⟩ := Ps.exists_mem
  exact ⟨W,coords,g,hd,N,W.place (some p),core,en,tr,ar,bounds,test,
    MixStage.localAtPlace (hd := hd) (bm := canonical T) cfg services hp⟩

theorem rankOfSpineV2
    (build : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      Conjectures.Bsd.BridgeLowerMega.HasOrder T.E.a T.E.b a → SpineInputsV2 T a) : RankLowerIndependentRationalProp :=
  MixStage.lowerIndependentOfRealized (fun T _ _ _ a ha ord => realizeV2 (build T a ha ord))

/-- Fixed gauge place task without the gauge field condition: translation and
    local services at the gauge of the mixed realization. -/
def PlaceTaskAtV2 : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs],
    Copies M → Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a →
    AdmissibleRules gs (canonical T) → CenterBounds T a gs → TestAdmissible a gs →
    Translates gs M Ps ∧ Services gs M Ps

theorem placeV2_of_place (place : FixedGauge.PlaceTaskAt) : PlaceTaskAtV2 := by
  intro T _ _ _ W _ _ _ Ps _ a gs hd M _ _ _ copies cfg rules center test
  obtain ⟨_, trn, services⟩ := place gs hd M copies cfg rules center test
  exact ⟨trn, services⟩

theorem spineInputsV2OfTasks (front : FrontTask) (trace : TraceTask)
    (rooms : RoomTask) (calibration : CalibrationTask) (place : PlaceTaskAtV2) :
    ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      Conjectures.Bsd.BridgeLowerMega.HasOrder T.E.a T.E.b a → SpineInputsV2 T a := by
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
  obtain ⟨trn, services⟩ := place gs hd M copies cfg rules center test
  exact ⟨D, dc, dt, ds, P, dr, gs, hd, M, core, en, transfer, trn, cfg, rules,
    center, test, services⟩

/-- Fixed gauge bridge to the frozen target with the V2 place task. -/
theorem s3_lower_of_front_trace_rooms_atV2 (front : FrontTask) (trace : TraceTask)
    (rooms : RoomTask) (calibration : CalibrationTask) (place : PlaceTaskAtV2) :
    RankLowerIndependentRationalProp :=
  rankOfSpineV2 (spineInputsV2OfTasks front trace rooms calibration place)

end Conjectures.Bsd.RankLowerIndependentRational.FixedGaugeV2
end
