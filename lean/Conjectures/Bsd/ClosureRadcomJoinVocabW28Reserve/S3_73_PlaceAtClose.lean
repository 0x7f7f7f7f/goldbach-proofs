import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_73_FixedGaugeBridgeV2

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C13/Translate, RADCOM/Mix and C15/StageProof. Exact decomposition of
   the fixed gauge place task into its five leaf obligations at one gauge:
   C13 translation, signed supply, prices, beams and prime tests. The gauge
   field condition of the earlier place task is removed by the V2 spine.
   Everything below is conditional on its displayed hypotheses. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.PlaceAtClose

open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower (Tower)
open Conjectures.Bsd.MegaC14C15 (GaugeSpec HorizontalData Mix)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.LowerDirectFasttrack (RankLowerIndependentRationalProp)
open Conjectures.Bsd.RankLowerIndependentRational.FixedGaugeV2
open Conjectures.Bsd

/-- C13 translation at the gauge of the mixed realization. -/
def TranslateLeaf : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs],
    Copies M → Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a →
    AdmissibleRules gs (canonical T) → CenterBounds T a gs → TestAdmissible a gs →
    Translates gs M Ps

/-- C14 signed supply of returns at every good place. -/
def SupplyLeaf : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs],
    Copies M → Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a →
    AdmissibleRules gs (canonical T) → CenterBounds T a gs → TestAdmissible a gs →
    LowerMixFixV1.RestoresAt gs M → ∀ p ∈ Ps,
      MixStage.Detect.SignedSupply gs M (W.place (some p))

/-- C14 price descent for every market. -/
def PricesLeaf : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs],
    Copies M → Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a →
    AdmissibleRules gs (canonical T) → CenterBounds T a gs → TestAdmissible a gs →
    LowerMixFixV1.RestoresAt gs M → MixStage.Market.HasPrices gs M

/-- C14 comparison beams at the good primes. -/
def BeamsLeaf : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs],
    Copies M → Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a →
    AdmissibleRules gs (canonical T) → CenterBounds T a gs → TestAdmissible a gs →
    MixStage.Compare.Beams gs M Ps

/-- C15 prime tests for every propagated foundation. -/
def TestsLeaf : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Conjectures.Bsd.MegaC14C15.Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Conjectures.Bsd.MegaC14C15.Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a)
    [Core M gs hd (canonical T)] [Energy M] [Transfer M gs],
    Copies M → Conjectures.Bsd.MegaC14C15.C15.Final T W Ps a →
    AdmissibleRules gs (canonical T) → CenterBounds T a gs → TestAdmissible a gs →
    ∀ {v : W.Place} {R : ℝ} {c : ℚ} {f k x y : Post a}
      (b : M.Found gs v R c f k x y), MixStage.Support.Tests b

/-- The five leaves of the fixed gauge place task. -/
structure PlaceLeaves : Prop where
  translate : TranslateLeaf
  supply : SupplyLeaf
  prices : PricesLeaf
  beams : BeamsLeaf
  tests : TestsLeaf

theorem placeAtV2_of_leaves (h : PlaceLeaves) : PlaceTaskAtV2 := by
  intro T _ _ _ W _ _ _ Ps _ a gs hd M _ _ _ copies cfg rules center test
  exact ⟨h.translate gs hd M copies cfg rules center test,
    ⟨h.supply gs hd M copies cfg rules center test,
     h.prices gs hd M copies cfg rules center test,
     h.beams gs hd M copies cfg rules center test,
     fun b => h.tests gs hd M copies cfg rules center test b⟩⟩

theorem leaves_of_placeAtV2 (h : PlaceTaskAtV2) : PlaceLeaves := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T _ _ _ W _ _ _ Ps _ a gs hd M _ _ _ copies cfg rules center test
    exact (h gs hd M copies cfg rules center test).1
  · intro T _ _ _ W _ _ _ Ps _ a gs hd M _ _ _ copies cfg rules center test
    exact (h gs hd M copies cfg rules center test).2.supply
  · intro T _ _ _ W _ _ _ Ps _ a gs hd M _ _ _ copies cfg rules center test
    exact (h gs hd M copies cfg rules center test).2.prices
  · intro T _ _ _ W _ _ _ Ps _ a gs hd M _ _ _ copies cfg rules center test
    exact (h gs hd M copies cfg rules center test).2.beams
  · intro T _ _ _ W _ _ _ Ps _ a gs hd M _ _ _ copies cfg rules center test
    intro v R c f k x y b
    exact (h gs hd M copies cfg rules center test).2.tests b

theorem placeAtV2_iff_leaves : PlaceTaskAtV2 ↔ PlaceLeaves :=
  ⟨leaves_of_placeAtV2, placeAtV2_of_leaves⟩

theorem placeLeaves_of_placeAt (place : RankLowerIndependentRational.FixedGauge.PlaceTaskAt) :
    PlaceLeaves :=
  leaves_of_placeAtV2 (placeV2_of_place place)

/-- C10 to C15 bridge with the place task reduced to its five leaves. -/
theorem s3_lower_of_front_trace_rooms_leaves (front : FrontTask) (trace : TraceTask)
    (rooms : RoomTask) (calibration : CalibrationTask) (leaves : PlaceLeaves) :
    RankLowerIndependentRationalProp :=
  s3_lower_of_front_trace_rooms_atV2 front trace rooms calibration
    (placeAtV2_of_leaves leaves)

end Conjectures.Bsd.RankLowerIndependentRational.PlaceAtClose
end
