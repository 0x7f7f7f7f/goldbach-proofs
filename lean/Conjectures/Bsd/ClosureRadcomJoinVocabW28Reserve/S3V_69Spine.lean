import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3V_69Axis
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3V_69Returns
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3V_69Found
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3V_69Compare
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3V_69Support

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Hub/Spine and C15/StageProof. The local inputs below are
   proof obligations at a single mixed realization. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.MixStage
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.BridgeLowerMega (HasOrder)
open Conjectures.Bsd.LowerDirectFasttrack (RankLowerIndependentRationalProp)
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open LowerHorizEndFixV1 LowerMixFixV1

variable {T : Tower} {W : Coh} {a : ℕ} {gs : GaugeSpec T.E} {M : Mix T W a}

structure Services [Coh.Zonal W] (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet) : Prop where
  supply : RestoresAt gs M → ∀ p ∈ Ps, Detect.SignedSupply gs M (W.place (some p))
  prices : RestoresAt gs M → Market.HasPrices gs M
  beams : Compare.Beams gs M Ps
  tests : ∀ {v : W.Place} {R : ℝ} {c : ℚ} {f k x y : Post a}
    (b : M.Found gs v R c f k x y), Support.Tests b

theorem localAtPlace [T.Laws] [T.Levels] [T.Bridge]
    [Coh.Coords W] [W.TorComplete] [W.Scaled] {Ps : GoodSet} [Coh.RRegular W Ps]
    {hd : HorizontalData W T.E} {bm : BaseMultSpec T}
    [core : Core M gs hd bm] [Energy M] [Transfer M gs] [Translates gs M Ps]
    (final : C15.Final T W Ps a) (services : Services gs M Ps)
    {p : Nat.Primes} (hp : p ∈ Ps) : AtPlace gs M (W.place (some p)) := by
  letI : Laws M := core.toLaws
  letI : Action M gs := core.toAction
  have res : RestoresAt gs M := restored final.scalars
  apply atPlace Ps p hp
  · intro C posts _
    exact Detect.simultaneous (services.supply res p hp) C posts
  · exact Market.propagates (services.prices res)
  · exact Compare.comparison Detect.surrogate services.beams
  · intro v R c f k x y r xy cmp propagation
    obtain ⟨b⟩ := propagation
    exact Support.finish b (services.tests b) r xy cmp

def SpineInputs (T : Tower) [T.Bridge] (a : ℕ) : Prop :=
  ∃ (W : Coh) (_ : Coh.Coords W) (_ : W.TorComplete) (_ : W.Scaled)
    (Ps : GoodSet) (_ : Coh.RRegular W Ps) (gs : GaugeSpec T.E)
    (hd : HorizontalData W T.E) (M : Mix T W a),
    HasOver gs ∧ Core M gs hd (canonical T) ∧ Energy M ∧ Transfer M gs ∧
    Translates gs M Ps ∧ C15.Final T W Ps a ∧ AdmissibleRules gs (canonical T) ∧
    CenterBounds T a gs ∧ TestAdmissible a gs ∧ Services gs M Ps

theorem realize [T.Laws] [T.Levels] [T.Bridge] (input : SpineInputs T a) : Realized T a := by
  obtain ⟨W,coords,tor,scaled,Ps,reg,g,hd,N,_,core,en,tr,tt,cfg,ar,bounds,test,services⟩ :=
    input
  obtain ⟨p,hp⟩ := Ps.exists_mem
  exact ⟨W,coords,g,hd,N,W.place (some p),core,en,tr,ar,bounds,test,
    localAtPlace (hd := hd) (bm := canonical T) cfg services hp⟩

theorem axisOfSpine
    (build : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      HasOrder T.E.a T.E.b a → SpineInputs T a) : AxisSource :=
  axisSource (fun T _ _ _ a ha ord => realize (build T a ha ord))

theorem rankOfSpine
    (build : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      HasOrder T.E.a T.E.b a → SpineInputs T a) : RankLowerIndependentRationalProp :=
  Hub.ofAxisSource (axisOfSpine build)

end Conjectures.Bsd.RankLowerIndependentRational.MixStage
end
