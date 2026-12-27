import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_74Hub
import Conjectures.Bsd.ClosureLowerMixFixV1
import Conjectures.Bsd.ClosureLowerHorizEndFixV1
import Conjectures.Bsd.LowerMixFixP461RestorationFixed

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C15/StageProof and Hub/Spine, specialized to the separated rows.
   The fixed gauge and all data belong to the same mixed system. -/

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

theorem restored [T.Laws] [W.Here] [Laws M] [Action M gs] [Energy M]
    (h : Nonempty (W.Linear ℂ)) : RestoresAt gs M :=
  letI : RestorationCoreFixed := LowerMixFixP461RestorationFixed
  ⟨fun hQ hP hstep hon hinner hle =>
    RestorationCoreFixed.reaches_of_aux_step gs M h hQ hP hstep hon hinner hle⟩

theorem atPlace [Coh.Zonal W] (Ps : GoodSet) (p : Nat.Primes) (hp : p ∈ Ps)
    (ret : ∀ C : ℝ, ∀ posts : Fin a → Post a, (∀ i, (posts i).lane.1 = i) →
      ∃ R > C, ∃ c : Fin a → ℤ, ∀ i, C * R < (c i : ℝ)^2 ∧
        M.Returns gs (W.place (some p)) R (c i) (posts i))
    (prop : M.Propagates gs)
    (cmp : ∃ D : ℝ, ∀ R ≥ D, ∀ q ∈ Ps, ∀ (c : ℚ) {x y : Post a}, x.Twin y →
        M.Comparable gs (W.place (some q)) R c x y)
    (sup : ∀ {v : W.Place} {R : ℝ} {c : ℚ} {f k x y : Post a}, 0 < R → x.Apart y →
        M.Comparable gs v R c x y → M.Propagated gs v R c f k x y → M.SupportedAt gs f R c) :
    AtPlace gs M (W.place (some p)) := by
  obtain ⟨D,comp⟩ := cmp
  exact {
    weight := W.place_weight _
    extended := W.extended _
    returns := fun C => ret C (post 1) (fun _ => rfl)
    propagation := prop
    comparison := ⟨D, fun R hR c i => comp R hR p hp c (twin (by decide) i)⟩
    support := fun i _ _ hr => sup hr (twin (n := 3) (m := 4) (by decide) i).apart
  }

/-- Final input for one tower after construction and translation.
    No choice of gauge at a different tower can be substituted here. -/
def Realized (T : Tower) [T.Bridge] (a : ℕ) : Prop :=
  ∃ (W : Coh) (_ : Coh.Coords W) (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (M : Mix T W a) (v : W.Place),
    Core M gs hd (canonical T) ∧ Energy M ∧ Transfer M gs ∧
    AdmissibleRules gs (canonical T) ∧ CenterBounds T a gs ∧
    TestAdmissible a gs ∧ AtPlace gs M v

theorem orderSource
    (build : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      HasOrder T.E.a T.E.b a → Realized T a) : OrderSource := by
  intro T laws levels bridge a ha ord
  obtain ⟨W,coords,g,hd,N,v,core,en,tr,ar,bounds,tests,place⟩ := build T a ha ord
  exact ⟨W,inferInstance,g,N,v,core.toLaws,core.toAction,fibresOfCore hd,ar,bounds,tests,place⟩

theorem axisSource
    (build : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      HasOrder T.E.a T.E.b a → Realized T a) : AxisSource :=
  axisSourceOfL1 Stage3AxisCenterL1 (orderSource build)

theorem lowerIndependentOfRealized
    (build : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
      HasOrder T.E.a T.E.b a → Realized T a) : RankLowerIndependentRationalProp :=
  Hub.ofAxisSource (axisSource build)

end Conjectures.Bsd.RankLowerIndependentRational.MixStage
end
