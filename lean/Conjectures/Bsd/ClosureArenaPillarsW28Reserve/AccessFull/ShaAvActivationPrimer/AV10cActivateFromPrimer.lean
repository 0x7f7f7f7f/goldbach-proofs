import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PlateFullFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV10aCanonicalCost

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1

namespace Conjectures.Bsd.ShaAvActivationPrimer

open ShaAvImpossibleV1.AR ShaInitialV2.Fixed PriceFixed PriceFixed.Fsq
open ShaOpsExactSupportsFull ShaOpsExactSupportsFull.Cross ShaAccessExact
open ShaOpsExactSupportsFull.Assembly ShaAvImpossibleV1.Terminal ShowCurtain

variable {u : ParamV} {d : ActDataV u}
local instance cf10 (a : ActDataV u) : NumberField a.K := a.nf
local instance cg10 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance ci10 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]

local instance sound10 {a : ActDataV u} (S : ModelFull a.script) : S.W.Sound := S.sound

/-- A single account suffices for all full tensor models of the script. -/
theorem activate_from_gaugeOpening_of_primer [PrimerTheoryV]
    (d : ActDataV u) (kit : Jets.MatrixKitV d) :
    ∃ ac : GaugeAccountV d, ∀ S : ModelFull d.script, targetMenu ≤ S.menu →
      (∀ s, PlateFullFixed d.script (S.slot s)) →
      TensorModel (hereV (a := d) S) →
      ∀ q : d.arena.Offsets, d.arena.Prepared q →
        ReadyV (hereV (a := d) S) q ac.bill := by
  obtain ⟨ac, ha⟩ := activate_from_gaugeOpening_of_estimates_pulse d kit
    (costEstimate_uncond kit) (motionEstimate_uncond kit)
  exact ⟨ac, fun S menu full => ha S menu full
    (Cross.maskRegular_of_full S.toFoldedSqFull full)⟩

end Conjectures.Bsd.ShaAvActivationPrimer

namespace Conjectures.Bsd.ArenaTopClean
open ShaAvActivationPrimer ShaInitialV2.Fixed ShaOpsExactSupportsFull ShaAvImpossibleV1.AR

theorem accessVFullExact_of_primer [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact]
    [PrimerTheoryV] : AccessVFullExact where
  activate a kit := by
    letI : NumberField a.K := a.nf
    letI : IsGalois ℚ a.K := a.gal
    obtain ⟨ac,h⟩ := activate_from_gaugeOpening_of_primer a kit
    exact ⟨ac,fun S hm _ => h S hm S.full⟩

theorem blockAccessVFullExact_of_primer
    (p : [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → PrimerTheoryV) :
    BlockAccessVFullExact := by
  intro _ _ _
  letI : PrimerTheoryV := p
  exact accessVFullExact_of_primer

end Conjectures.Bsd.ArenaTopClean
