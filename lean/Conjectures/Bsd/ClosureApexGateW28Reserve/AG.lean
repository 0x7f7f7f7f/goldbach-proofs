import Conjectures.Bsd.ClosureApexGateW28Reserve.AGApex
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGGate
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBridge
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGPrism
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGStar

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- SPDX-License-Identifier: Apache-2.0
   Entry points for the merged initial modules. The original version of
   each theorem is imported at its upstream namespace and signature. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.AG
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.EllipticRank
open DeskTheory DeskTheory.Proof
open Conjectures.Bsd

theorem hospitality [Spectrum.WAPI] (h : ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Goal) :
    Casting.Hospitality :=
  Apex.hospitality (starGoal h)

theorem fullAudience [ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PrismAPI] :
    @Gate.Audience wAPI := by
  letI := wAPI
  letI := prismAPI
  exact Gate.fullAudience

theorem both [ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PrismAPI]
    (h : ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Goal) :
    @Casting.Hospitality wAPI ∧ @Gate.Audience wAPI := by
  letI := wAPI
  exact ⟨hospitality h, fullAudience⟩

/-- The hosting kit works for every actual desk at every p619 finite place. -/
theorem watch [Spectrum.WAPI] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {d : ℕ} (h : Casting.ConcertHost K d) {α : Type}
    (x : Desk h.desk.setup α) (v : W1.FinPlace K) :
    (Kit.st x).reel.Watches (h.estate.arena v) (x.world v) :=
  h.estate.see x v

/-- Expose all of the witnesses for the caller's original script. -/
theorem contract [Spectrum.WAPI] [PrismAPI] (t : Gate.Script) (H : t.toTheater.House) :
    ∃ (r : Gate.Shard) (x : Gate.Cast t r), x.Quality ∧
      ∃ m : x.Meets, (x.palette m).Contract (x.extra m) := by
  obtain ⟨s⟩ := Gate.fullAudience t H
  exact ⟨s.r, s.x, s.quality, s.meets, s.contract⟩

end Conjectures.Bsd.ShaInitialV2.AG
end
