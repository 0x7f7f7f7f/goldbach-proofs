import Conjectures.Bsd.ClosureApexGateW28Reserve.AG
import Conjectures.Bsd.ShaAvInitP269PrismApi
import Conjectures.Bsd.ShaAvInitP269WapiOfPrism

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.AG

theorem prismAPI_merged : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PrismAPI :=
  Conjectures.Bsd.ShaAvInitP269PrismApi

theorem hospitality_and_fullAudience_of_starGoal
    (hStar : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Goal) :
    @OAI.NumberTheory.EllipticRank.Casting.Hospitality (@wAPI prismAPI_merged) ∧
    @OAI.NumberTheory.EllipticRank.Gate.Audience (@wAPI prismAPI_merged) := by
  letI := prismAPI_merged
  exact both hStar

end Conjectures.Bsd.ShaInitialV2.AG
end

namespace Conjectures.Bsd.ClosureApexGateW28Reserve.AGUncond
open Conjectures.Bsd.ShaInitialV2.AG

theorem hospitality_and_fullAudience_of_starGoal
    (hStar : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star.Goal) :
    @OAI.NumberTheory.EllipticRank.Casting.Hospitality (@wAPI prismAPI_merged) ∧
    @OAI.NumberTheory.EllipticRank.Gate.Audience (@wAPI prismAPI_merged) :=
  Conjectures.Bsd.ShaInitialV2.AG.hospitality_and_fullAudience_of_starGoal hStar

end Conjectures.Bsd.ClosureApexGateW28Reserve.AGUncond
