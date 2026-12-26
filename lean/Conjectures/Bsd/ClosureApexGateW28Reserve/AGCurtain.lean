import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase02
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGEncore
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGIpc

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Gate.Curtain -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.EllipticRank.Inv OAI.NumberTheory.RankCircuits Spectrum

private theorem relax {P : Palette} {E E' : P.Extra} (k : P.Contract E)
    (s : ∀ m, E m ⊆ E' m) : P.Contract E' := by
  intro t d
  obtain ⟨p,h,l,c,f⟩ := k t d
  refine ⟨p,h,l,c,fun a mem => ?_⟩
  have u := f a mem
  cases a with
  | menu m =>
    change P.Prices _ _ _ at u
    exact ⟨u.supports,u.cap,u.abs_self,convexHull_mono (s m) u.extra⟩
  | _ => exact u

theorem audience [WAPI] [PrismAPI]
    (inventory : ∀ {P : Palette} {E : P.Extra}, P.Bank E → P.Contract E) :
    Audience := by
  intro t house
  obtain ⟨r,⟨q⟩⟩ := Script.play house
  have m := q.meets house.rolling
  obtain ⟨b⟩ := (q.ready house m).bank
  refine ⟨⟨r,q.cast,q.quality house.rolling,m,
    relax (inventory b) (fun _ _ quote => ?_)⟩⟩
  obtain ⟨_,song⟩ := q.chorus m quote
  exact ⟨q.price_readout m quote,song.voice house⟩
end OAI.NumberTheory.EllipticRank.Gate
end
