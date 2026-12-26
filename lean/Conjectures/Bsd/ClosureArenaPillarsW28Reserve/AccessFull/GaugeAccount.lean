import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Ramp

/- Copyright (c) OpenAI. Apache-2.0.
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, ShaAV/SF/Activation. -/
noncomputable section

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaWearFixed

namespace Conjectures.Bsd.ShaAvActivationPrimer

/-- The designated-probe version of AccountV from the upstream account file. -/
structure GaugeAccountV {u : ParamV} (d : ActDataV u) where
  bill : ℚ → (Fee d.script → ℝ) → ℝ
  isFee q : IsFee (bill q)
  congr {q f f'} :
    (∀ b : Fee d.script, b.Valid targetMenu → f b = f' b) → bill q f = bill q f'
  opening {C f} :
    1e30 * C ≤ u.L → GaugeOpening C d.script f → ∀ q, bill q f ≤ 1

end Conjectures.Bsd.ShaAvActivationPrimer
