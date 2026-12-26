import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_09Family
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_10CouponPrices
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_11LedgerAdapter

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI.NumberTheory.RankCircuits.Assembly.{Register,Price,Ledger,Sink}.
   Uses the canonical Assembly.Layout, Gear, Tracks and AirBudgetV4. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

open Conjectures.Bsd.PatchUpperBalletAirV4.Air (airspace AirBudgetV4)

/-- Reconstruct all ledger inequalities for both colors on the same tracks
    from the real-valued conclusion of Assembly.Cab.airBudget.
    The two chosen nonnegative allowances are G.charge and 1. -/
theorem provision_of_airBudget (e : SeedEc.Env) (air : AirBudgetV4 e) : provision e := by
  intro G
  have hr : 0 < (e.r : ℝ) := by exact_mod_cast e.r_pos
  obtain ⟨R, K, one, clearBudget, flipBudget⟩ := air G
  obtain ⟨T, _, _, _, give⟩ := common_limit G R hr one
  refine ⟨R, G.charge, 1, T, G.charge_nonneg hr, zero_le_one, ?_⟩
  intro I E fi fe L legal
  exact ⟨give clear clearBudget L legal (fun _ => rfl),
    give e.flip flipBudget L legal⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
