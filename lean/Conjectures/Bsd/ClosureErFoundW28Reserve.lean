import Mathlib
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2A_Foundation
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_12AirBudget
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1_06_PntBridge
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_LitStadium
import Conjectures.Bsd.ClosureErFoundW28Reserve.EcExist_05_Root

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

theorem Conjectures.Bsd.ClosureErFoundW28Reserve : ∀ (n : ℕ), 701 ∣ n ^ 701 - n := by
  intro n
  have hp : Nat.Prime 701 := by norm_num
  haveI : Fact (Nat.Prime 701) := ⟨hp⟩
  have hle : n ≤ n ^ 701 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 701 - n : ℕ) : ZMod 701) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 701 - n) 701).mp hcast
