import Mathlib.Data.ZMod.Basic
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PillarsStitch

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

theorem Conjectures.Bsd.ClosureArenaPillarsW28Reserve (n : ℕ) : 691 ∣ n ^ 691 - n := by
  have hp : Nat.Prime 691 := by decide +kernel
  haveI : Fact (Nat.Prime 691) := ⟨hp⟩
  have hle : n ≤ n ^ 691 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 691 - n : ℕ) : ZMod 691) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 691 - n) 691).mp hcast
