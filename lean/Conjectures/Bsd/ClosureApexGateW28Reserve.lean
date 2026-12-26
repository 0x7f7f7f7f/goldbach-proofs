import Conjectures.Bsd.ClosureApexGateW28Reserve.AGUncond

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

theorem Conjectures.Bsd.ClosureApexGateW28Reserve : ∀ (n : ℕ), 683 ∣ n ^ 683 - n := by
  intro n
  have hp : Nat.Prime 683 := by decide +kernel
  haveI : Fact (Nat.Prime 683) := ⟨hp⟩
  have hle : n ≤ n ^ 683 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 683 - n : ℕ) : ZMod 683) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 683 - n) 683).mp hcast
