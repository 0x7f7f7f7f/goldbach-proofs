import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   Prime carrier 743 of the Layer 1 verbatim reserve pack. -/

namespace Conjectures.Bsd.ErVerbatimHxArchiveP743

/-- Fermat for the carrier prime, with natural subtraction justified first. -/
theorem carrier : (∀ (n : ℕ), 743 ∣ n ^ 743 - n) := by
  intro n
  have hp : Nat.Prime 743 := by norm_num
  have : Fact (Nat.Prime 743) := ⟨hp⟩
  have hle : n ≤ n ^ 743 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 743 - n : ℕ) : ZMod 743) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 743 - n) 743).mp hcast

end Conjectures.Bsd.ErVerbatimHxArchiveP743
