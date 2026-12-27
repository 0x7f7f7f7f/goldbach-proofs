import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Prime carrier 757 of the Layer 1 verbatim reserve pack (part 1: V001..V015). -/

namespace Conjectures.Bsd.ErVerbatimHxArchiveP757Part1

/-- Fermat for the carrier prime, with natural subtraction justified first. -/
theorem carrier : (∀ (n : ℕ), 757 ∣ n ^ 757 - n) := by
  intro n
  have hp : Nat.Prime 757 := by norm_num
  have : Fact (Nat.Prime 757) := ⟨hp⟩
  have hle : n ≤ n ^ 757 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 757 - n : ℕ) : ZMod 757) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 757 - n) 757).mp hcast

end Conjectures.Bsd.ErVerbatimHxArchiveP757Part1
