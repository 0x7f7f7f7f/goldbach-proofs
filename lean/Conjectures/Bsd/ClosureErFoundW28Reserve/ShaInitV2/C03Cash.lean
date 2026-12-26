import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C03CashField
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Real

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
CUT3_NSA_RSUM_CASH_GRID (seat C03): port of
`OAI/NumberTheory/RankCircuits/Cash.lean` (root of the Cash family).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).

Real-number cash rules. Statements are verbatim up to the namespace
`OAI.NumberTheory.RankCircuits` to `Conjectures.Bsd.ShaInitialV2.W2`; the rule-registration
tags of the (tactic-only) cash engine are not carried over.
-/

namespace Conjectures.Bsd.ShaInitialV2.W2.Cash.Rules

theorem realSqrt (x : ℝ) :
    0 ≤ √x ∧
    x ≤ √x^2 ∧
    (x < 0 ∨ √x^2 = x) ∧
    (√x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < √x) :=
  ⟨Real.sqrt_nonneg _,
   by rw [Real.sq_sqrt']; exact le_max_left _ _,
   (lt_or_ge x 0).imp_right Real.sq_sqrt,
   (le_or_gt x 0).imp_left Real.sqrt_eq_zero_of_nonpos,
   (le_or_gt x 0).imp_right Real.sqrt_pos.mpr⟩

theorem realFloor (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ x ∧ x < ⌊x⌋ + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem realCeil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x+1 :=
  ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

-- Natural floor and ceiling via rewriting toNat.
theorem realNFloor (x : ℝ) :
    (⌊x⌋₊ : ℝ) = ⌊x⌋.toNat := rfl

theorem realNCeil (x : ℝ) :
    (⌈x⌉₊ : ℝ) = ⌈x⌉.toNat := rfl

theorem realNorm (x : ℝ) : ‖x‖ = |x| := rfl

theorem realDist (x y : ℝ) : dist x y = |x-y| := rfl

end Conjectures.Bsd.ShaInitialV2.W2.Cash.Rules
