import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Steps

/-
SPDX-License-Identifier: Apache-2.0
A transition between rational tests at arbitrarily small distance.
-/

namespace SepDims359

/-- No monotonicity of the predicate is required. Use the first negative answer
on a sufficiently fine finite grid. -/
theorem rational_cut (P : ℚ → Prop) (q : ℚ) (hq : 0 < q)
    (yes : P 0) (no : ¬ P q) (ε : ℝ) (he : 0 < ε) :
    ∃ a b : ℚ, 0 ≤ a ∧ a ≤ b ∧ b ≤ q ∧ (b : ℝ) - a ≤ ε ∧ P a ∧ ¬ P b := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt ((q : ℝ) / ε)
  have qr : 0 < (q : ℝ) := by exact_mod_cast hq
  have np : 0 < (N : ℝ) := (div_pos qr he).trans hN
  have nq : 0 < (N : ℚ) := by exact_mod_cast np
  let d := q / (N : ℚ)
  have dp : 0 < d := div_pos hq nq
  have dl : (d : ℝ) < ε := by
    unfold d
    rw [Rat.cast_div,Rat.cast_natCast,div_lt_iff₀ np,mul_comm ε]
    exact (div_lt_iff₀ he).mp hN
  let f (i : ℕ) := i * d
  have last : f N = q := by
    unfold f d
    exact mul_div_cancel₀ q nq.ne'
  have hlast : ¬ P (f N) := last ▸ no
  have ex : ∃ i, ¬ P (f i) := ⟨N,hlast⟩
  have nz : Nat.find ex ≠ 0 := by
    intro h
    have h' := Nat.find_spec ex
    rw [h,show f 0 = 0 by simp [f]] at h'
    exact h' yes
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero nz
  change Nat.find ex = i + 1 at hi
  have si : i < Nat.find ex := hi ▸ Nat.lt_succ_self _
  have le : i+1 ≤ N := hi ▸ Nat.find_min' ex hlast
  have lp : f (i+1) ≤ q := by
    rw [← last]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) dp.le
  have diff : f (i+1) = f i + d := by simp [f,add_mul]
  refine ⟨f i,f (i+1),mul_nonneg (Nat.cast_nonneg _) dp.le,
    by rw [diff]; exact le_add_of_nonneg_right dp.le,lp,?_,
    not_not.mp (Nat.find_min ex si),?_⟩
  · rw [diff,Rat.cast_add,add_sub_cancel_left]
    exact dl.le
  · rw [← hi]
    exact Nat.find_spec ex

end SepDims359
