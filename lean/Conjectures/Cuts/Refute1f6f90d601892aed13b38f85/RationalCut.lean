import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Terminal

/-
SPDX-License-Identifier: Apache-2.0
A transition between rational tests at arbitrarily small distance.
-/

namespace M0356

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

namespace Layer
variable {A : Palette} (B : Layer A)

/-- Both values are tested on a common cylinder. -/
structure Cut (u z : Step) (p : Pt) (m n : ℕ) (a : ℚ × ℚ) : Prop where
  nn : 0 ≤ a.1
  le : a.1 ≤ a.2
  cap : z.val p + (a.2 : ℝ) ≤ 1
  width : (a.2 : ℝ) - a.1 ≤ tol n
  yes : ¬ B.loss u (z.bump p m a.1)
  no : B.loss u (z.bump p m a.2)

theorem has_cut {u z : Step} {p : Pt} {V : Set A.space} {m k : ℕ}
    (term : B.Terminal p V u m) (prev : Lift p m u z)
    (inV : z.element A ∈ V) (mk : m ≤ k) (n : ℕ) :
    ∃ a, B.Cut u z p k n a := by
  let q : ℚ := 1 - z.read p
  have low : z.val p < 1 := term.low _ inV
  have eq : z.val p + (q : ℝ) = 1 := by simp [q,Step.val]
  have hq : 0 < q := by
    have : 0 < (q : ℝ) := by linarith
    exact_mod_cast this
  let P (a : ℚ) := ¬ B.loss u (z.bump p k a)
  have test (a : ℚ) (ha : 0 ≤ a) (le : z.val p + a ≤ 1) :
      (z.bump p k a).element A ∈ V ↔ P a :=
    term.rule _ (prev.trans (Lift.bump z p k ha le) mk)
  have yes : P 0 := by
    apply (test 0 le_rfl (by simpa using low.le)).mp
    have e : (z.bump p k 0).element A = z.element A := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      change (z.bump p k 0).val x = z.val x
      simp [Step.bump_val]
    rwa [e]
  have no : ¬ P q := by
    intro ok
    have h := term.low _ ((test q hq.le eq.le).mpr ok)
    change (z.bump p k q).val p < 1 at h
    rw [Step.bump_center,eq] at h
    exact (lt_irrefl _ h)
  obtain ⟨a,b,ha,ab,hb,width,ya,nb⟩ := rational_cut P q hq yes no _ (tol_pos n)
  have hr : (b : ℝ) ≤ q := by exact_mod_cast hb
  exact ⟨(a,b),ha,ab,show z.val p + (b : ℝ) ≤ 1 from by linarith,width,ya,not_not.mp nb⟩

end Layer
end M0356