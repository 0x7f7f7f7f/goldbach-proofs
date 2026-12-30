import Mathlib

theorem Conjectures.Goldbach.BulkClippingResidual : (by
  classical
  exact ∀ (n : ℕ) (t : ℝ),
    let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
    let K := fun (n : ℕ) (t : ℝ) =>
      (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) /
        (L n : ℝ)
    let τ := fun n : ℕ => 1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2))
    let small := fun (n : ℕ) (t : ℝ) => max (-(τ n)) (min (τ n) (1 - K n t))
    ((1 - K n t - small n t =
        max (1 - K n t - τ n) (min (1 - K n t + τ n) 0)) ∧
      ((1 - K n t - small n t = 0) ↔ |1 - K n t| ≤ τ n))) := by
  intro n t L K τ small
  have hτdef : τ n = 1 / (2304 * (1 + (Real.log (n : ℝ)) ^ 2)) := rfl
  have hτ : 0 ≤ τ n := by
    rw [hτdef]
    positivity
  have hs : small n t = max (-(τ n)) (min (τ n) (1 - K n t)) := rfl
  rw [hs]
  set x := 1 - K n t with hx
  set u := τ n with hu
  have hu0 : 0 ≤ u := hτ
  constructor
  · by_cases h1 : x ≤ u
    · by_cases h2 : -u ≤ x
      · rw [min_eq_right h1, max_eq_right h2,
          min_eq_right (by linarith : (0 : ℝ) ≤ x + u),
          max_eq_right (by linarith : x - u ≤ 0)]
        simp
      · push_neg at h2
        rw [min_eq_right h1, max_eq_left (by linarith : x ≤ -u),
          min_eq_left (by linarith : x + u ≤ 0),
          max_eq_right (by linarith : x - u ≤ x + u)]
        ring
    · push_neg at h1
      rw [min_eq_left (by linarith : u ≤ x), max_eq_right (by linarith : -u ≤ u),
        min_eq_right (by linarith : (0 : ℝ) ≤ x + u),
        max_eq_left (by linarith : (0 : ℝ) ≤ x - u)]
  · by_cases h1 : x ≤ u
    · by_cases h2 : -u ≤ x
      · have hres : x - max (-u) (min u x) = 0 := by
          rw [min_eq_right h1, max_eq_right h2]
          simp
        rw [hres]
        constructor
        · intro _
          exact abs_le.mpr ⟨h2, h1⟩
        · intro _
          rfl
      · push_neg at h2
        have hres : x - max (-u) (min u x) = x + u := by
          rw [min_eq_right h1, max_eq_left (by linarith : x ≤ -u)]
          ring
        rw [hres]
        constructor
        · intro h
          exfalso
          linarith
        · intro h
          exfalso
          have h3 := abs_le.mp h
          linarith
    · push_neg at h1
      have hres : x - max (-u) (min u x) = x - u := by
        rw [min_eq_left (by linarith : u ≤ x), max_eq_right (by linarith : -u ≤ u)]
      rw [hres]
      constructor
      · intro h
        exfalso
        linarith
      · intro h
        exfalso
        have h3 := abs_le.mp h
        linarith
