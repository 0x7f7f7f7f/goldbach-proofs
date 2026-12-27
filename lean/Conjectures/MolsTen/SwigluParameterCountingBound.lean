import Mathlib

theorem Conjectures.MolsTen.SwigluParameterCountingBound : ∀ (d h : ℕ), 0 < d → 0 < h → 3 * (d * h) = d * h + d * h + d * h ∧ d * h ≤ 3 * (d * h) ∧ h ≤ 3 * (d * h) ∧ (h = 4 * d → 3 * (d * h) = 12 * (d * d)) := by
  intro d h hd hh
  have h1 : h ≤ d * h := Nat.le_mul_of_pos_left h hd
  refine ⟨by ring, by omega, by omega, fun he => by
    rw [he]
    ring⟩
