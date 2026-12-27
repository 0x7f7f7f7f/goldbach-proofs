import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsPtJSquareScale : (let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x); ∀ d j t : ℕ, t ≠ 0 → (pt d (t ^ 2 * j) ↔ pt d j)) := by
  intro pt d j t h
  have a : (t:ℚ) ≠ 0 := by exact_mod_cast h
  constructor
  · rintro ⟨r,y,p,e⟩
    refine ⟨r*t,y,p,?_⟩
    push_cast at e
    dsimp at e ⊢
    linear_combination e
  · rintro ⟨r,y,p,e⟩
    refine ⟨r/t,y,p,?_⟩
    push_cast
    dsimp at e ⊢
    rw [show (t:ℚ)^2*j*(r/t)^2 = j*r^2 by field_simp]
    exact e
