import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsPtPosWitness : (let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j:ℚ)*r^2; y^2=x^3-(d:ℚ)^2*x); ∀ d j : ℕ, pt d j → ∃ r y : ℚ, 0 < r ∧ 0 < y ∧ (let x := (j:ℚ)*r^2; y^2=x^3-(d:ℚ)^2*x)) := by
  rintro pt d j ⟨r,y,h,e⟩
  have p : r ≠ 0 := by rintro rfl; simp [h] at e
  exact ⟨|r|,|y|,abs_pos.mpr p,abs_pos.mpr h,by simpa only [sq_abs] using e⟩
