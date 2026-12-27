import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsPtTriangle : (let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x); ∀ d j : ℕ, d ≠ 0 → pt d j → ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (d : ℚ)) := by
  show ∀ d j : ℕ, d ≠ 0 → (∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x)) →
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (d : ℚ)
  intro d j hd h
  obtain ⟨r, y, hy, heq⟩ := h
  set x : ℚ := (j : ℚ) * r ^ 2 with hxdef
  have heq' : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x := heq
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0] at heq'
    simp at heq'
    exact hy heq'
  have hdpos : (0 : ℚ) < (d : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero hd
  have hxpos : 0 < x := by
    rw [hxdef]
    have hjq : (j : ℚ) ≠ 0 := by
      intro hj0
      apply hx
      rw [hxdef, hj0]
      simp
    have hr : r ≠ 0 := by
      intro hr0
      apply hx
      rw [hxdef, hr0]
      simp
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun hj => hjq (by simp [hj]))) (sq_pos_of_ne_zero hr)
  have hfact : y ^ 2 = x * (x ^ 2 - (d : ℚ) ^ 2) := by
    rw [heq']
    ring
  have hdiff : 0 < x ^ 2 - (d : ℚ) ^ 2 := by
    have hpos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    rw [hfact] at hpos
    exact (mul_pos_iff_of_pos_left hxpos).mp hpos
  have hyabs : (0 : ℚ) < |y| := abs_pos.mpr hy
  have hyabs2 : |y| ^ 2 = y ^ 2 := sq_abs y
  refine ⟨2 * (d : ℚ) * x / |y|, (x ^ 2 - (d : ℚ) ^ 2) / |y|, (x ^ 2 + (d : ℚ) ^ 2) / |y|, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (mul_pos (mul_pos (by norm_num) hdpos) hxpos) hyabs
  · exact div_pos hdiff hyabs
  · exact div_pos (add_pos (pow_pos hxpos 2) (pow_pos hdpos 2)) hyabs
  · rw [div_pow, div_pow, div_pow, hyabs2, ← add_div]
    congr 1
    ring
  · calc (2 * (d : ℚ) * x / |y|) * ((x ^ 2 - (d : ℚ) ^ 2) / |y|)
        = (2 * (d : ℚ) * (x * (x ^ 2 - (d : ℚ) ^ 2))) / |y| ^ 2 := by ring
      _ = (2 * (d : ℚ) * y ^ 2) / y ^ 2 := by rw [hyabs2, ← hfact]
      _ = 2 * (d : ℚ) := by
          rw [mul_div_assoc, div_self (pow_ne_zero 2 hy), mul_one]
