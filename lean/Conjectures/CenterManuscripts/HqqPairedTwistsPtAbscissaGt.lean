import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsPtAbscissaGt : (let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x); ∀ d j : ℕ, pt d j → ∃ r y : ℚ, r ≠ 0 ∧ y ≠ 0 ∧ (d : ℚ) < (j : ℚ) * r ^ 2 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x)) := by
  show ∀ d j : ℕ, (∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x)) →
    ∃ r y : ℚ, r ≠ 0 ∧ y ≠ 0 ∧ (d : ℚ) < (j : ℚ) * r ^ 2 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x)
  intro d j h
  obtain ⟨r, y, hy, heq⟩ := h
  have heq' : y ^ 2 = ((j : ℚ) * r ^ 2) ^ 3 - (d : ℚ) ^ 2 * ((j : ℚ) * r ^ 2) := heq
  have hx : (j : ℚ) * r ^ 2 ≠ 0 := by
    intro hx0
    rw [hx0] at heq'
    simp at heq'
    exact hy heq'
  obtain ⟨hjq, hr2⟩ := mul_ne_zero_iff.mp hx
  have hr : r ≠ 0 := by
    intro hr0
    apply hr2
    simp [hr0]
  have hxpos : 0 < (j : ℚ) * r ^ 2 :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun hj => hjq (by simp [hj]))) (sq_pos_of_ne_zero hr)
  have hfact : 0 < ((j : ℚ) * r ^ 2) * (((j : ℚ) * r ^ 2) ^ 2 - (d : ℚ) ^ 2) := by
    have hpos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    rw [heq'] at hpos
    have hring : ((j : ℚ) * r ^ 2) ^ 3 - (d : ℚ) ^ 2 * ((j : ℚ) * r ^ 2) =
        ((j : ℚ) * r ^ 2) * (((j : ℚ) * r ^ 2) ^ 2 - (d : ℚ) ^ 2) := by ring
    rwa [hring] at hpos
  have hsq : (d : ℚ) ^ 2 < ((j : ℚ) * r ^ 2) ^ 2 := by
    have h := (mul_pos_iff_of_pos_left hxpos).mp hfact
    linarith
  have hgt : (d : ℚ) < (j : ℚ) * r ^ 2 := by
    by_contra hle
    push_neg at hle
    have hd : (0 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.zero_le d
    have hprod := mul_nonneg (sub_nonneg.mpr hle) (show (0 : ℚ) ≤ (d : ℚ) + (j : ℚ) * r ^ 2 by linarith)
    nlinarith [hprod, hsq]
  exact ⟨r, y, hr, hy, hgt, heq⟩
