import Mathlib

theorem Conjectures.CenterManuscripts.YarrowBrambleFell : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, ((W a).Δ ≠ 0 → ¬ ((W a).c₄ = 0 ∧ (W a).c₆ = 0)) ∧ ((W a).c₄ = 0 → (W a).Δ = - (W a).c₆ ^ 2 / 1728 ∧ (W a).Δ ≤ 0 ∧ ((W a).Δ = 0 ↔ (W a).c₆ = 0)) ∧ ((W a).c₆ = 0 → (W a).Δ = (W a).c₄ ^ 3 / 1728 ∧ (0 < (W a).Δ ↔ 0 < (W a).c₄) ∧ ((W a).Δ < 0 ↔ (W a).c₄ < 0) ∧ ((W a).Δ = 0 ↔ (W a).c₄ = 0)) ∧ (0 < (W a).Δ → 0 < (W a).c₄ ∧ (W a).c₆ ^ 2 < (W a).c₄ ^ 3) ∧ ((W a).Δ < 0 → (W a).c₄ ^ 3 < (W a).c₆ ^ 2) ∧ ((W a).Δ = 0 → (W a).c₄ ^ 3 = (W a).c₆ ^ 2 ∧ ((W a).c₄ = 0 ↔ (W a).c₆ = 0)) ∧ ((W a).Δ ≠ 0 → ((W a).c₄ ^ 3 / (W a).Δ = 0 ↔ (W a).c₄ = 0) ∧ ((W a).c₄ ^ 3 / (W a).Δ = 1728 ↔ (W a).c₆ = 0))) := by
  intro W a
  have hb2 : (W a).b₂ = (a.1 ^ 2 + 4 * a.2.1) := rfl
  have hb4 : (W a).b₄ = (2 * a.2.2.2.1 + a.1 * a.2.2.1) := rfl
  have hb6 : (W a).b₆ = (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) := rfl
  have hb8 : (W a).b₈ = (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) := rfl
  have hc4 : (W a).c₄ = (a.1 ^ 2 + 4 * a.2.1) ^ 2 - 24 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) := by
    show (W a).b₂ ^ 2 - 24 * (W a).b₄ = (a.1 ^ 2 + 4 * a.2.1) ^ 2 - 24 * (2 * a.2.2.2.1 + a.1 * a.2.2.1)
    rw [hb2, hb4]
  have hc6 : (W a).c₆ = - (a.1 ^ 2 + 4 * a.2.1) ^ 3 + 36 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) - 216 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) := by
    show - (W a).b₂ ^ 3 + 36 * (W a).b₂ * (W a).b₄ - 216 * (W a).b₆ = - (a.1 ^ 2 + 4 * a.2.1) ^ 3 + 36 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) - 216 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2)
    rw [hb2, hb4, hb6]
  have hd : (W a).Δ = - (a.1 ^ 2 + 4 * a.2.1) ^ 2 * (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) - 8 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) ^ 3 - 27 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) ^ 2 + 9 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) := by
    show - (W a).b₂ ^ 2 * (W a).b₈ - 8 * (W a).b₄ ^ 3 - 27 * (W a).b₆ ^ 2 + 9 * (W a).b₂ * (W a).b₄ * (W a).b₆ = - (a.1 ^ 2 + 4 * a.2.1) ^ 2 * (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) - 8 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) ^ 3 - 27 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) ^ 2 + 9 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2)
    rw [hb2, hb4, hb6, hb8]
  have hrel : (W a).c₄ ^ 3 - (W a).c₆ ^ 2 = 1728 * (W a).Δ := by
    rw [hc4, hc6, hd]
    ring
  have hp4 : (W a).c₄ = 0 → (W a).c₄ ^ 3 = 0 := by
    intro h
    rw [h]
    norm_num
  have hp6 : (W a).c₆ = 0 → (W a).c₆ ^ 2 = 0 := by
    intro h
    rw [h]
    norm_num
  have h1 : ((W a).Δ ≠ 0 → ¬ ((W a).c₄ = 0 ∧ (W a).c₆ = 0)) := by
    intro hD hboth
    apply hD
    have e4 := hp4 hboth.1
    have e6 := hp6 hboth.2
    linarith [hrel, e4, e6]
  have h2 : ((W a).c₄ = 0 → (W a).Δ = - (W a).c₆ ^ 2 / 1728 ∧ (W a).Δ ≤ 0 ∧ ((W a).Δ = 0 ↔ (W a).c₆ = 0)) := by
    intro h4
    have e4 := hp4 h4
    refine ⟨by linarith [hrel, e4], by nlinarith [hrel, e4, sq_nonneg (W a).c₆], ?_⟩
    constructor
    · intro hD
      have e6 : (W a).c₆ ^ 2 = 0 := by linarith [hrel, e4, hD]
      simpa using e6
    · intro h6
      have e6 := hp6 h6
      linarith [hrel, e4, e6]
  have h3 : ((W a).c₆ = 0 → (W a).Δ = (W a).c₄ ^ 3 / 1728 ∧ (0 < (W a).Δ ↔ 0 < (W a).c₄) ∧ ((W a).Δ < 0 ↔ (W a).c₄ < 0) ∧ ((W a).Δ = 0 ↔ (W a).c₄ = 0)) := by
    intro h6
    have e6 := hp6 h6
    refine ⟨by linarith [hrel, e6], ?_, ?_, ?_⟩
    · constructor
      · intro hD
        by_contra hc
        push_neg at hc
        nlinarith [hrel, e6, hD, hc, sq_nonneg (W a).c₄]
      · intro hc
        have e3 : 0 < (W a).c₄ ^ 3 := pow_pos hc 3
        linarith [hrel, e6, e3]
    · constructor
      · intro hD
        by_contra hc
        push_neg at hc
        have e3 : 0 ≤ (W a).c₄ ^ 3 := pow_nonneg hc 3
        linarith [hrel, e6, hD, e3]
      · intro hc
        have hsq : 0 < (W a).c₄ ^ 2 := pow_two_pos_of_ne_zero (ne_of_lt hc)
        have hcube : (W a).c₄ ^ 3 < 0 := by
          have heq : (W a).c₄ ^ 3 = (W a).c₄ * (W a).c₄ ^ 2 := by ring
          rw [heq]
          exact mul_neg_of_neg_of_pos hc hsq
        linarith [hrel, e6, hcube]
    · constructor
      · intro hD
        have e4 : (W a).c₄ ^ 3 = 0 := by linarith [hrel, e6, hD]
        simpa using e4
      · intro h4
        have e4 := hp4 h4
        linarith [hrel, e6, e4]
  have h4 : (0 < (W a).Δ → 0 < (W a).c₄ ∧ (W a).c₆ ^ 2 < (W a).c₄ ^ 3) := by
    intro hD
    refine ⟨?_, by linarith [hrel, hD]⟩
    by_contra hc
    push_neg at hc
    nlinarith [hrel, hD, hc, sq_nonneg (W a).c₄, sq_nonneg (W a).c₆]
  have h5 : ((W a).Δ < 0 → (W a).c₄ ^ 3 < (W a).c₆ ^ 2) := by
    intro hD
    linarith [hrel, hD]
  have h6 : ((W a).Δ = 0 → (W a).c₄ ^ 3 = (W a).c₆ ^ 2 ∧ ((W a).c₄ = 0 ↔ (W a).c₆ = 0)) := by
    intro hD
    refine ⟨by linarith [hrel, hD], ?_⟩
    constructor
    · intro h4
      have e4 := hp4 h4
      have e6 : (W a).c₆ ^ 2 = 0 := by linarith [hrel, hD, e4]
      simpa using e6
    · intro h6
      have e6 := hp6 h6
      have e4 : (W a).c₄ ^ 3 = 0 := by linarith [hrel, hD, e6]
      simpa using e4
  have h7 : ((W a).Δ ≠ 0 → ((W a).c₄ ^ 3 / (W a).Δ = 0 ↔ (W a).c₄ = 0) ∧ ((W a).c₄ ^ 3 / (W a).Δ = 1728 ↔ (W a).c₆ = 0)) := by
    intro hD
    constructor
    · constructor
      · intro h
        have e4 : (W a).c₄ ^ 3 = 0 := (div_eq_zero_iff.mp h).resolve_right hD
        simpa using e4
      · intro h4
        have e4 := hp4 h4
        rw [e4]
        norm_num
    · constructor
      · intro h
        have e3 : (W a).c₄ ^ 3 = 1728 * (W a).Δ := (div_eq_iff hD).mp h
        have e6 : (W a).c₆ ^ 2 = 0 := by linarith [hrel, e3]
        simpa using e6
      · intro h6
        have e6 := hp6 h6
        rw [div_eq_iff hD]
        linarith [hrel, e6]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
