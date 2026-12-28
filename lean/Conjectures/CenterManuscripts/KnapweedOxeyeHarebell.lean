import Mathlib

theorem Conjectures.CenterManuscripts.KnapweedOxeyeHarebell : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, ((∃ r : ℚ, 4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 ∧ 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 0) ↔ (W a).Δ = 0) ∧ ((W a).c₄ ≠ 0 → (W a).c₄ ^ 2 * (12 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + 2 * (W a).b₄) = - 144 * (W a).Δ ∧ (W a).c₄ ^ 3 * (4 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 3 + (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₄ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + (W a).b₆) = 4 * (W a).c₆ * (W a).Δ) ∧ ((W a).Δ = 0 ∧ (W a).c₄ ≠ 0 → 4 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 3 + (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₄ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + (W a).b₆ = 0 ∧ 12 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + 2 * (W a).b₄ = 0 ∧ ∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = (t - ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄)) ^ 2 * (4 * t + (W a).b₂ + 8 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄))) ∧ ((W a).Δ = 0 ∧ (W a).c₄ = 0 → (W a).c₆ = 0 ∧ 4 * (- (W a).b₂ / 12) ^ 3 + (W a).b₂ * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 12) + (W a).b₆ = 0 ∧ 12 * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 12) + 2 * (W a).b₄ = 0 ∧ ∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = (t - (- (W a).b₂ / 12)) ^ 2 * (4 * t + (W a).b₂ + 8 * (- (W a).b₂ / 12))) ∧ (∀ r : ℚ, 4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 → 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 0 → (W a).Δ = 0 ∧ ((W a).c₄ = 0 → r = (- (W a).b₂ / 12)) ∧ ((W a).c₄ ≠ 0 → r = ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄))) ∧ ((W a).Δ ≠ 0 → ∀ r : ℚ, 4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 → 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ ≠ 0)) := by
  intro W a
  have hb2 : (W a).b₂ = (a.1 ^ 2 + 4 * a.2.1) := rfl
  have hb4 : (W a).b₄ = (2 * a.2.2.2.1 + a.1 * a.2.2.1) := rfl
  have hb6 : (W a).b₆ = (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) := rfl
  have hb8 : (W a).b₈ = (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) := rfl
  have hc4 : (W a).c₄ = (W a).b₂ ^ 2 - 24 * (W a).b₄ := rfl
  have hc6 : (W a).c₆ = - (W a).b₂ ^ 3 + 36 * (W a).b₂ * (W a).b₄ - 216 * (W a).b₆ := rfl
  have hd : (W a).Δ = - (W a).b₂ ^ 2 * (W a).b₈ - 8 * (W a).b₄ ^ 3 - 27 * (W a).b₆ ^ 2 + 9 * (W a).b₂ * (W a).b₄ * (W a).b₆ := rfl
  have h8 : 4 * (W a).b₈ = (W a).b₂ * (W a).b₆ - (W a).b₄ ^ 2 := by
    rw [hb2, hb4, hb6, hb8]
    ring
  have hdisc : 4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 16 * (W a).Δ := by
    rw [hd]
    linear_combination 4 * (W a).b₂ ^ 2 * h8
  have hDeltaC : (W a).c₄ ^ 3 - (W a).c₆ ^ 2 = 1728 * (W a).Δ := by
    rw [hc4, hc6, hd]
    linear_combination 432 * (W a).b₂ ^ 2 * h8
  have h2 : ((W a).c₄ ≠ 0 → (W a).c₄ ^ 2 * (12 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + 2 * (W a).b₄) = - 144 * (W a).Δ ∧ (W a).c₄ ^ 3 * (4 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 3 + (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₄ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + (W a).b₆) = 4 * (W a).c₆ * (W a).Δ) := by
    intro hc4ne
    constructor
    · have hmul : (W a).c₄ ^ 2 * (12 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + 2 * (W a).b₄) = 12 * (18 * (W a).b₆ - (W a).b₂ * (W a).b₄) ^ 2 + 2 * (W a).b₂ * (18 * (W a).b₆ - (W a).b₂ * (W a).b₄) * (W a).c₄ + 2 * (W a).b₄ * (W a).c₄ ^ 2 := by
        field_simp [hc4ne] <;> ring
      rw [hmul, hc4, hd]
      linear_combination - 36 * (W a).b₂ ^ 2 * h8
    · have hmul : (W a).c₄ ^ 3 * (4 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 3 + (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₄ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + (W a).b₆) = 4 * (18 * (W a).b₆ - (W a).b₂ * (W a).b₄) ^ 3 + (W a).b₂ * (18 * (W a).b₆ - (W a).b₂ * (W a).b₄) ^ 2 * (W a).c₄ + 2 * (W a).b₄ * (18 * (W a).b₆ - (W a).b₂ * (W a).b₄) * (W a).c₄ ^ 2 + (W a).b₆ * (W a).c₄ ^ 3 := by
        field_simp [hc4ne] <;> ring
      rw [hmul, hc4, hc6, hd]
      linear_combination (- (W a).b₂ ^ 2 * ((W a).b₂ ^ 3 - 36 * (W a).b₂ * (W a).b₄ + 216 * (W a).b₆)) * h8
  have h3 : ((W a).Δ = 0 ∧ (W a).c₄ ≠ 0 → 4 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 3 + (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₄ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + (W a).b₆ = 0 ∧ 12 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + 2 * (W a).b₄ = 0 ∧ ∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = (t - ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄)) ^ 2 * (4 * t + (W a).b₂ + 8 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄))) := by
    intro hboth
    have hid := h2 hboth.2
    have hFp0 : 12 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + 2 * (W a).b₄ = 0 := by
      have hprod : (W a).c₄ ^ 2 * (12 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + 2 * (W a).b₄) = 0 := by
        rw [hid.1, hboth.1]
        ring
      rcases mul_eq_zero.mp hprod with hpow | hval
      · exfalso
        exact pow_ne_zero 2 hboth.2 hpow
      · exact hval
    have hF0 : 4 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 3 + (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₄ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + (W a).b₆ = 0 := by
      have hprod : (W a).c₄ ^ 3 * (4 * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 3 + (W a).b₂ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) ^ 2 + 2 * (W a).b₄ * ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄) + (W a).b₆) = 0 := by
        rw [hid.2, hboth.1]
        ring
      rcases mul_eq_zero.mp hprod with hpow | hval
      · exfalso
        exact pow_ne_zero 3 hboth.2 hpow
      · exact hval
    exact ⟨hF0, hFp0, fun t => by linear_combination hF0 + (t - ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄)) * hFp0⟩
  have he1 : 4 * (- (W a).b₂ / 12) ^ 3 + (W a).b₂ * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 12) + (W a).b₆ = - (W a).c₆ / 216 := by
    rw [hc6]
    ring
  have he2 : 12 * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 12) + 2 * (W a).b₄ = - (W a).c₄ / 12 := by
    rw [hc4]
    ring
  have h4 : ((W a).Δ = 0 ∧ (W a).c₄ = 0 → (W a).c₆ = 0 ∧ 4 * (- (W a).b₂ / 12) ^ 3 + (W a).b₂ * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 12) + (W a).b₆ = 0 ∧ 12 * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 12) + 2 * (W a).b₄ = 0 ∧ ∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = (t - (- (W a).b₂ / 12)) ^ 2 * (4 * t + (W a).b₂ + 8 * (- (W a).b₂ / 12))) := by
    intro hboth
    have hc6eq : (W a).c₆ = 0 := by
      have hsq : (W a).c₆ ^ 2 = 0 := by
        rw [hboth.2, hboth.1] at hDeltaC
        linarith
      rw [pow_two] at hsq
      exact mul_self_eq_zero.mp hsq
    have hF1 : 4 * (- (W a).b₂ / 12) ^ 3 + (W a).b₂ * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 12) + (W a).b₆ = 0 := by
      rw [he1, hc6eq]
      norm_num
    have hFp1 : 12 * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 12) + 2 * (W a).b₄ = 0 := by
      rw [he2, hboth.2]
      norm_num
    exact ⟨hc6eq, hF1, hFp1, fun t => by linear_combination hF1 + (t - (- (W a).b₂ / 12)) * hFp1⟩
  have h5 : (∀ r : ℚ, 4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 → 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 0 → (W a).Δ = 0 ∧ ((W a).c₄ = 0 → r = (- (W a).b₂ / 12)) ∧ ((W a).c₄ ≠ 0 → r = ((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄))) := by
    intro r hF hFp
    have hdisc0 : 4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 0 := by
      linear_combination (- 4 * (W a).b₂ ^ 3 + 144 * (W a).b₂ * (W a).b₄ + 432 * (W a).b₂ * r ^ 2 + 864 * (W a).b₄ * r - 432 * (W a).b₆ + 1728 * r ^ 3) * hF + (- 2 * ((W a).b₂ * r + (W a).b₄ + 6 * r ^ 2) * (- (W a).b₂ ^ 2 + 8 * (W a).b₂ * r + 32 * (W a).b₄ + 48 * r ^ 2)) * hFp
    have hDelta0 : (W a).Δ = 0 := by linarith
    refine ⟨hDelta0, ?_, ?_⟩
    · intro hc4eq
      have hsqid : 12 * (r + (W a).b₂ / 12) ^ 2 = (12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄) + (W a).c₄ / 12 := by
        rw [hc4]
        ring
      rw [hFp, hc4eq] at hsqid
      have hsq : (r + (W a).b₂ / 12) ^ 2 = 0 := by linarith
      rw [pow_two] at hsq
      have hsum : r + (W a).b₂ / 12 = 0 := mul_self_eq_zero.mp hsq
      linarith
    · intro hc4ne
      have hkey : (W a).c₄ * r = 18 * (W a).b₆ - (W a).b₂ * (W a).b₄ := by
        rw [hc4]
        linear_combination - 18 * hF + (6 * r + (W a).b₂ / 2) * hFp
      rw [eq_div_iff hc4ne]
      linear_combination hkey
  have h1 : ((∃ r : ℚ, 4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 ∧ 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 0) ↔ (W a).Δ = 0) := by
    constructor
    · intro hex
      obtain ⟨r, hF, hFp⟩ := hex
      exact (h5 r hF hFp).1
    · intro hDelta0
      by_cases hc4eq : (W a).c₄ = 0
      · have hres := h4 ⟨hDelta0, hc4eq⟩
        exact ⟨(- (W a).b₂ / 12), hres.2.1, hres.2.2.1⟩
      · have hres := h3 ⟨hDelta0, hc4eq⟩
        exact ⟨((18 * (W a).b₆ - (W a).b₂ * (W a).b₄) / (W a).c₄), hres.1, hres.2.1⟩
  have h6 : ((W a).Δ ≠ 0 → ∀ r : ℚ, 4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 → 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ ≠ 0) := by
    intro hDeltaNe r hF hFp
    exact hDeltaNe (h5 r hF hFp).1
  exact ⟨h1, h2, h3, h4, h5, h6⟩
