import Mathlib

theorem Conjectures.CenterManuscripts.ZephyrCinderMoss : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x r : ℚ), (4 * (x - (W a).b₂ / 12) ^ 3 + (W a).b₂ * (x - (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (x - (W a).b₂ / 12) + (W a).b₆ = 4 * x ^ 3 - (W a).c₄ / 12 * x - (W a).c₆ / 216) ∧ (4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 16 * (W a).Δ ∧ (4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 0 ↔ (W a).Δ = 0) ∧ (0 < 4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ ↔ 0 < (W a).Δ) ∧ (4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ < 0 ↔ (W a).Δ < 0)) ∧ ((4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 ∧ 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 0) → (∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = (t - r) ^ 2 * (4 * t + (W a).b₂ + 8 * r)) ∧ (W a).Δ = 0) ∧ (((W a).c₄ = 0 ∧ (W a).c₆ = 0) ↔ (4 * (- (W a).b₂ / 12) ^ 3 + (W a).b₂ * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 12) + (W a).b₆ = 0 ∧ 12 * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 12) + 2 * (W a).b₄ = 0)) ∧ (4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 ↔ ∃ y : ℚ, (W a).toAffine.Equation r y ∧ 2 * y + a.1 * r + a.2.2.1 = 0)) := by
  intro W a x r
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
  have h1 : (4 * (x - (W a).b₂ / 12) ^ 3 + (W a).b₂ * (x - (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (x - (W a).b₂ / 12) + (W a).b₆ = 4 * x ^ 3 - (W a).c₄ / 12 * x - (W a).c₆ / 216) := by
    rw [hc4, hc6]
    ring
  have hdisc : 4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 16 * (W a).Δ := by
    rw [hd]
    linear_combination 4 * (W a).b₂ ^ 2 * h8
  have h2 : (4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 16 * (W a).Δ ∧ (4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 0 ↔ (W a).Δ = 0) ∧ (0 < 4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ ↔ 0 < (W a).Δ) ∧ (4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ < 0 ↔ (W a).Δ < 0)) := by
    refine ⟨hdisc, ?_, ?_, ?_⟩
    · rw [hdisc]
      constructor <;> intro h <;> linarith
    · rw [hdisc]
      constructor <;> intro h <;> linarith
    · rw [hdisc]
      constructor <;> intro h <;> linarith
  have h3 : ((4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 ∧ 12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 0) → (∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = (t - r) ^ 2 * (4 * t + (W a).b₂ + 8 * r)) ∧ (W a).Δ = 0) := by
    intro hboth
    refine ⟨fun t => by linear_combination hboth.1 + (t - r) * hboth.2, ?_⟩
    have hdisc0 : 4 * (W a).b₂ ^ 2 * (W a).b₄ ^ 2 - 128 * (W a).b₄ ^ 3 - 4 * (W a).b₂ ^ 3 * (W a).b₆ - 432 * (W a).b₆ ^ 2 + 144 * (W a).b₂ * (W a).b₄ * (W a).b₆ = 0 := by
      linear_combination (- 4 * (W a).b₂ ^ 3 + 144 * (W a).b₂ * (W a).b₄ + 432 * (W a).b₂ * r ^ 2 + 864 * (W a).b₄ * r - 432 * (W a).b₆ + 1728 * r ^ 3) * hboth.1 + (- 2 * ((W a).b₂ * r + (W a).b₄ + 6 * r ^ 2) * (- (W a).b₂ ^ 2 + 8 * (W a).b₂ * r + 32 * (W a).b₄ + 48 * r ^ 2)) * hboth.2
    linarith [hdisc, hdisc0]
  have he1 : 4 * (- (W a).b₂ / 12) ^ 3 + (W a).b₂ * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 12) + (W a).b₆ = - (W a).c₆ / 216 := by
    rw [hc6]
    ring
  have he2 : 12 * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 12) + 2 * (W a).b₄ = - (W a).c₄ / 12 := by
    rw [hc4]
    ring
  have h4 : (((W a).c₄ = 0 ∧ (W a).c₆ = 0) ↔ (4 * (- (W a).b₂ / 12) ^ 3 + (W a).b₂ * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 12) + (W a).b₆ = 0 ∧ 12 * (- (W a).b₂ / 12) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 12) + 2 * (W a).b₄ = 0)) := by
    constructor
    · intro hboth
      refine ⟨by rw [he1, hboth.2]; norm_num, by rw [he2, hboth.1]; norm_num⟩
    · intro hboth
      rw [he1] at hboth
      rw [he2] at hboth
      constructor <;> linarith [hboth.1, hboth.2]
  have h5 : (4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 ↔ ∃ y : ℚ, (W a).toAffine.Equation r y ∧ 2 * y + a.1 * r + a.2.2.1 = 0) := by
    constructor
    · intro hr
      rw [hb2, hb4, hb6] at hr
      refine ⟨(- (a.1 * r + a.2.2.1) / 2), ?_, by ring⟩
      rw [WeierstrassCurve.Affine.equation_iff]
      show (- (a.1 * r + a.2.2.1) / 2) ^ 2 + a.1 * r * (- (a.1 * r + a.2.2.1) / 2) + a.2.2.1 * (- (a.1 * r + a.2.2.1) / 2) = r ^ 3 + a.2.1 * r ^ 2 + a.2.2.2.1 * r + a.2.2.2.2
      linear_combination - hr / 4
    · intro hex
      obtain ⟨y, hy, ht⟩ := hex
      rw [WeierstrassCurve.Affine.equation_iff] at hy
      have hye : y ^ 2 + a.1 * r * y + a.2.2.1 * y = r ^ 3 + a.2.1 * r ^ 2 + a.2.2.2.1 * r + a.2.2.2.2 := hy
      rw [hb2, hb4, hb6]
      linear_combination (2 * y + a.1 * r + a.2.2.1) * ht - 4 * hye
  exact ⟨h1, h2, h3, h4, h5⟩
