import Mathlib

theorem Conjectures.CenterManuscripts.AngelicaGroundselRagwort : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ b c x y : ℚ, (W (1 - c, - b, - b, 0, 0)).toAffine.Equation x y → ((W (1 - c, - b, - b, 0, 0)).toAffine.Equation 0 0 ∧ (W (1 - c, - b, - b, 0, 0)).toAffine.Equation 0 b ∧ (W (1 - c, - b, - b, 0, 0)).toAffine.Equation b 0 ∧ (W (1 - c, - b, - b, 0, 0)).toAffine.Equation b (c * b) ∧ (W (1 - c, - b, - b, 0, 0)).toAffine.Equation c (c ^ 2) ∧ (W (1 - c, - b, - b, 0, 0)).toAffine.Equation c (b - c) ∧ (W (1 - c, - b, - b, 0, 0)).b₂ = (1 - c) ^ 2 - 4 * b ∧ (W (1 - c, - b, - b, 0, 0)).b₄ = b * (c - 1) ∧ (W (1 - c, - b, - b, 0, 0)).b₆ = b ^ 2 ∧ (W (1 - c, - b, - b, 0, 0)).b₈ = - (b ^ 3) ∧ (W (1 - c, - b, - b, 0, 0)).c₄ = (1 - c) ^ 4 + 16 * b ^ 2 - 8 * b * c ^ 2 - 8 * b * c + 16 * b ∧ (W (1 - c, - b, - b, 0, 0)).c₆ = 64 * b ^ 3 - 48 * b ^ 2 * c ^ 2 - 48 * b ^ 2 * c - 120 * b ^ 2 + 12 * b * c ^ 4 - 12 * b * c ^ 3 - 36 * b * c ^ 2 + 60 * b * c - 24 * b - c ^ 6 + 6 * c ^ 5 - 15 * c ^ 4 + 20 * c ^ 3 - 15 * c ^ 2 + 6 * c - 1 ∧ (W (1 - c, - b, - b, 0, 0)).Δ = b ^ 3 * (16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b + c ^ 4 - 3 * c ^ 3 + 3 * c ^ 2 - c) ∧ ((W (1 - c, - b, - b, 0, 0)).Δ ≠ 0 ↔ (b ≠ 0 ∧ 16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b + c ^ 4 - 3 * c ^ 3 + 3 * c ^ 2 - c ≠ 0)) ∧ (x = 0 → (y = 0 ∨ y = b)) ∧ (y = 0 → (x = 0 ∨ x = b)) ∧ (∀ t : ℚ, (c * t) ^ 2 + (1 - c) * t * (c * t) - b * (c * t) - (t ^ 3 - b * t ^ 2) = - (t * (t - b) * (t - c))) ∧ (∀ t : ℚ, t * (t - b) * (t - c) = 0 → (W (1 - c, - b, - b, 0, 0)).toAffine.Equation t (c * t)) ∧ (c * b = - (1 - c) * b + b ∧ b - c = - (c ^ 2) - (1 - c) * c + b))) := by
  intro W b c x y hM
  have h00 : (W (1 - c, - b, - b, 0, 0)).toAffine.Equation (0) (0) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0) ^ 2 + (1 - c) * (0) * (0) + (- b) * (0) = (0) ^ 3 + (- b) * (0) ^ 2 + 0 * (0) + 0
    ring
  have h0b : (W (1 - c, - b, - b, 0, 0)).toAffine.Equation (0) (b) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (b) ^ 2 + (1 - c) * (0) * (b) + (- b) * (b) = (0) ^ 3 + (- b) * (0) ^ 2 + 0 * (0) + 0
    ring
  have hb0 : (W (1 - c, - b, - b, 0, 0)).toAffine.Equation (b) (0) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0) ^ 2 + (1 - c) * (b) * (0) + (- b) * (0) = (b) ^ 3 + (- b) * (b) ^ 2 + 0 * (b) + 0
    ring
  have hbcb : (W (1 - c, - b, - b, 0, 0)).toAffine.Equation (b) (c * b) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (c * b) ^ 2 + (1 - c) * (b) * (c * b) + (- b) * (c * b) = (b) ^ 3 + (- b) * (b) ^ 2 + 0 * (b) + 0
    ring
  have hcc : (W (1 - c, - b, - b, 0, 0)).toAffine.Equation (c) (c ^ 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (c ^ 2) ^ 2 + (1 - c) * (c) * (c ^ 2) + (- b) * (c ^ 2) = (c) ^ 3 + (- b) * (c) ^ 2 + 0 * (c) + 0
    ring
  have hcbc : (W (1 - c, - b, - b, 0, 0)).toAffine.Equation (c) (b - c) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (b - c) ^ 2 + (1 - c) * (c) * (b - c) + (- b) * (b - c) = (c) ^ 3 + (- b) * (c) ^ 2 + 0 * (c) + 0
    ring
  have hB2 : (W (1 - c, - b, - b, 0, 0)).b₂ = (1 - c) ^ 2 - 4 * b := by
    show (1 - c) ^ 2 + 4 * (- b) = (1 - c) ^ 2 - 4 * b
    ring
  have hB4 : (W (1 - c, - b, - b, 0, 0)).b₄ = b * (c - 1) := by
    show 2 * 0 + (1 - c) * (- b) = b * (c - 1)
    ring
  have hB6 : (W (1 - c, - b, - b, 0, 0)).b₆ = b ^ 2 := by
    show (- b) ^ 2 + 4 * 0 = b ^ 2
    ring
  have hB8 : (W (1 - c, - b, - b, 0, 0)).b₈ = - (b ^ 3) := by
    show (1 - c) ^ 2 * 0 + 4 * (- b) * 0 - (1 - c) * (- b) * 0 + (- b) * (- b) ^ 2 - 0 ^ 2 = - (b ^ 3)
    ring
  have hC4 : (W (1 - c, - b, - b, 0, 0)).c₄ = (1 - c) ^ 4 + 16 * b ^ 2 - 8 * b * c ^ 2 - 8 * b * c + 16 * b := by
    show ((1 - c) ^ 2 + 4 * (- b)) ^ 2 - 24 * (2 * 0 + (1 - c) * (- b)) = (1 - c) ^ 4 + 16 * b ^ 2 - 8 * b * c ^ 2 - 8 * b * c + 16 * b
    ring
  have hC6 : (W (1 - c, - b, - b, 0, 0)).c₆ = 64 * b ^ 3 - 48 * b ^ 2 * c ^ 2 - 48 * b ^ 2 * c - 120 * b ^ 2 + 12 * b * c ^ 4 - 12 * b * c ^ 3 - 36 * b * c ^ 2 + 60 * b * c - 24 * b - c ^ 6 + 6 * c ^ 5 - 15 * c ^ 4 + 20 * c ^ 3 - 15 * c ^ 2 + 6 * c - 1 := by
    show - ((1 - c) ^ 2 + 4 * (- b)) ^ 3 + 36 * ((1 - c) ^ 2 + 4 * (- b)) * (2 * 0 + (1 - c) * (- b)) - 216 * ((- b) ^ 2 + 4 * 0) = 64 * b ^ 3 - 48 * b ^ 2 * c ^ 2 - 48 * b ^ 2 * c - 120 * b ^ 2 + 12 * b * c ^ 4 - 12 * b * c ^ 3 - 36 * b * c ^ 2 + 60 * b * c - 24 * b - c ^ 6 + 6 * c ^ 5 - 15 * c ^ 4 + 20 * c ^ 3 - 15 * c ^ 2 + 6 * c - 1
    ring
  have hDelta : (W (1 - c, - b, - b, 0, 0)).Δ = b ^ 3 * (16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b + c ^ 4 - 3 * c ^ 3 + 3 * c ^ 2 - c) := by
    show - ((1 - c) ^ 2 + 4 * (- b)) ^ 2 * ((1 - c) ^ 2 * 0 + 4 * (- b) * 0 - (1 - c) * (- b) * 0 + (- b) * (- b) ^ 2 - 0 ^ 2) - 8 * (2 * 0 + (1 - c) * (- b)) ^ 3 - 27 * ((- b) ^ 2 + 4 * 0) ^ 2 + 9 * ((1 - c) ^ 2 + 4 * (- b)) * (2 * 0 + (1 - c) * (- b)) * ((- b) ^ 2 + 4 * 0) = b ^ 3 * (16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b + c ^ 4 - 3 * c ^ 3 + 3 * c ^ 2 - c)
    ring
  have hDeltaIff : (W (1 - c, - b, - b, 0, 0)).Δ ≠ 0 ↔ (b ≠ 0 ∧ 16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b + c ^ 4 - 3 * c ^ 3 + 3 * c ^ 2 - c ≠ 0) := by
    rw [hDelta]
    constructor
    · intro h
      constructor
      · intro hb
        apply h
        rw [hb]
        ring
      · intro hs
        apply h
        rw [hs]
        ring
    · intro h
      exact mul_ne_zero (pow_ne_zero 3 h.1) h.2
  have hEq : y ^ 2 + (1 - c) * x * y + (- b) * y = x ^ 3 + (- b) * x ^ 2 + 0 * x + 0 := by
    have h2 := hM
    rw [WeierstrassCurve.Affine.equation_iff] at h2
    exact h2
  have hX0 : x = 0 → (y = 0 ∨ y = b) := by
    intro hx
    rw [hx] at hEq
    have h3 : y * (y - b) = 0 := by linear_combination hEq
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (sub_eq_zero.mp h4)
  have hY0 : y = 0 → (x = 0 ∨ x = b) := by
    intro hy
    rw [hy] at hEq
    have h3 : x ^ 2 * (x - b) = 0 := by linear_combination - hEq
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact Or.inl ((pow_eq_zero_iff (by norm_num)).mp h4)
    · exact Or.inr (sub_eq_zero.mp h4)
  have hLine : ∀ t : ℚ, (c * t) ^ 2 + (1 - c) * t * (c * t) - b * (c * t) - (t ^ 3 - b * t ^ 2) = - (t * (t - b) * (t - c)) := by
    intro t
    ring
  have hLinePt : ∀ t : ℚ, t * (t - b) * (t - c) = 0 → (W (1 - c, - b, - b, 0, 0)).toAffine.Equation t (c * t) := by
    intro t ht
    rw [WeierstrassCurve.Affine.equation_iff]
    show (c * t) ^ 2 + (1 - c) * t * (c * t) + (- b) * (c * t) = t ^ 3 + (- b) * t ^ 2 + 0 * t + 0
    linear_combination - ht
  have hNeg : c * b = - (1 - c) * b + b ∧ b - c = - (c ^ 2) - (1 - c) * c + b := by
    constructor <;> ring
  exact ⟨h00, h0b, hb0, hbcb, hcc, hcbc, hB2, hB4, hB6, hB8, hC4, hC6, hDelta, hDeltaIff, hX0, hY0, hLine, hLinePt, hNeg⟩
