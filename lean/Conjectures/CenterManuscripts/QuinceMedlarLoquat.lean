import Mathlib

theorem Conjectures.CenterManuscripts.QuinceMedlarLoquat : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); let P := fun (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x : ℚ) => (3 * x ^ 4 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 3 + 3 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x ^ 2 + 3 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) * x + (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2)); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y m : ℚ), (W a).toAffine.Equation x y → (2 * y + a.1 * x + a.2.2.1) ≠ 0 → (2 * y + a.1 * x + a.2.2.1) * m = (3 * x ^ 2 + 2 * a.2.1 * x + a.2.2.2.1 - a.1 * y) → (P a x = 3 * x ^ 4 + (W a).b₂ * x ^ 3 + 3 * (W a).b₄ * x ^ 2 + 3 * (W a).b₆ * x + (W a).b₈ ∧ ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x) * (2 * y + a.1 * x + a.2.2.1) ^ 2 = - P a x ∧ ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) = x ↔ P a x = 0) ∧ (((m ^ 2 + a.1 * m - a.2.1 - 2 * x) = x ∧ (- (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1) = - y - a.1 * x - a.2.2.1) ↔ P a x = 0) ∧ (((m ^ 2 + a.1 * m - a.2.1 - 2 * x) = x ∧ y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x) = y) ↔ P a x = 0) ∧ (∀ m2 : ℚ, (2 * y + a.1 * x + a.2.2.1) * m2 = (3 * x ^ 2 + 2 * a.2.1 * x + a.2.2.2.1 - a.1 * y) → m2 = m) ∧ (∀ m2 : ℚ, (- (2 * y + a.1 * x + a.2.2.1)) * m2 = (3 * x ^ 2 + 2 * a.2.1 * x + a.2.2.2.1 - a.1 * (- y - a.1 * x - a.2.2.1)) → m2 = - m - a.1 ∧ (m2 ^ 2 + a.1 * m2 - a.2.1 - 2 * x) = (m ^ 2 + a.1 * m - a.2.1 - 2 * x) ∧ (- ((- y - a.1 * x - a.2.2.1) + m2 * ((m2 ^ 2 + a.1 * m2 - a.2.1 - 2 * x) - x)) - a.1 * (m2 ^ 2 + a.1 * m2 - a.2.1 - 2 * x) - a.2.2.1) = - (- (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1))) := by
  intro W P a x y m heq hD hm
  have heq2 : y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := by
    have h := heq
    rw [WeierstrassCurve.Affine.equation_iff] at h
    exact h
  have hR : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0 := by
    linear_combination heq2
  have hP : P a x = (3 * x ^ 4 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 3 + 3 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x ^ 2 + 3 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) * x + (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2)) := rfl
  have hkey : ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x) * (2 * y + a.1 * x + a.2.2.1) ^ 2 = - P a x := by
    show ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x) * (2 * y + a.1 * x + a.2.2.1) ^ 2 = - (3 * x ^ 4 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 3 + 3 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x ^ 2 + 3 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) * x + (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2))
    linear_combination ((2 * y + a.1 * x + a.2.2.1) * m + (3 * x ^ 2 + 2 * a.2.1 * x + a.2.2.2.1 - a.1 * y) + a.1 * (2 * y + a.1 * x + a.2.2.1)) * hm - (a.1 ^ 2 + 4 * a.2.1 + 12 * x) * hR
  have hXiff : (m ^ 2 + a.1 * m - a.2.1 - 2 * x) = x ↔ P a x = 0 := by
    constructor
    · intro hX
      rw [hX] at hkey
      simp at hkey
      exact hkey
    · intro hP0
      rw [hP0] at hkey
      simp at hkey
      rcases hkey with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hD
  have hY : (m ^ 2 + a.1 * m - a.2.1 - 2 * x) = x → (- (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1) = - y - a.1 * x - a.2.2.1 := by
    intro hX
    rw [hX]
    ring
  have hT : (m ^ 2 + a.1 * m - a.2.1 - 2 * x) = x → y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x) = y := by
    intro hX
    rw [hX]
    ring
  refine ⟨rfl, hkey, hXiff, ⟨fun h => hXiff.mp h.1, fun h => ⟨hXiff.mpr h, hY (hXiff.mpr h)⟩⟩,
    ⟨fun h => hXiff.mp h.1, fun h => ⟨hXiff.mpr h, hT (hXiff.mpr h)⟩⟩, ?_, ?_⟩
  · intro m2 hm2
    have h : (2 * y + a.1 * x + a.2.2.1) * m2 = (2 * y + a.1 * x + a.2.2.1) * m := by rw [hm2, hm]
    exact mul_left_cancel₀ hD h
  · intro m2 hm2
    have hcheck : (- (2 * y + a.1 * x + a.2.2.1)) * (- m - a.1) = (3 * x ^ 2 + 2 * a.2.1 * x + a.2.2.2.1 - a.1 * (- y - a.1 * x - a.2.2.1)) := by
      linear_combination hm
    have hm2eq : m2 = - m - a.1 := by
      have h : (- (2 * y + a.1 * x + a.2.2.1)) * m2 = (- (2 * y + a.1 * x + a.2.2.1)) * (- m - a.1) := by rw [hm2, hcheck]
      exact mul_left_cancel₀ (neg_ne_zero.mpr hD) h
    refine ⟨hm2eq, ?_, ?_⟩
    · rw [hm2eq]
      ring
    · rw [hm2eq]
      ring
