import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.SafflowerMadderReseda : let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y U V : ℚ, 4 * b ^ 3 + 27 * (c + a ^ 2) ^ 2 ≠ 0 → x + a ≠ 0 → x ^ 2 + 2 * a * x = y ^ 3 + b * y + c → (W (0, 0, 0, b, c + a ^ 2)).toAffine.Equation U V → V ≠ 0 → ((W (0, 0, 0, b, c + a ^ 2)).toAffine.Equation y (x + a) ∧ (W (0, 0, 0, b, c + a ^ 2)).toAffine.Equation y (- (x + a)) ∧ (x + a) ^ 2 = y ^ 3 + b * y + c + a ^ 2 ∧ (- (x + a)) ^ 2 = y ^ 3 + b * y + c + a ^ 2 ∧ (- 2 * a - x) ^ 2 + 2 * a * (- 2 * a - x) = y ^ 3 + b * y + c ∧ - 2 * a - x + a = - (x + a) ∧ y ^ 3 + b * y + c + a ^ 2 ≠ 0 ∧ x ^ 2 + 2 * a * x = (x + a) ^ 2 - a ^ 2 ∧ V ^ 2 = U ^ 3 + b * U + c + a ^ 2 ∧ (W (0, 0, 0, b, c + a ^ 2)).toAffine.Equation U (- V) ∧ (V - a) ^ 2 + 2 * a * (V - a) = U ^ 3 + b * U + c ∧ (- V - a) ^ 2 + 2 * a * (- V - a) = U ^ 3 + b * U + c ∧ V - a + a = V ∧ - V - a + a = - V ∧ U ^ 3 + b * U + c + a ^ 2 ≠ 0 ∧ (V - a) ^ 2 + 2 * a * (V - a) = V ^ 2 - a ^ 2 ∧ (W (0, 0, 0, b, c + a ^ 2)).b₂ = 0 ∧ (W (0, 0, 0, b, c + a ^ 2)).b₄ = 2 * b ∧ (W (0, 0, 0, b, c + a ^ 2)).b₆ = 4 * (c + a ^ 2) ∧ (W (0, 0, 0, b, c + a ^ 2)).b₈ = - b ^ 2 ∧ (W (0, 0, 0, b, c + a ^ 2)).c₄ = - 48 * b ∧ (W (0, 0, 0, b, c + a ^ 2)).c₆ = - 864 * (c + a ^ 2) ∧ (W (0, 0, 0, b, c + a ^ 2)).Δ = - 16 * (4 * b ^ 3 + 27 * (c + a ^ 2) ^ 2) ∧ (W (0, 0, 0, b, c + a ^ 2)).Δ ≠ 0 ∧ (W (0, 0, 0, b, c + a ^ 2)).c₄ ^ 3 - (W (0, 0, 0, b, c + a ^ 2)).c₆ ^ 2 = 1728 * (W (0, 0, 0, b, c + a ^ 2)).Δ) := by
  intro W a b c x y U V hD hxa hsrc hUV hV
  have hUV2 : V ^ 2 = U ^ 3 + b * U + c + a ^ 2 := by
    have h : V ^ 2 + 0 * U * V + 0 * V = U ^ 3 + 0 * U ^ 2 + b * U + (c + a ^ 2) := by
      have h2 := hUV
      rw [WeierstrassCurve.Affine.equation_iff] at h2
      exact h2
    linear_combination h
  have hsq : (x + a) ^ 2 = y ^ 3 + b * y + c + a ^ 2 := by
    linear_combination hsrc
  have hsrcne : y ^ 3 + b * y + c + a ^ 2 ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hxa
  have hUne : U ^ 3 + b * U + c + a ^ 2 ≠ 0 := by
    rw [← hUV2]
    exact pow_ne_zero 2 hV
  have hb2 : (W (0, 0, 0, b, c + a ^ 2)).b₂ = 0 := by
    show (0 : ℚ) ^ 2 + 4 * 0 = 0
    ring
  have hb4 : (W (0, 0, 0, b, c + a ^ 2)).b₄ = 2 * b := by
    show 2 * b + 0 * 0 = 2 * b
    ring
  have hb6 : (W (0, 0, 0, b, c + a ^ 2)).b₆ = 4 * (c + a ^ 2) := by
    show (0 : ℚ) ^ 2 + 4 * (c + a ^ 2) = 4 * (c + a ^ 2)
    ring
  have hb8 : (W (0, 0, 0, b, c + a ^ 2)).b₈ = - b ^ 2 := by
    show (0 : ℚ) ^ 2 * (c + a ^ 2) + 4 * 0 * (c + a ^ 2) - 0 * 0 * b + 0 * (0 : ℚ) ^ 2 - b ^ 2 = - b ^ 2
    ring
  have hc4 : (W (0, 0, 0, b, c + a ^ 2)).c₄ = - 48 * b := by
    have h : (W (0, 0, 0, b, c + a ^ 2)).c₄ = (W (0, 0, 0, b, c + a ^ 2)).b₂ ^ 2 - 24 * (W (0, 0, 0, b, c + a ^ 2)).b₄ := rfl
    rw [h, hb2, hb4]
    ring
  have hc6 : (W (0, 0, 0, b, c + a ^ 2)).c₆ = - 864 * (c + a ^ 2) := by
    have h : (W (0, 0, 0, b, c + a ^ 2)).c₆ = - (W (0, 0, 0, b, c + a ^ 2)).b₂ ^ 3 + 36 * (W (0, 0, 0, b, c + a ^ 2)).b₂ * (W (0, 0, 0, b, c + a ^ 2)).b₄ - 216 * (W (0, 0, 0, b, c + a ^ 2)).b₆ := rfl
    rw [h, hb2, hb4, hb6]
    ring
  have hDelta : (W (0, 0, 0, b, c + a ^ 2)).Δ = - 16 * (4 * b ^ 3 + 27 * (c + a ^ 2) ^ 2) := by
    have h : (W (0, 0, 0, b, c + a ^ 2)).Δ = - (W (0, 0, 0, b, c + a ^ 2)).b₂ ^ 2 * (W (0, 0, 0, b, c + a ^ 2)).b₈ - 8 * (W (0, 0, 0, b, c + a ^ 2)).b₄ ^ 3 - 27 * (W (0, 0, 0, b, c + a ^ 2)).b₆ ^ 2 + 9 * (W (0, 0, 0, b, c + a ^ 2)).b₂ * (W (0, 0, 0, b, c + a ^ 2)).b₄ * (W (0, 0, 0, b, c + a ^ 2)).b₆ := rfl
    rw [h, hb2, hb4, hb6, hb8]
    ring
  have hDne : (W (0, 0, 0, b, c + a ^ 2)).Δ ≠ 0 := by
    rw [hDelta]
    exact mul_ne_zero (by norm_num) hD
  have hrel : (W (0, 0, 0, b, c + a ^ 2)).c₄ ^ 3 - (W (0, 0, 0, b, c + a ^ 2)).c₆ ^ 2 = 1728 * (W (0, 0, 0, b, c + a ^ 2)).Δ := by
    rw [hc4, hc6, hDelta]
    ring
  refine ⟨?_, ?_, hsq, ?_, ?_, ?_, hsrcne, ?_, hUV2, ?_, ?_, ?_, ?_, ?_, hUne, ?_,
    hb2, hb4, hb6, hb8, hc4, hc6, hDelta, hDne, hrel⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (x + a) ^ 2 + 0 * y * (x + a) + 0 * (x + a) = y ^ 3 + 0 * y ^ 2 + b * y + (c + a ^ 2)
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- (x + a)) ^ 2 + 0 * y * (- (x + a)) + 0 * (- (x + a)) = y ^ 3 + 0 * y ^ 2 + b * y + (c + a ^ 2)
    linear_combination hsrc
  · linear_combination hsrc
  · linear_combination hsrc
  · ring
  · ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- V) ^ 2 + 0 * U * (- V) + 0 * (- V) = U ^ 3 + 0 * U ^ 2 + b * U + (c + a ^ 2)
    linear_combination hUV2
  · linear_combination hUV2
  · linear_combination hUV2
  · ring
  · ring
  · ring
