import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.OrrisVetiverGalangal : let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y U V P Q : ℚ, a ^ 2 - 4 * b ≠ 0 → c ^ 2 + a * c + b ≠ 0 → y ≠ 0 → y ^ 2 = (x - c) * (x ^ 2 + a * x + b) → (W (0, a - c, 0, b - a * c, - b * c)).toAffine.Equation U V → V ≠ 0 → (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).toAffine.Equation P Q → Q ≠ 0 → ((W (0, a - c, 0, b - a * c, - b * c)).toAffine.Equation x y ∧ (W (0, a - c, 0, b - a * c, - b * c)).toAffine.Equation x (- y) ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).toAffine.Equation (x - c) y ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).toAffine.Equation (x - c) (- y) ∧ (W (0, a - c, 0, b - a * c, - b * c)).toAffine.Equation c 0 ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).toAffine.Equation 0 0 ∧ x - c ≠ 0 ∧ x ^ 2 + a * x + b ≠ 0 ∧ V ^ 2 = U ^ 3 + (a - c) * U ^ 2 + (b - a * c) * U - b * c ∧ V ^ 2 = (U - c) * (U ^ 2 + a * U + b) ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).toAffine.Equation (U - c) V ∧ Q ^ 2 = P ^ 3 + (a + 2 * c) * P ^ 2 + (c ^ 2 + a * c + b) * P ∧ Q ^ 2 = P * ((P + c) ^ 2 + a * (P + c) + b) ∧ (W (0, a - c, 0, b - a * c, - b * c)).toAffine.Equation (P + c) Q ∧ (W (0, a - c, 0, b - a * c, - b * c)).b₂ = 4 * a - 4 * c ∧ (W (0, a - c, 0, b - a * c, - b * c)).b₄ = 2 * b - 2 * a * c ∧ (W (0, a - c, 0, b - a * c, - b * c)).b₆ = - 4 * b * c ∧ (W (0, a - c, 0, b - a * c, - b * c)).b₈ = - a ^ 2 * c ^ 2 - 2 * a * b * c - b ^ 2 + 4 * b * c ^ 2 ∧ (W (0, a - c, 0, b - a * c, - b * c)).c₄ = 16 * (a ^ 2 + a * c - 3 * b + c ^ 2) ∧ (W (0, a - c, 0, b - a * c, - b * c)).c₆ = - 64 * a ^ 3 - 96 * a ^ 2 * c + 288 * a * b + 96 * a * c ^ 2 + 576 * b * c + 64 * c ^ 3 ∧ (W (0, a - c, 0, b - a * c, - b * c)).Δ = 16 * (a ^ 2 - 4 * b) * (c ^ 2 + a * c + b) ^ 2 ∧ (W (0, a - c, 0, b - a * c, - b * c)).Δ ≠ 0 ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₂ = 4 * a + 8 * c ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₄ = 2 * b + 2 * a * c + 2 * c ^ 2 ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₆ = 0 ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₈ = - (c ^ 2 + a * c + b) ^ 2 ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).c₄ = (W (0, a - c, 0, b - a * c, - b * c)).c₄ ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).c₆ = (W (0, a - c, 0, b - a * c, - b * c)).c₆ ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).Δ = (W (0, a - c, 0, b - a * c, - b * c)).Δ ∧ (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).Δ ≠ 0) := by
  intro W a b c x y U V P Q hd1 hd2 hy hsrc hUV hV hPQ hQ
  have hUV2 : V ^ 2 = U ^ 3 + (a - c) * U ^ 2 + (b - a * c) * U - b * c := by
    have h : V ^ 2 + 0 * U * V + 0 * V = U ^ 3 + (a - c) * U ^ 2 + (b - a * c) * U + - b * c := by
      have h2 := hUV
      rw [WeierstrassCurve.Affine.equation_iff] at h2
      exact h2
    linear_combination h
  have hPQ2 : Q ^ 2 = P ^ 3 + (a + 2 * c) * P ^ 2 + (c ^ 2 + a * c + b) * P := by
    have h : Q ^ 2 + 0 * P * Q + 0 * Q = P ^ 3 + (a + 2 * c) * P ^ 2 + (c ^ 2 + a * c + b) * P + 0 := by
      have h2 := hPQ
      rw [WeierstrassCurve.Affine.equation_iff] at h2
      exact h2
    linear_combination h
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hprod : (x - c) * (x ^ 2 + a * x + b) ≠ 0 := by
    rw [← hsrc]
    exact hy2
  have hxne : x - c ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hqne : x ^ 2 + a * x + b ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hb21 : (W (0, a - c, 0, b - a * c, - b * c)).b₂ = 4 * a - 4 * c := by
    show (0 : ℚ) ^ 2 + 4 * (a - c) = 4 * a - 4 * c
    ring
  have hb41 : (W (0, a - c, 0, b - a * c, - b * c)).b₄ = 2 * b - 2 * a * c := by
    show 2 * (b - a * c) + 0 * 0 = 2 * b - 2 * a * c
    ring
  have hb61 : (W (0, a - c, 0, b - a * c, - b * c)).b₆ = - 4 * b * c := by
    show (0 : ℚ) ^ 2 + 4 * (- b * c) = - 4 * b * c
    ring
  have hb81 : (W (0, a - c, 0, b - a * c, - b * c)).b₈ = - a ^ 2 * c ^ 2 - 2 * a * b * c - b ^ 2 + 4 * b * c ^ 2 := by
    show (0 : ℚ) ^ 2 * (- b * c) + 4 * (a - c) * (- b * c) - 0 * 0 * (b - a * c) + (a - c) * (0 : ℚ) ^ 2 - (b - a * c) ^ 2 = - a ^ 2 * c ^ 2 - 2 * a * b * c - b ^ 2 + 4 * b * c ^ 2
    ring
  have hc41 : (W (0, a - c, 0, b - a * c, - b * c)).c₄ = 16 * (a ^ 2 + a * c - 3 * b + c ^ 2) := by
    have h : (W (0, a - c, 0, b - a * c, - b * c)).c₄ = (W (0, a - c, 0, b - a * c, - b * c)).b₂ ^ 2 - 24 * (W (0, a - c, 0, b - a * c, - b * c)).b₄ := rfl
    rw [h, hb21, hb41]
    ring
  have hc61 : (W (0, a - c, 0, b - a * c, - b * c)).c₆ = - 64 * a ^ 3 - 96 * a ^ 2 * c + 288 * a * b + 96 * a * c ^ 2 + 576 * b * c + 64 * c ^ 3 := by
    have h : (W (0, a - c, 0, b - a * c, - b * c)).c₆ = - (W (0, a - c, 0, b - a * c, - b * c)).b₂ ^ 3 + 36 * (W (0, a - c, 0, b - a * c, - b * c)).b₂ * (W (0, a - c, 0, b - a * c, - b * c)).b₄ - 216 * (W (0, a - c, 0, b - a * c, - b * c)).b₆ := rfl
    rw [h, hb21, hb41, hb61]
    ring
  have hD1 : (W (0, a - c, 0, b - a * c, - b * c)).Δ = 16 * (a ^ 2 - 4 * b) * (c ^ 2 + a * c + b) ^ 2 := by
    have h : (W (0, a - c, 0, b - a * c, - b * c)).Δ = - (W (0, a - c, 0, b - a * c, - b * c)).b₂ ^ 2 * (W (0, a - c, 0, b - a * c, - b * c)).b₈ - 8 * (W (0, a - c, 0, b - a * c, - b * c)).b₄ ^ 3 - 27 * (W (0, a - c, 0, b - a * c, - b * c)).b₆ ^ 2 + 9 * (W (0, a - c, 0, b - a * c, - b * c)).b₂ * (W (0, a - c, 0, b - a * c, - b * c)).b₄ * (W (0, a - c, 0, b - a * c, - b * c)).b₆ := rfl
    rw [h, hb21, hb41, hb61, hb81]
    ring
  have hD1ne : (W (0, a - c, 0, b - a * c, - b * c)).Δ ≠ 0 := by
    rw [hD1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd1) (pow_ne_zero 2 hd2)
  have hb22 : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₂ = 4 * a + 8 * c := by
    show (0 : ℚ) ^ 2 + 4 * (a + 2 * c) = 4 * a + 8 * c
    ring
  have hb42 : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₄ = 2 * b + 2 * a * c + 2 * c ^ 2 := by
    show 2 * (c ^ 2 + a * c + b) + 0 * 0 = 2 * b + 2 * a * c + 2 * c ^ 2
    ring
  have hb62 : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₆ = 0 := by
    show (0 : ℚ) ^ 2 + 4 * (0 : ℚ) = 0
    ring
  have hb82 : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₈ = - (c ^ 2 + a * c + b) ^ 2 := by
    show (0 : ℚ) ^ 2 * (0 : ℚ) + 4 * (a + 2 * c) * (0 : ℚ) - 0 * 0 * (c ^ 2 + a * c + b) + (a + 2 * c) * (0 : ℚ) ^ 2 - (c ^ 2 + a * c + b) ^ 2 = - (c ^ 2 + a * c + b) ^ 2
    ring
  have hc42 : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).c₄ = 16 * (a ^ 2 + a * c - 3 * b + c ^ 2) := by
    have h : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).c₄ = (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₂ ^ 2 - 24 * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₄ := rfl
    rw [h, hb22, hb42]
    ring
  have hc62 : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).c₆ = - 64 * a ^ 3 - 96 * a ^ 2 * c + 288 * a * b + 96 * a * c ^ 2 + 576 * b * c + 64 * c ^ 3 := by
    have h : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).c₆ = - (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₂ ^ 3 + 36 * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₂ * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₄ - 216 * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₆ := rfl
    rw [h, hb22, hb42, hb62]
    ring
  have hD2 : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).Δ = 16 * (a ^ 2 - 4 * b) * (c ^ 2 + a * c + b) ^ 2 := by
    have h : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).Δ = - (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₂ ^ 2 * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₈ - 8 * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₄ ^ 3 - 27 * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₆ ^ 2 + 9 * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₂ * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₄ * (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).b₆ := rfl
    rw [h, hb22, hb42, hb62, hb82]
    ring
  have hD2ne : (W (0, a + 2 * c, 0, c ^ 2 + a * c + b, 0)).Δ ≠ 0 := by
    rw [hD2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd1) (pow_ne_zero 2 hd2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hxne, hqne, hUV2, ?_, ?_, hPQ2, ?_, ?_,
    hb21, hb41, hb61, hb81, hc41, hc61, hD1, hD1ne,
    hb22, hb42, hb62, hb82, ?_, ?_, ?_, hD2ne⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + (a - c) * x ^ 2 + (b - a * c) * x + - b * c
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- y) ^ 2 + 0 * x * (- y) + 0 * (- y) = x ^ 3 + (a - c) * x ^ 2 + (b - a * c) * x + - b * c
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + 0 * (x - c) * y + 0 * y = (x - c) ^ 3 + (a + 2 * c) * (x - c) ^ 2 + (c ^ 2 + a * c + b) * (x - c) + 0
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- y) ^ 2 + 0 * (x - c) * (- y) + 0 * (- y) = (x - c) ^ 3 + (a + 2 * c) * (x - c) ^ 2 + (c ^ 2 + a * c + b) * (x - c) + 0
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * c * (0 : ℚ) + 0 * (0 : ℚ) = c ^ 3 + (a - c) * c ^ 2 + (b - a * c) * c + - b * c
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * (0 : ℚ) * (0 : ℚ) + 0 * (0 : ℚ) = (0 : ℚ) ^ 3 + (a + 2 * c) * (0 : ℚ) ^ 2 + (c ^ 2 + a * c + b) * (0 : ℚ) + 0
    ring
  · linear_combination hUV2
  · rw [WeierstrassCurve.Affine.equation_iff]
    show V ^ 2 + 0 * (U - c) * V + 0 * V = (U - c) ^ 3 + (a + 2 * c) * (U - c) ^ 2 + (c ^ 2 + a * c + b) * (U - c) + 0
    linear_combination hUV2
  · linear_combination hPQ2
  · rw [WeierstrassCurve.Affine.equation_iff]
    show Q ^ 2 + 0 * (P + c) * Q + 0 * Q = (P + c) ^ 3 + (a - c) * (P + c) ^ 2 + (b - a * c) * (P + c) + - b * c
    linear_combination hPQ2
  · rw [hc42, hc41]
  · rw [hc62, hc61]
  · rw [hD2, hD1]
