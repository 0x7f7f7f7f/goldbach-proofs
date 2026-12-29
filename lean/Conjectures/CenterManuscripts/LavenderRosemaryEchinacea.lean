import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.LavenderRosemaryEchinacea : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y U V : ℚ, c ≠ 0 → (4 * a ^ 3 * c - a ^ 2 * b ^ 2 - 18 * a * b * c + 4 * b ^ 3 + 27 * c ^ 2) ≠ 0 → x ≠ 0 → y ≠ 0 → y ^ 2 = x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x → (W (0, b, 0, a * c, c ^ 2)).toAffine.Equation U V → V ≠ 0 → ((y ^ 2 = x * (x ^ 3 + a * x ^ 2 + b * x + c)) ∧ ((- y) ^ 2 = x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x) ∧ ((W (0, b, 0, a * c, c ^ 2)).toAffine.Equation (c / x) (c * y / x ^ 2)) ∧ ((W (0, b, 0, a * c, c ^ 2)).toAffine.Equation (c / x) (- (c * y / x ^ 2))) ∧ ((W (0, b, 0, a * c, c ^ 2)).toAffine.Equation 0 c) ∧ ((W (0, b, 0, a * c, c ^ 2)).toAffine.Equation 0 (- c)) ∧ (V ^ 2 = U ^ 3 + b * U ^ 2 + a * c * U + c ^ 2) ∧ ((2 * V) ^ 2 = 4 * U ^ 3 + 4 * b * U ^ 2 + 4 * a * c * U + 4 * c ^ 2) ∧ (4 * U ^ 3 + 4 * b * U ^ 2 + 4 * a * c * U + 4 * c ^ 2 ≠ 0) ∧ ((c * y / x ^ 2) ^ 2 = (c / x) ^ 3 + b * (c / x) ^ 2 + a * c * (c / x) + c ^ 2) ∧ ((y / x) ^ 2 = x ^ 2 + a * x + b + c / x) ∧ ((W (0, b, 0, a * c, c ^ 2)).b₂ = 4 * b) ∧ ((W (0, b, 0, a * c, c ^ 2)).b₄ = 2 * a * c) ∧ ((W (0, b, 0, a * c, c ^ 2)).b₆ = 4 * c ^ 2) ∧ ((W (0, b, 0, a * c, c ^ 2)).b₈ = 4 * b * c ^ 2 - a ^ 2 * c ^ 2) ∧ ((W (0, b, 0, a * c, c ^ 2)).c₄ = 16 * b ^ 2 - 48 * a * c) ∧ ((W (0, b, 0, a * c, c ^ 2)).c₆ = 288 * a * b * c - 64 * b ^ 3 - 864 * c ^ 2) ∧ ((W (0, b, 0, a * c, c ^ 2)).Δ = - 16 * c ^ 2 * (4 * a ^ 3 * c - a ^ 2 * b ^ 2 - 18 * a * b * c + 4 * b ^ 3 + 27 * c ^ 2)) ∧ ((W (0, b, 0, a * c, c ^ 2)).Δ ≠ 0) ∧ ((W (0, b, 0, a * c, c ^ 2)).c₄ ^ 3 - (W (0, b, 0, a * c, c ^ 2)).c₆ ^ 2 = 1728 * (W (0, b, 0, a * c, c ^ 2)).Δ) ∧ ((W (0, b, 0, a * c, c ^ 2)).Δ / (- 16 * c ^ 2) = (4 * a ^ 3 * c - a ^ 2 * b ^ 2 - 18 * a * b * c + 4 * b ^ 3 + 27 * c ^ 2)) ∧ ((c * y / x ^ 2) * x ^ 2 = c * y) ∧ (x ^ 3 + a * x ^ 2 + b * x + c = y ^ 2 / x) ∧ (U ^ 3 + b * U ^ 2 + a * c * U + c ^ 2 ≠ 0) ∧ ((W (0, b, 0, a * c, c ^ 2)).toAffine.Equation U (- V)))) := by
  intro W a b c x y U V hc hK hx hy hq hS hV
  rw [WeierstrassCurve.Affine.equation_iff] at hS
  have h7 : V ^ 2 = U ^ 3 + b * U ^ 2 + a * c * U + c ^ 2 := by
    linear_combination hS
  have h10 : (c * y / x ^ 2) ^ 2 = (c / x) ^ 3 + b * (c / x) ^ 2 + a * c * (c / x) + c ^ 2 := by
    field_simp [hx]
    linear_combination hq
  have h11 : (y / x) ^ 2 = x ^ 2 + a * x + b + c / x := by
    field_simp [hx]
    linear_combination hq
  have h23 : x ^ 3 + a * x ^ 2 + b * x + c = y ^ 2 / x := by
    field_simp [hx]
    linear_combination - hq
  have hs2 : (W (0, b, 0, a * c, c ^ 2)).b₂ = 4 * b := by
    show (0 : ℚ) ^ 2 + 4 * b = 4 * b
    ring
  have hs4 : (W (0, b, 0, a * c, c ^ 2)).b₄ = 2 * a * c := by
    show 2 * (a * c) + 0 * 0 = 2 * a * c
    ring
  have hs6 : (W (0, b, 0, a * c, c ^ 2)).b₆ = 4 * c ^ 2 := by
    show (0 : ℚ) ^ 2 + 4 * c ^ 2 = 4 * c ^ 2
    ring
  have hs8 : (W (0, b, 0, a * c, c ^ 2)).b₈ = 4 * b * c ^ 2 - a ^ 2 * c ^ 2 := by
    show (0 : ℚ) ^ 2 * c ^ 2 + 4 * b * c ^ 2 - 0 * 0 * (a * c) + b * (0 : ℚ) ^ 2 - (a * c) ^ 2 = 4 * b * c ^ 2 - a ^ 2 * c ^ 2
    ring
  have hsc4 : (W (0, b, 0, a * c, c ^ 2)).c₄ = 16 * b ^ 2 - 48 * a * c := by
    show (W (0, b, 0, a * c, c ^ 2)).b₂ ^ 2 - 24 * (W (0, b, 0, a * c, c ^ 2)).b₄ = 16 * b ^ 2 - 48 * a * c
    rw [hs2, hs4]
    ring
  have hsc6 : (W (0, b, 0, a * c, c ^ 2)).c₆ = 288 * a * b * c - 64 * b ^ 3 - 864 * c ^ 2 := by
    show - (W (0, b, 0, a * c, c ^ 2)).b₂ ^ 3 + 36 * (W (0, b, 0, a * c, c ^ 2)).b₂ * (W (0, b, 0, a * c, c ^ 2)).b₄ - 216 * (W (0, b, 0, a * c, c ^ 2)).b₆ = 288 * a * b * c - 64 * b ^ 3 - 864 * c ^ 2
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (0, b, 0, a * c, c ^ 2)).Δ = - 16 * c ^ 2 * (4 * a ^ 3 * c - a ^ 2 * b ^ 2 - 18 * a * b * c + 4 * b ^ 3 + 27 * c ^ 2) := by
    show - (W (0, b, 0, a * c, c ^ 2)).b₂ ^ 2 * (W (0, b, 0, a * c, c ^ 2)).b₈ - 8 * (W (0, b, 0, a * c, c ^ 2)).b₄ ^ 3 - 27 * (W (0, b, 0, a * c, c ^ 2)).b₆ ^ 2 + 9 * (W (0, b, 0, a * c, c ^ 2)).b₂ * (W (0, b, 0, a * c, c ^ 2)).b₄ * (W (0, b, 0, a * c, c ^ 2)).b₆ = - 16 * c ^ 2 * (4 * a ^ 3 * c - a ^ 2 * b ^ 2 - 18 * a * b * c + 4 * b ^ 3 + 27 * c ^ 2)
    rw [hs2, hs8, hs4, hs6]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7, ?_, ?_, h10, h11, hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ?_, ?_, ?_, h23, ?_, ?_⟩
  · linear_combination hq
  · linear_combination hq
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (c * y / x ^ 2) ^ 2 + 0 * (c / x) * (c * y / x ^ 2) + 0 * (c * y / x ^ 2) = (c / x) ^ 3 + b * (c / x) ^ 2 + a * c * (c / x) + c ^ 2
    linear_combination h10
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- (c * y / x ^ 2)) ^ 2 + 0 * (c / x) * (- (c * y / x ^ 2)) + 0 * (- (c * y / x ^ 2)) = (c / x) ^ 3 + b * (c / x) ^ 2 + a * c * (c / x) + c ^ 2
    linear_combination h10
  · rw [WeierstrassCurve.Affine.equation_iff]
    show c ^ 2 + 0 * 0 * c + 0 * c = (0 : ℚ) ^ 3 + b * (0 : ℚ) ^ 2 + a * c * 0 + c ^ 2
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- c) ^ 2 + 0 * 0 * (- c) + 0 * (- c) = (0 : ℚ) ^ 3 + b * (0 : ℚ) ^ 2 + a * c * 0 + c ^ 2
    ring
  · linear_combination 4 * h7
  · have h8 : (2 * V) ^ 2 = 4 * U ^ 3 + 4 * b * U ^ 2 + 4 * a * c * U + 4 * c ^ 2 := by
      linear_combination 4 * h7
    rw [← h8]
    exact pow_ne_zero 2 (mul_ne_zero (by norm_num) hV)
  · rw [hsD]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hK
  · rw [hsc4, hsc6, hsD]
    ring
  · rw [hsD]
    field_simp [hc]
  · field_simp [hx]
  · rw [← h7]
    exact pow_ne_zero 2 hV
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- V) ^ 2 + 0 * U * (- V) + 0 * (- V) = U ^ 3 + b * U ^ 2 + a * c * U + c ^ 2
    linear_combination h7
