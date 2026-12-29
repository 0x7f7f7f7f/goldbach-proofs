import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.ArnicaTarragonChervil : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b d x y U V : ℚ, d ≠ 0 → ((a ^ 2 + 4 * b) ^ 2 - 64 * d) ≠ 0 → x ≠ 0 → 2 * y + a * x ≠ 0 → (W (a, b, 0, d, 0)).toAffine.Equation x y → (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).toAffine.Equation U V → 2 * V + a * U ≠ 0 → ((y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 + d * x) ∧ ((W (a, b, 0, d, 0)).toAffine.Equation 0 0) ∧ ((W (a, b, 0, d, 0)).toAffine.Equation x (- y - a * x)) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).toAffine.Equation (x + d / x) (y - d * (y + a * x) / x ^ 2)) ∧ (V ^ 2 + a * U * V = U ^ 3 + b * U ^ 2 - 4 * d * U - (a ^ 2 + 4 * b) * d) ∧ ((2 * y + a * x) ^ 2 = 4 * x ^ 3 + (a ^ 2 + 4 * b) * x ^ 2 + 4 * d * x) ∧ (4 * x ^ 3 + (a ^ 2 + 4 * b) * x ^ 2 + 4 * d * x ≠ 0) ∧ ((2 * V + a * U) ^ 2 = 4 * U ^ 3 + (a ^ 2 + 4 * b) * U ^ 2 - 16 * d * U - 4 * (a ^ 2 + 4 * b) * d) ∧ (4 * U ^ 3 + (a ^ 2 + 4 * b) * U ^ 2 - 16 * d * U - 4 * (a ^ 2 + 4 * b) * d ≠ 0) ∧ ((W (a, b, 0, d, 0)).b₂ = (a ^ 2 + 4 * b)) ∧ ((W (a, b, 0, d, 0)).b₄ = 2 * d) ∧ ((W (a, b, 0, d, 0)).b₆ = 0) ∧ ((W (a, b, 0, d, 0)).b₈ = - d ^ 2) ∧ ((W (a, b, 0, d, 0)).c₄ = (a ^ 2 + 4 * b) ^ 2 - 48 * d) ∧ ((W (a, b, 0, d, 0)).c₆ = - (a ^ 2 + 4 * b) ^ 3 + 72 * (a ^ 2 + 4 * b) * d) ∧ ((W (a, b, 0, d, 0)).Δ = d ^ 2 * ((a ^ 2 + 4 * b) ^ 2 - 64 * d)) ∧ ((W (a, b, 0, d, 0)).Δ ≠ 0) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₂ = (a ^ 2 + 4 * b)) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₄ = - 8 * d) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₆ = - 4 * (a ^ 2 + 4 * b) * d) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₈ = - d * (a ^ 2 + 4 * b) ^ 2 - 16 * d ^ 2) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).c₄ = (a ^ 2 + 4 * b) ^ 2 + 192 * d) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).c₆ = - (a ^ 2 + 4 * b) ^ 3 + 576 * (a ^ 2 + 4 * b) * d) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).Δ = d * ((a ^ 2 + 4 * b) ^ 2 - 64 * d) ^ 2) ∧ ((W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).Δ ≠ 0) ∧ (((a ^ 2 + 4 * b) ^ 2 - 64 * d) * (W (a, b, 0, d, 0)).Δ = d * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).Δ))) := by
  intro W a b d x y U V hd hK hx h2y hS hT h2V
  rw [WeierstrassCurve.Affine.equation_iff] at hS
  rw [WeierstrassCurve.Affine.equation_iff] at hT
  have h1 : y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 + d * x := by
    linear_combination hS
  have h5 : V ^ 2 + a * U * V = U ^ 3 + b * U ^ 2 - 4 * d * U - (a ^ 2 + 4 * b) * d := by
    linear_combination hT
  have hS0 : y ^ 2 + a * x * y - (x ^ 3 + b * x ^ 2 + d * x) = 0 := by
    linear_combination h1
  have h7 : (2 * y + a * x) ^ 2 = 4 * x ^ 3 + (a ^ 2 + 4 * b) * x ^ 2 + 4 * d * x := by
    linear_combination 4 * h1
  have h9 : (2 * V + a * U) ^ 2 = 4 * U ^ 3 + (a ^ 2 + 4 * b) * U ^ 2 - 16 * d * U - 4 * (a ^ 2 + 4 * b) * d := by
    linear_combination 4 * h5
  have hs2 : (W (a, b, 0, d, 0)).b₂ = a ^ 2 + 4 * b := by
    show a ^ 2 + 4 * b = a ^ 2 + 4 * b
    ring
  have hs4 : (W (a, b, 0, d, 0)).b₄ = 2 * d := by
    show 2 * d + a * 0 = 2 * d
    ring
  have hs6 : (W (a, b, 0, d, 0)).b₆ = 0 := by
    show (0 : ℚ) ^ 2 + 4 * 0 = 0
    ring
  have hs8 : (W (a, b, 0, d, 0)).b₈ = - d ^ 2 := by
    show a ^ 2 * 0 + 4 * b * 0 - a * 0 * d + b * (0 : ℚ) ^ 2 - d ^ 2 = - d ^ 2
    ring
  have ht2 : (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₂ = a ^ 2 + 4 * b := by
    show a ^ 2 + 4 * b = a ^ 2 + 4 * b
    ring
  have ht4 : (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₄ = - 8 * d := by
    show 2 * (- 4 * d) + a * 0 = - 8 * d
    ring
  have ht6 : (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₆ = - 4 * (a ^ 2 + 4 * b) * d := by
    show (0 : ℚ) ^ 2 + 4 * (- (a ^ 2 + 4 * b) * d) = - 4 * (a ^ 2 + 4 * b) * d
    ring
  have ht8 : (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₈ = - d * (a ^ 2 + 4 * b) ^ 2 - 16 * d ^ 2 := by
    show a ^ 2 * (- (a ^ 2 + 4 * b) * d) + 4 * b * (- (a ^ 2 + 4 * b) * d) - a * 0 * (- 4 * d) + b * (0 : ℚ) ^ 2 - (- 4 * d) ^ 2 = - d * (a ^ 2 + 4 * b) ^ 2 - 16 * d ^ 2
    ring
  have hsc4 : (W (a, b, 0, d, 0)).c₄ = (a ^ 2 + 4 * b) ^ 2 - 48 * d := by
    show (W (a, b, 0, d, 0)).b₂ ^ 2 - 24 * (W (a, b, 0, d, 0)).b₄ = (a ^ 2 + 4 * b) ^ 2 - 48 * d
    rw [hs2, hs4]
    ring
  have hsc6 : (W (a, b, 0, d, 0)).c₆ = - (a ^ 2 + 4 * b) ^ 3 + 72 * (a ^ 2 + 4 * b) * d := by
    show - (W (a, b, 0, d, 0)).b₂ ^ 3 + 36 * (W (a, b, 0, d, 0)).b₂ * (W (a, b, 0, d, 0)).b₄ - 216 * (W (a, b, 0, d, 0)).b₆ = - (a ^ 2 + 4 * b) ^ 3 + 72 * (a ^ 2 + 4 * b) * d
    rw [hs2, hs4, hs6]
    ring
  have hsD : (W (a, b, 0, d, 0)).Δ = d ^ 2 * ((a ^ 2 + 4 * b) ^ 2 - 64 * d) := by
    show - (W (a, b, 0, d, 0)).b₂ ^ 2 * (W (a, b, 0, d, 0)).b₈ - 8 * (W (a, b, 0, d, 0)).b₄ ^ 3 - 27 * (W (a, b, 0, d, 0)).b₆ ^ 2 + 9 * (W (a, b, 0, d, 0)).b₂ * (W (a, b, 0, d, 0)).b₄ * (W (a, b, 0, d, 0)).b₆ = d ^ 2 * ((a ^ 2 + 4 * b) ^ 2 - 64 * d)
    rw [hs2, hs8, hs4, hs6]
    ring
  have htc4 : (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).c₄ = (a ^ 2 + 4 * b) ^ 2 + 192 * d := by
    show (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₂ ^ 2 - 24 * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₄ = (a ^ 2 + 4 * b) ^ 2 + 192 * d
    rw [ht2, ht4]
    ring
  have htc6 : (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).c₆ = - (a ^ 2 + 4 * b) ^ 3 + 576 * (a ^ 2 + 4 * b) * d := by
    show - (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₂ ^ 3 + 36 * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₂ * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₄ - 216 * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₆ = - (a ^ 2 + 4 * b) ^ 3 + 576 * (a ^ 2 + 4 * b) * d
    rw [ht2, ht4, ht6]
    ring
  have htD : (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).Δ = d * ((a ^ 2 + 4 * b) ^ 2 - 64 * d) ^ 2 := by
    show - (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₂ ^ 2 * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₈ - 8 * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₄ ^ 3 - 27 * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₆ ^ 2 + 9 * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₂ * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₄ * (W (a, b, 0, - 4 * d, - (a ^ 2 + 4 * b) * d)).b₆ = d * ((a ^ 2 + 4 * b) ^ 2 - 64 * d) ^ 2
    rw [ht2, ht8, ht4, ht6]
    ring
  refine ⟨h1, ?_, ?_, ?_, h5, h7, ?_, h9, ?_, hs2, hs4, hs6, hs8, hsc4, hsc6, hsD, ?_, ht2, ht4, ht6, ht8, htc4, htc6, htD, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + a * 0 * 0 + 0 * 0 = (0 : ℚ) ^ 3 + b * (0 : ℚ) ^ 2 + d * 0 + 0
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- y - a * x) ^ 2 + a * x * (- y - a * x) + 0 * (- y - a * x) = x ^ 3 + b * x ^ 2 + d * x + 0
    linear_combination h1
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (y - d * (y + a * x) / x ^ 2) ^ 2 + a * (x + d / x) * (y - d * (y + a * x) / x ^ 2) + 0 * (y - d * (y + a * x) / x ^ 2) = (x + d / x) ^ 3 + b * (x + d / x) ^ 2 + (- 4 * d) * (x + d / x) + (- (a ^ 2 + 4 * b) * d)
    field_simp [hx]
    linear_combination (x ^ 2 - d) ^ 2 * hS0
  · rw [← h7]
    exact pow_ne_zero 2 h2y
  · rw [← h9]
    exact pow_ne_zero 2 h2V
  · rw [hsD]
    exact mul_ne_zero (pow_ne_zero 2 hd) hK
  · rw [htD]
    exact mul_ne_zero hd (pow_ne_zero 2 hK)
  · rw [hsD, htD]
    ring
