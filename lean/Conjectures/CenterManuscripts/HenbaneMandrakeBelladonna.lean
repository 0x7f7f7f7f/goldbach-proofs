import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.HenbaneMandrakeBelladonna : let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d x y U V : ℚ, - a ^ 4 * (a ^ 2 * d - a * b * c - c ^ 2) - 8 * (2 * c + a * b) ^ 3 - 27 * (b ^ 2 + 4 * d) ^ 2 + 9 * a ^ 2 * (2 * c + a * b) * (b ^ 2 + 4 * d) ≠ 0 → 2 * y + a * x + b ≠ 0 → y ^ 2 + a * x * y + b * y = x ^ 3 + c * x + d → (W (a, 0, b, c, d)).toAffine.Equation U V → 2 * V + a * U + b ≠ 0 → ((W (a, 0, b, c, d)).toAffine.Equation x y ∧ (W (a, 0, b, c, d)).toAffine.Equation x (- y - a * x - b) ∧ y - (- y - a * x - b) = 2 * y + a * x + b ∧ (2 * y + a * x + b) ^ 2 = 4 * x ^ 3 + a ^ 2 * x ^ 2 + 2 * (2 * c + a * b) * x + (b ^ 2 + 4 * d) ∧ 4 * x ^ 3 + a ^ 2 * x ^ 2 + 2 * (2 * c + a * b) * x + (b ^ 2 + 4 * d) ≠ 0 ∧ V ^ 2 + a * U * V + b * V = U ^ 3 + c * U + d ∧ (W (a, 0, b, c, d)).toAffine.Equation U (- V - a * U - b) ∧ V - (- V - a * U - b) = 2 * V + a * U + b ∧ (2 * V + a * U + b) ^ 2 = 4 * U ^ 3 + a ^ 2 * U ^ 2 + 2 * (2 * c + a * b) * U + (b ^ 2 + 4 * d) ∧ 4 * U ^ 3 + a ^ 2 * U ^ 2 + 2 * (2 * c + a * b) * U + (b ^ 2 + 4 * d) ≠ 0 ∧ (W (a, 0, b, c, d)).b₂ = a ^ 2 ∧ (W (a, 0, b, c, d)).b₄ = 2 * c + a * b ∧ (W (a, 0, b, c, d)).b₆ = b ^ 2 + 4 * d ∧ (W (a, 0, b, c, d)).b₈ = a ^ 2 * d - a * b * c - c ^ 2 ∧ (W (a, 0, b, c, d)).c₄ = a ^ 4 - 48 * c - 24 * a * b ∧ (W (a, 0, b, c, d)).c₆ = - a ^ 6 + 36 * a ^ 3 * b + 72 * a ^ 2 * c - 216 * b ^ 2 - 864 * d ∧ (W (a, 0, b, c, d)).Δ = - a ^ 4 * (a ^ 2 * d - a * b * c - c ^ 2) - 8 * (2 * c + a * b) ^ 3 - 27 * (b ^ 2 + 4 * d) ^ 2 + 9 * a ^ 2 * (2 * c + a * b) * (b ^ 2 + 4 * d) ∧ (W (a, 0, b, c, d)).Δ ≠ 0 ∧ (W (a, 0, b, c, d)).c₄ ^ 3 - (W (a, 0, b, c, d)).c₆ ^ 2 = 1728 * (W (a, 0, b, c, d)).Δ ∧ 4 * (W (a, 0, b, c, d)).b₈ = (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₆ - (W (a, 0, b, c, d)).b₄ ^ 2 ∧ (W (a, 0, b, c, d)).c₄ = (W (a, 0, b, c, d)).b₂ ^ 2 - 24 * (W (a, 0, b, c, d)).b₄ ∧ (W (a, 0, b, c, d)).c₆ = - (W (a, 0, b, c, d)).b₂ ^ 3 + 36 * (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₄ - 216 * (W (a, 0, b, c, d)).b₆ ∧ (W (a, 0, b, c, d)).Δ = - (W (a, 0, b, c, d)).b₂ ^ 2 * (W (a, 0, b, c, d)).b₈ - 8 * (W (a, 0, b, c, d)).b₄ ^ 3 - 27 * (W (a, 0, b, c, d)).b₆ ^ 2 + 9 * (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₄ * (W (a, 0, b, c, d)).b₆ ∧ (2 * y + a * x + b) ^ 2 = 4 * (x ^ 3 + c * x + d) + (a * x + b) ^ 2 ∧ (2 * V + a * U + b) ^ 2 = 4 * (U ^ 3 + c * U + d) + (a * U + b) ^ 2) := by
  intro W a b c d x y U V hD hy hsrc hUV hV
  have hUV2 : V ^ 2 + a * U * V + b * V = U ^ 3 + c * U + d := by
    have h : V ^ 2 + a * U * V + b * V = U ^ 3 + 0 * U ^ 2 + c * U + d := by
      have h2 := hUV
      rw [WeierstrassCurve.Affine.equation_iff] at h2
      exact h2
    linear_combination h
  have hsq : (2 * y + a * x + b) ^ 2 = 4 * x ^ 3 + a ^ 2 * x ^ 2 + 2 * (2 * c + a * b) * x + (b ^ 2 + 4 * d) := by
    linear_combination 4 * hsrc
  have hsqU : (2 * V + a * U + b) ^ 2 = 4 * U ^ 3 + a ^ 2 * U ^ 2 + 2 * (2 * c + a * b) * U + (b ^ 2 + 4 * d) := by
    linear_combination 4 * hUV2
  have hne : 4 * x ^ 3 + a ^ 2 * x ^ 2 + 2 * (2 * c + a * b) * x + (b ^ 2 + 4 * d) ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hy
  have hneU : 4 * U ^ 3 + a ^ 2 * U ^ 2 + 2 * (2 * c + a * b) * U + (b ^ 2 + 4 * d) ≠ 0 := by
    rw [← hsqU]
    exact pow_ne_zero 2 hV
  have hb2 : (W (a, 0, b, c, d)).b₂ = a ^ 2 := by
    show a ^ 2 + 4 * 0 = a ^ 2
    ring
  have hb4 : (W (a, 0, b, c, d)).b₄ = 2 * c + a * b := by
    show 2 * c + a * b = 2 * c + a * b
    ring
  have hb6 : (W (a, 0, b, c, d)).b₆ = b ^ 2 + 4 * d := by
    show b ^ 2 + 4 * d = b ^ 2 + 4 * d
    ring
  have hb8 : (W (a, 0, b, c, d)).b₈ = a ^ 2 * d - a * b * c - c ^ 2 := by
    show a ^ 2 * d + 4 * 0 * d - a * b * c + 0 * b ^ 2 - c ^ 2 = a ^ 2 * d - a * b * c - c ^ 2
    ring
  have hc4 : (W (a, 0, b, c, d)).c₄ = a ^ 4 - 48 * c - 24 * a * b := by
    have h : (W (a, 0, b, c, d)).c₄ = (W (a, 0, b, c, d)).b₂ ^ 2 - 24 * (W (a, 0, b, c, d)).b₄ := rfl
    rw [h, hb2, hb4]
    ring
  have hc6 : (W (a, 0, b, c, d)).c₆ = - a ^ 6 + 36 * a ^ 3 * b + 72 * a ^ 2 * c - 216 * b ^ 2 - 864 * d := by
    have h : (W (a, 0, b, c, d)).c₆ = - (W (a, 0, b, c, d)).b₂ ^ 3 + 36 * (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₄ - 216 * (W (a, 0, b, c, d)).b₆ := rfl
    rw [h, hb2, hb4, hb6]
    ring
  have hDelta : (W (a, 0, b, c, d)).Δ = - a ^ 4 * (a ^ 2 * d - a * b * c - c ^ 2) - 8 * (2 * c + a * b) ^ 3 - 27 * (b ^ 2 + 4 * d) ^ 2 + 9 * a ^ 2 * (2 * c + a * b) * (b ^ 2 + 4 * d) := by
    have h : (W (a, 0, b, c, d)).Δ = - (W (a, 0, b, c, d)).b₂ ^ 2 * (W (a, 0, b, c, d)).b₈ - 8 * (W (a, 0, b, c, d)).b₄ ^ 3 - 27 * (W (a, 0, b, c, d)).b₆ ^ 2 + 9 * (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₄ * (W (a, 0, b, c, d)).b₆ := rfl
    rw [h, hb2, hb4, hb6, hb8]
    ring
  have hDne : (W (a, 0, b, c, d)).Δ ≠ 0 := by
    rw [hDelta]
    exact hD
  have hrel : (W (a, 0, b, c, d)).c₄ ^ 3 - (W (a, 0, b, c, d)).c₆ ^ 2 = 1728 * (W (a, 0, b, c, d)).Δ := by
    rw [hc4, hc6, hDelta]
    ring
  have hb8rel : 4 * (W (a, 0, b, c, d)).b₈ = (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₆ - (W (a, 0, b, c, d)).b₄ ^ 2 := by
    rw [hb2, hb4, hb6, hb8]
    ring
  have hc4rel : (W (a, 0, b, c, d)).c₄ = (W (a, 0, b, c, d)).b₂ ^ 2 - 24 * (W (a, 0, b, c, d)).b₄ := rfl
  have hc6rel : (W (a, 0, b, c, d)).c₆ = - (W (a, 0, b, c, d)).b₂ ^ 3 + 36 * (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₄ - 216 * (W (a, 0, b, c, d)).b₆ := rfl
  have hDrel : (W (a, 0, b, c, d)).Δ = - (W (a, 0, b, c, d)).b₂ ^ 2 * (W (a, 0, b, c, d)).b₈ - 8 * (W (a, 0, b, c, d)).b₄ ^ 3 - 27 * (W (a, 0, b, c, d)).b₆ ^ 2 + 9 * (W (a, 0, b, c, d)).b₂ * (W (a, 0, b, c, d)).b₄ * (W (a, 0, b, c, d)).b₆ := rfl
  refine ⟨?_, ?_, ?_, hsq, hne, hUV2, ?_, ?_, hsqU, hneU,
    hb2, hb4, hb6, hb8, hc4, hc6, hDelta, hDne, hrel, hb8rel, hc4rel, hc6rel, hDrel, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + a * x * y + b * y = x ^ 3 + 0 * x ^ 2 + c * x + d
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- y - a * x - b) ^ 2 + a * x * (- y - a * x - b) + b * (- y - a * x - b) = x ^ 3 + 0 * x ^ 2 + c * x + d
    linear_combination hsrc
  · ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- V - a * U - b) ^ 2 + a * U * (- V - a * U - b) + b * (- V - a * U - b) = U ^ 3 + 0 * U ^ 2 + c * U + d
    linear_combination hUV2
  · ring
  · linear_combination 4 * hsrc
  · linear_combination 4 * hUV2
