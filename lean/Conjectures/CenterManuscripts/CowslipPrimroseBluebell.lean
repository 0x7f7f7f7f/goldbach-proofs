import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

theorem Conjectures.CenterManuscripts.CowslipPrimroseBluebell : let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y U V : ℚ, (a - b) * (b - c) * (c - a) ≠ 0 → y ≠ 0 → y ^ 2 = (x - a) * (x - b) * (x - c) → (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).toAffine.Equation U V → V ≠ 0 → ((W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).toAffine.Equation x y ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).toAffine.Equation x (- y) ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).toAffine.Equation a 0 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).toAffine.Equation b 0 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).toAffine.Equation c 0 ∧ (2 * y) ^ 2 = 4 * (x - a) * (x - b) * (x - c) ∧ (2 * y) ^ 2 = 4 * x ^ 3 - 4 * (a + b + c) * x ^ 2 + 4 * (a * b + b * c + c * a) * x - 4 * a * b * c ∧ 4 * x ^ 3 - 4 * (a + b + c) * x ^ 2 + 4 * (a * b + b * c + c * a) * x - 4 * a * b * c ≠ 0 ∧ V ^ 2 = (U - a) * (U - b) * (U - c) ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).toAffine.Equation U (- V) ∧ (2 * V) ^ 2 = 4 * (U - a) * (U - b) * (U - c) ∧ (2 * V) ^ 2 = 4 * U ^ 3 - 4 * (a + b + c) * U ^ 2 + 4 * (a * b + b * c + c * a) * U - 4 * a * b * c ∧ 4 * U ^ 3 - 4 * (a + b + c) * U ^ 2 + 4 * (a * b + b * c + c * a) * U - 4 * a * b * c ≠ 0 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ = - 4 * (a + b + c) ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ = 2 * (a * b + b * c + c * a) ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ = - 4 * a * b * c ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₈ = - a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c - a ^ 2 * c ^ 2 + 2 * a * b ^ 2 * c + 2 * a * b * c ^ 2 - b ^ 2 * c ^ 2 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₄ = 16 * a ^ 2 - 16 * a * b - 16 * a * c + 16 * b ^ 2 - 16 * b * c + 16 * c ^ 2 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₆ = 64 * a ^ 3 - 96 * a ^ 2 * b - 96 * a ^ 2 * c - 96 * a * b ^ 2 + 384 * a * b * c - 96 * a * c ^ 2 + 64 * b ^ 3 - 96 * b ^ 2 * c - 96 * b * c ^ 2 + 64 * c ^ 3 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ = 16 * (a - b) ^ 2 * (b - c) ^ 2 * (c - a) ^ 2 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ ≠ 0 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₄ ^ 3 - (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₆ ^ 2 = 1728 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ ∧ 4 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₈ = (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ - (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ ^ 2 ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ = - (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ ^ 2 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₈ - 8 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ ^ 3 - 27 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ ^ 2 + 9 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ ∧ (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₄ = (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ ^ 2 - 24 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄) := by
  intro W a b c x y U V hdiff hy hsrc hUV hV
  have hUV2 : V ^ 2 = (U - a) * (U - b) * (U - c) := by
    have h : V ^ 2 + 0 * U * V + 0 * V = U ^ 3 + (- a - b - c) * U ^ 2 + (a * b + b * c + c * a) * U + (- a * b * c) := by
      have h2 := hUV
      rw [WeierstrassCurve.Affine.equation_iff] at h2
      exact h2
    linear_combination h
  have hsq : (2 * y) ^ 2 = 4 * (x - a) * (x - b) * (x - c) := by
    linear_combination 4 * hsrc
  have hsx : (2 * y) ^ 2 = 4 * x ^ 3 - 4 * (a + b + c) * x ^ 2 + 4 * (a * b + b * c + c * a) * x - 4 * a * b * c := by
    linear_combination 4 * hsrc
  have hne : 4 * x ^ 3 - 4 * (a + b + c) * x ^ 2 + 4 * (a * b + b * c + c * a) * x - 4 * a * b * c ≠ 0 := by
    rw [← hsx]
    exact pow_ne_zero 2 (mul_ne_zero (by norm_num) hy)
  have hsqU : (2 * V) ^ 2 = 4 * (U - a) * (U - b) * (U - c) := by
    linear_combination 4 * hUV2
  have hsU : (2 * V) ^ 2 = 4 * U ^ 3 - 4 * (a + b + c) * U ^ 2 + 4 * (a * b + b * c + c * a) * U - 4 * a * b * c := by
    linear_combination 4 * hUV2
  have hneU : 4 * U ^ 3 - 4 * (a + b + c) * U ^ 2 + 4 * (a * b + b * c + c * a) * U - 4 * a * b * c ≠ 0 := by
    rw [← hsU]
    exact pow_ne_zero 2 (mul_ne_zero (by norm_num) hV)
  have hb2 : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ = - 4 * (a + b + c) := by
    show (0 : ℚ) ^ 2 + 4 * (- a - b - c) = - 4 * (a + b + c)
    ring
  have hb4 : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ = 2 * (a * b + b * c + c * a) := by
    show 2 * (a * b + b * c + c * a) + 0 * 0 = 2 * (a * b + b * c + c * a)
    ring
  have hb6 : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ = - 4 * a * b * c := by
    show (0 : ℚ) ^ 2 + 4 * (- a * b * c) = - 4 * a * b * c
    ring
  have hb8 : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₈ = - a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c - a ^ 2 * c ^ 2 + 2 * a * b ^ 2 * c + 2 * a * b * c ^ 2 - b ^ 2 * c ^ 2 := by
    show (0 : ℚ) ^ 2 * (- a * b * c) + 4 * (- a - b - c) * (- a * b * c) - 0 * 0 * (a * b + b * c + c * a) + (- a - b - c) * (0 : ℚ) ^ 2 - (a * b + b * c + c * a) ^ 2 = - a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c - a ^ 2 * c ^ 2 + 2 * a * b ^ 2 * c + 2 * a * b * c ^ 2 - b ^ 2 * c ^ 2
    ring
  have hc4 : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₄ = 16 * a ^ 2 - 16 * a * b - 16 * a * c + 16 * b ^ 2 - 16 * b * c + 16 * c ^ 2 := by
    have h : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₄ = (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ ^ 2 - 24 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ := rfl
    rw [h, hb2, hb4]
    ring
  have hc6 : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₆ = 64 * a ^ 3 - 96 * a ^ 2 * b - 96 * a ^ 2 * c - 96 * a * b ^ 2 + 384 * a * b * c - 96 * a * c ^ 2 + 64 * b ^ 3 - 96 * b ^ 2 * c - 96 * b * c ^ 2 + 64 * c ^ 3 := by
    have h : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₆ = - (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ ^ 3 + 36 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ - 216 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ := rfl
    rw [h, hb2, hb4, hb6]
    ring
  have hDrel : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ = - (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ ^ 2 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₈ - 8 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ ^ 3 - 27 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ ^ 2 + 9 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ := rfl
  have hDelta : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ = 16 * (a - b) ^ 2 * (b - c) ^ 2 * (c - a) ^ 2 := by
    rw [hDrel, hb2, hb4, hb6, hb8]
    ring
  have hDne : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ ≠ 0 := by
    rw [hDelta]
    have h1 : (a - b) * (b - c) ≠ 0 := (mul_ne_zero_iff.mp hdiff).1
    have hab : a - b ≠ 0 := (mul_ne_zero_iff.mp h1).1
    have hbc : b - c ≠ 0 := (mul_ne_zero_iff.mp h1).2
    have hca : c - a ≠ 0 := (mul_ne_zero_iff.mp hdiff).2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hab)) (pow_ne_zero 2 hbc)) (pow_ne_zero 2 hca)
  have hrel : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₄ ^ 3 - (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₆ ^ 2 = 1728 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).Δ := by
    rw [hc4, hc6, hDelta]
    ring
  have hb8rel : 4 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₈ = (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₆ - (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ ^ 2 := by
    rw [hb2, hb4, hb6, hb8]
    ring
  have hc4rel : (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).c₄ = (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₂ ^ 2 - 24 * (W (0, - a - b - c, 0, a * b + b * c + c * a, - a * b * c)).b₄ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hsq, hsx, hne, hUV2, ?_, hsqU, hsU, hneU,
    hb2, hb4, hb6, hb8, hc4, hc6, hDelta, hDne, hrel, hb8rel, hDrel, hc4rel⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + (- a - b - c) * x ^ 2 + (a * b + b * c + c * a) * x + (- a * b * c)
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- y) ^ 2 + 0 * x * (- y) + 0 * (- y) = x ^ 3 + (- a - b - c) * x ^ 2 + (a * b + b * c + c * a) * x + (- a * b * c)
    linear_combination hsrc
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * a * 0 + 0 * 0 = a ^ 3 + (- a - b - c) * a ^ 2 + (a * b + b * c + c * a) * a + (- a * b * c)
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * b * 0 + 0 * 0 = b ^ 3 + (- a - b - c) * b ^ 2 + (a * b + b * c + c * a) * b + (- a * b * c)
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * c * 0 + 0 * 0 = c ^ 3 + (- a - b - c) * c ^ 2 + (a * b + b * c + c * a) * c + (- a * b * c)
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- V) ^ 2 + 0 * U * (- V) + 0 * (- V) = U ^ 3 + (- a - b - c) * U ^ 2 + (a * b + b * c + c * a) * U + (- a * b * c)
    linear_combination hUV2
