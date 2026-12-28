import Mathlib

theorem Conjectures.CenterManuscripts.ComfreyDittanyHorehound : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (d x y : ℚ), ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₂ = (W a).b₂ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₄ = (W a).b₄ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₆ = (W a).b₆ + 4 * d ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₈ = (W a).b₈ + d * (W a).b₂ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₄ = (W a).c₄ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ = (W a).c₆ - 864 * d ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).Δ + (W a).c₆ * d - 432 * d ^ 2) ∧ (((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d) ∧ (d = 0 → ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y ↔ (W a).toAffine.Equation x y)) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y → (W a).toAffine.Equation x y → d = 0) ∧ (∀ d' : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y → (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d')).toAffine.Equation x y → d' = d)) ∧ (1728 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).c₄ ^ 3 - ((W a).c₆ - 864 * d) ^ 2 ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = 0 ↔ (W a).Δ + (W a).c₆ * d = 432 * d ^ 2) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ = 0 ↔ (W a).c₆ = 864 * d) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₄ = 0 ↔ (W a).c₄ = 0)) ∧ (|(W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ - (W a).Δ| ≤ |(W a).c₆| * |d| + 432 * d ^ 2 ∧ |(W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ - (W a).c₆| = 864 * |d| ∧ |(W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₆ - (W a).b₆| = 4 * |d| ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y → |d| ≤ (|y| ^ 2 + |a.1| * |x| * |y| + |a.2.2.1| * |y| + |x| ^ 3 + |a.2.1| * x ^ 2 + |a.2.2.2.1| * |x| + |a.2.2.2.2|))) ∧ (∀ e : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (d + e))).Δ = (W a).Δ + (W a).c₆ * (d + e) - 432 * (d + e) ^ 2 ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (d + e))).c₆ = (W a).c₆ - 864 * (d + e) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (d + e))).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d + e)) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).Δ = (W a).Δ - (W a).c₆ * d - 432 * d ^ 2 ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).c₆ = (W a).c₆ + 864 * d ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ + (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).Δ = 2 * (W a).Δ - 864 * d ^ 2 ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ - (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).Δ = 2 * (W a).c₆ * d ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = - d)) ∧ (((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).Δ ↔ (W a).c₆ * d = 432 * d ^ 2) ∧ (d ≠ 0 → ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).Δ ↔ (W a).c₆ = 432 * d)) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ = (W a).c₆ ↔ d = 0) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₆ = (W a).b₆ ↔ d = 0) ∧ (∀ e : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + e)).c₆ = (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ → e = d))) := by
  intro W a d x y
  have hb2 : ∀ t : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₂ = (W a).b₂ := by
    intro t
    show a.1 ^ 2 + 4 * a.2.1 = a.1 ^ 2 + 4 * a.2.1
    ring
  have hb4 : ∀ t : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₄ = (W a).b₄ := by
    intro t
    show 2 * a.2.2.2.1 + a.1 * a.2.2.1 = 2 * a.2.2.2.1 + a.1 * a.2.2.1
    ring
  have hb6 : ∀ t : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₆ = (W a).b₆ + 4 * t := by
    intro t
    show a.2.2.1 ^ 2 + 4 * (a.2.2.2.2 + t) = (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) + 4 * t
    ring
  have hb8 : ∀ t : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₈ = (W a).b₈ + t * (W a).b₂ := by
    intro t
    show a.1 ^ 2 * (a.2.2.2.2 + t) + 4 * a.2.1 * (a.2.2.2.2 + t) - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2 =
        (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) + t * (a.1 ^ 2 + 4 * a.2.1)
    ring
  have hc4 : ∀ t : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).c₄ = (W a).c₄ := by
    intro t
    show (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₂ ^ 2 - 24 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₄ = (W a).b₂ ^ 2 - 24 * (W a).b₄
    rw [hb2 t, hb4 t]
  have hc6 : ∀ t : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).c₆ = (W a).c₆ - 864 * t := by
    intro t
    show - (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₂ ^ 3 + 36 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₂ * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₄ - 216 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₆ =
        (- (W a).b₂ ^ 3 + 36 * (W a).b₂ * (W a).b₄ - 216 * (W a).b₆) - 864 * t
    rw [hb2 t, hb4 t, hb6 t]
    ring
  have hΔ : ∀ t : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).Δ = (W a).Δ + (W a).c₆ * t - 432 * t ^ 2 := by
    intro t
    show - (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₂ ^ 2 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₈ - 8 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₄ ^ 3 - 27 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₆ ^ 2 + 9 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₂ * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₄ * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).b₆ =
        (- (W a).b₂ ^ 2 * (W a).b₈ - 8 * (W a).b₄ ^ 3 - 27 * (W a).b₆ ^ 2 + 9 * (W a).b₂ * (W a).b₄ * (W a).b₆) +
        (- (W a).b₂ ^ 3 + 36 * (W a).b₂ * (W a).b₄ - 216 * (W a).b₆) * t - 432 * t ^ 2
    rw [hb2 t, hb4 t, hb6 t, hb8 t]
    ring
  have hrel : 1728 * (W a).Δ = (W a).c₄ ^ 3 - (W a).c₆ ^ 2 := by
    show 1728 * (- (W a).b₂ ^ 2 * (W a).b₈ - 8 * (W a).b₄ ^ 3 - 27 * (W a).b₆ ^ 2 + 9 * (W a).b₂ * (W a).b₄ * (W a).b₆) =
        ((W a).b₂ ^ 2 - 24 * (W a).b₄) ^ 3 - (- (W a).b₂ ^ 3 + 36 * (W a).b₂ * (W a).b₄ - 216 * (W a).b₆) ^ 2
    have h8rel : 4 * (W a).b₈ = (W a).b₂ * (W a).b₆ - (W a).b₄ ^ 2 := by
      show 4 * (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) =
          (a.1 ^ 2 + 4 * a.2.1) * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) - (2 * a.2.2.2.1 + a.1 * a.2.2.1) ^ 2
      ring
    linear_combination (- 432 * (W a).b₂ ^ 2) * h8rel
  have heq : ∀ t : ℚ, ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + t)).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = t) := by
    intro t
    rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + (a.2.2.2.2 + t) ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = t
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have heqa : ((W a).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have h1 : ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₂ = (W a).b₂ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₄ = (W a).b₄ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₆ = (W a).b₆ + 4 * d ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₈ = (W a).b₈ + d * (W a).b₂ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₄ = (W a).c₄ ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ = (W a).c₆ - 864 * d ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).Δ + (W a).c₆ * d - 432 * d ^ 2) := ⟨hb2 d, hb4 d, hb6 d, hb8 d, hc4 d, hc6 d, hΔ d⟩
  have h2 : (((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d) ∧ (d = 0 → ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y ↔ (W a).toAffine.Equation x y)) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y → (W a).toAffine.Equation x y → d = 0) ∧ (∀ d' : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y → (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d')).toAffine.Equation x y → d' = d)) := by
    refine ⟨heq d, ?_, ?_, ?_⟩
    · intro hd
      rw [heq d, heqa, hd]
    · intro heqd heq0
      have h1' : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d := (heq d).mp heqd
      have h2' : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0 := heqa.mp heq0
      linarith
    · intro d' heqd heqd'
      have h1' : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d := (heq d).mp heqd
      have h2' : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d' := (heq d').mp heqd'
      linarith
  have h3 : (1728 * (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).c₄ ^ 3 - ((W a).c₆ - 864 * d) ^ 2 ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = 0 ↔ (W a).Δ + (W a).c₆ * d = 432 * d ^ 2) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ = 0 ↔ (W a).c₆ = 864 * d) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₄ = 0 ↔ (W a).c₄ = 0)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination hrel + 1728 * (hΔ d)
    · rw [hΔ d]
      constructor
      · intro h
        linear_combination h
      · intro h
        linear_combination h
    · rw [hc6 d]
      constructor
      · intro h
        linear_combination h
      · intro h
        linear_combination h
    · rw [hc4 d]
  have h4 : (|(W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ - (W a).Δ| ≤ |(W a).c₆| * |d| + 432 * d ^ 2 ∧ |(W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ - (W a).c₆| = 864 * |d| ∧ |(W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₆ - (W a).b₆| = 4 * |d| ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).toAffine.Equation x y → |d| ≤ (|y| ^ 2 + |a.1| * |x| * |y| + |a.2.2.1| * |y| + |x| ^ 3 + |a.2.1| * x ^ 2 + |a.2.2.2.1| * |x| + |a.2.2.2.2|))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hdiff : (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ - (W a).Δ = (W a).c₆ * d - 432 * d ^ 2 := by
        linear_combination hΔ d
      have g1 := abs_add_le ((W a).c₆ * d) (- (432 * d ^ 2))
      have hsub : ((W a).c₆ * d - 432 * d ^ 2) = ((W a).c₆ * d) + (- (432 * d ^ 2)) := by ring
      rw [← hsub] at g1
      have ht1 : |(W a).c₆ * d| = |(W a).c₆| * |d| := abs_mul _ _
      have ht2 : |- (432 * d ^ 2)| = 432 * d ^ 2 := by
        rw [abs_neg, abs_mul, abs_pow, sq_abs]
        norm_num
      rw [hdiff]
      linarith
    · have hdiff : (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ - (W a).c₆ = - (864 * d) := by
        linear_combination hc6 d
      rw [hdiff, abs_neg, abs_mul]
      norm_num
    · have hdiff : (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₆ - (W a).b₆ = 4 * d := by
        linear_combination hb6 d
      rw [hdiff, abs_mul]
      norm_num
    intro heqd
    have hRd : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d := (heq d).mp heqd
    have ht1 : |y ^ 2| = |y| ^ 2 := abs_pow y 2
    have ht2 : |a.1 * x * y| = |a.1| * |x| * |y| := by
      rw [abs_mul, abs_mul]
    have ht3 : |a.2.2.1 * y| = |a.2.2.1| * |y| := abs_mul _ _
    have ht4 : |- x ^ 3| = |x| ^ 3 := by
      rw [abs_neg, abs_pow]
    have ht5 : |- a.2.1 * x ^ 2| = |a.2.1| * x ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, sq_abs]
    have ht6 : |- a.2.2.2.1 * x| = |a.2.2.2.1| * |x| := by
      rw [abs_mul, abs_neg]
    have ht7 : |- a.2.2.2.2| = |a.2.2.2.2| := abs_neg _
    have g1 := abs_add_le (y ^ 2) (a.1 * x * y)
    have g2 := abs_add_le ((y ^ 2 + a.1 * x * y)) (a.2.2.1 * y)
    have g3 := abs_add_le (((y ^ 2 + a.1 * x * y) + a.2.2.1 * y)) (- x ^ 3)
    have g4 := abs_add_le ((((y ^ 2 + a.1 * x * y) + a.2.2.1 * y) + - x ^ 3)) (- a.2.1 * x ^ 2)
    have g5 := abs_add_le (((((y ^ 2 + a.1 * x * y) + a.2.2.1 * y) + - x ^ 3) + - a.2.1 * x ^ 2)) (- a.2.2.2.1 * x)
    have g6 := abs_add_le ((((((y ^ 2 + a.1 * x * y) + a.2.2.1 * y) + - x ^ 3) + - a.2.1 * x ^ 2) + - a.2.2.2.1 * x)) (- a.2.2.2.2)
    have hsum : |((((((y ^ 2 + a.1 * x * y) + a.2.2.1 * y) + - x ^ 3) + - a.2.1 * x ^ 2) + - a.2.2.2.1 * x) + - a.2.2.2.2)| ≤ |y| ^ 2 + |a.1| * |x| * |y| + |a.2.2.1| * |y| + |x| ^ 3 + |a.2.1| * x ^ 2 + |a.2.2.2.1| * |x| + |a.2.2.2.2| := by
      linarith
    have hReq : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = ((((((y ^ 2 + a.1 * x * y) + a.2.2.1 * y) + - x ^ 3) + - a.2.1 * x ^ 2) + - a.2.2.2.1 * x) + - a.2.2.2.2) := by ring
    rw [← hRd, hReq]
    exact hsum
  have h5 : (∀ e : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (d + e))).Δ = (W a).Δ + (W a).c₆ * (d + e) - 432 * (d + e) ^ 2 ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (d + e))).c₆ = (W a).c₆ - 864 * (d + e) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (d + e))).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = d + e)) := by
    intro e
    exact ⟨hΔ (d + e), hc6 (d + e), heq (d + e)⟩
  have h6 : ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).Δ = (W a).Δ - (W a).c₆ * d - 432 * d ^ 2 ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).c₆ = (W a).c₆ + 864 * d ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ + (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).Δ = 2 * (W a).Δ - 864 * d ^ 2 ∧ (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ - (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).Δ = 2 * (W a).c₆ * d ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + (- d))).toAffine.Equation x y ↔ (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = - d)) := by
    refine ⟨?_, ?_, ?_, ?_, heq (- d)⟩
    · linear_combination hΔ (- d)
    · linear_combination hc6 (- d)
    · linear_combination (hΔ d) + (hΔ (- d))
    · linear_combination (hΔ d) - (hΔ (- d))
  have h7 : (((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).Δ ↔ (W a).c₆ * d = 432 * d ^ 2) ∧ (d ≠ 0 → ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).Δ = (W a).Δ ↔ (W a).c₆ = 432 * d)) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ = (W a).c₆ ↔ d = 0) ∧ ((W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).b₆ = (W a).b₆ ↔ d = 0) ∧ (∀ e : ℚ, (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + e)).c₆ = (W (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 + d)).c₆ → e = d)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hΔ d]
      constructor
      · intro h
        linear_combination h
      · intro h
        linear_combination h
    · intro hd
      rw [hΔ d]
      constructor
      · intro h
        have hmul : d * (W a).c₆ = d * (432 * d) := by
          linear_combination h
        exact mul_left_cancel₀ hd hmul
      · intro h
        linear_combination d * h
    · rw [hc6 d]
      constructor
      · intro h
        have hmul : 864 * d = 0 := by
          linear_combination - h
        linarith
      · intro h
        rw [h]
        ring
    · rw [hb6 d]
      constructor
      · intro h
        have hmul : 4 * d = 0 := by
          linear_combination h
        linarith
      · intro h
        rw [h]
        ring
    · intro e he
      rw [hc6 e, hc6 d] at he
      linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
