import Mathlib

theorem Conjectures.CenterManuscripts.MugwortNettlePlantain : (let R := fun (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ) => ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2); let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y t u : ℚ), (R a (x + t) (y + u) = R a (x) (y) + (u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3) ∧ ((W a).toAffine.Equation (x + t) (y + u) ↔ R a (x) (y) = - (u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3)) ∧ ((W a).toAffine.Equation (x) (y) ↔ R a (x) (y) = 0)) ∧ (R a (x) (y + u) = R a (x) (y) + u * (u + 2 * y + a.1 * x + a.2.2.1) ∧ ((W a).toAffine.Equation (x) (y) → ((W a).toAffine.Equation (x) (y + u) ↔ u = 0 ∨ u = - (2 * y + a.1 * x + a.2.2.1))) ∧ ((W a).toAffine.Equation (x) (y) → (W a).toAffine.Equation (x) (y + u) → |u| ≤ 2 * |y| + |a.1| * |x| + |a.2.2.1|)) ∧ (R a (x + t) (y) = R a (x) (y) + t * ((a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - (3 * x + a.2.1) * t - t ^ 2) ∧ ((W a).toAffine.Equation (x) (y) → ((W a).toAffine.Equation (x + t) (y) ↔ t = 0 ∨ (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - (3 * x + a.2.1) * t - t ^ 2 = 0)) ∧ (R a (x + t) (y) - R a (x - t) (y) = 2 * t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - 2 * t ^ 3)) ∧ ((R a (x) (y + u) - 2 * R a (x) (y) + R a (x) (y - u)) = 2 * u ^ 2 ∧ R a (x + t) (y) - 2 * R a (x) (y) + R a (x - t) (y) = - (6 * x + 2 * a.2.1) * t ^ 2 ∧ (R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y)) = - 6 * t ^ 3 ∧ (R a (x + t) (y + u) - R a (x + t) (y) - R a (x) (y + u) + R a (x) (y)) = a.1 * t * u) ∧ ((t ≠ 0 → u ≠ 0 → a.1 = (R a (x + t) (y + u) - R a (x + t) (y) - R a (x) (y + u) + R a (x) (y)) / (t * u)) ∧ (u ≠ 0 → (R a (x) (y + u) - R a (x) (y - u)) / (2 * u) = 2 * y + a.1 * x + a.2.2.1) ∧ (t ≠ 0 → (R a (x + t) (y) - R a (x - t) (y)) / (2 * t) = (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - t ^ 2) ∧ ((R a (x + t) (y + u) - R a (x + t) (y) - R a (x) (y + u) + R a (x) (y)) = 0 ↔ a.1 = 0 ∨ t = 0 ∨ u = 0) ∧ (0 ≤ (R a (x) (y + u) - 2 * R a (x) (y) + R a (x) (y - u)) ∧ ((R a (x) (y + u) - 2 * R a (x) (y) + R a (x) (y - u)) = 0 ↔ u = 0))) ∧ ((∀ t' u' : ℚ, R a ((x + t) + t') ((y + u) + u') = R a (x + t) (y + u) + (u' * (2 * (y + u) + a.1 * (x + t) + a.2.2.1) + u' ^ 2 + t' * (a.1 * (y + u) - 3 * (x + t) ^ 2 - 2 * a.2.1 * (x + t) - a.2.2.2.1) + a.1 * t' * u' - (3 * (x + t) + a.2.1) * t' ^ 2 - t' ^ 3) ∧ R a ((x + t) + t') ((y + u) + u') = R a (x) (y) + ((u + u') * (2 * (y) + a.1 * (x) + a.2.2.1) + (u + u') ^ 2 + (t + t') * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * (t + t') * (u + u') - (3 * (x) + a.2.1) * (t + t') ^ 2 - (t + t') ^ 3)) ∧ R a (x + t - t) (y + u - u) = R a (x) (y) ∧ |R a (x + t) (y + u) - R a (x) (y)| ≤ |u * (2 * y + a.1 * x + a.2.2.1)| + |u ^ 2| + |t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1)| + |a.1 * t * u| + |- ((3 * x + a.2.1) * t ^ 2)| + |- (t ^ 3)|) ∧ ((0 < t → (R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y)) < 0) ∧ (t < 0 → 0 < (R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y))) ∧ ((R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y)) = 0 ↔ t = 0) ∧ ((W a).toAffine.Equation (x) (y) → (W a).toAffine.Equation (x + t) (y + u) → (u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3) = 0) ∧ ((u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3) = 0 → ((W a).toAffine.Equation (x + t) (y + u) ↔ (W a).toAffine.Equation (x) (y))))) := by
  intro R W a x y t u
  have hincat : ∀ X Y T U : ℚ, R a (X + T) (Y + U) = R a X Y + (U * (2 * (Y) + a.1 * (X) + a.2.2.1) + U ^ 2 + T * (a.1 * (Y) - 3 * (X) ^ 2 - 2 * a.2.1 * (X) - a.2.2.2.1) + a.1 * T * U - (3 * (X) + a.2.1) * T ^ 2 - T ^ 3) := by
    intro X Y T U
    show ((Y + U) ^ 2 + a.1 * (X + T) * (Y + U) + a.2.2.1 * (Y + U) - (X + T) ^ 3 - a.2.1 * (X + T) ^ 2 - a.2.2.2.1 * (X + T) - a.2.2.2.2) = ((Y) ^ 2 + a.1 * (X) * (Y) + a.2.2.1 * (Y) - (X) ^ 3 - a.2.1 * (X) ^ 2 - a.2.2.2.1 * (X) - a.2.2.2.2) + (U * (2 * (Y) + a.1 * (X) + a.2.2.1) + U ^ 2 + T * (a.1 * (Y) - 3 * (X) ^ 2 - 2 * a.2.1 * (X) - a.2.2.2.1) + a.1 * T * U - (3 * (X) + a.2.1) * T ^ 2 - T ^ 3)
    ring
  have hinc : ∀ T U : ℚ, R a (x + T) (y + U) = R a (x) (y) + (U * (2 * (y) + a.1 * (x) + a.2.2.1) + U ^ 2 + T * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * T * U - (3 * (x) + a.2.1) * T ^ 2 - T ^ 3) := by
    intro T U
    exact hincat x y T U
  have heq : ∀ X Y : ℚ, ((W a).toAffine.Equation (X) (Y) ↔ R a X Y = 0) := by
    intro X Y
    rw [WeierstrassCurve.Affine.equation_iff]
    show Y ^ 2 + a.1 * X * Y + a.2.2.1 * Y = X ^ 3 + a.2.1 * X ^ 2 + a.2.2.2.1 * X + a.2.2.2.2 ↔ ((Y) ^ 2 + a.1 * (X) * (Y) + a.2.2.1 * (Y) - (X) ^ 3 - a.2.1 * (X) ^ 2 - a.2.2.2.1 * (X) - a.2.2.2.2) = 0
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have hy : R a (x) (y + u) = R a (x) (y) + u * (u + 2 * y + a.1 * x + a.2.2.1) := by
    show ((y + u) ^ 2 + a.1 * (x) * (y + u) + a.2.2.1 * (y + u) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) = ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) + u * (u + 2 * y + a.1 * x + a.2.2.1)
    ring
  have hx : R a (x + t) (y) = R a (x) (y) + t * ((a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - (3 * x + a.2.1) * t - t ^ 2) := by
    show ((y) ^ 2 + a.1 * (x + t) * (y) + a.2.2.1 * (y) - (x + t) ^ 3 - a.2.1 * (x + t) ^ 2 - a.2.2.2.1 * (x + t) - a.2.2.2.2) = ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) + t * ((a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - (3 * x + a.2.1) * t - t ^ 2)
    ring
  have hcentx : R a (x + t) (y) - R a (x - t) (y) = 2 * t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - 2 * t ^ 3 := by
    show ((y) ^ 2 + a.1 * (x + t) * (y) + a.2.2.1 * (y) - (x + t) ^ 3 - a.2.1 * (x + t) ^ 2 - a.2.2.2.1 * (x + t) - a.2.2.2.2) - ((y) ^ 2 + a.1 * (x - t) * (y) + a.2.2.1 * (y) - (x - t) ^ 3 - a.2.1 * (x - t) ^ 2 - a.2.2.2.1 * (x - t) - a.2.2.2.2) = 2 * t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - 2 * t ^ 3
    ring
  have hdy2 : (R a (x) (y + u) - 2 * R a (x) (y) + R a (x) (y - u)) = 2 * u ^ 2 := by
    show ((y + u) ^ 2 + a.1 * (x) * (y + u) + a.2.2.1 * (y + u) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) - 2 * ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) + ((y - u) ^ 2 + a.1 * (x) * (y - u) + a.2.2.1 * (y - u) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) = 2 * u ^ 2
    ring
  have hdx2 : R a (x + t) (y) - 2 * R a (x) (y) + R a (x - t) (y) = - (6 * x + 2 * a.2.1) * t ^ 2 := by
    show ((y) ^ 2 + a.1 * (x + t) * (y) + a.2.2.1 * (y) - (x + t) ^ 3 - a.2.1 * (x + t) ^ 2 - a.2.2.2.1 * (x + t) - a.2.2.2.2) - 2 * ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) + ((y) ^ 2 + a.1 * (x - t) * (y) + a.2.2.1 * (y) - (x - t) ^ 3 - a.2.1 * (x - t) ^ 2 - a.2.2.2.1 * (x - t) - a.2.2.2.2) = - (6 * x + 2 * a.2.1) * t ^ 2
    ring
  have hdx3 : (R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y)) = - 6 * t ^ 3 := by
    show ((y) ^ 2 + a.1 * (x + 3 * t) * (y) + a.2.2.1 * (y) - (x + 3 * t) ^ 3 - a.2.1 * (x + 3 * t) ^ 2 - a.2.2.2.1 * (x + 3 * t) - a.2.2.2.2) - 3 * ((y) ^ 2 + a.1 * (x + 2 * t) * (y) + a.2.2.1 * (y) - (x + 2 * t) ^ 3 - a.2.1 * (x + 2 * t) ^ 2 - a.2.2.2.1 * (x + 2 * t) - a.2.2.2.2) + 3 * ((y) ^ 2 + a.1 * (x + t) * (y) + a.2.2.1 * (y) - (x + t) ^ 3 - a.2.1 * (x + t) ^ 2 - a.2.2.2.1 * (x + t) - a.2.2.2.2) - ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) = - 6 * t ^ 3
    ring
  have hmix : (R a (x + t) (y + u) - R a (x + t) (y) - R a (x) (y + u) + R a (x) (y)) = a.1 * t * u := by
    show ((y + u) ^ 2 + a.1 * (x + t) * (y + u) + a.2.2.1 * (y + u) - (x + t) ^ 3 - a.2.1 * (x + t) ^ 2 - a.2.2.2.1 * (x + t) - a.2.2.2.2) - ((y) ^ 2 + a.1 * (x + t) * (y) + a.2.2.1 * (y) - (x + t) ^ 3 - a.2.1 * (x + t) ^ 2 - a.2.2.2.1 * (x + t) - a.2.2.2.2) - ((y + u) ^ 2 + a.1 * (x) * (y + u) + a.2.2.1 * (y + u) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) + ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) = a.1 * t * u
    ring
  have hcenty : R a (x) (y + u) - R a (x) (y - u) = 2 * u * (2 * y + a.1 * x + a.2.2.1) := by
    show ((y + u) ^ 2 + a.1 * (x) * (y + u) + a.2.2.1 * (y + u) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) - ((y - u) ^ 2 + a.1 * (x) * (y - u) + a.2.2.1 * (y - u) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) = 2 * u * (2 * y + a.1 * x + a.2.2.1)
    ring
  have h1 : (R a (x + t) (y + u) = R a (x) (y) + (u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3) ∧ ((W a).toAffine.Equation (x + t) (y + u) ↔ R a (x) (y) = - (u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3)) ∧ ((W a).toAffine.Equation (x) (y) ↔ R a (x) (y) = 0)) := by
    refine ⟨hinc t u, ?_, heq x y⟩
    rw [heq (x + t) (y + u), hinc t u]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have h2 : (R a (x) (y + u) = R a (x) (y) + u * (u + 2 * y + a.1 * x + a.2.2.1) ∧ ((W a).toAffine.Equation (x) (y) → ((W a).toAffine.Equation (x) (y + u) ↔ u = 0 ∨ u = - (2 * y + a.1 * x + a.2.2.1))) ∧ ((W a).toAffine.Equation (x) (y) → (W a).toAffine.Equation (x) (y + u) → |u| ≤ 2 * |y| + |a.1| * |x| + |a.2.2.1|)) := by
    refine ⟨hy, ?_, ?_⟩
    · intro hxy
      have h0 : R a (x) (y) = 0 := (heq x y).mp hxy
      rw [heq x (y + u), hy, h0]
      constructor
      · intro h
        have hmul : u * (u + 2 * y + a.1 * x + a.2.2.1) = 0 := by
          linear_combination h
        rcases mul_eq_zero.mp hmul with h' | h'
        · exact Or.inl h'
        · right
          linear_combination h'
      · intro h
        rcases h with h' | h'
        · rw [h']
          ring
        · have h'' : u + 2 * y + a.1 * x + a.2.2.1 = 0 := by
            linear_combination h'
          rw [h'']
          ring
    · intro hxy hxyu
      have h0 : R a (x) (y) = 0 := (heq x y).mp hxy
      have h1' : R a (x) (y + u) = 0 := (heq x (y + u)).mp hxyu
      rw [hy, h0] at h1'
      have hmul : u * (u + 2 * y + a.1 * x + a.2.2.1) = 0 := by
        linear_combination h1'
      rcases mul_eq_zero.mp hmul with h' | h'
      · rw [h']
        simp only [abs_zero]
        positivity
      · have hu : u = - (2 * y + a.1 * x + a.2.2.1) := by
          linear_combination h'
        rw [hu, abs_neg]
        have g1 := abs_add_le (2 * y + a.1 * x) a.2.2.1
        have g2 := abs_add_le (2 * y) (a.1 * x)
        have ht1 : |2 * y| = 2 * |y| := by
          rw [abs_mul]
          norm_num
        have ht2 : |a.1 * x| = |a.1| * |x| := abs_mul _ _
        linarith
  have h3 : (R a (x + t) (y) = R a (x) (y) + t * ((a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - (3 * x + a.2.1) * t - t ^ 2) ∧ ((W a).toAffine.Equation (x) (y) → ((W a).toAffine.Equation (x + t) (y) ↔ t = 0 ∨ (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - (3 * x + a.2.1) * t - t ^ 2 = 0)) ∧ (R a (x + t) (y) - R a (x - t) (y) = 2 * t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - 2 * t ^ 3)) := by
    refine ⟨hx, ?_, hcentx⟩
    intro hxy
    have h0 : R a (x) (y) = 0 := (heq x y).mp hxy
    rw [heq (x + t) y, hx, h0]
    constructor
    · intro h
      have hmul : t * ((a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - (3 * x + a.2.1) * t - t ^ 2) = 0 := by
        linear_combination h
      exact mul_eq_zero.mp hmul
    · intro h
      rcases h with h' | h'
      · rw [h']
        ring
      · rw [h']
        ring
  have h4 : ((R a (x) (y + u) - 2 * R a (x) (y) + R a (x) (y - u)) = 2 * u ^ 2 ∧ R a (x + t) (y) - 2 * R a (x) (y) + R a (x - t) (y) = - (6 * x + 2 * a.2.1) * t ^ 2 ∧ (R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y)) = - 6 * t ^ 3 ∧ (R a (x + t) (y + u) - R a (x + t) (y) - R a (x) (y + u) + R a (x) (y)) = a.1 * t * u) := ⟨hdy2, hdx2, hdx3, hmix⟩
  have h5 : ((t ≠ 0 → u ≠ 0 → a.1 = (R a (x + t) (y + u) - R a (x + t) (y) - R a (x) (y + u) + R a (x) (y)) / (t * u)) ∧ (u ≠ 0 → (R a (x) (y + u) - R a (x) (y - u)) / (2 * u) = 2 * y + a.1 * x + a.2.2.1) ∧ (t ≠ 0 → (R a (x + t) (y) - R a (x - t) (y)) / (2 * t) = (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1) - t ^ 2) ∧ ((R a (x + t) (y + u) - R a (x + t) (y) - R a (x) (y + u) + R a (x) (y)) = 0 ↔ a.1 = 0 ∨ t = 0 ∨ u = 0) ∧ (0 ≤ (R a (x) (y + u) - 2 * R a (x) (y) + R a (x) (y - u)) ∧ ((R a (x) (y + u) - 2 * R a (x) (y) + R a (x) (y - u)) = 0 ↔ u = 0))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ht hu
      rw [eq_div_iff (mul_ne_zero ht hu), hmix]
      ring
    · intro hu
      rw [div_eq_iff (mul_ne_zero (by norm_num) hu), hcenty]
      ring
    · intro ht
      rw [div_eq_iff (mul_ne_zero (by norm_num) ht), hcentx]
      ring
    · rw [hmix]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
        · exact Or.inr (Or.inr h')
      · intro h
        rcases h with h' | h' | h'
        · rw [h']
          ring
        · rw [h']
          ring
        · rw [h']
          ring
    · rw [hdy2]
      positivity
    · rw [hdy2]
      constructor
      · intro h
        have hsq : u ^ 2 = 0 := by
          linarith
        exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq
      · intro h
        rw [h]
        ring
  have h6 : ((∀ t' u' : ℚ, R a ((x + t) + t') ((y + u) + u') = R a (x + t) (y + u) + (u' * (2 * (y + u) + a.1 * (x + t) + a.2.2.1) + u' ^ 2 + t' * (a.1 * (y + u) - 3 * (x + t) ^ 2 - 2 * a.2.1 * (x + t) - a.2.2.2.1) + a.1 * t' * u' - (3 * (x + t) + a.2.1) * t' ^ 2 - t' ^ 3) ∧ R a ((x + t) + t') ((y + u) + u') = R a (x) (y) + ((u + u') * (2 * (y) + a.1 * (x) + a.2.2.1) + (u + u') ^ 2 + (t + t') * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * (t + t') * (u + u') - (3 * (x) + a.2.1) * (t + t') ^ 2 - (t + t') ^ 3)) ∧ R a (x + t - t) (y + u - u) = R a (x) (y) ∧ |R a (x + t) (y + u) - R a (x) (y)| ≤ |u * (2 * y + a.1 * x + a.2.2.1)| + |u ^ 2| + |t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1)| + |a.1 * t * u| + |- ((3 * x + a.2.1) * t ^ 2)| + |- (t ^ 3)|) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t' u'
      constructor
      · exact hincat (x + t) (y + u) t' u'
      · have e1 : x + t + t' = x + (t + t') := by ring
        have e2 : y + u + u' = y + (u + u') := by ring
        rw [e1, e2]
        exact hinc (t + t') (u + u')
    · rw [add_sub_cancel_right, add_sub_cancel_right]
    ·
      have g1 := abs_add_le (u * (2 * y + a.1 * x + a.2.2.1)) (u ^ 2)
      have g2 := abs_add_le ((u * (2 * y + a.1 * x + a.2.2.1) + u ^ 2)) (t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1))
      have g3 := abs_add_le (((u * (2 * y + a.1 * x + a.2.2.1) + u ^ 2) + t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1))) (a.1 * t * u)
      have g4 := abs_add_le ((((u * (2 * y + a.1 * x + a.2.2.1) + u ^ 2) + t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1)) + a.1 * t * u)) (- ((3 * x + a.2.1) * t ^ 2))
      have g5 := abs_add_le (((((u * (2 * y + a.1 * x + a.2.2.1) + u ^ 2) + t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1)) + a.1 * t * u) + - ((3 * x + a.2.1) * t ^ 2))) (- (t ^ 3))
      have hsum : |(((((u * (2 * y + a.1 * x + a.2.2.1) + u ^ 2) + t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1)) + a.1 * t * u) + - ((3 * x + a.2.1) * t ^ 2)) + - (t ^ 3))| ≤ |u * (2 * y + a.1 * x + a.2.2.1)| + |u ^ 2| + |t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1)| + |a.1 * t * u| + |- ((3 * x + a.2.1) * t ^ 2)| + |- (t ^ 3)| := by
        linarith
      have hdiff : R a (x + t) (y + u) - R a (x) (y) = (((((u * (2 * y + a.1 * x + a.2.2.1) + u ^ 2) + t * (a.1 * y - 3 * x ^ 2 - 2 * a.2.1 * x - a.2.2.2.1)) + a.1 * t * u) + - ((3 * x + a.2.1) * t ^ 2)) + - (t ^ 3)) := by
        have h := hinc t u
        linear_combination h
      rw [hdiff]
      exact hsum
  have h7 : ((0 < t → (R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y)) < 0) ∧ (t < 0 → 0 < (R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y))) ∧ ((R a (x + 3 * t) (y) - 3 * R a (x + 2 * t) (y) + 3 * R a (x + t) (y) - R a (x) (y)) = 0 ↔ t = 0) ∧ ((W a).toAffine.Equation (x) (y) → (W a).toAffine.Equation (x + t) (y + u) → (u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3) = 0) ∧ ((u * (2 * (y) + a.1 * (x) + a.2.2.1) + u ^ 2 + t * (a.1 * (y) - 3 * (x) ^ 2 - 2 * a.2.1 * (x) - a.2.2.2.1) + a.1 * t * u - (3 * (x) + a.2.1) * t ^ 2 - t ^ 3) = 0 → ((W a).toAffine.Equation (x + t) (y + u) ↔ (W a).toAffine.Equation (x) (y)))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ht
      rw [hdx3]
      have hpos : 0 < t ^ 3 := pow_pos ht 3
      linarith
    · intro ht
      rw [hdx3]
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero (ne_of_lt ht)
      have hneg : t ^ 3 < 0 := by
        have e : t ^ 3 = t * t ^ 2 := by ring
        rw [e]
        exact mul_neg_of_neg_of_pos ht ht2
      linarith
    · rw [hdx3]
      constructor
      · intro h
        by_contra ht
        have hne : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
        apply hne
        linarith
      · intro h
        rw [h]
        ring
    · intro hxy hxyu
      have h0 : R a (x) (y) = 0 := (heq x y).mp hxy
      have h1' : R a (x + t) (y + u) = 0 := (heq (x + t) (y + u)).mp hxyu
      rw [hinc t u, h0] at h1'
      linear_combination h1'
    · intro hinc0
      rw [heq (x + t) (y + u), heq x y, hinc t u, hinc0]
      simp
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
