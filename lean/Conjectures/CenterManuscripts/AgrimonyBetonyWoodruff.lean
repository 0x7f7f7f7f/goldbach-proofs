import Mathlib

theorem Conjectures.CenterManuscripts.AgrimonyBetonyWoodruff : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y t w : ℚ), (y ≠ 0 → t = - x / y → w = - 1 / y → (W a).toAffine.Equation x y → (w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) ∧ w ≠ 0 ∧ x = t / w ∧ y = - 1 / w ∧ (t = 0 ↔ x = 0) ∧ t * w = x / y ^ 2 ∧ (0 < w ↔ y < 0)) ∧ (w ≠ 0 → ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) ↔ (W a).toAffine.Equation (t / w) (- 1 / w))) ∧ ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) → w - t ^ 3 = w * (a.1 * t + a.2.1 * t ^ 2 + a.2.2.1 * w + a.2.2.2.1 * t * w + a.2.2.2.2 * w ^ 2) ∧ w - t ^ 3 - a.1 * t ^ 4 = w * (a.1 ^ 2 * t ^ 2 + a.2.1 * t ^ 2 + a.1 * a.2.1 * t ^ 3 + a.2.2.1 * w + a.1 * a.2.2.1 * t * w + a.2.2.2.1 * t * w + a.1 * a.2.2.2.1 * t ^ 2 * w + a.2.2.2.2 * w ^ 2 + a.1 * a.2.2.2.2 * t * w ^ 2) ∧ (w = 0 → t = 0) ∧ (t ≠ 0 → w ≠ 0) ∧ (t = 0 → w = a.2.2.1 * w ^ 2 + a.2.2.2.2 * w ^ 3) ∧ (t = 0 → w ≠ 0 → 1 = a.2.2.1 * w + a.2.2.2.2 * w ^ 2)) ∧ ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) → |w - t ^ 3| ≤ |w| * (|a.1| * |t| + |a.2.1| * t ^ 2 + |a.2.2.1| * |w| + |a.2.2.2.1| * |t| * |w| + |a.2.2.2.2| * w ^ 2)) ∧ (∀ t' w' : ℚ, w ≠ 0 → w' ≠ 0 → t / w = t' / w' → - 1 / w = - 1 / w' → t = t' ∧ w = w') ∧ (y ≠ 0 → t = - x / y → w = - 1 / y → ((W a).toAffine.Equation x y ↔ (w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3))) ∧ ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) → w ≠ 0 → (W a).toAffine.Equation (t / w) (- 1 / w) ∧ - (t / w) / (- 1 / w) = t ∧ - 1 / (- 1 / w) = w)) := by
  intro W a x y t w
  have hres : ∀ p q : ℚ, (W a).toAffine.Equation p q ↔
      q ^ 2 + a.1 * p * q + a.2.2.1 * q - p ^ 3 - a.2.1 * p ^ 2 - a.2.2.2.1 * p - a.2.2.2.2 = 0 := by
    intro p q
    rw [WeierstrassCurve.Affine.equation_iff]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have h6 : (y ≠ 0 → t = - x / y → w = - 1 / y → ((W a).toAffine.Equation x y ↔ (w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3))) := by
    intro hy ht hw
    have hid : (w - (t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3)) = - (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) / y ^ 3 := by
      rw [ht, hw]
      field_simp
      ring
    constructor
    · intro heq
      have hr : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0 := (hres x y).mp heq
      rw [hr] at hid
      have hzero : (w - (t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3)) = 0 := by
        rw [hid]
        ring
      linear_combination hzero
    · intro hE
      have hzero : (w - (t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3)) = 0 := by
        linear_combination hE
      rw [hzero] at hid
      have hr : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0 := by
        have hmul : - (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0 := by
          have h2 : (- (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) / y ^ 3) * y ^ 3 = 0 := by
            rw [← hid]
            ring
          rw [div_mul_cancel₀ _ (pow_ne_zero 3 hy)] at h2
          exact h2
        linarith
      exact (hres x y).mpr hr
  have h2 : (w ≠ 0 → ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) ↔ (W a).toAffine.Equation (t / w) (- 1 / w))) := by
    intro hw
    have hid : (- 1 / w) ^ 2 + a.1 * (t / w) * (- 1 / w) + a.2.2.1 * (- 1 / w) - (t / w) ^ 3 -
        a.2.1 * (t / w) ^ 2 - a.2.2.2.1 * (t / w) - a.2.2.2.2 = (w - (t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3)) / w ^ 3 := by
      field_simp
      ring
    constructor
    · intro hE
      have hzero : (w - (t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3)) = 0 := by
        linear_combination hE
      apply (hres (t / w) (- 1 / w)).mpr
      rw [hid, hzero]
      ring
    · intro heq
      have hr := (hres (t / w) (- 1 / w)).mp heq
      rw [hid] at hr
      have hzero : (w - (t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3)) = 0 := by
        have hmul : (w - (t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3)) / w ^ 3 * w ^ 3 = 0 := by
          rw [hr]
          ring
        rw [div_mul_cancel₀ _ (pow_ne_zero 3 hw)] at hmul
        exact hmul
      linear_combination hzero
  have h1 : (y ≠ 0 → t = - x / y → w = - 1 / y → (W a).toAffine.Equation x y → (w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) ∧ w ≠ 0 ∧ x = t / w ∧ y = - 1 / w ∧ (t = 0 ↔ x = 0) ∧ t * w = x / y ^ 2 ∧ (0 < w ↔ y < 0)) := by
    intro hy ht hw heq
    have hE : (w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) := (h6 hy ht hw).mp heq
    have hwne : w ≠ 0 := by
      rw [hw]
      exact div_ne_zero (by norm_num) hy
    refine ⟨hE, hwne, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht, hw]
      field_simp
    · rw [hw]
      field_simp
    · rw [ht, div_eq_zero_iff]
      simp [hy]
    · rw [ht, hw]
      field_simp
    · rw [hw]
      constructor
      · intro h
        by_contra hy2
        push_neg at hy2
        rcases hy2.eq_or_lt with rfl | hypos
        · simp at h
        · have hneg := div_neg_of_neg_of_pos (by norm_num : (-1 : ℚ) < 0) hypos
          linarith
      · intro h
        exact div_pos_of_neg_of_neg (by norm_num) h
  have h3 : ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) → w - t ^ 3 = w * (a.1 * t + a.2.1 * t ^ 2 + a.2.2.1 * w + a.2.2.2.1 * t * w + a.2.2.2.2 * w ^ 2) ∧ w - t ^ 3 - a.1 * t ^ 4 = w * (a.1 ^ 2 * t ^ 2 + a.2.1 * t ^ 2 + a.1 * a.2.1 * t ^ 3 + a.2.2.1 * w + a.1 * a.2.2.1 * t * w + a.2.2.2.1 * t * w + a.1 * a.2.2.2.1 * t ^ 2 * w + a.2.2.2.2 * w ^ 2 + a.1 * a.2.2.2.2 * t * w ^ 2) ∧ (w = 0 → t = 0) ∧ (t ≠ 0 → w ≠ 0) ∧ (t = 0 → w = a.2.2.1 * w ^ 2 + a.2.2.2.2 * w ^ 3) ∧ (t = 0 → w ≠ 0 → 1 = a.2.2.1 * w + a.2.2.2.2 * w ^ 2)) := by
    intro hE
    have hfact : w - t ^ 3 = w * (a.1 * t + a.2.1 * t ^ 2 + a.2.2.1 * w + a.2.2.2.1 * t * w + a.2.2.2.2 * w ^ 2) := by
      linear_combination hE
    have hfact2 : w - t ^ 3 - a.1 * t ^ 4 = w * (a.1 ^ 2 * t ^ 2 + a.2.1 * t ^ 2 + a.1 * a.2.1 * t ^ 3 + a.2.2.1 * w + a.1 * a.2.2.1 * t * w + a.2.2.2.1 * t * w + a.1 * a.2.2.2.1 * t ^ 2 * w + a.2.2.2.2 * w ^ 2 + a.1 * a.2.2.2.2 * t * w ^ 2) := by
      linear_combination hE + a.1 * t * hfact
    have hw0 : w = 0 → t = 0 := by
      intro hwz
      have ht3 : t ^ 3 = 0 := by
        rw [hwz] at hE
        linear_combination - hE
      exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp ht3
    refine ⟨hfact, hfact2, hw0, ?_, ?_, ?_⟩
    · intro htne hwz
      exact htne (hw0 hwz)
    · intro htz
      rw [htz] at hE
      linear_combination hE
    · intro htz hwne
      have hval : w = a.2.2.1 * w ^ 2 + a.2.2.2.2 * w ^ 3 := by
        rw [htz] at hE
        linear_combination hE
      exact mul_right_cancel₀ hwne (by linear_combination hval)
  have h4 : ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) → |w - t ^ 3| ≤ |w| * (|a.1| * |t| + |a.2.1| * t ^ 2 + |a.2.2.1| * |w| + |a.2.2.2.1| * |t| * |w| + |a.2.2.2.2| * w ^ 2)) := by
    intro hE
    have hfact : w - t ^ 3 = w * (a.1 * t + a.2.1 * t ^ 2 + a.2.2.1 * w + a.2.2.2.1 * t * w + a.2.2.2.2 * w ^ 2) := (h3 hE).1
    have ht1 : |a.1 * t| = |a.1| * |t| := abs_mul _ _
    have ht2 : |a.2.1 * t ^ 2| = |a.2.1| * t ^ 2 := by
      rw [abs_mul, abs_pow, sq_abs]
    have ht3 : |a.2.2.1 * w| = |a.2.2.1| * |w| := abs_mul _ _
    have ht4 : |a.2.2.2.1 * t * w| = |a.2.2.2.1| * |t| * |w| := by
      rw [abs_mul, abs_mul]
    have ht5 : |a.2.2.2.2 * w ^ 2| = |a.2.2.2.2| * w ^ 2 := by
      rw [abs_mul, abs_pow, sq_abs]
    have habs : |(a.1 * t + a.2.1 * t ^ 2 + a.2.2.1 * w + a.2.2.2.1 * t * w + a.2.2.2.2 * w ^ 2)| ≤ |a.1| * |t| + |a.2.1| * t ^ 2 + |a.2.2.1| * |w| +
        |a.2.2.2.1| * |t| * |w| + |a.2.2.2.2| * w ^ 2 := by
      have g1 := abs_add_le (a.1 * t + a.2.1 * t ^ 2 + a.2.2.1 * w + a.2.2.2.1 * t * w) (a.2.2.2.2 * w ^ 2)
      have g2 := abs_add_le (a.1 * t + a.2.1 * t ^ 2 + a.2.2.1 * w) (a.2.2.2.1 * t * w)
      have g3 := abs_add_le (a.1 * t + a.2.1 * t ^ 2) (a.2.2.1 * w)
      have g4 := abs_add_le (a.1 * t) (a.2.1 * t ^ 2)
      linarith
    rw [hfact, abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg w)
  have h5 : (∀ t' w' : ℚ, w ≠ 0 → w' ≠ 0 → t / w = t' / w' → - 1 / w = - 1 / w' → t = t' ∧ w = w') := by
    intro t' w' hw hw' htw hww
    have hweq : w = w' := by
      field_simp at hww
      linarith
    refine ⟨?_, hweq⟩
    rw [hweq] at htw
    field_simp at htw
    linarith
  have h7 : ((w = t ^ 3 + a.1 * t * w + a.2.1 * t ^ 2 * w + a.2.2.1 * w ^ 2 + a.2.2.2.1 * t * w ^ 2 + a.2.2.2.2 * w ^ 3) → w ≠ 0 → (W a).toAffine.Equation (t / w) (- 1 / w) ∧ - (t / w) / (- 1 / w) = t ∧ - 1 / (- 1 / w) = w) := by
    intro hE hw
    refine ⟨(h2 hw).mp hE, ?_, ?_⟩
    · field_simp
    · field_simp
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
