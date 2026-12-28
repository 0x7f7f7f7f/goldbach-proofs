import Mathlib

theorem Conjectures.CenterManuscripts.BurdockCelandineFumitory : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y u v : ℚ), (x ≠ 0 → u = 1 / x → v = y / x ^ 2 → (W a).toAffine.Equation x y → (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) ∧ u ≠ 0 ∧ x = 1 / u ∧ y = v / u ^ 2 ∧ (v = 0 ↔ y = 0) ∧ u * v = y / x ^ 3 ∧ (0 < u ↔ 0 < x)) ∧ (u ≠ 0 → ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) ↔ (W a).toAffine.Equation (1 / u) (v / u ^ 2))) ∧ ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) → v ^ 2 - u = u * (- a.1 * v - a.2.2.1 * u * v + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3) ∧ v * (v + a.1 * u + a.2.2.1 * u ^ 2) = u * (1 + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3) ∧ (u = 0 → v = 0) ∧ (v ≠ 0 → u ≠ 0) ∧ (v = 0 → u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4 = 0) ∧ (v = 0 → u ≠ 0 → 1 + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3 = 0)) ∧ ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) → |v ^ 2 - u| ≤ |u| * (|a.1| * |v| + |a.2.2.1| * |u| * |v| + |a.2.1| * |u| + |a.2.2.2.1| * u ^ 2 + |a.2.2.2.2| * |u| ^ 3)) ∧ (∀ u' v' : ℚ, u ≠ 0 → u' ≠ 0 → 1 / u = 1 / u' → v / u ^ 2 = v' / u' ^ 2 → u = u' ∧ v = v') ∧ (x ≠ 0 → u = 1 / x → v = y / x ^ 2 → ((W a).toAffine.Equation x y ↔ (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4))) ∧ ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) → u ≠ 0 → (W a).toAffine.Equation (1 / u) (v / u ^ 2) ∧ 1 / (1 / u) = u ∧ (v / u ^ 2) / (1 / u) ^ 2 = v)) := by
  intro W a x y u v
  have hres : ∀ p q : ℚ, (W a).toAffine.Equation p q ↔
      q ^ 2 + a.1 * p * q + a.2.2.1 * q - p ^ 3 - a.2.1 * p ^ 2 - a.2.2.2.1 * p - a.2.2.2.2 = 0 := by
    intro p q
    rw [WeierstrassCurve.Affine.equation_iff]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have h6 : (x ≠ 0 → u = 1 / x → v = y / x ^ 2 → ((W a).toAffine.Equation x y ↔ (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4))) := by
    intro hx hu hv
    have hid : (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v - u - a.2.1 * u ^ 2 - a.2.2.2.1 * u ^ 3 - a.2.2.2.2 * u ^ 4) = (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) / x ^ 4 := by
      rw [hu, hv]
      field_simp
    constructor
    · intro heq
      have hr : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0 := (hres x y).mp heq
      rw [hr] at hid
      have hzero : (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v - u - a.2.1 * u ^ 2 - a.2.2.2.1 * u ^ 3 - a.2.2.2.2 * u ^ 4) = 0 := by
        rw [hid]
        ring
      linear_combination hzero
    · intro hE
      have hzero : (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v - u - a.2.1 * u ^ 2 - a.2.2.2.1 * u ^ 3 - a.2.2.2.2 * u ^ 4) = 0 := by
        linear_combination hE
      rw [hzero] at hid
      have hr : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) = 0 := by
        have hmul : (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) / x ^ 4 * x ^ 4 = 0 := by
          rw [← hid]
          ring
        rw [div_mul_cancel₀ _ (pow_ne_zero 4 hx)] at hmul
        exact hmul
      exact (hres x y).mpr hr
  have h2 : (u ≠ 0 → ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) ↔ (W a).toAffine.Equation (1 / u) (v / u ^ 2))) := by
    intro hu
    have hid : (v / u ^ 2) ^ 2 + a.1 * (1 / u) * (v / u ^ 2) + a.2.2.1 * (v / u ^ 2) - (1 / u) ^ 3 -
        a.2.1 * (1 / u) ^ 2 - a.2.2.2.1 * (1 / u) - a.2.2.2.2 = (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v - u - a.2.1 * u ^ 2 - a.2.2.2.1 * u ^ 3 - a.2.2.2.2 * u ^ 4) / u ^ 4 := by
      field_simp
    constructor
    · intro hE
      have hzero : (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v - u - a.2.1 * u ^ 2 - a.2.2.2.1 * u ^ 3 - a.2.2.2.2 * u ^ 4) = 0 := by
        linear_combination hE
      apply (hres (1 / u) (v / u ^ 2)).mpr
      rw [hid, hzero]
      ring
    · intro heq
      have hr := (hres (1 / u) (v / u ^ 2)).mp heq
      rw [hid] at hr
      have hzero : (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v - u - a.2.1 * u ^ 2 - a.2.2.2.1 * u ^ 3 - a.2.2.2.2 * u ^ 4) = 0 := by
        have hmul : (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v - u - a.2.1 * u ^ 2 - a.2.2.2.1 * u ^ 3 - a.2.2.2.2 * u ^ 4) / u ^ 4 * u ^ 4 = 0 := by
          rw [hr]
          ring
        rw [div_mul_cancel₀ _ (pow_ne_zero 4 hu)] at hmul
        exact hmul
      linear_combination hzero
  have h1 : (x ≠ 0 → u = 1 / x → v = y / x ^ 2 → (W a).toAffine.Equation x y → (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) ∧ u ≠ 0 ∧ x = 1 / u ∧ y = v / u ^ 2 ∧ (v = 0 ↔ y = 0) ∧ u * v = y / x ^ 3 ∧ (0 < u ↔ 0 < x)) := by
    intro hx hu hv heq
    have hE : (v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) := (h6 hx hu hv).mp heq
    have hune : u ≠ 0 := by
      rw [hu]
      exact div_ne_zero (by norm_num) hx
    refine ⟨hE, hune, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu]
      field_simp
    · rw [hu, hv]
      field_simp
    · rw [hv, div_eq_zero_iff]
      simp [hx]
    · rw [hu, hv]
      field_simp
    · rw [hu]
      constructor
      · intro h
        by_contra hx2
        push_neg at hx2
        rcases hx2.eq_or_lt with rfl | hxneg
        · simp at h
        · have hneg := div_neg_of_pos_of_neg (by norm_num : (0 : ℚ) < 1) hxneg
          linarith
      · intro h
        exact div_pos (by norm_num) h
  have h3 : ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) → v ^ 2 - u = u * (- a.1 * v - a.2.2.1 * u * v + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3) ∧ v * (v + a.1 * u + a.2.2.1 * u ^ 2) = u * (1 + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3) ∧ (u = 0 → v = 0) ∧ (v ≠ 0 → u ≠ 0) ∧ (v = 0 → u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4 = 0) ∧ (v = 0 → u ≠ 0 → 1 + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3 = 0)) := by
    intro hE
    have hfact : v ^ 2 - u = u * (- a.1 * v - a.2.2.1 * u * v + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3) := by
      linear_combination hE
    have hu0 : u = 0 → v = 0 := by
      intro huz
      have hv2 : v ^ 2 = 0 := by
        rw [huz] at hE
        linear_combination hE
      exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hv2
    refine ⟨hfact, ?_, hu0, ?_, ?_, ?_⟩
    · linear_combination hE
    · intro hvne huz
      exact hvne (hu0 huz)
    · intro hvz
      rw [hvz] at hE
      linear_combination - hE
    · intro hvz hune
      have hval : u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4 = 0 := by
        rw [hvz] at hE
        linear_combination - hE
      exact mul_left_cancel₀ hune (by linear_combination hval)
  have h4 : ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) → |v ^ 2 - u| ≤ |u| * (|a.1| * |v| + |a.2.2.1| * |u| * |v| + |a.2.1| * |u| + |a.2.2.2.1| * u ^ 2 + |a.2.2.2.2| * |u| ^ 3)) := by
    intro hE
    have hfact : v ^ 2 - u = u * (- a.1 * v - a.2.2.1 * u * v + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3) := (h3 hE).1
    have ht1 : |(- a.1 * v)| = |a.1| * |v| := by
      rw [abs_mul, abs_neg]
    have ht2 : |(- a.2.2.1 * u * v)| = |a.2.2.1| * |u| * |v| := by
      rw [abs_mul, abs_mul, abs_neg]
    have ht3 : |a.2.1 * u| = |a.2.1| * |u| := abs_mul _ _
    have ht4 : |a.2.2.2.1 * u ^ 2| = |a.2.2.2.1| * u ^ 2 := by
      rw [abs_mul, abs_pow, sq_abs]
    have ht5 : |a.2.2.2.2 * u ^ 3| = |a.2.2.2.2| * |u| ^ 3 := by
      rw [abs_mul, abs_pow]
    have habs : |(- a.1 * v - a.2.2.1 * u * v + a.2.1 * u + a.2.2.2.1 * u ^ 2 + a.2.2.2.2 * u ^ 3)| ≤ |a.1| * |v| + |a.2.2.1| * |u| * |v| + |a.2.1| * |u| +
        |a.2.2.2.1| * u ^ 2 + |a.2.2.2.2| * |u| ^ 3 := by
      have g1 := abs_add_le (- a.1 * v - a.2.2.1 * u * v + a.2.1 * u + a.2.2.2.1 * u ^ 2) (a.2.2.2.2 * u ^ 3)
      have g2 := abs_add_le (- a.1 * v - a.2.2.1 * u * v + a.2.1 * u) (a.2.2.2.1 * u ^ 2)
      have g3 := abs_add_le (- a.1 * v - a.2.2.1 * u * v) (a.2.1 * u)
      have g4 := abs_add_le (- a.1 * v) (- a.2.2.1 * u * v)
      have hsub : (- a.1 * v - a.2.2.1 * u * v) = (- a.1 * v) + (- a.2.2.1 * u * v) := by ring
      rw [← hsub] at g4
      linarith
    rw [hfact, abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg u)
  have h5 : (∀ u' v' : ℚ, u ≠ 0 → u' ≠ 0 → 1 / u = 1 / u' → v / u ^ 2 = v' / u' ^ 2 → u = u' ∧ v = v') := by
    intro u' v' hu hu' huu hvv
    have hueq : u = u' := by
      field_simp at huu
      linarith
    refine ⟨hueq, ?_⟩
    rw [hueq] at hvv
    field_simp at hvv
    linarith
  have h7 : ((v ^ 2 + a.1 * u * v + a.2.2.1 * u ^ 2 * v = u + a.2.1 * u ^ 2 + a.2.2.2.1 * u ^ 3 + a.2.2.2.2 * u ^ 4) → u ≠ 0 → (W a).toAffine.Equation (1 / u) (v / u ^ 2) ∧ 1 / (1 / u) = u ∧ (v / u ^ 2) / (1 / u) ^ 2 = v) := by
    intro hE hu
    refine ⟨(h2 hu).mp hE, ?_, ?_⟩
    · field_simp
    · field_simp
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
