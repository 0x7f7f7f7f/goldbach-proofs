import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.CenterManuscripts.ChamomileVervainHyssop : (let R := fun (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ) => ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2); let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, ∃ u : ℚ, (0 < u ∧ (∃ m1 m2 m3 m4 m6 : ℤ, u * a.1 = (m1 : ℚ) ∧ u ^ 2 * a.2.1 = (m2 : ℚ) ∧ u ^ 3 * a.2.2.1 = (m3 : ℚ) ∧ u ^ 4 * a.2.2.2.1 = (m4 : ℚ) ∧ u ^ 6 * a.2.2.2.2 = (m6 : ℚ)) ∧ ((W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).Δ ≠ 0 ↔ (W a).Δ ≠ 0) ∧ ((W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).c₄ = 0 ↔ (W a).c₄ = 0) ∧ ((W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).c₆ = 0 ↔ (W a).c₆ = 0) ∧ (∃ M : ℤ, (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).Δ = (M : ℚ)) ∧ (∃ M : ℤ, (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).c₄ = (M : ℚ)) ∧ (∃ M : ℤ, (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).c₆ = (M : ℚ)) ∧ (∀ x y : ℚ, R (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2) (u ^ 2 * x) (u ^ 3 * y) = u ^ 6 * R a x y) ∧ (∀ x y : ℚ, (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).toAffine.Equation (u ^ 2 * x) (u ^ 3 * y) ↔ (W a).toAffine.Equation x y) ∧ (∀ X Y : ℚ, (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).toAffine.Equation X Y ↔ (W a).toAffine.Equation (X / u ^ 2) (Y / u ^ 3)))) := by
  intro R W a
  let D : ℕ := a.1.den * a.2.1.den * a.2.2.1.den * a.2.2.2.1.den * a.2.2.2.2.den
  let u : ℚ := D
  have hu : 0 < u := by
    dsimp [u,D]
    have hp0 := Rat.den_pos a.1
    have hp1 := Rat.den_pos a.2.1
    have hp2 := Rat.den_pos a.2.2.1
    have hp3 := Rat.den_pos a.2.2.2.1
    have hp4 := Rat.den_pos a.2.2.2.2
    positivity
  have hi (z : ℚ) (k : ℕ) (hz : z.den ∣ D) : ∃ m : ℤ, u ^ (k+1) * z = (m : ℚ) := by
    obtain ⟨c,hc⟩ := hz
    refine ⟨(D : ℤ)^k * c * z.num, ?_⟩
    have he := (div_eq_iff (Nat.cast_ne_zero.mpr (Rat.den_pos z).ne' : (z.den : ℚ) ≠ 0)).mp (Rat.num_div_den z)
    dsimp [u]
    push_cast
    rw [he,hc]
    push_cast
    ring
  obtain ⟨m1,h1⟩ := hi a.1 0 ⟨a.2.1.den * a.2.2.1.den * a.2.2.2.1.den * a.2.2.2.2.den,by unfold D; ring⟩
  obtain ⟨m2,h2⟩ := hi a.2.1 1 ⟨a.1.den * a.2.2.1.den * a.2.2.2.1.den * a.2.2.2.2.den,by unfold D; ring⟩
  obtain ⟨m3,h3⟩ := hi a.2.2.1 2 ⟨a.1.den * a.2.1.den * a.2.2.2.1.den * a.2.2.2.2.den,by unfold D; ring⟩
  obtain ⟨m4,h4⟩ := hi a.2.2.2.1 3 ⟨a.1.den * a.2.1.den * a.2.2.1.den * a.2.2.2.2.den,by unfold D; ring⟩
  obtain ⟨m6,h6⟩ := hi a.2.2.2.2 5 ⟨a.1.den * a.2.1.den * a.2.2.1.den * a.2.2.2.1.den,by unfold D; ring⟩
  norm_num at h1 h2 h3 h4 h6
  let b : ℚ × ℚ × ℚ × ℚ × ℚ := (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)
  let Z : WeierstrassCurve ℤ := ⟨m1,m2,m3,m4,m6⟩
  have hm : W b = Z.map (Int.castRingHom ℚ) := by
    dsimp only [b]
    rw [h1,h2,h3,h4,h6]
    rfl
  have hΔ : (W b).Δ = u ^ 12 * (W a).Δ := by
    simp only [W,b,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hc₄ : (W b).c₄ = u ^ 4 * (W a).c₄ := by
    simp only [W,b,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hc₆ : (W b).c₆ = u ^ 6 * (W a).c₆ := by
    simp only [W,b,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hr (x y : ℚ) : R b (u ^ 2 * x) (u ^ 3 * y) = u ^ 6 * R a x y := by
    dsimp [R,b]
    ring
  have he (c : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ) : (W c).toAffine.Equation x y ↔ R c x y = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [sub_add_eq_sub_sub]
    rfl
  have hxy (x y : ℚ) : (W b).toAffine.Equation (u^2*x) (u^3*y) ↔ (W a).toAffine.Equation x y := by
    rw [he,he,hr]
    simp [hu.ne']
  refine ⟨u,hu,⟨m1,m2,m3,m4,m6,h1,h2,h3,h4,h6⟩,?_,?_,?_,⟨Z.Δ,?_⟩,⟨Z.c₄,?_⟩,⟨Z.c₆,?_⟩,hr,hxy,?_⟩
  · rw [hΔ]; simp [hu.ne']
  · rw [hc₄]; simp [hu.ne']
  · rw [hc₆]; simp [hu.ne']
  · rw [hm,WeierstrassCurve.map_Δ] <;> rfl
  · rw [hm,WeierstrassCurve.map_c₄] <;> rfl
  · rw [hm,WeierstrassCurve.map_c₆] <;> rfl
  · intro X Y
    have hv := hxy (X/u^2) (Y/u^3)
    rw [mul_div_cancel₀ X (pow_ne_zero 2 hu.ne'),mul_div_cancel₀ Y (pow_ne_zero 3 hu.ne')] at hv
    exact hv