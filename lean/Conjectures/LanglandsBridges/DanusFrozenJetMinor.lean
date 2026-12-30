import Mathlib

theorem Conjectures.LanglandsBridges.DanusFrozenJetMinor : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I]
      (A : Matrix I I (PowerSeries k)) (x : I → PowerSeries k) (q : ℕ),
      (A.map PowerSeries.constantCoeff).det ≠ 0 →
      (∀ i, PowerSeries.X^q ∣ A.mulVec x i) →
      (∀ i, PowerSeries.X^q ∣ x i) ∧
        ((∀ i, ∀ j ≥ q, PowerSeries.coeff j (x i) = 0) → x = 0)) := by
  classical
  intro k I _ _ _ A x q hdet hdiv
  have hmap : PowerSeries.constantCoeff A.det = (A.map PowerSeries.constantCoeff).det :=
    RingHom.map_det PowerSeries.constantCoeff A
  have hcc : PowerSeries.constantCoeff A.det ≠ 0 := by
    rw [hmap]
    exact hdet
  have hunit : IsUnit A.det :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hcc)
  have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hunit
  obtain ⟨u, hu⟩ := hAunit
  have hleft : (↑u⁻¹ : Matrix I I (PowerSeries k)) * A = 1 := by
    rw [← hu]
    exact u.inv_mul
  have hx : x = Matrix.mulVec (↑u⁻¹ : Matrix I I (PowerSeries k)) (Matrix.mulVec A x) := by
    rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have hdiv' : ∀ i, PowerSeries.X^q ∣ x i := by
    intro i
    have hxi : x i = ∑ j, (↑u⁻¹ : Matrix I I (PowerSeries k)) i j * (Matrix.mulVec A x) j := by
      conv_lhs => rw [hx]
      exact Matrix.mulVec_apply_eq_sum _ _ _
    rw [hxi]
    exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdiv j) _)
  refine ⟨hdiv', ?_⟩
  intro hcoeff
  funext i
  obtain ⟨c, hc⟩ := hdiv' i
  have hc0 : c = 0 := by
    ext n
    rw [← PowerSeries.coeff_X_pow_mul c q n, ← hc, hcoeff i (n + q) (by omega)]
    simp
  rw [hc, hc0, mul_zero]
  rfl
