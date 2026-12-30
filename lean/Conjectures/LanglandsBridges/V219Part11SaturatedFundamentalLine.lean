import Mathlib

theorem Conjectures.LanglandsBridges.V219Part11SaturatedFundamentalLine : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (v : I → PowerSeries k),
      v ≠ 0 →
      ∃ (m : ℕ) (w : I → PowerSeries k),
        (∀ i, v i = PowerSeries.X ^ m * w i) ∧
        (∃ i, IsUnit (w i)) ∧
        (∀ u : I → PowerSeries k,
          ((∃ a : PowerSeries k, a ≠ 0 ∧ ∃ b : PowerSeries k, a • u = b • v) ↔
            ∃ c : PowerSeries k, u = c • w)) ∧
        ∀ (l : ℕ) (z : I → PowerSeries k),
          (∀ i, v i = PowerSeries.X ^ l * z i) →
          (∃ i, IsUnit (z i)) → l = m ∧ z = w) := by
  classical
  intro k I _ _ v hv
  have hXu : ¬ IsUnit (PowerSeries.X : PowerSeries k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have hX0 : ∀ n : ℕ, (PowerSeries.X : PowerSeries k) ^ n ≠ 0 := fun n => pow_ne_zero n PowerSeries.X_ne_zero
  have huniq : ∀ (l m : ℕ) (z w : I → PowerSeries k), (∀ i, PowerSeries.X ^ l * z i = PowerSeries.X ^ m * w i) →
      (∃ i, IsUnit (z i)) → m ≤ l := by
    rintro l m z w h ⟨i, hi⟩
    by_contra hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
    have h1 : z i = PowerSeries.X * (PowerSeries.X ^ d * w i) := by
      apply mul_left_cancel₀ (hX0 l)
      rw [h i]; ring
    rw [h1] at hi
    exact hXu (isUnit_of_mul_isUnit_left hi)
  have hex : ∃ n : ℕ, ¬ ∀ i, PowerSeries.X ^ n ∣ v i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    obtain ⟨n, hn⟩ := (PowerSeries.exists_coeff_ne_zero_iff_ne_zero).mpr hi
    exact ⟨n + 1, fun h => hn (PowerSeries.X_pow_dvd_iff.mp (h i) n (Nat.lt_succ_self n))⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (∀ i, PowerSeries.X ^ m ∣ v i) ∧ ¬ ∀ i, PowerSeries.X ^ (m + 1) ∣ v i := by
    have h0 : Nat.find hex ≠ 0 := fun h => by
      have h1 := Nat.find_spec hex
      rw [h] at h1
      exact h1 fun i => by rw [pow_zero]; exact one_dvd _
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨m, not_not.mp (Nat.find_min hex (by omega)), ?_⟩
    have h1 := Nat.find_spec hex
    rw [hm] at h1
    exact h1
  choose w hw using hm1
  have hwu : ∃ i, IsUnit (w i) := by
    by_contra h
    push Not at h
    refine hm2 fun i => ?_
    have h1 : PowerSeries.X ∣ w i := by
      rw [PowerSeries.X_dvd_iff]
      by_contra h2
      exact h i (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h2))
    rw [hw i, pow_succ]
    exact mul_dvd_mul_left _ h1
  refine ⟨m, w, hw, hwu, fun u => ⟨?_, ?_⟩, fun l z hz hzu => ?_⟩
  · rintro ⟨a, ha, b, hab⟩
    obtain ⟨i0, h0⟩ := hwu
    obtain ⟨y, hy⟩ := h0.exists_right_inv
    refine ⟨u i0 * y, funext fun i => ?_⟩
    have e1 : a * u i = b * v i := congrFun hab i
    have e2 : a * u i0 = b * v i0 := congrFun hab i0
    rw [hw] at e1 e2
    apply mul_left_cancel₀ ha
    change a * u i = a * (u i0 * y * w i)
    linear_combination e1 - y * w i * e2 - b * PowerSeries.X ^ m * w i * hy
  · rintro ⟨c, rfl⟩
    refine ⟨PowerSeries.X ^ m, hX0 m, c, funext fun i => ?_⟩
    change PowerSeries.X ^ m * (c * w i) = c * v i
    rw [hw i]; ring
  · have h1 : ∀ i, PowerSeries.X ^ l * z i = PowerSeries.X ^ m * w i := fun i => (hz i).symm.trans (hw i)
    have h2 : l = m := le_antisymm (huniq m l w z (fun i => (h1 i).symm) hwu) (huniq l m z w h1 hzu)
    refine ⟨h2, funext fun i => ?_⟩
    have h3 := h1 i
    rw [h2] at h3
    exact mul_left_cancel₀ (hX0 m) h3
