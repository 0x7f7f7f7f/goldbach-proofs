import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.SingularWeierstrassVariableChangeOrigin : ∀ (k : Type) [Field k] [PerfectField k] (W : WeierstrassCurve k), W.Δ = 0 → ∃ c : WeierstrassCurve.VariableChange k, (c • W).a₃ = 0 ∧ (c • W).a₄ = 0 ∧ (c • W).a₆ = 0 := by
  intro k _ _ W hdW
  have hof : ∀ (V : WeierstrassCurve k) (c : WeierstrassCurve.VariableChange k),
      ((c • V).Δ = 0 → ∃ d : WeierstrassCurve.VariableChange k,
        (d • (c • V)).a₃ = 0 ∧ (d • (c • V)).a₄ = 0 ∧ (d • (c • V)).a₆ = 0) →
      V.Δ = 0 → ∃ d : WeierstrassCurve.VariableChange k,
        (d • V).a₃ = 0 ∧ (d • V).a₄ = 0 ∧ (d • V).a₆ = 0 := by
    intro V c h hd
    obtain ⟨d, hh⟩ := h (by rw [WeierstrassCurve.variableChange_Δ, hd, mul_zero])
    exact ⟨d * c, by rwa [mul_smul]⟩
  have hdouble : ∀ (V : WeierstrassCurve k) [V.IsShortNF] (r : k),
      3 * r ^ 2 = -V.a₄ → V.a₆ + r * V.a₄ + r ^ 3 = 0 →
      ∃ c : WeierstrassCurve.VariableChange k,
        (c • V).a₃ = 0 ∧ (c • V).a₄ = 0 ∧ (c • V).a₆ = 0 := by
    intro V _ r hr he
    refine ⟨⟨1, r, 0, 0⟩, ?_, ?_, ?_⟩ <;>
      simp [WeierstrassCurve.variableChange_def, hr, he]
  have hshort3 : ∀ [CharP k 3] (V : WeierstrassCurve k) [V.IsShortNF], V.Δ = 0 →
      ∃ c : WeierstrassCurve.VariableChange k,
        (c • V).a₃ = 0 ∧ (c • V).a₄ = 0 ∧ (c • V).a₆ = 0 := by
    intro _ V _ hd
    rw [WeierstrassCurve.Δ_of_isShortNF_of_char_three] at hd
    have hz : V.a₄ = 0 := by simpa using hd
    obtain ⟨r, hr⟩ := surjective_frobenius k 3 (-V.a₆)
    change r ^ 3 = _ at hr
    exact hdouble V r (by grind) (by rw [hz, hr]; ring)
  have hchar2 : ∀ [CharP k 2] (V : WeierstrassCurve k), V.IsCharTwoNF → V.Δ = 0 →
      ∃ c : WeierstrassCurve.VariableChange k,
        (c • V).a₃ = 0 ∧ (c • V).a₄ = 0 ∧ (c • V).a₆ = 0 := by
    intro _ V h hd
    cases h with
    | of_j_ne_zero =>
      rw [WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at hd
      refine ⟨1, ?_, ?_, ?_⟩ <;> rw [one_smul]
      · exact V.a₃_of_isCharTwoJNeZeroNF
      · exact V.a₄_of_isCharTwoJNeZeroNF
      · exact hd
    | of_j_eq_zero =>
      rw [WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at hd
      have hz : V.a₃ = 0 := by simpa using hd
      obtain ⟨r, hr⟩ := surjective_frobenius k 2 V.a₄
      obtain ⟨t, ht⟩ := surjective_frobenius k 2 V.a₆
      change r ^ 2 = _ at hr
      change t ^ 2 = _ at ht
      refine ⟨⟨1, r, 0, t⟩, ?_, ?_, ?_⟩ <;>
        simp [WeierstrassCurve.variableChange_def, hz, ← hr, ← ht] <;> grind
  have hchar3 : ∀ [CharP k 3] (V : WeierstrassCurve k), V.IsCharThreeNF → V.Δ = 0 →
      ∃ c : WeierstrassCurve.VariableChange k,
        (c • V).a₃ = 0 ∧ (c • V).a₄ = 0 ∧ (c • V).a₆ = 0 := by
    intro _ V h hd
    cases h with
    | of_j_eq_zero => exact hshort3 V hd
    | of_j_ne_zero =>
      have h1 := V.a₁_of_isCharThreeJNeZeroNF
      have h3 := V.a₃_of_isCharThreeJNeZeroNF
      by_cases he : V.a₂ = 0
      · haveI : V.IsShortNF := ⟨h1, he, h3⟩
        exact hshort3 V hd
      · rw [WeierstrassCurve.Δ_of_isCharThreeJNeZeroNF_of_char_three] at hd
        refine ⟨1, ?_, ?_, ?_⟩ <;> rw [one_smul]
        · exact h3
        · exact V.a₄_of_isCharThreeJNeZeroNF
        · simpa [he] using hd
  have hshort : (2 : k) ≠ 0 → (3 : k) ≠ 0 → ∀ (V : WeierstrassCurve k) [V.IsShortNF],
      V.Δ = 0 → ∃ c : WeierstrassCurve.VariableChange k,
        (c • V).a₃ = 0 ∧ (c • V).a₄ = 0 ∧ (c • V).a₆ = 0 := by
    intro h2 h3 V _ hd
    have h16 : (16 : k) ≠ 0 := by
      rw [show (16 : k) = 2 ^ 4 by ring]
      exact pow_ne_zero _ h2
    rw [WeierstrassCurve.Δ_of_isShortNF, mul_eq_zero] at hd
    replace hd := hd.resolve_left (neg_ne_zero.mpr h16)
    by_cases hz : V.a₄ = 0
    · rw [hz, show (27 : k) = 3 ^ 3 by ring] at hd
      have hz' : V.a₆ = 0 := by simpa [h3] using hd
      exact hdouble V 0 (by rw [hz]; ring) (by rw [hz']; ring)
    · let r := -3 * V.a₆ / (2 * V.a₄)
      have hr : 3 * r ^ 2 = -V.a₄ := by
        unfold r
        field_simp
        linear_combination hd
      apply hdouble V r hr
      have hr' : 3 * V.a₆ + r * (2 * V.a₄) = 0 := by
        rw [div_mul_cancel₀ _ (mul_ne_zero h2 hz)]
        ring
      apply (mul_eq_zero.mp (show 3 * (V.a₆ + r * V.a₄ + r ^ 3) = (0 : k) from ?_)).resolve_left h3
      linear_combination hr' + r * hr
  by_cases h2 : (2 : k) = 0
  · haveI : CharP k 2 :=
      (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h2)
    obtain ⟨c, hc⟩ := W.exists_variableChange_isCharTwoNF
    exact hof W c (hchar2 _ hc) hdW
  by_cases h3 : (3 : k) = 0
  · haveI : CharP k 3 :=
      (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h3)
    obtain ⟨c, hc⟩ := W.exists_variableChange_isCharThreeNF
    exact hof W c (hchar3 _ hc) hdW
  letI := invertibleOfNonzero h2
  letI := invertibleOfNonzero h3
  obtain ⟨c, hc⟩ := W.exists_variableChange_isShortNF
  exact hof W c (hshort h2 h3 _) hdW
