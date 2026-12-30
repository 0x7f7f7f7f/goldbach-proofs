import Mathlib

theorem Conjectures.LanglandsBridges.DanusMinusculeSquareJets : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n : ℕ) (Y Z : Polynomial k),
      ((Polynomial.X^n ∣ Y^2 ∧ Polynomial.X^n ∣ Z^2) ↔
       (Polynomial.X^((n+1)/2) ∣ Y ∧ Polynomial.X^((n+1)/2) ∣ Z)) ∧
      (Polynomial.X^n ∣ Y^2 → Polynomial.X^n ∣ Z^2 → Polynomial.X^n ∣ Y * Z)) := by
  intro k _ n Y Z
  have hdvd_iff : ∀ (P : Polynomial k) (m : ℕ),
      Polynomial.X ^ m ∣ P ↔ P = 0 ∨ m ≤ P.natTrailingDegree := by
    intro P m
    constructor
    · intro h
      by_cases hP : P = 0
      · exact Or.inl hP
      · refine Or.inr ?_
        have : m ≤ P.rootMultiplicity 0 :=
          (Polynomial.le_rootMultiplicity_iff hP).2 (by simpa using h)
        simpa [Polynomial.rootMultiplicity_eq_natTrailingDegree'] using this
    · intro h
      cases h with
      | inl hP => simp [hP]
      | inr hm =>
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hm)
  have hceil : ∀ d : ℕ, n ≤ 2 * d ↔ (n + 1) / 2 ≤ d := by
    intro d
    omega
  have hsq : ∀ P : Polynomial k, Polynomial.X ^ n ∣ P ^ 2 ↔ Polynomial.X ^ ((n + 1) / 2) ∣ P := by
    intro P
    rw [hdvd_iff, hdvd_iff]
    by_cases hP : P = 0
    · simp [hP]
    · have hP2 : P ^ 2 ≠ 0 := pow_ne_zero 2 hP
      have htr : (P ^ 2).natTrailingDegree = 2 * P.natTrailingDegree := by
        rw [pow_two, Polynomial.natTrailingDegree_mul hP hP, two_mul]
      constructor
      · intro h
        cases h with
        | inl h0 => exact (hP2 h0).elim
        | inr hm =>
          refine Or.inr ?_
          have : n ≤ 2 * P.natTrailingDegree := by simpa [htr] using hm
          exact (hceil _).1 this
      · intro h
        cases h with
        | inl h0 => exact (hP h0).elim
        | inr hm =>
          refine Or.inr ?_
          have : n ≤ 2 * P.natTrailingDegree := (hceil _).2 hm
          simpa [htr] using this
  constructor
  · constructor
    · intro h
      exact ⟨(hsq Y).1 h.1, (hsq Z).1 h.2⟩
    · intro h
      exact ⟨(hsq Y).2 h.1, (hsq Z).2 h.2⟩
  · intro hY hZ
    have hY' := (hsq Y).1 hY
    have hZ' := (hsq Z).1 hZ
    rw [hdvd_iff] at hY' hZ' ⊢
    by_cases hYZ : Y * Z = 0
    · exact Or.inl hYZ
    · have hY0 : Y ≠ 0 := left_ne_zero_of_mul hYZ
      have hZ0 : Z ≠ 0 := right_ne_zero_of_mul hYZ
      have hy : (n + 1) / 2 ≤ Y.natTrailingDegree := by
        cases hY' with
        | inl h => exact (hY0 h).elim
        | inr h => exact h
      have hz : (n + 1) / 2 ≤ Z.natTrailingDegree := by
        cases hZ' with
        | inl h => exact (hZ0 h).elim
        | inr h => exact h
      refine Or.inr ?_
      have hsum : Y.natTrailingDegree + Z.natTrailingDegree = (Y * Z).natTrailingDegree :=
        (Polynomial.natTrailingDegree_mul hY0 hZ0).symm
      have : n ≤ Y.natTrailingDegree + Z.natTrailingDegree := by
        have h2 : n ≤ 2 * ((n + 1) / 2) := by omega
        have : (n + 1) / 2 + (n + 1) / 2 ≤ Y.natTrailingDegree + Z.natTrailingDegree :=
          Nat.add_le_add hy hz
        omega
      simpa [hsum] using this
