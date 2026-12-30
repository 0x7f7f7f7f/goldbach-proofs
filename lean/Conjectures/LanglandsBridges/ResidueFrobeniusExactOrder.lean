import Mathlib

theorem Conjectures.LanglandsBridges.ResidueFrobeniusExactOrder : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Algebra k E] [FiniteDimensional k E]
      (σ : E ≃ₐ[k] E) (d : ℕ),
      (∀ x, σ x = x ^ (Fintype.card k ^ d)) →
      orderOf σ = Module.finrank k E / Nat.gcd (Module.finrank k E) d ∧
      Nat.card {x : E // σ x = x} =
        Fintype.card k ^ Nat.gcd (Module.finrank k E) d ∧
      (∀ r : ℤ, Iff (σ ^ r = 1)
        ((Module.finrank k E : ℤ) ∣ (d : ℤ) * r))) := by
  classical
  intro k E _ _ _ _ _ σ d hσ
  have : Finite E := Module.finite_of_finite k
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k E
  have hφ : orderOf φ = Module.finrank k E := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k E
  have hs : σ = φ ^ d := by
    refine AlgEquiv.ext fun x => ?_
    rw [hσ, AlgEquiv.coe_pow]
    exact (congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate k E d) x).symm
  have ho : orderOf σ = Module.finrank k E / Nat.gcd (Module.finrank k E) d := by
    rw [hs, orderOf_pow, hφ]
  refine ⟨ho, ?_, fun r => ?_⟩
  · let F := IntermediateField.fixedField (Subgroup.zpowers σ)
    have hF : ∀ x, σ x = x ↔ x ∈ F := by
      intro x
      rw [IntermediateField.mem_fixedField_iff]
      constructor
      · intro h f hf
        have h1 : Subgroup.zpowers σ ≤ MulAction.stabilizer (E ≃ₐ[k] E) x := by
          rw [Subgroup.zpowers_le]
          exact h
        exact h1 hf
      · exact fun h => h σ (Subgroup.mem_zpowers σ)
    rw [Nat.card_congr (Equiv.subtypeEquivRight hF)]
    change Nat.card F = _
    rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
    congr 1
    have h1 : Module.finrank F E = orderOf σ := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    have h2 := Module.finrank_mul_finrank k F E
    have hn : 0 < Module.finrank k E := Module.finrank_pos
    have hg := Nat.gcd_dvd_left (Module.finrank k E) d
    have h3 := Nat.mul_div_cancel' hg
    rw [h1, ho] at h2
    have h4 : 0 < Module.finrank k E / Nat.gcd (Module.finrank k E) d :=
      Nat.div_pos (Nat.le_of_dvd hn hg) (Nat.gcd_pos_of_pos_left _ hn)
    exact Nat.eq_of_mul_eq_mul_right h4 (h2.trans h3.symm)
  · rw [hs, ← hφ, orderOf_dvd_iff_zpow_eq_one, zpow_mul, zpow_natCast]
