import Mathlib

theorem Conjectures.LanglandsBridges.DanusTranslatedConicDensity : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Infinite k] [Fintype I] (f : MvPolynomial (I ⊕ I) k),
      (∀ d u : I → kˣ, MvPolynomial.eval
        (Sum.elim (fun i => (u i).val) (fun i => (d i).val * (u i).val ^ 2)) f = 0) →
      f = 0) := by
  classical
  intro k I _ _ _ f hf
  let P : MvPolynomial (I ⊕ I) k := ∏ j : I ⊕ I, MvPolynomial.X j
  have hPf_eval : ∀ x : I ⊕ I → k, MvPolynomial.eval x (P * f) = 0 := by
    intro x
    rw [map_mul]
    by_cases hall : ∀ j : I ⊕ I, x j ≠ 0
    · let u : I → kˣ := fun i => Units.mk0 (x (Sum.inl i)) (hall (Sum.inl i))
      let d : I → kˣ := fun i =>
        Units.mk0 (x (Sum.inr i) / (x (Sum.inl i)) ^ 2)
          (div_ne_zero (hall (Sum.inr i)) (pow_ne_zero 2 (hall (Sum.inl i))))
      have hx : x = Sum.elim (fun i => (u i).val) (fun i => (d i).val * (u i).val ^ 2) := by
        funext j
        cases j with
        | inl i => rfl
        | inr i =>
          simp only [Sum.elim_inr, u, d, Units.val_mk0]
          exact (div_mul_cancel₀ _ (pow_ne_zero 2 (hall (Sum.inl i)))).symm
      rw [hx, hf d u, mul_zero]
    · push_neg at hall
      obtain ⟨j0, hj0⟩ := hall
      have hP0 : MvPolynomial.eval x P = 0 := by
        simp only [P, map_prod, MvPolynomial.eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ j0) hj0
      rw [hP0, zero_mul]
  have hPf : P * f = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [hPf_eval x, map_zero]
  have hPne : P ≠ 0 := by
    dsimp only [P]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => MvPolynomial.X_ne_zero j
  exact (mul_eq_zero.mp hPf).resolve_left hPne
