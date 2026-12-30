import Mathlib

theorem Conjectures.LanglandsBridges.V214Part9WakimotoJetDiscrepancy : (by
  classical
  exact
    ∀ (I L V : Type) [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
      [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsNilpotent L V]
      (D : L → ℕ → Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ))
      (ε : V →ₗ[ℂ] MvPolynomial I ℂ),
      (∀ i : I, MvPolynomial.pderiv i ∈
        Submodule.span (MvPolynomial I ℂ) (Set.range fun p : L × ℕ => D p.1 p.2)) →
      (∀ x : L, ∀ v : V, D x 0 (ε v) = ε ⁅x, v⁆) →
      (∀ x : L, ∀ n : ℕ, ∀ v : V, D x (n+1) (ε v) = 0) →
      (∀ v, MvPolynomial.constantCoeff (ε v) = 0) →
      ε = 0) := by
  classical
  intro I L V _ _ _ _ _ _ _ D ε h h0 hn hc
  obtain ⟨k,hk⟩ := LieModule.IsNilpotent.nilpotent ℂ L V
  have aux (n) (e : ∀ v ∈ LieModule.lowerCentralSeries ℂ L V n, ε v = 0) : ε = 0 := by
    induction n with
    | zero => exact LinearMap.ext fun v => e v (by simp)
    | succ n ih =>
      apply ih
      intro v hv
      have hd (i : I) : MvPolynomial.pderiv i (ε v) = 0 := by
        have hi := h i
        generalize (MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ)) = d at hi ⊢
        induction hi using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨⟨x,m⟩,rfl⟩ := hz
          cases m with
          | zero => rw [h0];apply e;rw [LieModule.lowerCentralSeries_succ];exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hv
          | succ m => exact hn _ _ _
        | zero => rfl
        | add _ _ _ _ h1 h2 => simp [h1,h2]
        | smul _ _ _ h1 => simp [h1]
      ext m
      rw [MvPolynomial.coeff_zero]
      by_cases hm : m = 0
      · subst m;simpa [MvPolynomial.constantCoeff_eq] using hc v
      obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hm
      have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      have he := MvPolynomial.coeff_pderiv (i := i) (ε v) (m - Finsupp.single i 1)
      rw [hd,MvPolynomial.coeff_zero,tsub_add_cancel_of_le le] at he
      exact (mul_eq_zero.mp he.symm).resolve_right (by norm_cast)
  exact aux k (by rw [hk];simp)
