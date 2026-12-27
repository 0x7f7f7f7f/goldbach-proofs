import Mathlib

theorem Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard : ((∀ S : ℕ → Prop, ComputablePred S → ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∀ p ∈ q.den.primeFactors, S p) ↔ ∃ x : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q x : Fin (m+1) → ℚ) P = 0)) → ((∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q)))) := by
  intro h
  obtain ⟨m,P,hP⟩ := h (fun _ => False) (by exact ⟨inferInstance, Computable.const false⟩)
  refine ⟨m,P,fun q => (hP q).symm.trans ?_⟩
  constructor
  · intro t
    have hd : q.den = 1 := by
      by_contra n
      obtain ⟨p,hp,hq⟩ := Nat.exists_prime_and_dvd n
      exact t p (Nat.mem_primeFactors.mpr ⟨hp,hq,q.den_ne_zero⟩)
    exact ⟨q.num,by simpa [hd] using q.num_div_den⟩
  · rintro ⟨z,rfl⟩
    simp
