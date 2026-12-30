import Mathlib

theorem Conjectures.LanglandsBridges.DanusPositiveBinomialFactors : (∀ (I : Type) [Fintype I] (P : I → Polynomial ℤ) (b : ℕ),
    (∀ i, (P i).coeff 0 = 1) → (∏ i, P i) = (1 + Polynomial.X)^b →
    ∀ i, P i = (1 + Polynomial.X)^((P i).coeff 1).toNat) := by
  intro I _ P b h0 hprod i
  have hp : Prime (1 + Polynomial.X : Polynomial ℤ) := by
    simpa [sub_eq_add_neg, add_comm] using Polynomial.prime_X_sub_C (-1 : ℤ)
  have hd : P i ∣ (1 + Polynomial.X)^b := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem P (Finset.mem_univ i)
  obtain ⟨n, _, u, hu⟩ := (dvd_prime_pow hp b).mp hd
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hc] at hu
  have hc1 : c = 1 := by
    simpa [Polynomial.coeff_mul_C, h0 i, Polynomial.coeff_one_add_X_pow] using
      congrArg (fun f : Polynomial ℤ => f.coeff 0) hu
  have heq : P i = (1 + Polynomial.X)^n := by simpa [hc1] using hu
  rw [heq, Polynomial.coeff_one_add_X_pow, Nat.choose_one_right, Int.toNat_natCast]
