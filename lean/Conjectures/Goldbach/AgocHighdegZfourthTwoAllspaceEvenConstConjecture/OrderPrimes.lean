import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.OrderBase

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from UnitPrimes in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Prime ideals over rational primes in a pure quartic field. -/

noncomputable section
open scoped Classical BigOperators

namespace Qrt2.Orders

open Qrt2.Field Qrt2.Fejer
open Qrt2.Supply (modulus modulus_ne)

open Qrt2.Supply (scalar scalar_ne period)
theorem modulus_absNorm (m : ℕ) : (modulus m).absNorm = period m := rfl

theorem modulus_quotient_card (m : ℕ) : Nat.card (O ⧸ modulus m) = period m :=
  (Ideal.absNorm_eq_natCard _).symm

def primesAbove (m : ℕ) : Finset (Ideal O) := idealPrimeFactors (modulus m)

theorem mem_primesAbove {m : ℕ} (hm : 0 < m) {I : Ideal O} :
    I ∈ primesAbove m ↔ I.IsPrime ∧ modulus m ≤ I :=
  mem_idealPrimeFactors (modulus_ne hm)

theorem scalar_absNorm (m : ℕ) : (scalar m).absNorm = m ^ 4 := by
  rw [scalar,Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,rank]

def rationalPrimes (m : ℕ) : Finset (Ideal O) := idealPrimeFactors (scalar m)

theorem mem_rationalPrimes {m : ℕ} (hm : 0 < m) {I : Ideal O} :
    I ∈ rationalPrimes m ↔ I.IsPrime ∧ (m : O) ∈ I :=
  mem_primeDivisors (Nat.cast_ne_zero.mpr hm.ne')

theorem prime_absNorm_data {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    ∃ p f : ℕ, p.Prime ∧ (p : O) ∈ I ∧ 0 < f ∧ f ≤ 4 ∧ I.absNorm = p ^ f := by
  let _ := hI.isMaximal hI₀
  obtain ⟨p, f, hf, hpI, hp, heq⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpI)
  change I.absNorm ∣ (scalar p).absNorm at hdvd
  rw [heq, scalar_absNorm] at hdvd
  exact ⟨p, f, hp, hpI, hf, (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_dvd (pow_pos hp.pos _) hdvd), heq⟩

theorem absNorm_primeAbove_pow {p : ℕ} (hp : p.Prime) {I : Ideal O} (hI : I ∈ rationalPrimes p) :
    ∃ f : ℕ, 0 < f ∧ f ≤ 4 ∧ I.absNorm = p ^ f := by
  obtain ⟨hi, hpi⟩ := (mem_rationalPrimes hp.pos).mp hI
  have hI₀ : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hpi
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hpi
  obtain ⟨q, f, hq, _, hf₀, hf₃, heq⟩ := prime_absNorm_data hi hI₀
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpi)
  change I.absNorm ∣ (scalar p).absNorm at hdvd
  rw [heq, scalar_absNorm] at hdvd
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow ((dvd_pow_self q hf₀.ne').trans hdvd))
  exact ⟨f, hf₀, hf₃, hqp ▸ heq⟩

theorem rationalPrimes_card_le_four {p : ℕ} (hp : p.Prime) : (rationalPrimes p).card ≤ 4 := by
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  have hd : (∏ I ∈ rationalPrimes p, I) ∣ scalar p := by
    exact (Multiset.toFinset_prod_dvd_prod
      (UniqueFactorizationMonoid.normalizedFactors (scalar p))).trans
        (dvd_of_eq (Ideal.prod_normalizedFactors_eq_self (scalar_ne hp.pos)))
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  rw [map_prod, scalar_absNorm] at hn
  rw [← Finset.prod_const]
  refine (Finset.prod_le_prod fun I hI => ?_).trans (Nat.le_of_dvd (pow_pos hp.pos _) hn)
  obtain ⟨f, hf, _, h⟩ := absNorm_primeAbove_pow hp hI
  simpa only [h, pow_one] using (Nat.pow_le_pow_right hp.pos hf)


end Qrt2.Orders
end
end
