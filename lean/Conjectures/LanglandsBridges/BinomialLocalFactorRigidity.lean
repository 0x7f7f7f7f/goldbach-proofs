import Mathlib

theorem Conjectures.LanglandsBridges.BinomialLocalFactorRigidity : (by
  classical
  exact
    ∀ (ι : Type*) [Fintype ι] (F : ι → PowerSeries ℕ) (b : ℕ),
      (∀ i, PowerSeries.coeff 0 (F i) = 1) →
      (∏ i, F i) = (1 + PowerSeries.X : PowerSeries ℕ) ^ b →
      (∑ i, PowerSeries.coeff 1 (F i)) = b ∧
        (∀ (i : ι) (n : ℕ),
          PowerSeries.coeff n (F i) = Nat.choose (PowerSeries.coeff 1 (F i)) n)) := by
  classical
  intro ι inst F b h0 hprod
  have binom (k n : ℕ) :
      PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℕ) ^ k) = k.choose n := by
    have h := Polynomial.coeff_coe ((1 + Polynomial.X : Polynomial ℕ) ^ k) n
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coeff_one_add_X_pow, Nat.cast_id] at h
    exact h
  have trunc_eq (f g : PowerSeries ℕ) (hg : PowerSeries.coeff 0 g = 1)
      (h : f * g = (1 + PowerSeries.X) ^ b) :
      (PowerSeries.trunc (b + 1) f : PowerSeries ℕ) = f := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split
    · rfl
    · have hn : b < n := by omega
      have hz := congrArg (PowerSeries.coeff n) h
      rw [binom, Nat.choose_eq_zero_of_lt hn, PowerSeries.coeff_mul] at hz
      have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz
        (n, 0) (by simp)
      simpa [hg] using ht.symm
  have rigid (i : ι) : F i =
      (1 + PowerSeries.X) ^ (PowerSeries.coeff 1 (F i)) := by
    let g := ∏ j ∈ Finset.univ.erase i, F j
    have hg : PowerSeries.coeff 0 g = 1 := by
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 ⊢
      simp [g, map_prod, h0]
    have he : F i * g = (1 + PowerSeries.X) ^ b :=
      (Finset.mul_prod_erase _ F (Finset.mem_univ i)).trans hprod
    let p := PowerSeries.trunc (b + 1) (F i)
    let q := PowerSeries.trunc (b + 1) g
    have hp : (p : PowerSeries ℕ) = F i := trunc_eq _ _ hg he
    have hq : (q : PowerSeries ℕ) = g := trunc_eq _ _ (h0 i) ((mul_comm _ _).trans he)
    have hpq : p * q = (1 + Polynomial.X) ^ b := by
      apply Polynomial.coe_injective ℕ
      rw [Polynomial.coe_mul, hp, hq, he, Polynomial.coe_pow, Polynomial.coe_add,
        Polynomial.coe_one, Polynomial.coe_X]
    let φ := Nat.castRingHom ℤ
    have hd : p.map φ ∣ (1 + Polynomial.X : Polynomial ℤ) ^ b := by
      refine ⟨q.map φ, ?_⟩
      rw [← Polynomial.map_mul, hpq, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X]
    have prime : Prime (1 + Polynomial.X : Polynomial ℤ) := by
      simpa [sub_eq_add_neg, add_comm] using Polynomial.prime_X_sub_C (-1 : ℤ)
    obtain ⟨k, _, u, hu⟩ := (dvd_prime_pow prime b).mp hd
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hc] at hu
    have hpc (n : ℕ) : p.coeff n = PowerSeries.coeff n (F i) := by
      rw [← hp, Polynomial.coeff_coe]
    have hc1 := congrArg (fun a : Polynomial ℤ => a.coeff 0) hu
    simp [Polynomial.coeff_map, hpc, h0,
      Polynomial.coeff_one_add_X_pow] at hc1
    have heq : p.map φ = (1 + Polynomial.X) ^ k := by
      simpa [show c = 1 by omega] using hu
    have hall (n : ℕ) : PowerSeries.coeff n (F i) = k.choose n := by
      have hn := congrArg (fun a : Polynomial ℤ => a.coeff n) heq
      simp only [Polynomial.coeff_map, hpc, Polynomial.coeff_one_add_X_pow] at hn
      change ((PowerSeries.coeff n (F i) : ℕ) : ℤ) = (k.choose n : ℤ) at hn
      exact_mod_cast hn
    have hk : PowerSeries.coeff 1 (F i) = k := by simpa using hall 1
    rw [hk]
    ext n
    rw [hall, binom]
  constructor
  · have hs : (1 + PowerSeries.X : PowerSeries ℕ) ^ (∑ i, PowerSeries.coeff 1 (F i)) =
        (1 + PowerSeries.X) ^ b := by
      rw [← Finset.prod_pow_eq_pow_sum, ← hprod]
      exact Finset.prod_congr rfl fun i _ => (rigid i).symm
    simpa only [binom, Nat.choose_one_right] using congrArg (PowerSeries.coeff 1) hs
  · intro i n
    exact (congrArg (PowerSeries.coeff n) (rigid i)).trans (binom _ _)
