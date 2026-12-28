import Mathlib
import Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction
import Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion

theorem Conjectures.ArxivProblems.CayleyFourSalemEllOneModFourColoring : ∀ α : ℂ, IsIntegral ℤ α → Polynomial.reverse (minpoly ℤ α) = minpoly ℤ α → Even (minpoly ℤ α).natDegree → ∀ A B : ℤ, ∀ q : Polynomial ℤ, minpoly ℤ α = (Polynomial.X ^ 2 + 1) * q + Polynomial.C B * Polynomial.X + Polynomial.C A → ∀ ℓ : ℕ, ℓ.Prime → ℓ % 4 = 1 → (ℓ : ℤ) ∣ A ^ 2 + B ^ 2 → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro α hα hrev hdeg A B q hf
  have key : ∀ m : ℕ, ∀ s : ℕ → ZMod m, (∀ j : ℕ, s (j + 2) + s j = 0) →
      (∀ j : ℕ, (A : ZMod m) * s j + (B : ZMod m) * s (j + 1) = 0) →
      ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m,
        ∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
          Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = s n := by
    intro m s hs2 hrem
    apply Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction α hα m s
    let T : (ℕ → ZMod m) →ₗ[ℤ] (ℕ → ZMod m) :=
      { toFun := fun t j => t (j + 1)
        map_add' := fun t u => rfl
        map_smul' := fun a t => rfl }
    have hTpow : ∀ (n : ℕ) (t : ℕ → ZMod m) (j : ℕ), ((T ^ n) t) j = t (j + n) := by
      intro n
      induction n with
      | zero => intro t j; simp
      | succ n ih =>
        intro t j
        rw [pow_succ', Module.End.mul_apply]
        show ((T ^ n) t) (j + 1) = t (j + (n + 1))
        rw [ih]
        show t (j + 1 + n) = t (j + (n + 1))
        congr 1
        omega
    have hkill : Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 + 1) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 + 1) s) j =
          s (j + 2) + s j := by
        simp only [map_add, map_pow, Polynomial.aeval_X, map_one, LinearMap.add_apply,
          Module.End.one_apply, Pi.add_apply]
        rw [hTpow 2 s j]
      rw [h1]
      exact hs2 j
    have hrem0 : Polynomial.aeval T (Polynomial.C B * Polynomial.X + Polynomial.C A) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T (Polynomial.C B * Polynomial.X + Polynomial.C A) s) j =
          (B : ZMod m) * s (j + 1) + (A : ZMod m) * s j := by
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.add_apply,
          LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
          Module.End.intCast_apply, Pi.add_apply, Pi.mul_apply, Pi.intCast_apply,
          Pi.smul_apply,
          zsmul_eq_mul]
        rw [show T s j = s (j + 1) from rfl]
      rw [h1, add_comm]
      exact hrem j
    have hprod : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 + 1) * q) s = 0 := by
      have hcomm : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 + 1) * q) s =
          Polynomial.aeval T q (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 + 1) s) := by
        rw [mul_comm, map_mul, Module.End.mul_apply]
      rw [hcomm, hkill, map_zero]
    have hfs : Polynomial.aeval T (minpoly ℤ α) s = 0 := by
      rw [hf, show (Polynomial.X ^ 2 + 1) * q + Polynomial.C B * Polynomial.X +
            Polynomial.C A = ((Polynomial.X ^ 2 + 1) * q) +
            (Polynomial.C B * Polynomial.X + Polynomial.C A) from by ring,
        map_add, LinearMap.add_apply, hprod, hrem0, add_zero]
    intro j
    have hj := congrFun hfs j
    rw [Polynomial.aeval_eq_sum_range] at hj
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] at hj
    rw [← hj]
    apply Finset.sum_congr rfl
    intro i _
    rw [hTpow i s j, zsmul_eq_mul, add_comm j i]
  intro ℓ hℓprime hℓmod hdiv
  have hℓ5 : 5 ≤ ℓ := by
    have h2 := hℓprime.two_le
    omega
  haveI : Fact ℓ.Prime := ⟨hℓprime⟩
  haveI : NeZero ℓ := ⟨by omega⟩
  obtain ⟨m, hm⟩ := hdeg
  have hdeg2 : (minpoly ℤ α).natDegree = 2 * m := by omega
  set E : ℂ → ℂ := fun z => Polynomial.eval₂ (Int.castRingHom ℂ) z (minpoly ℤ α) with hE
  have hrevE : ∀ z : ℂ, z ≠ 0 → E z⁻¹ * z ^ (minpoly ℤ α).natDegree = E z := by
    intro z hz
    haveI : Invertible z := invertibleOfNonzero hz
    have h := Polynomial.eval₂_reverse_mul_pow (Int.castRingHom ℂ) z (minpoly ℤ α)
    rw [hrev, invOf_eq_inv] at h
    exact h
  have hrem4 : ∀ z : ℂ, z ^ 2 + 1 = 0 → E z = (B : ℂ) * z + (A : ℂ) := by
    intro z hz
    have h1 : E z = (z ^ 2 + 1) * Polynomial.eval₂ (Int.castRingHom ℂ) z q +
        (B : ℂ) * z + (A : ℂ) := by
      simp only [hE, hf, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C]
      simp only [show ∀ n : ℤ, (Int.castRingHom ℂ) n = (n : ℂ) from fun n => rfl]
    rw [h1, hz]
    simp
  have haxis : A = 0 ∨ B = 0 := by
    have hI : (Complex.I) ^ 2 + 1 = 0 := by simp
    have hnegI : (-Complex.I) ^ 2 + 1 = 0 := by simp
    have h := hrevE Complex.I Complex.I_ne_zero
    rw [Complex.inv_I, hdeg2, pow_mul] at h
    have hpow : (Complex.I ^ 2) ^ m = (-1 : ℂ) ^ m := by simp
    rw [hpow, hrem4 Complex.I hI, hrem4 (-Complex.I) hnegI] at h
    rcases Nat.even_or_odd m with hmpar | hmpar
    · rw [hmpar.neg_one_pow] at h
      have him := congrArg Complex.im h
      simp at him
      right
      have hB' : (B : ℝ) = 0 := by linarith
      exact_mod_cast hB'
    · rw [hmpar.neg_one_pow] at h
      have hre := congrArg Complex.re h
      simp at hre
      left
      have hA' : (A : ℝ) = 0 := by linarith
      exact_mod_cast hA'
  have hℓprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓprime
  have hABint : (ℓ : ℤ) ∣ A ∧ (ℓ : ℤ) ∣ B := by
    rcases haxis with hA0 | hB0
    · rw [hA0] at hdiv
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hdiv
      exact ⟨by rw [hA0]; exact dvd_zero _, Prime.dvd_of_dvd_pow hℓprimeZ hdiv⟩
    · rw [hB0] at hdiv
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hdiv
      exact ⟨Prime.dvd_of_dvd_pow hℓprimeZ hdiv, by rw [hB0]; exact dvd_zero _⟩
  have hAB : (A : ZMod ℓ) = 0 ∧ (B : ZMod ℓ) = 0 := by
    constructor
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd A ℓ).mpr hABint.1
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd B ℓ).mpr hABint.2
  obtain ⟨ψ, hψ⟩ := key ℓ (fun n => if n % 4 < 2 then (1 : ZMod ℓ) else -1) (by
    intro j
    have hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by
      have hlt : j % 4 < 4 := Nat.mod_lt j (by norm_num)
      omega
    rcases hj with h | h | h | h <;>
      simp [h, show (j + 2) % 4 = (j % 4 + 2) % 4 by omega]) (by
    intro j
    rw [hAB.1, hAB.2]
    simp)
  set col : ZMod ℓ → Fin 4 :=
    fun t => ⟨if t.val = ℓ - 1 then 3 else t.val % 3, by
      by_cases h : t.val = ℓ - 1 <;> simp [h] <;> omega⟩ with hcoldef
  have hcolval : ∀ t : ZMod ℓ,
      (col t).val = if t.val = ℓ - 1 then 3 else t.val % 3 := by
    intro t
    simp only [hcoldef]
  have hvalcast : ∀ t : ZMod ℓ, ((t.val : ℕ) : ZMod ℓ) = t := by
    intro t
    simp
  have hplus : ∀ t : ZMod ℓ, col (t + 1) ≠ col t := by
    intro t heq
    have hv := congrArg Fin.val heq
    rw [hcolval, hcolval] at hv
    have hlt : t.val < ℓ := ZMod.val_lt t
    by_cases ht : t.val = ℓ - 1
    · have htp1 : (t + 1).val = 0 := by
        have h1 : t + 1 = ((ℓ : ℕ) : ZMod ℓ) := by
          rw [← hvalcast t, ht]
          push_cast [Nat.cast_sub (show 1 ≤ ℓ by omega)]
          simp
        rw [h1]
        simp
      rw [htp1, ht] at hv
      simp only [show ¬ (0 = ℓ - 1) by omega, if_false, if_true, Nat.zero_mod] at hv
      omega
    · have htp1 : (t + 1).val = t.val + 1 := by
        have h1 : t + 1 = ((t.val + 1 : ℕ) : ZMod ℓ) := by
          nth_rewrite 1 [← hvalcast t]
          push_cast
          ring
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [htp1] at hv
      by_cases ht2 : t.val + 1 = ℓ - 1
      · rw [if_pos ht2, if_neg ht] at hv
        omega
      · rw [if_neg ht2, if_neg ht] at hv
        omega
  have hminus : ∀ t : ZMod ℓ, col (t - 1) ≠ col t := by
    intro t heq
    have hv := congrArg Fin.val heq
    rw [hcolval, hcolval] at hv
    have hlt : t.val < ℓ := ZMod.val_lt t
    by_cases ht0 : t.val = 0
    · have htm1 : (t - 1).val = ℓ - 1 := by
        have h1 : t - 1 = ((ℓ - 1 : ℕ) : ZMod ℓ) := by
          have ht : t = 0 := by
            rw [← hvalcast t, ht0]
            simp
          rw [ht]
          push_cast [Nat.cast_sub (show 1 ≤ ℓ by omega)]
          simp
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [htm1, ht0] at hv
      simp only [show ¬ (0 = ℓ - 1) by omega, if_false, if_true, Nat.zero_mod] at hv
      omega
    · have htm1 : (t - 1).val = t.val - 1 := by
        have h1 : t - 1 = ((t.val - 1 : ℕ) : ZMod ℓ) := by
          nth_rewrite 1 [← hvalcast t]
          push_cast [Nat.cast_sub (show 1 ≤ t.val by omega)]
          ring
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [htm1] at hv
      by_cases ht : t.val = ℓ - 1
      · have hne : t.val - 1 ≠ ℓ - 1 := by omega
        rw [if_neg hne, if_pos ht] at hv
        omega
      · have hne : t.val - 1 ≠ ℓ - 1 := by omega
        rw [if_neg hne, if_neg ht] at hv
        omega
  refine Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion α
    ⟨ℓ, ψ, col, 4, by norm_num, ?_, ?_⟩
  · intro n
    rw [hψ, hψ]
    simp [show (n + 4) % 4 = n % 4 by omega]
  · intro t i hi
    rw [hψ]
    have hsi : (if i % 4 < 2 then (1 : ZMod ℓ) else -1) = 1 ∨
        (if i % 4 < 2 then (1 : ZMod ℓ) else -1) = -1 := by
      by_cases h : i % 4 < 2 <;> simp [h]
    rcases hsi with h | h <;> rw [h]
    · exact ⟨hplus t, hminus t⟩
    · constructor
      · rw [show t + (-1 : ZMod ℓ) = t - 1 by ring]
        exact hminus t
      · rw [show t - (-1 : ZMod ℓ) = t + 1 by ring]
        exact hplus t
