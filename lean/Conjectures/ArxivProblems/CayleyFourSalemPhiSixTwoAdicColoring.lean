import Mathlib
import Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction
import Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion

set_option maxHeartbeats 400000 in
theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSixTwoAdicColoring : (∀ α : ℂ, IsIntegral ℤ α → ∀ U V : ℤ, ∀ q : Polynomial ℤ, minpoly ℤ α = (Polynomial.X ^ 2 - Polynomial.X + 1) * q + Polynomial.C V * Polynomial.X + Polynomial.C U → 4 ∣ U → 4 ∣ V → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  -- Adapted from Conjectures.ArxivProblems.CayleyFourSalemPhiThreePrimeColoring.
  intro α hα U V q hf hu hv
  have key : ∀ m : ℕ, ∀ s : ℕ → ZMod m, (∀ j : ℕ, s (j + 2) - s (j + 1) + s j = 0) →
      (∀ j : ℕ, (U : ZMod m) * s j + (V : ZMod m) * s (j + 1) = 0) →
      ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m,
        ∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
          Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = s n := by
    intro m s hs3 hrem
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
    have hkill : Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) s) j =
          s (j + 2) - s (j + 1) + s j := by
        simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, map_add, map_pow, Polynomial.aeval_X, map_one, LinearMap.add_apply,
          Module.End.one_apply, Pi.add_apply, pow_one]
        rw [hTpow 2 s j, show T s j = s (j + 1) from rfl]
      rw [h1]
      exact hs3 j
    have hrem0 : Polynomial.aeval T (Polynomial.C V * Polynomial.X + Polynomial.C U) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T (Polynomial.C V * Polynomial.X + Polynomial.C U) s) j =
          (V : ZMod m) * s (j + 1) + (U : ZMod m) * s j := by
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.add_apply,
          LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
          Module.End.intCast_apply, Pi.add_apply, Pi.mul_apply, Pi.intCast_apply,
          Pi.smul_apply,
          zsmul_eq_mul]
        rw [show T s j = s (j + 1) from rfl]
      rw [h1, add_comm]
      exact hrem j
    have hprod : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) * q) s = 0 := by
      have hcomm : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) * q) s =
          Polynomial.aeval T q (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) s) := by
        rw [mul_comm, map_mul, Module.End.mul_apply]
      rw [hcomm, hkill, map_zero]
    have hfs : Polynomial.aeval T (minpoly ℤ α) s = 0 := by
      rw [hf, show (Polynomial.X ^ 2 - Polynomial.X + 1) * q + Polynomial.C V * Polynomial.X +
            Polynomial.C U = ((Polynomial.X ^ 2 - Polynomial.X + 1) * q) +
            (Polynomial.C V * Polynomial.X + Polynomial.C U) from by ring,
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
  have hUV : (U : ZMod 4) = 0 ∧ (V : ZMod 4) = 0 :=
    ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd U 4).mpr hu, (ZMod.intCast_zmod_eq_zero_iff_dvd V 4).mpr hv⟩
  let s : ℕ → ZMod 4 := fun n => if n % 6 = 0 then 1 else if n % 6 = 1 then 2 else if n % 6 = 2 then 1 else if n % 6 = 3 then -1 else if n % 6 = 4 then -2 else -1
  obtain ⟨ψ,hψ⟩ := key 4 s (by
    intro j
    have hj := Nat.mod_lt j (by decide : 0 < 6)
    unfold s
    rw [show (j+1) % 6 = (j % 6 + 1) % 6 by omega, show (j+2) % 6 = (j % 6 + 2) % 6 by omega]
    generalize j % 6 = r at *
    interval_cases r <;> norm_num <;> ring) (by intro j; simp [hUV.1,hUV.2])
  let col : ZMod 4 → Fin 4 := fun t => ⟨t.val, ZMod.val_lt t⟩
  have sep : ∀ t d : ZMod 4, d ≠ 0 → col (t+d) ≠ col t ∧ col (t-d) ≠ col t := by decide
  refine Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion α
    ⟨4, ψ, col, 6, by norm_num, ?_, ?_⟩
  · intro n
    rw [hψ, hψ]
    simp [s]
  · intro t i hi
    rw [hψ]
    apply sep
    interval_cases i <;> decide
