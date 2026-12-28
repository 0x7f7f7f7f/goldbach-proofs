import Mathlib
import Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction
import Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSixRemainderLiftColoring : ∀ α : ℂ, IsIntegral ℤ α → ∀ U V : ℤ, ∀ q : Polynomial ℤ, minpoly ℤ α = (Polynomial.X ^ 2 - Polynomial.X + 1) * q + Polynomial.C V * Polynomial.X + Polynomial.C U → 10 ∣ U → 10 ∣ V → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro α hα U V q hf hU hV
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ZMod 10, ∀ n : ℕ, s n = (if n % 6 = 0 then (1 : ZMod 10) else
      if n % 6 = 1 then 2 else if n % 6 = 2 then 1 else
      if n % 6 = 3 then -1 else if n % 6 = 4 then -2 else -1) :=
    ⟨fun n => (if n % 6 = 0 then (1 : ZMod 10) else
      if n % 6 = 1 then 2 else if n % 6 = 2 then 1 else
      if n % 6 = 3 then -1 else if n % 6 = 4 then -2 else -1), fun n => rfl⟩
  have hs6 : ∀ j : ℕ, s (j + 2) - s (j + 1) + s j = 0 := by
    intro j
    have hj : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by
      have hlt : j % 6 < 6 := Nat.mod_lt j (by norm_num)
      omega
    rcases hj with h | h | h | h | h | h <;>
      simp [hsdef, h, show (j + 1) % 6 = (j % 6 + 1) % 6 by omega,
        show (j + 2) % 6 = (j % 6 + 2) % 6 by omega] <;> ring
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  have hU0 : ∀ j : ℕ, (U : ZMod 10) * s j = 0 := by
    intro j
    have hU10 : (U : ZMod 10) = 0 := by
      rw [hu]
      push_cast
      rw [show (10 : ZMod 10) = 0 by decide]
      simp
    rw [hU10]
    simp
  have hV0 : ∀ j : ℕ, (V : ZMod 10) * s j = 0 := by
    intro j
    have hV10 : (V : ZMod 10) = 0 := by
      rw [hv]
      push_cast
      rw [show (10 : ZMod 10) = 0 by decide]
      simp
    rw [hV10]
    simp
  have hrem : ∀ j : ℕ, (V : ZMod 10) * s (j + 1) + (U : ZMod 10) * s j = 0 := by
    intro j
    rw [hV0, hU0]
    simp
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod 10,
      ∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
        Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = s n := by
    apply Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction α hα 10 s
    let T : (ℕ → ZMod 10) →ₗ[ℤ] (ℕ → ZMod 10) :=
      { toFun := fun t j => t (j + 1)
        map_add' := fun t u => rfl
        map_smul' := fun a t => rfl }
    have hTpow : ∀ (n : ℕ) (t : ℕ → ZMod 10) (j : ℕ), ((T ^ n) t) j = t (j + n) := by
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
        rw [show ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) =
            Polynomial.X ^ 2 - (Polynomial.X - 1) by ring]
        simp only [map_sub, map_pow, Polynomial.aeval_X, map_one,
          LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, pow_one]
        rw [hTpow 2 s j, show T s j = s (j + 1) from rfl]
        ring
      rw [h1]
      exact hs6 j
    have hrem0 : Polynomial.aeval T (Polynomial.C V * Polynomial.X + Polynomial.C U) s = 0 := by
      funext j
      have h1 : (Polynomial.aeval T (Polynomial.C V * Polynomial.X + Polynomial.C U) s) j =
          (V : ZMod 10) * s (j + 1) + (U : ZMod 10) * s j := by
        rw [show Polynomial.C V * Polynomial.X + Polynomial.C U =
            Polynomial.C V * Polynomial.X - Polynomial.C (-U) by
          rw [map_neg]
          ring]
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
          Module.End.one_apply, Module.End.intCast_apply, Pi.sub_apply,
          Pi.mul_apply, Pi.intCast_apply, Pi.smul_apply, zsmul_eq_mul]
        rw [show T s j = s (j + 1) from rfl]
        push_cast
        ring
      rw [h1]
      exact hrem j
    have hprod : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) * q) s = 0 := by
      have hcomm : Polynomial.aeval T (((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) * q) s =
          Polynomial.aeval T q (Polynomial.aeval T ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X + 1) s) := by
        rw [mul_comm, map_mul, Module.End.mul_apply]
      rw [hcomm, hkill, map_zero]
    have hfs : Polynomial.aeval T (minpoly ℤ α) s = 0 := by
      rw [hf, show (Polynomial.X ^ 2 - Polynomial.X + 1) * q + Polynomial.C V * Polynomial.X +
            Polynomial.C U = ((Polynomial.X ^ 2 - Polynomial.X + 1) * q) -
            (-(Polynomial.C V * Polynomial.X + Polynomial.C U)) by ring,
        map_sub, LinearMap.sub_apply, hprod, map_neg, LinearMap.neg_apply, hrem0]
      simp
    intro j
    have hj := congrFun hfs j
    rw [Polynomial.aeval_eq_sum_range] at hj
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] at hj
    rw [← hj]
    apply Finset.sum_congr rfl
    intro i _
    rw [hTpow i s j, zsmul_eq_mul, show j + i = i + j by omega]
  have hcol : ∀ x : ZMod 10, (x + 1).val % 3 + 3 * ((x + 1).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) ∧
      (x - 1).val % 3 + 3 * ((x - 1).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) ∧
      (x + 2).val % 3 + 3 * ((x + 2).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) ∧
      (x - 2).val % 3 + 3 * ((x - 2).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) ∧
      (x + -1).val % 3 + 3 * ((x + -1).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) ∧
      (x - -1).val % 3 + 3 * ((x - -1).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) ∧
      (x + -2).val % 3 + 3 * ((x + -2).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) ∧
      (x - -2).val % 3 + 3 * ((x - -2).val / 9) ≠ x.val % 3 + 3 * (x.val / 9) := by
    decide
  refine Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion α
    ⟨10, ψ, fun t => ⟨t.val % 3 + 3 * (t.val / 9), by have h := ZMod.val_lt t; omega⟩, 6, by norm_num, ?_, ?_⟩
  · intro n
    rw [hψ, hψ, hsdef, hsdef, show (n + 6) % 6 = n % 6 by omega]
  · intro t i hi
    rw [hψ]
    interval_cases i <;> simp only [hsdef] <;> norm_num
    · exact ⟨(hcol t).1, (hcol t).2.1⟩
    · exact ⟨(hcol t).2.2.1, (hcol t).2.2.2.1⟩
    · exact ⟨(hcol t).1, (hcol t).2.1⟩
    · exact ⟨(hcol t).2.2.2.2.1, (hcol t).1⟩
    · exact ⟨(hcol t).2.2.2.2.2.2.1, (hcol t).2.2.1⟩
    · exact ⟨(hcol t).2.2.2.2.1, (hcol t).1⟩
