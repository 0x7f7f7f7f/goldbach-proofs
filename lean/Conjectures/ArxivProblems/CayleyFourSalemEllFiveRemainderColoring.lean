import Mathlib
import Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction
import Conjectures.ArxivProblems.CayleyFourSalemQuotientLiftColoringCriterion
import Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion


set_option maxHeartbeats 400000 in

theorem Conjectures.ArxivProblems.CayleyFourSalemEllFiveRemainderColoring : (∀ α : ℂ, IsIntegral ℤ α → ∀ A B : ℤ, ∀ q : Polynomial ℤ, minpoly ℤ α = (Polynomial.X ^ 2 + 1) * q + Polynomial.C B * Polynomial.X + Polynomial.C A → 25 ∣ A ^ 2 + B ^ 2 → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  intro α ha A B q hq hd
  have h : ((A : ZMod 25)^2 + (B : ZMod 25)^2) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (A^2+B^2) 25).mpr hd
  have cases25 : ∀ a b : ZMod 25, a^2 + b^2 = 0 →
      b*7+a=0 ∨ b*18+a=0 ∨ (a*5=0 ∧ b*5=0) := by decide +kernel
  have make (s : ℕ → ZMod 25) (u : ∀ j, s (j+2) + s j = 0)
      (v : ∀ j, (B : ZMod 25)*s (j+1) + (A : ZMod 25)*s j = 0) :
      ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod 25, ∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ : Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = s n := by
    apply Conjectures.ArxivProblems.CayleyFourMinpolySequenceFunctionalConstruction α ha 25 s
    let T : (ℕ → ZMod 25) →ₗ[ℤ] (ℕ → ZMod 25) :=
      { toFun := fun t j => t (j + 1)
        map_add' := fun t u => rfl
        map_smul' := fun a t => rfl }
    have hTpow : ∀ (n : ℕ) (t : ℕ → ZMod 25) (j : ℕ), ((T ^ n) t) j = t (j + n) := by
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
    have hzero : Polynomial.aeval T (Polynomial.X^2 + (1 : Polynomial ℤ)) s = 0 := by
      rw [map_add, map_pow, Polynomial.aeval_X, map_one]
      funext j
      change ((T^2) s) j + s j = 0
      rw [hTpow]
      exact u j
    have hf : Polynomial.aeval T (minpoly ℤ α) s = 0 := by
      rw [hq, mul_comm _ q, map_add, map_add, map_mul, LinearMap.add_apply, LinearMap.add_apply, Module.End.mul_apply, hzero, map_zero,
        zero_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
      funext j
      change (B • (T s j)) + (A • s j) = (0 : ZMod 25)
      rw [zsmul_eq_mul, zsmul_eq_mul]
      exact v j
    intro j
    rw [Polynomial.aeval_eq_sum_range] at hf
    have hh := congrFun hf j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    rw [hTpow i s j, zsmul_eq_mul, add_comm j i]
  rcases cases25 A B h with e|e|⟨ea,eb⟩
  · obtain ⟨ψ,hψ⟩ := make (fun n => (7 : ZMod 25)^n) (by
      intro j
      rw [pow_add, show (7 : ZMod 25)^2 = -1 by decide]
      ring) (by
      intro j
      rw [pow_succ]
      linear_combination (7 : ZMod 25)^j * e)
    exact Conjectures.ArxivProblems.CayleyFourSalemQuotientLiftColoringCriterion α
      (Or.inl ⟨ψ, Or.inl hψ⟩)
  · obtain ⟨ψ,hψ⟩ := make (fun n => (18 : ZMod 25)^n) (by
      intro j
      rw [pow_add, show (18 : ZMod 25)^2 = -1 by decide]
      ring) (by
      intro j
      rw [pow_succ]
      linear_combination (18 : ZMod 25)^j * e)
    exact Conjectures.ArxivProblems.CayleyFourSalemQuotientLiftColoringCriterion α
      (Or.inl ⟨ψ, Or.inr hψ⟩)
  · let s : ℕ → ZMod 25 := fun j => if j % 4 < 2 then 5 else -5
    obtain ⟨ψ,hψ⟩ := make s (by
      intro j
      unfold s
      split <;> split <;> first | omega | ring) (by
      intro j
      unfold s
      split <;> split <;> simp [mul_neg, ea, eb])
    apply Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion α
    refine ⟨25, ψ, (fun t => ⟨(t.val / 5) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 3)) (by decide : 3 < 4)⟩), 4, by decide, ?_, ?_⟩
    · intro n
      rw [hψ, hψ]
      simp [s]
    · intro t i hi
      rw [hψ]
      unfold s
      revert t
      interval_cases i <;> decide +kernel
