import Mathlib
import Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion


set_option maxHeartbeats 400000 in

theorem Conjectures.ArxivProblems.CayleyFourSalemQuotientLiftColoringCriterion : (∀ α : ℂ, ((∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod 25, (∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ : Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = (7 : ZMod 25) ^ n) ∨ (∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ : Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = (18 : ZMod 25) ^ n)) ∨ (∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod 8, (∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ : Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = if n % 3 = 0 then 1 else if n % 3 = 1 then 2 else 5) ∨ (∀ n : ℕ, ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ : Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) = if n % 3 = 0 then 1 else if n % 3 = 1 then 5 else 2))) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  intro α h
  apply Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion α
  rcases h with ⟨ψ,h|h⟩ | ⟨ψ,h|h⟩
  · refine ⟨25, ψ, (fun t => ⟨t.val % 2 + (if t.val < 18 then 0 else 2), by split <;> omega⟩), 4, by decide, ?_, ?_⟩
    · intro n
      rw [h, h, pow_add, show (7 : ZMod 25)^4 = 1 by decide, mul_one]
    · intro t i hi
      rw [h]
      revert t
      interval_cases i <;> decide +kernel
  · refine ⟨25, ψ, (fun t => ⟨t.val % 2 + (if t.val < 18 then 0 else 2), by split <;> omega⟩), 4, by decide, ?_, ?_⟩
    · intro n
      rw [h, h, pow_add, show (18 : ZMod 25)^4 = 1 by decide, mul_one]
    · intro t i hi
      rw [h]
      revert t
      interval_cases i <;> decide +kernel
  · refine ⟨8, ψ, (fun t => ⟨t.val % 4, by omega⟩), 3, by decide, ?_, ?_⟩
    · intro n
      rw [h, h, Nat.add_mod_right]
    · intro t i hi
      rw [h]
      revert t
      interval_cases i <;> decide +kernel
  · refine ⟨8, ψ, (fun t => ⟨t.val % 4, by omega⟩), 3, by decide, ?_, ?_⟩
    · intro n
      rw [h, h, Nat.add_mod_right]
    · intro t i hi
      rw [h]
      revert t
      interval_cases i <;> decide +kernel
