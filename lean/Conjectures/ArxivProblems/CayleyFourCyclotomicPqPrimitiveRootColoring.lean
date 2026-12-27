import Mathlib
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional
import Conjectures.ArxivProblems.CayleyFourAdditiveZmodStepColoringCriterion
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantOneThreeModFourColoring
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantQOneModFourColoring

theorem Conjectures.ArxivProblems.CayleyFourCyclotomicPqPrimitiveRootColoring : (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α : ℂ, IsPrimitiveRoot α (p * q) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  have key : ∀ P Q : ℕ, P.Prime → Q.Prime → Q < P → ¬ (P = 5 ∧ Q = 3) →
      ∀ α : ℂ, IsPrimitiveRoot α (P * Q) →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
    intro P Q hP hQ hQP hex α hα
    obtain ⟨ψ, hψ⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional P Q hP hQ
      (ne_of_gt hQP) α hα
    have hP2 : 2 ≤ P := hP.two_le
    have hQ2 : 2 ≤ Q := hQ.two_le
    obtain ⟨col, hcol⟩ : ∃ col : ZMod P → Fin 4, ∀ t : ZMod P,
        col (t + 1) ≠ col t ∧ col (t - 1) ≠ col t ∧
        col (t + (1 - (Q : ZMod P))) ≠ col t ∧
        col (t - (1 - (Q : ZMod P))) ≠ col t := by
      by_cases hQeq2 : Q = 2
      · subst hQeq2
        have hPgt : 2 < P := hQP
        have hP4 : P % 4 = 1 ∨ P % 4 = 3 := by
          have hodd : P % 2 = 1 := by
            rcases Nat.Prime.eq_two_or_odd hP with h | h
            · omega
            · exact h
          omega
        refine ⟨fun t => ⟨(2 * t).val % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
        have hplus : ∀ t : ZMod P, (2 * (t + 1)).val % 4 ≠ (2 * t).val % 4 := by
          intro t hcon
          haveI : NeZero P := ⟨by omega⟩
          have hx : (2 * t).val < P := ZMod.val_lt _
          have hval : (2 * (t + 1)).val = ((2 * t).val + 2) % P := by
            have e : (2 : ZMod P) * (t + 1) = 2 * t + ((2 : ℕ) : ZMod P) := by
              push_cast
              ring
            rw [e, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hPgt]
          rw [hval] at hcon
          by_cases hlt : (2 * t).val + 2 < P
          · rw [Nat.mod_eq_of_lt hlt] at hcon
            omega
          · have hmod : ((2 * t).val + 2) % P = (2 * t).val + 2 - P := by
              rw [Nat.mod_eq_sub_mod (by omega : P ≤ (2 * t).val + 2),
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hcon
            omega
        intro t
        have h1 : (⟨(2 * (t + 1)).val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) ≠
            ⟨(2 * t).val % 4, Nat.mod_lt _ (by norm_num)⟩ := by
          intro hcon
          exact hplus t (Fin.mk.inj hcon)
        have h2 : (⟨(2 * (t - 1)).val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) ≠
            ⟨(2 * t).val % 4, Nat.mod_lt _ (by norm_num)⟩ := by
          have h := hplus (t - 1)
          rw [sub_add_cancel] at h
          intro hcon
          exact h (Fin.mk.inj hcon).symm
        refine ⟨h1, h2, ?_, ?_⟩
        · have e : t + (1 - ((2 : ℕ) : ZMod P)) = t - 1 := by
            push_cast
            ring
          rw [e]
          exact h2
        · have e : t - (1 - ((2 : ℕ) : ZMod P)) = t + 1 := by
            push_cast
            ring
          rw [e]
          exact h1
      · have hQodd : Q % 2 = 1 := by
          rcases Nat.Prime.eq_two_or_odd hQ with h | h
          · exact absurd h hQeq2
          · exact h
        have hPodd : P % 2 = 1 := by
          rcases Nat.Prime.eq_two_or_odd hP with h | h
          · omega
          · exact h
        have hP4 : P % 4 = 1 ∨ P % 4 = 3 := by omega
        have hQ4 : Q % 4 = 1 ∨ Q % 4 = 3 := by omega
        rcases hQ4 with hQ4 | hQ4
        · exact Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantQOneModFourColoring P Q
            (by omega) hQP hP4 hQ4
        · rcases hP4 with hP4 | hP4
          · have hP5 : 5 < P := by
              by_contra hle
              push_neg at hle
              apply hex
              omega
            exact Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantOneThreeModFourColoring P Q
              hQP hP5 hP4 hQ4
          · exact Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring P Q
              hQP hP4 hQ4
    apply Conjectures.ArxivProblems.CayleyFourAdditiveZmodStepColoringCriterion α
    refine ⟨P, ψ, {1, -1, 1 - (Q : ZMod P), -(1 - (Q : ZMod P))}, col, ?_, ?_⟩
    · intro n
      have hval : ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
          Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) =
          if Q ∣ n then 1 - (Q : ZMod P) else 1 := by
        have e : (⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
            Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n =
            ⟨α ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩ := by
          ext
          simp
        rw [e]
        exact hψ n
      rw [hval]
      by_cases hn : Q ∣ n <;> simp [hn]
    · intro t s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact (hcol t).1
      · rw [show t + -1 = t - 1 by ring]
        exact (hcol t).2.1
      · exact (hcol t).2.2.1
      · rw [show t + -(1 - (Q : ZMod P)) = t - (1 - (Q : ZMod P)) by ring]
        exact (hcol t).2.2.2
  intro p q hp hq hpq α hα
  by_cases h35 : (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3)
  · have hα35 : IsPrimitiveRoot α (3 * 5) := by
      rcases h35 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hα
      · rwa [mul_comm] at hα
    obtain ⟨ψ, hψ⟩ := Conjectures.ArxivProblems.CayleyFourCyclotomicPqTraceFunctional 3 5
      (by norm_num) (by norm_num) (by norm_num) α hα35
    apply Conjectures.ArxivProblems.CayleyFourAdditiveZmodStepColoringCriterion α
    refine ⟨3, ψ, {1, -1, 2, -2},
      fun t => ⟨t.val, by have h := ZMod.val_lt t; omega⟩, ?_, ?_⟩
    · intro n
      have hval : ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
          Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) =
          if 5 ∣ n then 1 - ((5 : ℕ) : ZMod 3) else 1 := by
        have e : (⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
            Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n =
            ⟨α ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) n⟩ := by
          ext
          simp
        rw [e]
        exact hψ n
      rw [hval]
      by_cases hn : 5 ∣ n <;> simp only [hn, if_true, if_false] <;> decide
    · decide
  · rcases lt_trichotomy p q with h | h | h
    · apply key q p hq hp h _ α _
      · intro hcon
        exact h35 (Or.inl ⟨hcon.2, hcon.1⟩)
      · rwa [mul_comm] at hα
    · exact absurd h hpq
    · apply key p q hp hq h _ α hα
      intro hcon
      exact h35 (Or.inr hcon)
