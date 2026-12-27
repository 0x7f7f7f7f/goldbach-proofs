import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourAdditiveZmodThreeCriterion : (∀ α : ℂ,
      (∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod 3,
        ∀ n : ℕ,
          ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
            Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) ≠ 0) →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) →
            c x ≠ c y) := by
  rintro a ⟨f,h⟩
  let b : Algebra.adjoin ℤ ({a} : Set ℂ) := ⟨a,Algebra.self_mem_adjoin_singleton ℤ a⟩
  refine ⟨fun x => Fin.castSucc (f x : Fin 3),?_⟩
  rintro x y ⟨n,e⟩ z
  have u : f x = f y := Fin.castSucc_injective _ z
  apply h n
  change f (b^n) = 0
  rcases e with e|e
  · rw [show b^n = y-x from Subtype.ext (by simpa [b] using e.symm),map_sub,u,sub_self]
  · rw [show b^n = x-y from Subtype.ext (by change a^n = x.val-y.val; rw [← neg_sub,e,neg_neg]),map_sub,u,sub_self]
