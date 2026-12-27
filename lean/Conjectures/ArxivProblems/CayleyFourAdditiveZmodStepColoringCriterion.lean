import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourAdditiveZmodStepColoringCriterion : (∀ α : ℂ,
      (∃ m : ℕ, ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m,
        ∃ S : Finset (ZMod m), ∃ col : ZMod m → Fin 4,
          (∀ n : ℕ,
            ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n) ∈ S ∧
            -(ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n)) ∈ S) ∧
          ∀ t : ZMod m, ∀ s ∈ S, col (t + s) ≠ col t) →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) →
            c x ≠ c y) := by
  rintro a ⟨m,f,S,c,h,t⟩
  let b : Algebra.adjoin ℤ ({a} : Set ℂ) := ⟨a,Algebra.self_mem_adjoin_singleton ℤ a⟩
  refine ⟨fun x => c (f x),?_⟩
  rintro x y ⟨n,e⟩
  have u : f (y-x) ∈ S := by
    rcases e with e|e
    · rw [show y-x = b^n from Subtype.ext (by simpa [b] using e)]
      exact (h n).1
    · rw [show y-x = -(b^n) from Subtype.ext (by simpa [b] using e),map_neg]
      exact (h n).2
  simpa [map_sub] using (t (f x) _ u).symm
