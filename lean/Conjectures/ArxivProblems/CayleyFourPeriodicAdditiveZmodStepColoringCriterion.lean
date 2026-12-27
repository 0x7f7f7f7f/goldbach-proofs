import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourPeriodicAdditiveZmodStepColoringCriterion : (∀ α : ℂ,
      (∃ m : ℕ, ∃ ψ : Algebra.adjoin ℤ ({α} : Set ℂ) →+ ZMod m,
        ∃ col : ZMod m → Fin 4, ∃ k : ℕ,
          0 < k ∧
          (∀ n : ℕ,
            ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ (n + k)) =
            ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ n)) ∧
          ∀ t : ZMod m, ∀ i : ℕ, i < k →
            col (t + ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ i)) ≠ col t ∧
            col (t - ψ ((⟨α, Algebra.self_mem_adjoin_singleton ℤ α⟩ :
              Algebra.adjoin ℤ ({α} : Set ℂ)) ^ i)) ≠ col t) →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) →
            c x ≠ c y) := by
  rintro a ⟨m,f,c,k,l,h,t⟩
  let b : Algebra.adjoin ℤ ({a} : Set ℂ) := ⟨a,Algebra.self_mem_adjoin_singleton ℤ a⟩
  have p : Function.Periodic (fun n : ℕ => f (b^n)) k := h
  refine ⟨fun x => c (f x),?_⟩
  rintro x y ⟨n,e⟩
  have z := t (f x) (n % k) (Nat.mod_lt n l)
  have r : f (b^(n % k)) = f (b^n) := p.map_mod_nat n
  change c (f x + f (b^(n % k))) ≠ _ ∧ c (f x - f (b^(n % k))) ≠ _ at z
  rw [r] at z
  rcases e with e|e
  · rw [show b^n = y-x from Subtype.ext (by simpa [b] using e.symm),map_sub] at z
    simpa using z.1.symm
  · rw [show b^n = x-y from Subtype.ext (by change a^n = x.val-y.val;rw [← neg_sub,e,neg_neg]),map_sub] at z
    simpa using z.2.symm
