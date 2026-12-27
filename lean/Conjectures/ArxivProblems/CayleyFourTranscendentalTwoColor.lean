import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourTranscendentalTwoColor : (∀ α : ℂ, Transcendental ℚ α →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 2,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  intro α h
  have ht : Transcendental ℤ α := h.restrictScalars (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
  let a : Algebra.adjoin ℤ ({α} : Set ℂ) := ⟨α,Algebra.subset_adjoin (Set.mem_singleton α)⟩
  let f := Algebra.adjoin.evalOfTranscendental α ht (1 : ZMod 2)
  have ha : f a = 1 := by
    simpa only [Polynomial.aeval_X] using
      (Algebra.adjoin.evalOfTranscendental_aeval (p := (Polynomial.X : Polynomial ℤ)) α ht (1 : ZMod 2))
  refine ⟨fun x => f x, ?_⟩
  rintro x y ⟨n, hn⟩ he
  change f x = f y at he
  have hz : f (y - x) = 0 := by rw [map_sub, he, sub_self]
  rcases hn with hn | hn
  · have heq : y - x = a ^ n := by
      apply Subtype.ext
      simpa [a] using hn
    rw [heq, map_pow, ha, one_pow] at hz
    exact one_ne_zero hz
  · have heq : y - x = -(a ^ n) := by
      apply Subtype.ext
      simpa [a] using hn
    rw [heq, map_neg, map_pow, ha, one_pow, neg_eq_zero] at hz
    exact one_ne_zero hz
