import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromySpace

namespace ResearchSupport.Defs.Ramanujan
noncomputable section

variable {A : Type} [Ring A] [Algebra ℂ A]

abbrev MatrixPolynomial (A : Type) [Ring A] [Algebra ℂ A] :=
  MvPolynomial (A →ₗ[ℂ] ℂ) ℂ

def atMatrix (p : MatrixPolynomial A) (a : A) :=
  MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l a) p

/-- Polynomial restrictions along an affine line, in arbitrary ambient coordinates. -/
theorem restrictLine (p : MatrixPolynomial A) (a b : A) :
    ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t = atMatrix p ((1-t) • a + t • b) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t => by simp [atMatrix]⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g, fun t => by rw [Polynomial.eval_add, hf, hg]; simp [atMatrix]⟩
  | mul_X p l hp =>
    obtain ⟨f,hf⟩ := hp
    refine ⟨f * ((1-Polynomial.X) * Polynomial.C (l a) + Polynomial.X * Polynomial.C (l b)), ?_⟩
    intro t
    rw [Polynomial.eval_mul, hf]
    simp [atMatrix]
    exact Or.inl (mul_comm _ _)

theorem meetOnLines (p q : MatrixPolynomial A) (a b c d : A)
    (hp : atMatrix p a ≠ 0) (hq : atMatrix q d ≠ 0) :
    ∃ t : ℂ, atMatrix p ((1-t) • a + t • b) ≠ 0 ∧
      atMatrix q ((1-t) • c + t • d) ≠ 0 := by
  obtain ⟨f,hf⟩ := restrictLine p a b
  obtain ⟨g,hg⟩ := restrictLine q c d
  have hn : f * g ≠ 0 := by
    refine mul_ne_zero (fun e => hp ?_) (fun e => hq ?_)
    · simpa [e] using (hf 0).symm
    · simpa [e] using (hg 1).symm
  obtain ⟨t,ht⟩ := (Polynomial.finite_setOfPred_isRoot hn).exists_notMem
  change (f * g).eval t ≠ 0 at ht
  rw [Polynomial.eval_mul, hf, hg, mul_ne_zero_iff] at ht
  exact ⟨t,ht⟩

end
end ResearchSupport.Defs.Ramanujan
