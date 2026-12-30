import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.NormNum

theorem Conjectures.LanglandsBridges.DanusParabolaFiniteAlgebra : (by
  classical
  exact
    ∀ (R A I : Type) [CommRing R] [CharP R 2] [CommRing A] [Algebra R A]
      [Fintype I] (a b : I → A) (r : I → R),
      (∀ i, b i = algebraMap R A (r i) + a i ^ 2) →
      (∀ i, a i ^ 3 + algebraMap R A (r i) * a i = 0) →
      Algebra.adjoin R (Set.range a ∪ Set.range b) = ⊤ →
      Module.Finite R A) := by
  classical
  intro R A I _ _ _ _ _ a b r hb ha h
  have hi : ∀ i, IsIntegral R (a i) := by
    intro i
    refine ⟨Polynomial.X^3 + Polynomial.C (r i) * Polynomial.X, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_add
      exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
    · simpa using ha i
  have hj : ∀ i, IsIntegral R (b i) := by
    intro i
    rw [hb i, pow_two]
    exact isIntegral_algebraMap.add ((hi i).mul (hi i))
  have hf : (Set.range a ∪ Set.range b).Finite :=
    (Set.finite_range a).union (Set.finite_range b)
  have hs : ∀ x ∈ Set.range a ∪ Set.range b, IsIntegral R x := by
    intro x hx
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact hi i
    · exact hj i
  have hfg := fg_adjoin_of_finite hf hs
  rw [h] at hfg
  exact Module.Finite.of_fg_top hfg
