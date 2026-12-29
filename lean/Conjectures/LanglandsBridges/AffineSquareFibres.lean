import Conjectures.LanglandsBridges.AffineSquareFibres.Normal
import Conjectures.LanglandsBridges.AffineSquareFibres.Indep
import Conjectures.LanglandsBridges.AffineSquareFibres.Span
import Conjectures.LanglandsBridges.AffineSquareFibres.Reduced
import Conjectures.LanglandsBridges.AffineSquareFibres.Count

theorem Conjectures.LanglandsBridges.AffineSquareFibres : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k]
      (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (b : Fin n → k),
      let X : Fin n → MvPolynomial (Fin n) k := MvPolynomial.X
      let f := fun i : Fin n =>
        X i ^ 2 - (MvPolynomial.C (b i) + ∑ j : Fin n, MvPolynomial.C (A i j) * X j)
      let I := Ideal.span (Set.range f)
      let B := fun s : Finset (Fin n) => Ideal.Quotient.mk I (∏ i ∈ s, X i)
      let S := {x : Fin n → k | ∀ i : Fin n, x i ^ 2 = b i + ∑ j : Fin n, A i j * x j}
      LinearIndependent k B ∧
      Submodule.span k (Set.range B) = ⊤ ∧
      Module.finrank k (MvPolynomial (Fin n) k ⧸ I) = 2 ^ n ∧
      (A.det ≠ 0 → S.Finite ∧ S.ncard = 2 ^ n)) := by
  classical
  intro k _ _ _ n A b X f I B S
  have hi : LinearIndependent k B := SqAff.indep A b (SqAff.reductions A b)
  have hs : Submodule.span k (Set.range B) = ⊤ := SqAff.spanning A b
  let e := Module.Basis.mk hi hs.ge
  have hfin : FiniteDimensional k (MvPolynomial (Fin n) k ⧸ I) :=
    Module.Finite.of_basis e
  have hd : Module.finrank k (MvPolynomial (Fin n) k ⧸ I) = 2^n := by
    rw [Module.finrank_eq_card_basis e]
    simp
  refine ⟨hi, hs, hd, fun h => ?_⟩
  obtain ⟨hf,hn⟩ := SqAff.count A b hfin (SqAff.reduced A b hfin h)
  exact ⟨hf,hn.trans hd⟩
