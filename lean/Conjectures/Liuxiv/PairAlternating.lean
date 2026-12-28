import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Data.Fintype.Prod


theorem Conjectures.Liuxiv.PairAlternating : (by
  classical
  exact ∀ {R : Type} [CommRing R] (r d : ℕ), r ^ 2 < d → ∀ f : AlternatingMap R (Matrix (Fin r) (Fin r) R) (Matrix (Fin r) (Fin r) R) (Fin d), f = 0) := by
  intro R inst r d hd f
  apply (Matrix.stdBasis R (Fin r) (Fin r)).ext_alternating
  intro v hv
  have h := Fintype.card_le_of_injective v hv
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at h
  rw [pow_two] at hd
  exact (hd.not_ge h).elim
