import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Data.Fintype.Prod

private theorem wordLocal : (by
  classical
  exact ∀ {R : Type} [CommRing R] (r d : ℕ), ∀ (B : Matrix (Fin r) (Fin r) R) (Y : Fin d → Matrix (Fin r) (Fin r) R), ∃ f : ((Fin d → Matrix (Fin r) (Fin r) R) →ₘₗ[R] (Matrix (Fin r) (Fin r) R)), ∀ X : Fin d → Matrix (Fin r) (Fin r) R, f X = B * (List.ofFn (fun i : Fin d => X i * Y i)).prod) := by
  intro R inst r d B Y
  let P := MultilinearMap.mkPiAlgebraFin R d (Matrix (Fin r) (Fin r) R)
  let Q : (Fin d → Matrix (Fin r) (Fin r) R) →ₘₗ[R] Matrix (Fin r) (Fin r) R :=
    P.compLinearMap (fun i => LinearMap.mulRight R (Y i))
  exact ⟨(LinearMap.mulLeft R B).compMultilinearMap Q, fun X => rfl⟩
private theorem altLocal : (by
  classical
  exact ∀ {R : Type} [CommRing R] (r d : ℕ), r ^ 2 < d → ∀ f : AlternatingMap R (Matrix (Fin r) (Fin r) R) (Matrix (Fin r) (Fin r) R) (Fin d), f = 0) := by
  intro R inst r d hd f
  apply (Matrix.stdBasis R (Fin r) (Fin r)).ext_alternating
  intro v hv
  have h := Fintype.card_le_of_injective v hv
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at h
  rw [pow_two] at hd
  exact (hd.not_ge h).elim

theorem Conjectures.Liuxiv.PairIdentity : (by
  classical
  exact ∀ {R : Type} [CommRing R] (r d : ℕ), r ^ 2 < d → ∀ (B : Matrix (Fin r) (Fin r) R) (Y : Fin d → Matrix (Fin r) (Fin r) R), ∀ X : Fin d → Matrix (Fin r) (Fin r) R, (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • (B * (List.ofFn (fun i : Fin d => X (σ i) * Y i)).prod)) = 0) := by
  intro R inst r d h B Y X
  obtain ⟨f,hf⟩ := wordLocal r d B Y
  have t := altLocal r d h (MultilinearMap.alternatization f)
  have a : MultilinearMap.alternatization f X = 0 := by rw [t]; rfl
  rw [MultilinearMap.alternatization_apply] at a
  refine Eq.trans ?_ a
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [← hf]
  rfl
