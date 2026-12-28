import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic


theorem Conjectures.Liuxiv.PairWord : (by
  classical
  exact ∀ {R : Type} [CommRing R] (r d : ℕ), ∀ (B : Matrix (Fin r) (Fin r) R) (Y : Fin d → Matrix (Fin r) (Fin r) R), ∃ f : ((Fin d → Matrix (Fin r) (Fin r) R) →ₘₗ[R] (Matrix (Fin r) (Fin r) R)), ∀ X : Fin d → Matrix (Fin r) (Fin r) R, f X = B * (List.ofFn (fun i : Fin d => X i * Y i)).prod) := by
  intro R inst r d B Y
  let P := MultilinearMap.mkPiAlgebraFin R d (Matrix (Fin r) (Fin r) R)
  let Q : (Fin d → Matrix (Fin r) (Fin r) R) →ₘₗ[R] Matrix (Fin r) (Fin r) R :=
    P.compLinearMap (fun i => LinearMap.mulRight R (Y i))
  exact ⟨(LinearMap.mulLeft R B).compMultilinearMap Q, fun X => rfl⟩
