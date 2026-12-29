import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing

open exteriorPower

theorem Conjectures.Liuxiv.DvrMinorProductBound : (∀ (R K : Type) [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (π : R), π ≠ 0 →
  ∀ (n k : ℕ) (X Y : Matrix (Fin n) (Fin n) K) (a b : ℤ),
    let ι := algebraMap R K
    let bound := fun (M : Matrix (Fin n) (Fin n) K) (s : ℤ) =>
      ∀ i j : Fin k ↪ Fin n, ∃ u : R, (M.submatrix i j).det = ι π ^ s * ι u
    bound X a → bound Y b → bound (X * Y) (a + b)) := by
  classical
  intro R K _ _ _ _ _ π hπ n k X Y a b ι bound hX hY i j
  let B := Pi.basisFun K (Fin n)
  let P := B.exteriorPower k
  let f : Fin k → Module.Dual K (Fin n → K) := fun r => dotProductBilin K K (X (i r))
  let v : Fin k → Fin n → K := fun r t => Y t (j r)
  let φ := pairingDual K (Fin n → K) k (ιMulti K k f)
  let z := ιMulti K k v
  let T := Set.powersetCard (Fin n) k
  let e : (s : ↥T) → (Fin k ↪ Fin n) := fun s =>
    (Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding
  have h : ((X*Y).submatrix i j).det = φ z := by
    unfold φ z
    rw [pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose ((X*Y).submatrix i j)]
    rfl
  have hv (s : ↥T) : P.repr z s = (Y.submatrix (e s) j).det := by
    unfold P z
    rw [basis_repr_apply, ιMultiDual_apply_ιMulti, ← Matrix.det_transpose (Y.submatrix (e s) j)]
    congr 1
  have hf (s : ↥T) : φ (P s) = (X.submatrix i (e s)).det := by
    unfold φ P
    rw [basis_apply, ιMulti_family, pairingDual_ιMulti_ιMulti,
      ← Matrix.det_transpose (X.submatrix i (e s))]
    congr 1
    ext r t
    change (X (i t)) ⬝ᵥ (Pi.basisFun K (Fin n) (e s r)) = X (i t) (e s r)
    rw [Pi.basisFun_apply, dotProduct_single_one]
  choose u hu using fun s : ↥T => hX i (e s)
  choose w hw using fun s : ↥T => hY (e s) j
  have hp : ι π ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hπ
  refine ⟨∑ s : ↥T, u s * w s, ?_⟩
  rw [h, ← P.sum_repr z, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, hv, hf, hu, hw, zpow_add₀ hp, map_mul]
  ac_rfl
