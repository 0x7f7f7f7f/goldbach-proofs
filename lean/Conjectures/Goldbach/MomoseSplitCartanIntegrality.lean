import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SplitCartanMain
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.GlobalReciprocity

-- SPDX-License-Identifier: Apache-2.0

/-!
Odd-prime integrality of the `j`-invariant for rational points on `X_split^+(p)` (`p ≥ 37`),
the Mazur–Momose–Merel / Bilu–Parent integrality theorem.

Proved via a 5-stage decoupled pipeline built atop Jit Wu Yap's Coleman-integral
method and N. Yamaguchi's Nyll global class field theory modules in the Goldbach
archive (Apache-2.0):
1. `SplitCartanData`: Galois generator pair `{U, V}`, rational quadratic invariants
   `s_rat, p_rat : ℚ`, and local Tate dichotomy (Hensel in `ℚ_[ℓ]` for Subcase A,
   ultrametric quadratic value-group exclusion for Subcase B).
2. `SplitCartanDivisor`: Effective `ℚ`-rational fibre divisors `W_div` (Subcase A,
   degree `p - 1`) and `X_div` (Subcase B, degree `2`) on `X_0(p)` lying completely
   in the single cusp disk `D_ℓ(o)`.
3. `GeneralTransfer`: Generalization of `CuspMove.move` and `CuspZeros.transfer` to
   arbitrary effective `ℚ`-rational divisors.
4. `SplitCartanDetect`: Coleman-primitive non-vanishing detectors for Subcases A & B.
5. `SplitCartanMain`: Level-`p` exclusion, `p`-adic safety, and odd-prime exclusion.
-/

theorem Conjectures.Goldbach.MomoseSplitCartanIntegrality : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → 37 ≤ p →
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p:ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p:ℤ) • h P.val = 0
        rw [← map_zsmul,show (p:ℤ) • P.val = 0 from P.property,map_zero]⟩
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∃ (e : T E ≃+ (Fin 2 → ZMod p)) (U V : Submodule (ZMod p) (Fin 2 → ZMod p)),
        U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V ∧
        ∀ g : K ≃ₐ[ℚ] K,
          let sends (D R : Submodule (ZMod p) (Fin 2 → ZMod p)) :=
            ∀ v ∈ D, e (act E g (e.symm v)) ∈ R
          (sends U U ∧ sends V V) ∨ (sends U V ∧ sends V U)) →
        ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ E.j.den) :=
  SplitCartan.momose_of_law (fun p _ _ => MazurQuotient.absoluteLaw p)
