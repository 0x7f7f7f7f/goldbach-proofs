import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusPoleQuadraticReparametrization : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] (L d : Rˣ) (B z r g : R)
      (D Y : I → R),
      let Q := L.val * d.val + B*z
      let u := z * (d⁻¹).val
      let h := d.val * g
      z * ((∑ i, D i * Y i) + g*r + Q*g^2) =
        u * ((∑ i, d.val*D i*Y i) + h*r + (L.val+B*u)*h^2) ∧
      (∀ ℓ : (R × (I → R)) →ₗ[R] R,
        ∃ e : (R × R × (I → R)) ≃ₗ[R] (R × R × (I → R)),
          (∀ v, e v = (v.1 - z * ℓ v.2, v.2)) ∧
          (∀ v, e.symm v = (v.1 + z * ℓ v.2, v.2)))) := by
  classical
  intro R I _ _ L d B z r g D Y
  dsimp only
  constructor
  · have hsum : ∑ i : I, d.val * D i * Y i = d.val * ∑ i : I, D i * Y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    have hd : d.val * (d⁻¹).val = 1 := d.mul_inv
    set S : R := ∑ i : I, D i * Y i
    linear_combination
      -(z * S + z * g * r + z * L.val * d.val * g ^ 2 + B * z ^ 2 * g ^ 2 * (d.val * (d⁻¹).val) + B * z ^ 2 * g ^ 2) * hd
  · intro ℓ
    refine ⟨{
      toFun := fun v => (v.1 - z * ℓ v.2, v.2)
      invFun := fun v => (v.1 + z * ℓ v.2, v.2)
      map_add' := fun v w => by
        apply Prod.ext
        · change (v.1 + w.1) - z * ℓ (v.2 + w.2) = (v.1 - z * ℓ v.2) + (w.1 - z * ℓ w.2)
          rw [map_add]
          ring
        · rfl
      map_smul' := fun c v => by
        apply Prod.ext
        · change c * v.1 - z * ℓ (c • v.2) = c * (v.1 - z * ℓ v.2)
          rw [map_smul, smul_eq_mul]
          ring
        · rfl
      left_inv := fun v => by
        apply Prod.ext
        · change (v.1 - z * ℓ v.2) + z * ℓ v.2 = v.1
          ring
        · rfl
      right_inv := fun v => by
        apply Prod.ext
        · change (v.1 + z * ℓ v.2) - z * ℓ v.2 = v.1
          ring
        · rfl
    }, fun _ => rfl, fun _ => rfl⟩
