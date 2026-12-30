import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusMatchedTensorRetraction : (by
  classical
  exact
    ∀ (k I X Y Z : Type) [Field k] [CharZero k] [Fintype I]
      [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
      (e : X ≃ₗ[k] Y) (u : I → Z) (b : I → Module.Dual k Z)
      (F : X →ₗ[k] TensorProduct k Y (PiTensorProduct k (fun _ : I => Z))),
      (∀ i, b i (u i) = 3875) →
      (∀ x, F x = TensorProduct.tmul k (e x) (PiTensorProduct.tprod k u)) →
      ∃ r : TensorProduct k Y (PiTensorProduct k (fun _ : I => Z)) →ₗ[k] X,
        (∀ x, r (F x) = x) ∧
        ∀ y z, r (TensorProduct.tmul k y (PiTensorProduct.tprod k z)) =
          (∏ i, (3875 : k)⁻¹ * b i (z i)) • e.symm y) := by
  classical
  intro k I X Y Z _ _ _ _ _ _ _ _ _ e u b F hb hf
  let l : PiTensorProduct k (fun _ : I => Z) →ₗ[k] k := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k I k).compLinearMap (fun i => (3875:k)⁻¹ • b i))
  let r := (TensorProduct.rid k X).toLinearMap.comp (TensorProduct.map e.symm.toLinearMap l)
  have h (y : Y) (z : I → Z) : r (TensorProduct.tmul k y (PiTensorProduct.tprod k z)) =
      (∏ i, (3875 : k)⁻¹ * b i (z i)) • e.symm y := by
    unfold r l
    rw [LinearMap.comp_apply,TensorProduct.map_tmul,PiTensorProduct.lift.tprod,LinearEquiv.coe_coe,TensorProduct.rid_tmul]
    rfl
  refine ⟨r,?_,h⟩
  intro x
  rw [hf,h]
  have he : (3875:k)⁻¹ * 3875 = 1 := inv_mul_cancel₀ (by norm_num)
  simp [hb,he]
