import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.InertiaImage
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A]
local instance (priority := 100) : LieRing A := LieRing.ofAssociativeRing

def conjMap (u : Aˣ) : Module.End ℂ A := LinearMap.mulLeftRight ℂ (u.val, (u⁻¹).val)

theorem conj_apply (u : Aˣ) (x : A) :
    conjMap u x = u.val * x * (u⁻¹).val := rfl

theorem conj_mul (u v : Aˣ) (x : A) :
    conjMap u (conjMap v x) = conjMap (u*v) x := by
  simp [conj_apply,mul_assoc]

theorem conj_bracket (u : Aˣ) (x y : A) :
    conjMap u ⁅x,y⁆ = ⁅conjMap u x,conjMap u y⁆ := by
  simp [Ring.lie_def,conj_apply,mul_sub,sub_mul,mul_assoc]

variable (L : LieSubalgebra ℂ A) (G : Subgroup Aˣ)
  (closed : ∀ u ∈ G, ∀ x ∈ L, conjMap u x ∈ L)

def inducedAdjoint (u : G) : L ≃ₗ⁅ℂ⁆ L where
  toFun x := ⟨_,closed u u.property _ x.property⟩
  invFun x := ⟨_,closed (u⁻¹ : G) (u⁻¹ : G).property _ x.property⟩
  left_inv x := by
    apply Subtype.ext
    change conjMap (u.val)⁻¹ (conjMap u.val x.val) = _
    rw [conj_mul,inv_mul_cancel]
    simp [conj_apply]
  right_inv x := by
    apply Subtype.ext
    change conjMap u.val (conjMap (u.val)⁻¹ x.val) = _
    rw [conj_mul,mul_inv_cancel]
    simp [conj_apply]
  map_add' x y := Subtype.ext (map_add (conjMap u.val) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (conjMap u.val) c x.val)
  map_lie' {x y} := Subtype.ext (conj_bracket u.val x.val y.val)

theorem adjMultiplication (u v : G) (x : L) :
    inducedAdjoint L G closed u (inducedAdjoint L G closed v x) =
    inducedAdjoint L G closed (u*v) x :=
  Subtype.ext (conj_mul u.val v.val x.val)

theorem adjSemisimple (u : G) (hs : (conjMap u.val).IsSemisimple) :
    Module.End.IsSemisimple (inducedAdjoint L G closed u).toLinearEquiv.toLinearMap :=
  hs.restrict (p := L.toSubmodule) (fun x hx => closed u u.property x hx)

end
end ResearchSupport.Defs.Ramanujan.Integration
