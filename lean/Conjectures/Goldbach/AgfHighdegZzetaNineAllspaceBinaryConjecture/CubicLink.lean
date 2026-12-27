import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.AlgebraCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.UnitPrimes

-- SPDX-License-Identifier: Apache-2.0
/- The real cubic subring and the units used in the verified cubic proof. -/

namespace CycloNine

theorem cubic_mul (x y : C3) :
    cubic (Cubic81.prod x y) = cubic x * cubic y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp only [cubic,Cubic81.prod]
  push_cast
  linear_combination -((b:O)*f + (c:O)*e + (c:O)*f*t) * rel

end CycloNine

namespace NineCM
noncomputable section
open NineCM.Field

def incl : Cubic81.Triple →+ Triple where
  toFun x := (x,0)
  map_zero' := rfl
  map_add' := by intros;exact Prod.ext rfl (zero_add _).symm

theorem incl_inj : Function.Injective incl :=
  fun _ _ h => congrArg Prod.fst h

@[simp] theorem norm_incl (x : Cubic81.Triple) : ‖incl x‖ = ‖x‖ := by
  change ‖(x, (0:Cubic81.Triple))‖ = _
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]

theorem of_incl (x : Cubic81.Triple) : ofTriple (incl x) = CycloNine.cubic x := by
  change ofTriple (x,0) = _
  rw [ofTriple_def,CycloNine.cubic_zero,mul_zero,add_zero]

@[simp] theorem incl_one : incl Cubic81.one = one := by
  apply ofTriple_inj
  rw [of_incl,ofTriple_one]
  simp [CycloNine.cubic,Cubic81.one]

theorem incl_mul (x y : Cubic81.Triple) :
    incl (Cubic81.prod x y) = prod (incl x) (incl y) := by
  apply ofTriple_inj
  rw [ofTriple_mul,of_incl,of_incl,of_incl,CycloNine.cubic_mul]

theorem prod_incl (x : Cubic81.Triple) (v : Triple) :
    prod (incl x) v = (Cubic81.prod x v.1, Cubic81.prod x v.2) := by
  rcases v with ⟨a,b⟩
  apply ofTriple_inj
  rw [ofTriple_mul,of_incl,ofTriple_def,ofTriple_def,CycloNine.cubic_mul,CycloNine.cubic_mul]
  ring

theorem incl_unit {x : Cubic81.Triple} (h : (Cubic81.normForm x).natAbs = 1) :
    (normForm (incl x)).natAbs = 1 := by
  obtain ⟨y,hx,_⟩ := Cubic81.inverse_exists h
  have h' := congrArg (fun a => (normForm (incl a)).natAbs) hx
  simp only [incl_mul,norm_prod,Int.natAbs_mul,incl_one,norm_one,Int.natAbs_one] at h'
  exact Nat.eq_one_of_mul_eq_one_left h'

namespace Field

def into : Cubic81.Field.O →+* O where
  toFun x := ofTriple (incl (Cubic81.Field.coords.symm x))
  map_zero' := by simp
  map_one' := by
    rw [← Cubic81.Field.ofTriple_one]
    change ofTriple (incl (Cubic81.Field.coords.symm (Cubic81.Field.coords _))) = _
    rw [AddEquiv.symm_apply_apply,incl_one,ofTriple_one]
  map_add' := by intros; simp only [map_add]
  map_mul' := by
    intro x y
    obtain ⟨a,rfl⟩ := Cubic81.Field.ofTriple_onto x
    obtain ⟨b,rfl⟩ := Cubic81.Field.ofTriple_onto y
    simp only [← Cubic81.Field.ofTriple_mul,Cubic81.Orders.coords_ofTriple,
      incl_mul,ofTriple_mul]

theorem into_ofTriple (x : Cubic81.Triple) : into (Cubic81.Field.ofTriple x) = ofTriple (incl x) :=
  congrArg (fun u => ofTriple (incl u)) (Cubic81.Orders.coords_ofTriple x)

theorem into_inj : Function.Injective into :=
  ofTriple_inj.comp (incl_inj.comp Cubic81.Field.coords.symm.injective)

abbrev root : O := CycloNine.t
theorem root_cube : root^3 = 3*root+1 := CycloNine.rel

theorem into_root : into Cubic81.Field.root = root := by
  have h : Cubic81.Field.root = Cubic81.Field.ofTriple (0,1,0) := by
    simp [Cubic81.Field.ofTriple_def]
  rw [h,into_ofTriple,of_incl]
  simp [CycloNine.cubic,root]

end Field

namespace Fejer

export Cubic81.Fejer (Expo expo grow turn flip expo_mul expo_inv expo_zero Root regular root_exists)

def unitMap : Expo →* Oˣ := (Units.map into.toMonoidHom).comp Cubic81.Fejer.unitMap
def unitVec (g : Expo) := incl (Cubic81.Fejer.unitVec g)

theorem unitVec_eval (g : Expo) : ofTriple (unitVec g) = (unitMap g : O) := by
  rw [unitVec,← into_ofTriple,Cubic81.Fejer.unitVec_eval]
  rfl

theorem unitVec_inj : Function.Injective unitVec := incl_inj.comp Cubic81.Fejer.unitVec_inj

theorem unitVec_mul (g h : Expo) : unitVec (g*h) = prod (unitVec g) (unitVec h) := by
  simp only [unitVec,Cubic81.Fejer.unitVec_mul,incl_mul]

theorem unitVec_one : unitVec 1 = one := by rw [unitVec,Cubic81.Fejer.unitVec_one,incl_one]
theorem unitVec_norm (g : Expo) : (normForm (unitVec g)).natAbs = 1 :=
  incl_unit (Cubic81.Fejer.unitVec_norm g)

theorem unitVec_ne (g : Expo) : unitVec g ≠ 0 := fun h =>
  Cubic81.Fejer.unitVec_ne g (incl_inj (h.trans (map_zero incl).symm))

theorem unitVec_neg (g : Expo) : unitVec (flip * g) = -unitVec g := by
  rw [unitVec,Cubic81.Fejer.unitVec_neg,map_neg];rfl

theorem unitVec_flip : unitVec flip = -one := by
  rw [unitVec,Cubic81.Fejer.unitVec_flip,map_neg,incl_one]

theorem unit_turn : (unitMap turn : O) = root := by
  rw [← unitVec_eval,unitVec,Cubic81.Fejer.unitVec_turn,of_incl]
  simp [CycloNine.cubic,root]

theorem unit_grow : (unitMap grow : O) = root+1 := by
  rw [← unitVec_eval,unitVec,Cubic81.Fejer.unitVec_grow,of_incl]
  simp [CycloNine.cubic,root,add_comm]

theorem unit_flip : (unitMap flip : O) = -1 := by
  rw [← unitVec_eval,unitVec_flip,map_neg,ofTriple_one]

def sideLabel : Fin 3 → Expo := ![turn, flip*grow*turn⁻¹, flip*grow⁻¹]

theorem sideLabel_eq (i : Fin 3) : (unitMap (sideLabel i) : O) = CycloNine.side i := by
  fin_cases i
  · exact unit_turn
  · change (unitMap (flip*grow*turn⁻¹) : O) = 2-root^2
    apply mul_right_cancel₀ (unitMap turn).ne_zero
    rw [map_mul,map_inv,Units.val_mul,mul_assoc,Units.inv_mul,mul_one,
      map_mul,Units.val_mul,unit_flip,unit_grow,unit_turn]
    linear_combination root_cube
  · change (unitMap (flip*grow⁻¹) : O) = root^2-root-2
    apply mul_right_cancel₀ (unitMap grow).ne_zero
    rw [map_mul,map_inv,Units.val_mul,mul_assoc,Units.inv_mul,mul_one,unit_flip,unit_grow]
    linear_combination -root_cube

end Fejer
end
end NineCM
