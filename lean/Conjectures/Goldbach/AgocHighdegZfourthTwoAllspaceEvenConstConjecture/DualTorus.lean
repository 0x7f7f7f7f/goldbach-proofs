import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.VolumeRows

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from Separation in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! A cube of lattice displacements, with separation along its expanding axis. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


def axisVec : Fin 4 → Triple := ![(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]

theorem cube_coords {m : ℕ} (x : Node m) : cube axisVec x =
    (((x 0).val : ℤ), ((x 1).val : ℤ), ((x 2).val : ℤ), ((x 3).val : ℤ)) := by
  ext <;> simp [cube, Fin.sum_univ_four, axisVec]

theorem cube_inj {m : ℕ} [NeZero m] :
    Function.Injective (cube axisVec : Node m → Triple) := by
  intro x y he
  rw [cube_coords, cube_coords, Prod.mk.injEq, Prod.mk.injEq,Prod.mk.injEq] at he
  funext i
  apply ZMod.val_injective
  fin_cases i
  · exact_mod_cast he.1
  · exact_mod_cast he.2.1
  · exact_mod_cast he.2.2.1
  · exact_mod_cast he.2.2.2

def act (u : Expo) : Triple →+ Triple where
  toFun := prod (unitVec u)
  map_zero' := by
    have h := prod_sub (unitVec u) 0 0
    simpa using h
  map_add' := by
    intro a b
    have h := prod_sub (unitVec u) (a+b) b
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

theorem act_apply (u : Expo) (x : Triple) : act u x = prod (unitVec u) x := rfl

theorem act_mul (u v : Expo) (x : Triple) : act (u*v) x = act u (act v x) := by
  simp only [act_apply, unitVec_mul, prod_assoc]

theorem act_one (x : Triple) : act 1 x = x := by
  rw [act_apply, unitVec_one, one_prod]

theorem act_inj (u : Expo) : Function.Injective (act u) := by
  intro x y h
  have he := congrArg (act u⁻¹) h
  rwa [←act_mul, ←act_mul, inv_mul_cancel, act_one, act_one] at he

theorem act_neg (u : Expo) (x : Triple) : act (flip*u) x = -act u x := by
  rw [act_mul, act_apply flip, unitVec_flip]
  generalize act u x = y
  rcases y with ⟨a,b,c,d⟩
  simp [prod, one]

theorem cube_map {Γ H : Type*} [AddCommGroup Γ] [AddCommGroup H]
    (L : Γ →+ H) (v : Fin 4 → Γ) {m : ℕ} (x : Node m) :
    cube (fun i => L (v i)) x = L (cube v x) := by
  simp [cube, map_sum, map_nsmul]


end Qrt2.Fejer
end
end

section
/-! Four Fourier coordinates over three archimedean places. -/

noncomputable section
open Filter
open scoped Topology

namespace Qrt2.Rank
abbrev Torus := Fin 4 → AddCircle (1 : ℝ)

def torusOp (r : Fin 4 → Fin 4 → ℤ) (x : Torus) (i : Fin 4) : AddCircle (1 : ℝ) :=
  ∑ j, r i j • x j

lemma torusOp_cont (r : Fin 4 → Fin 4 → ℤ) : Continuous (torusOp r) :=
  continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
    (continuous_apply j).zsmul (r i j)

lemma torusOp_add (r : Fin 4 → Fin 4 → ℤ) (x y : Torus) :
    torusOp r (x+y) = torusOp r x + torusOp r y := by
  funext i
  simp only [torusOp,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma torusOp_nsmul (r : Fin 4 → Fin 4 → ℤ) (n : ℕ) (x : Torus) :
    torusOp r (n • x) = n • torusOp r x := by
  funext i
  simp only [torusOp,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

def torusProj (C : Dyn.Space ≃L[ℝ] (Fin 4 → ℝ)) : Dyn.Space →+ Torus where
  toFun a i := ((C a i : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by funext i; rw [map_zero]; rfl
  map_add' a b := by funext i; rw [map_add]; rfl

lemma torusProj_quotient (C : Dyn.Space ≃L[ℝ] (Fin 4 → ℝ)) : IsOpenQuotientMap (torusProj C) := by
  let f := fun (_ : Fin 4) (x : ℝ) => (x : AddCircle (1 : ℝ))
  have hf : ∀ i, IsOpenQuotientMap (f i) := fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap hf).comp C.toHomeomorph.isOpenQuotientMap

lemma torusProj_gap (C : Dyn.Space ≃L[ℝ] (Fin 4 → ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Dyn.Space, torusProj C a = 0 → ‖a‖ < δ → a = 0 := by
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp (C.continuous.continuousAt (x := 0)))
    1 zero_lt_one
  refine ⟨δ,hδ,fun a ha h => C.injective ?_⟩
  have hca := hd (x := a) (by rwa [dist_zero_right])
  rw [map_zero,dist_zero_right] at hca
  rw [map_zero]
  funext i
  have hi : ((C a i : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun ha i
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
  rw [zsmul_eq_mul,mul_one] at hn
  have hni := (norm_le_pi_norm (C a) i).trans_lt hca
  rw [← hn,Real.norm_eq_abs] at hni
  have hni' : |n| < 1 := by exact_mod_cast hni
  rw [abs_lt] at hni'
  have hn0 : n = 0 := by omega
  rw [← hn,hn0,Int.cast_zero]
  rfl

structure Frame (G : Type) [CommGroup G] where
  C : Dyn.Space ≃L[ℝ] (Fin 4 → ℝ)
  row : G → Fin 4 → Fin 4 → ℤ
  α : G →* Dyn.Space
  commute : ∀ g a i, C (α g * a) i = ∑ j, (row g i j : ℝ) * C a j
  expand : ∀ i, ∃ g, Dyn.Expands (α g) i
  separate : ∀ i j, i ≠ j → ∃ g : ℕ → G,
    Tendsto (fun n => (α (g n)).1 i) atTop (𝓝 1) ∧
    Tendsto (fun n => |(α (g n)).1 j|) atTop atTop

namespace Frame
variable {G : Type} [CommGroup G] (F : Frame G)

lemma equiv (g : G) (a : Dyn.Space) :
    torusProj F.C (F.α g * a) = torusOp (F.row g) (torusProj F.C a) := by
  funext i
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change q (F.C (F.α g * a) i) = ∑ j, F.row g i j • q (F.C a j)
  simp only [F.commute,map_sum,← zsmul_eq_mul,map_zsmul]

lemma op_one (x : Torus) : torusOp (F.row 1) x = x := by
  obtain ⟨a,rfl⟩ := (torusProj_quotient F.C).surjective x
  rw [← F.equiv,map_one F.α,one_mul]

lemma op_mul (g h : G) (x : Torus) :
    torusOp (F.row (g*h)) x = torusOp (F.row g) (torusOp (F.row h) x) := by
  obtain ⟨a,rfl⟩ := (torusProj_quotient F.C).surjective x
  rw [← F.equiv,← F.equiv,← F.equiv,map_mul F.α,
    mul_assoc]

def homeo (g : G) : Torus ≃ₜ Torus where
  toFun := torusOp (F.row g)
  invFun := torusOp (F.row g⁻¹)
  left_inv x := by rw [← F.op_mul,inv_mul_cancel,F.op_one]
  right_inv x := by rw [← F.op_mul,mul_inv_cancel,F.op_one]
  continuous_toFun := torusOp_cont _
  continuous_invFun := torusOp_cont _

def model : Dyn.Model G Torus where
  op := F.homeo
  op_one := F.op_one
  op_mul := F.op_mul
  phase := F.α
  π := torusProj F.C
  cont := (torusProj_quotient F.C).continuous
  isOpen := (torusProj_quotient F.C).isOpenMap
  onto := (torusProj_quotient F.C).surjective
  gap := (torusProj_gap F.C).choose
  gap_pos := (torusProj_gap F.C).choose_spec.1
  isolated := (torusProj_gap F.C).choose_spec.2
  equiv := F.equiv
  expand := F.expand
  separate := F.separate

lemma model_op (g : G) (x : Torus) (i : Fin 4) :
    F.model.op g x i = ∑ j, F.row g i j • x j := rfl

lemma model_proj (a : Dyn.Space) (i : Fin 4) :
    F.model.π a i = ((F.C a i : ℝ) : AddCircle (1 : ℝ)) := rfl

end Frame
end Qrt2.Rank

end
end

section

/-! Positive Fourier convention on the dual of the order. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace Qrt2.Fejer
open Rank

def entries (v : Triple) : Fin 4 → ℤ := ![v.1,v.2.1,v.2.2.1,v.2.2.2]

lemma entries_add (v w : Triple) (i : Fin 4) : entries (v+w) i = entries v i + entries w i := by
  fin_cases i <;> rfl

lemma entries_zero (i : Fin 4) : entries 0 i = 0 := by
  fin_cases i <;> rfl

def pairing (x : Torus) : Triple →+ AddCircle (1 : ℝ) where
  toFun v := ∑ i, entries v i • x i
  map_zero' := by simp [entries_zero]
  map_add' v w := by simp only [entries_add,add_smul,Finset.sum_add_distrib]

lemma pairing_apply (x : Torus) (v : Triple) :
    pairing x v = ∑ i, entries v i • x i := rfl

lemma pairing_coord (x : Torus) (v : Triple) :
    pairing x v = v.1 • x 0 + v.2.1 • x 1 + v.2.2.1 • x 2 + v.2.2.2 • x 3 := by
  rw [pairing_apply,Fin.sum_univ_four]
  rfl

lemma pairing_add (x y : Torus) (v : Triple) : pairing (x+y) v = pairing x v + pairing y v := by
  simp only [pairing_apply,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma pairing_nsmul (n : ℕ) (x : Torus) (v : Triple) : pairing (n • x) v = pairing x (n • v) := by
  rw [map_nsmul]
  simp only [pairing_apply,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma continuous_pairing (v : Triple) : Continuous (fun x => pairing x v) :=
  continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).zsmul (entries v i)

def chi (x : Torus) : AddChar Triple ℂ where
  toFun v := (AddCircle.toCircle (pairing x v) : ℂ)
  map_zero_eq_one' := by rw [map_zero,AddCircle.toCircle_zero,Circle.coe_one]
  map_add_eq_mul' v w := by rw [map_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma chi_apply (x : Torus) (v : Triple) :
    chi x v = (AddCircle.toCircle (pairing x v) : ℂ) := rfl

lemma chi_norm (x : Torus) (v : Triple) : ‖chi x v‖ = 1 := Circle.norm_coe _

lemma chi_add (x y : Torus) (v : Triple) : chi (x+y) v = chi x v * chi y v := by
  simp only [chi_apply,pairing_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma chi_nsmul (n : ℕ) (x : Torus) (v : Triple) : chi (n • x) v = chi x (n • v) := by
  rw [chi_apply,pairing_nsmul,chi_apply]

lemma chi_sub (x : Torus) (v w : Triple) : chi x (v-w) = chi x v * conj (chi x w) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul]
  simp only [chi_apply,map_neg,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]

lemma continuous_chi (v : Triple) : Continuous (fun x => chi x v) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_pairing v))

lemma chi_lift_sub (a b : ℝ) :
    ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) -
      (AddCircle.toCircle (b : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 2*Real.pi*‖a-b‖ := by
  rw [AddCircle.toCircle_apply_mk,AddCircle.toCircle_apply_mk,div_one]
  have he : Circle.exp (2*Real.pi*a) =
      Circle.exp (2*Real.pi*(a-b)) * Circle.exp (2*Real.pi*b) := by
    rw [← Circle.exp_add]
    congr 1
    ring
  rw [he,Circle.coe_mul,← sub_one_mul,norm_mul,Circle.norm_coe,mul_one,Circle.coe_exp,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]

end Qrt2.Fejer

end
end

section

/-! Dual torus for the quartic order, keeping the complex phase. -/

noncomputable section
open MeasureTheory

namespace Qrt2.Fejer
open Rank

lemma entries_expand (v : Triple) : ∑ j, entries v j • axisVec j = v := by
  rcases v with ⟨a,b,c,d⟩
  rw [Fin.sum_univ_four]
  change a • ((1,0,0,0) : Triple) + b • ((0,1,0,0) : Triple) + c • ((0,0,1,0) : Triple) + d • ((0,0,0,1) : Triple) = _
  ext <;> simp

lemma eval_expand (t : ℝ) (v : Triple) (i : Fin 2) :
    ∑ j, (entries v j : ℝ) * realPlaces t i (axisVec j) = realPlaces t i v := by
  have he := congrArg (realPlaces t i) (entries_expand v)
  simp only [map_sum,map_zsmul] at he
  simpa only [zsmul_eq_mul] using he


end Qrt2.Fejer
end
end
