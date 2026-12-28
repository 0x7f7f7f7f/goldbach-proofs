import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalTwistedProgressions
-- SPDX-License-Identifier: Apache-2.0

private theorem complexUnitZpow (k : ℤ) : (1:ℂ)^k = 1 := one_zpow k

section
/-! Conjugates of translations in bottom-row coordinates. -/

namespace HeckeShadow.Rankin

open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev Row := ℤ × ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def mat (r : Row) (x : ℝ) : Mat :=
  !![1 + x*r.1*r.2, x*r.2^2; -x*r.1^2, 1 - x*r.1*r.2]

theorem det_mat (r : Row) (x : ℝ) : (mat r x).det = 1 := by
  simp [mat,det_fin_two]
  ring

theorem mat_mul (r : Row) (x y : ℝ) : mat r x * mat r y = mat r (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

theorem mat_zero (r : Row) : mat r 0 = 1 := by simp [mat,one_fin_two]

def U (r : Row) (x : ℝ) : GL (Fin 2) ℝ :=
  ⟨mat r x,mat r (-x),by rw [mat_mul,add_neg_cancel,mat_zero],
    by rw [mat_mul,neg_add_cancel,mat_zero]⟩

theorem det_U (r : Row) (x : ℝ) : ((U r x).det:ℝ) = 1 := det_mat r x

theorem scale_U (r : Row) (m : ℤ) (x : ℝ) : U (m • r) x = U r (x*m^2) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U,mat,zsmul_eq_mul] <;> ring

def bottom (g : SL(2,ℤ)) : Row := (g 1 0,g 1 1)

theorem conjugate_U (g : SL(2,ℤ)) (x : ℝ) :
    mapGL ℝ g * U (bottom g) x = upperRightHom x * mapGL ℝ g := by
  have h : (g 0 0:ℝ) * g 1 1 - (g 0 1:ℝ)*g 1 0 = 1 := by
    exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 from
      (det_fin_two (g:Matrix _ _ ℤ)).symm.trans (det_coe g))
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U,mat,bottom,upperRightHom_apply,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination x * (g 1 0:ℝ) * h
  · linear_combination x * (g 1 1:ℝ) * h
  · ring
  · ring

def slash (f : CuspForm 𝒮ℒ 12) (r : Row) (x : ℝ) := (f:ℍ → ℂ) ∣[(12:ℤ)] U r x

theorem slash_row (f : CuspForm 𝒮ℒ 12) (g : SL(2,ℤ)) (x : ℝ) :
    ((f:ℍ → ℂ) ∣[(12:ℤ)] (upperRightHom x)) ∣[(12:ℤ)] (mapGL ℝ g) =
    slash f (bottom g) x := by
  rw [← SlashAction.slash_mul,← conjugate_U,SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) f _ ⟨g,rfl⟩]
  rfl

end

end HeckeShadow.Rankin
end

section
/-! Changing a lattice vector by a multiple of the level. -/

namespace HeckeShadow.Rankin

open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ
def wedge (r w : Row) := r.1*w.2-r.2*w.1
def outer (r w : Row) : IMat := !![r.2*w.1, r.2*w.2; -r.1*w.1, -r.1*w.2]

def changeMat (q a b j : ℤ) (r w : Row) : IMat :=
  1 + j • outer r r - b • outer w r - (b + a*b*wedge r w) • outer r w -
    (b*q) • outer w w

set_option maxHeartbeats 1200000 in
theorem ratio_mat {q a b j : ℤ} {r w : Row} (hq : q ≠ 0)
    (hj : a-b-a*b*wedge r w = q*j) :
    mat r (a/(q:ℝ)) * mat (r + q • w) (-(b/(q:ℝ))) =
      (changeMat q a b j r w).map (Int.castRingHom ℝ) := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have he : (a:ℝ)-b-a*b*((r.1:ℝ)*w.2-r.2*w.1) = q*(j:ℝ) := by
    unfold wedge at hj
    exact_mod_cast hj
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [mat,Matrix.mul_apply,Fin.sum_univ_two,changeMat,wedge,outer,zsmul_eq_mul] <;>
    field_simp
  · linear_combination (r.1:ℝ) * r.2 * q * he
  · linear_combination (r.2:ℝ)^2 * q * he
  · linear_combination -(r.1:ℝ)^2 * q * he
  · linear_combination -(r.1:ℝ) * r.2 * q * he

theorem slash_integer (f : CuspForm 𝒮ℒ 12) {A B : GL (Fin 2) ℝ}
    (hA : (A.det:ℝ) = 1) (hB : (B.det:ℝ) = 1) (g : IMat)
    (hg : (↑(A * B⁻¹) : Mat) = g.map (Int.castRingHom ℝ)) :
    (f:ℍ → ℂ) ∣[(12:ℤ)] A = (f:ℍ → ℂ) ∣[(12:ℤ)] B := by
  have hd : (A * B⁻¹).det.val = 1 := by
    rw [map_mul,map_inv,Units.val_mul,hA,one_mul]
    have hh := (B.det).mul_inv
    rw [hB,one_mul] at hh
    exact hh
  rw [val_det_apply,hg] at hd
  change ((Int.castRingHom ℝ).mapMatrix g).det = 1 at hd
  rw [← RingHom.map_det] at hd
  change (g.det : ℝ) = 1 at hd
  have hd' : g.det = 1 := by exact_mod_cast hd
  let γ : SL(2,ℤ) := ⟨g,hd'⟩
  have h : mapGL ℝ γ = A * B⁻¹ := by
    apply Units.ext
    rw [mapGL_coe_matrix,hg]
    rfl
  have he : A = mapGL ℝ γ * B := by rw [h,inv_mul_cancel_right]
  rw [he,SlashAction.slash_mul,SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) f _ ⟨γ,rfl⟩]

theorem row_step (f : CuspForm 𝒮ℒ 12) {q : ℤ} (hq : q ≠ 0) {r w : Row} {a b : ℤ}
    (hd : q ∣ a-b-a*b*wedge r w) :
    slash f r (a/(q:ℝ)) = slash f (r+q • w) (b/(q:ℝ)) := by
  obtain ⟨j,hj⟩ := hd
  exact slash_integer f (det_U _ _) (det_U _ _) _ (ratio_mat hq hj)

end

end HeckeShadow.Rankin
end

section
/-! Averaging translations along the residue fibers of a primitive row. -/

namespace HeckeShadow.Rankin

open Matrix
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev Cells (Q : ℕ) := ZMod Q × ZMod Q
variable {Q : ℕ} [NeZero Q]

def lift (v : Cells Q) : Row := ((v.1.val:ℤ),(v.2.val:ℤ))
def move (r : Row) (v : Cells Q) := r + (Q:ℤ) • lift v
def pairing (r : Row) (v : Cells Q) : ZMod Q := (r.1:ZMod Q)*v.2 - (r.2:ZMod Q)*v.1
def prim (Q : ℕ) (r : Row) := ∃ v : Cells Q, pairing r v = 1

omit [NeZero Q] in
theorem pair_move (r : Row) (u v : Cells Q) :
    pairing (move r v) u = pairing r u := by
  simp [pairing,move,zsmul_eq_mul]

omit [NeZero Q] in
theorem prim_move (r : Row) (v : Cells Q) : prim Q (move r v) ↔ prim Q r := by
  simp only [prim,pair_move]

theorem wedge_cast (r : Row) (u v : Cells Q) :
    (wedge (move r v) (lift (v+u) - lift v):ZMod Q) = pairing r u := by
  simp [wedge,move,lift,pairing]

omit [NeZero Q] in
theorem prim_scaled {r : Row} (h : Int.gcd r.1 r.2 = 1)
    (m : ℤ) (hm : IsUnit (m:ZMod Q)) : prim Q (m • r) := by
  obtain ⟨a,b,hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  have hh : (a:ZMod Q)*r.1 + (b:ZMod Q)*r.2 = 1 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod Q)) hab
  refine ⟨(-(b:ZMod Q)*(m:ZMod Q)⁻¹,(a:ZMod Q)*(m:ZMod Q)⁻¹),?_⟩
  rw [show m • r = (m*r.1,m*r.2) by ext <;> simp [zsmul_eq_mul]]
  simp only [pairing,Int.cast_mul]
  calc
    _ = ((a:ZMod Q)*r.1 + (b:ZMod Q)*r.2) * ((m:ZMod Q)*(m:ZMod Q)⁻¹) := by ring
    _ = 1 := by rw [hh,ZMod.mul_inv_of_unit _ hm,one_mul]

omit [NeZero Q] in
theorem prim_choose {r : Row} (hr : prim Q r) (a : ZMod Q) :
    ∃ u : Cells Q, pairing r u = a := by
  obtain ⟨v,hv⟩ := hr
  refine ⟨(v.1*a,v.2*a),?_⟩
  unfold pairing at *
  dsimp only
  linear_combination a * hv

theorem move_slash (f : CuspForm 𝒮ℒ 12) (r : Row) (a : ZMod Q)
    (u : Cells Q) (hu : a - 1 - a * pairing r u = 0) (v : Cells Q) :
    slash f (move r v) (a.val/(Q:ℝ)) =
      slash f (move r (v+u)) (1/(Q:ℝ)) := by
  let w := lift (v+u) - lift v
  have he : move r v + (Q:ℤ) • w = move r (v+u) := by
    unfold move w
    rw [smul_sub]
    abel
  have hd : (Q:ℤ) ∣ (a.val:ℤ)-1-(a.val:ℤ)*1*wedge (move r v) w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [w,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val,
      mul_one,wedge_cast]
    exact hu
  have hq : (Q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have h := row_step f hq hd
  rw [he] at h
  push_cast at h
  exact h

theorem translated_sum (f : CuspForm 𝒮ℒ 12) {r : Row} (hr : prim Q r)
    {a : ZMod Q} (ha : IsUnit a) (z : ℍ) :
    (∑ v : Cells Q, slash f (move r v) (a.val/(Q:ℝ)) z) =
      ∑ v : Cells Q, slash f (move r v) (1/(Q:ℝ)) z := by
  obtain ⟨u,hu⟩ := prim_choose hr (a⁻¹ * (a-1))
  have he : a-1-a*pairing r u = 0 := by rw [hu,← mul_assoc,ZMod.mul_inv_of_unit _ ha,one_mul,sub_self]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight u) (fun v => slash f (move r v) (1/(Q:ℝ)) z))
  exact Finset.sum_congr rfl (fun v _ => congrFun (move_slash f r a u he v) z)

end

end HeckeShadow.Rankin
end

section
/-! Fourier transform in the translation parameter. -/

namespace HeckeShadow.Rankin

open Complex Filter Function.Periodic Matrix Finset
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

def shifted (f : CuspForm 𝒮ℒ 12) (t : ℕ) (z : ℍ) :=
  (Q:ℂ)⁻¹ * ∑ j : ZMod Q, ZMod.dft χ j * Twist.translate f (Twist.rat j*t) z

theorem shift_phase (j : ZMod Q) (t n : ℕ) :
    qParam 1 ((Twist.rat j*t:ℚ):ℂ)^n = ZMod.stdAddChar (j * ((t:ZMod Q)*(n:ZMod Q))) := by
  rw [← Nat.cast_mul,← Twist.phase,qParam,qParam,← exp_nat_mul,← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem q_sum (f : CuspForm 𝒮ℒ 12) (x : ℚ) (z : ℍ) :
    HasSum (fun n => qParam 1 (x:ℂ)^n * ((qExpansion 1 f).coeff n * qParam 1 z ^ n))
      (Twist.translate f x z) := by
  refine (ModularForm.hasSum_qExpansion (Twist.translate f x) zero_lt_one
    (Twist.period x) z).congr_fun (fun n => ?_)
  rw [Twist.coeff_shift]
  ring

theorem shifted_sum (f : CuspForm 𝒮ℒ 12) (t : ℕ) (z : ℍ) :
    HasSum (fun n : ℕ => χ ((t:ZMod Q)*(n:ZMod Q)) * ((qExpansion 1 f).coeff n * qParam 1 z ^ n))
      (shifted χ f t z) := by
  have h := hasSum_sum (s := univ)
    (f := fun j : ZMod Q => fun n : ℕ =>
      ZMod.dft χ j * (qParam 1 ((Twist.rat j*t:ℚ):ℂ)^n *
        ((qExpansion 1 f).coeff n * qParam 1 z ^ n)))
    (a := fun j => ZMod.dft χ j * Twist.translate f (Twist.rat j*t) z)
    (fun j _ => (q_sum f (Twist.rat j*t) z).mul_left _)
  refine (h.mul_left (Q:ℂ)⁻¹).congr_fun (fun n => ?_)
  have hi := congrFun (ZMod.dft.symm_apply_apply (χ : ZMod Q → ℂ)) ((t:ZMod Q)*(n:ZMod Q))
  rw [ZMod.invDFT_apply] at hi
  simp only [smul_eq_mul] at hi
  rw [← hi,mul_assoc,sum_mul]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [shift_phase]; ring)

theorem shifted_scale (f : CuspForm 𝒮ℒ 12) (t : ℕ) (z : ℍ) :
    shifted χ f t z = χ t * shifted χ f 1 z := by
  apply (shifted_sum χ f t z).unique
  refine ((shifted_sum χ f 1 z).mul_left (χ t)).congr_fun (fun n => ?_)
  simp [map_mul,mul_assoc]

theorem shift_one (f : CuspForm 𝒮ℒ 12) (z : ℍ) :
    HasSum (fun n : ℕ => χ n * (qExpansion 1 f).coeff n * qParam 1 z ^ n)
      (shifted χ f 1 z) := by
  simpa only [Nat.cast_one,one_mul,mul_assoc] using shifted_sum χ f 1 z

end

end HeckeShadow.Rankin
end

section
/-! Evaluating the row kernel on a coset and its integer multiples. -/

namespace HeckeShadow.Rankin

open Matrix Matrix.SpecialLinearGroup Finset DRMeasure
open UpperHalfPlane hiding I
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped MatrixGroups ModularForm UpperHalfPlane ComplexConjugate

noncomputable section
variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

def V (r : Row) (z : ℍ) : ℂ :=
  (Q:ℂ)⁻¹ * ∑ j : ZMod Q, ZMod.dft χ j *
    petersson 12 f (slash f r (j.val/(Q:ℝ))) z

def V0 (z : ℍ) := petersson 12 f (shifted χ f 1) z

def W (s : ℂ) (z : ℍ) := (z.im:ℂ)^s * V0 χ f z

theorem slash_translated (g : SL(2,ℤ)) (x : ℚ) (z : ℍ) :
    petersson 12 f (slash f (bottom g) (x:ℝ)) z =
    petersson 12 f (Twist.translate f x) (g • z) := by
  rw [← petersson_slash_SL,ModularForm.SL_slash,ModularForm.SL_slash]
  change _ = petersson 12 ((f:ℍ → ℂ) ∣[(12:ℤ)] mapGL ℝ g)
    ((Twist.translate f x:ℍ → ℂ) ∣[(12:ℤ)] mapGL ℝ g) z
  rw [
    SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) f _ ⟨g,rfl⟩,← slash_row]
  rfl

theorem slash_scaled (g : SL(2,ℤ)) (m : ℤ) (j : ZMod Q) (z : ℍ) :
    petersson 12 f (slash f (m • bottom g) (j.val/(Q:ℝ))) z =
    petersson 12 f (Twist.translate f (Twist.rat j * (m.natAbs^2:ℕ))) (g • z) := by
  rw [← slash_translated,slash,scale_U]
  congr 3
  unfold Twist.rat
  push_cast
  simp

theorem V_scaled (g : SL(2,ℤ)) (m : ℤ) (z : ℍ) :
    V χ f (m • bottom g) z = (χ m.natAbs)^2 * V0 χ f (g • z) := by
  unfold V
  simp_rw [slash_scaled]
  have hs := shifted_scale χ f (m.natAbs^2) (g • z)
  rw [Nat.cast_pow,map_pow] at hs
  unfold V0 petersson
  rw [← mul_assoc,mul_left_comm ((χ m.natAbs)^2),← hs]
  simp only [shifted,mul_sum,sum_mul]
  exact sum_congr rfl (fun j _ => by ring)

theorem bottom_eq (r : CosetIdx) :
    bottom (gamma0CuspRepresentative 1 1 r) = DeltaRankin.row r := rfl

theorem vec_eq (r : CosetIdx) (n : ℕ) (b : Bool) : DeltaRankin.vec (r,n,b) =
    DeltaRankin.signN n b • bottom (gamma0CuspRepresentative 1 1 r) := by
  rw [bottom_eq]
  ext <;> simp [DeltaRankin.vec,zsmul_eq_mul]

theorem V_vec (r : CosetIdx) (n : ℕ) (b : Bool) (z : ℍ) :
    V χ f (DeltaRankin.vec (r,n,b)) z = (χ (n+1:ℕ))^2 * V0 χ f (r.out⁻¹ • z) := by
  rw [vec_eq,V_scaled,gamma0_cusp_representative_smul,one_smul]
  have h : (DeltaRankin.signN n b).natAbs = n+1 := by
    cases b <;> simp [DeltaRankin.signN] <;> omega
  rw [h]

end

end HeckeShadow.Rankin
end

section
/-! Cancellation in each row residue class for a primitive character. -/

namespace HeckeShadow.Rankin

open Matrix Finset DRMeasure
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm UpperHalfPlane ComplexConjugate

noncomputable section
variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

theorem V_neg (r : Row) (z : ℍ) : V χ f (-r) z = V χ f r z := by
  have h (x : ℝ) : U (-r) x = U r x := by simpa using scale_U r (-1) x
  simp only [V,slash,h]

theorem vanishing_nonprim [Nontrivial (ZMod Q)] {r : Row} (hr : ¬ prim Q r) (z : ℍ) :
    V χ f r z = 0 := by
  by_cases h : r = 0
  · rw [h,← zero_smul ℤ (bottom (1:SL(2,ℤ))),V_scaled]
    simp [MulChar.map_zero]
  obtain ⟨⟨a,n,b⟩,rfl⟩ := DeltaRankin.vsurj r h
  rw [V_vec]
  have hnu : ¬ IsUnit ((n+1:ℕ):ZMod Q) := by
    intro hu
    apply hr
    rw [vec_eq,bottom_eq]
    apply prim_scaled (DeltaRankin.rgcd a)
    cases b
    · simp only [DeltaRankin.signN,Bool.false_eq_true,↓reduceIte,Int.cast_neg]
      exact (show IsUnit (((n:ℤ)+1:ℤ):ZMod Q) by simpa using hu).neg
    · simpa [DeltaRankin.signN] using hu
  rw [MulChar.map_nonunit χ hnu,zero_pow (by decide : 2≠0),zero_mul]

theorem dft_sum [Nontrivial (ZMod Q)] : (∑ j, ZMod.dft χ j) = 0 := by
  have hi := congrFun (ZMod.dft.symm_apply_apply (χ : ZMod Q → ℂ)) 0
  rw [ZMod.invDFT_apply] at hi
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  simpa [hq,MulChar.map_zero] using hi

theorem dft_support (hχ : χ.IsPrimitive) {a : ZMod Q} (ha : ¬ IsUnit a) :
    ZMod.dft χ a = 0 := by
  rw [hχ.fourierTransform_eq_inv_mul_gaussSum, MulChar.map_nonunit _ (by simpa using ha),zero_mul]

theorem row_cancel [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) (r : Row) (z : ℍ) :
    ∑ v : Cells Q, V χ f (move r v) z = 0 := by
  by_cases hr : prim Q r
  · unfold V
    rw [← mul_sum,sum_comm]
    have he (a : ZMod Q) :
        (∑ v : Cells Q, ZMod.dft χ a * petersson 12 f (slash f (move r v) (a.val/(Q:ℝ))) z) =
          ZMod.dft χ a * (∑ v : Cells Q, petersson 12 f (slash f (move r v) (1/(Q:ℝ))) z) := by
      by_cases ha : IsUnit a
      · simp only [petersson,← mul_sum,← sum_mul,translated_sum f hr ha z]
      · simp [dft_support χ hχ ha]
    simp_rw [he]
    rw [← sum_mul,dft_sum,zero_mul,mul_zero]
  · exact sum_eq_zero (fun v _ => vanishing_nonprim χ f (fun h => hr ((prim_move r v).mp h)) z)

theorem row_cancel_sub [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) (r : Row) (z : ℍ) :
    ∑ v : Cells Q, V χ f (r - (Q:ℤ) • lift v) z = 0 := by
  have he (v : Cells Q) : move (-r) v = -(r - (Q:ℤ) • lift v) := by unfold move; abel
  simpa only [he,V_neg] using row_cancel χ f hχ (-r) z

end

end HeckeShadow.Rankin
end

section
-- Adapted from Mathlib.Analysis.Fourier.AddCircle and Mathlib.NumberTheory.ModularForms.Bounds.

/-! A sesquilinear Parseval identity for two different q-expansions. -/

namespace HeckeShadow.Rankin

open MeasureTheory Complex AddCircle UpperHalfPlane
open scoped ComplexConjugate Real InnerProductSpace Manifold UpperHalfPlane

noncomputable section

theorem cross_sum {T : ℝ} [Fact (0 < T)] (f g : Lp ℂ 2 (@haarAddCircle T _)) :
    HasSum (fun n => conj (fourierCoeff f n) * fourierCoeff g n)
      (∫ x : AddCircle T, conj (f x) * g x ∂haarAddCircle) := by
  simp_rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply,inner_conj_symm]
  simpa only [L2.inner_def f g,RCLike.inner_apply'] using
    fourierBasis.hasSum_inner_mul_inner f g

theorem cross_on {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    HasSum (fun n => conj (fourierCoeffOn hab f n) * fourierCoeffOn hab g n)
      ((b-a)⁻¹ • ∫ x in a..b, conj (f x) * g x) := by
  have := Fact.mk (by linarith : 0 < b-a)
  rw [← add_sub_cancel a b] at hf hg
  have h := hf.memLp_liftIoc.haarAddCircle
  have k := hg.memLp_liftIoc.haarAddCircle
  convert cross_sum h.toLp k.toLp
  · simp [fourierCoeff_congr_ae h.coeFn_toLp,
      fourierCoeff_liftIoc_eq]
  · simp [fourierCoeff_congr_ae k.coeFn_toLp,fourierCoeff_liftIoc_eq]
  · nth_rw 2 [← add_sub_cancel a b]
    rw [← integral_liftIoc_eq_intervalIntegral,← integral_haarAddCircle]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp,k.coeFn_toLp] with x hx hy
    rw [hx,hy]
    rfl

theorem cross_parseval {f g : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hp : Function.Periodic (f ∘ ofComplex) h) (hd : MDiff f)
    (hb : IsBoundedAtImInfty f)
    (kp : Function.Periodic (g ∘ ofComplex) h) (kd : MDiff g)
    (kb : IsBoundedAtImInfty g) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => conj ((qExpansion h f).coeff n) * (qExpansion h g).coeff n *
       Real.exp (-(4 * π * n * y / h)))
      (h⁻¹ • ∫ x in 0..h, conj (f ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩) *
        g ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩) := by
  have cont (a : ℍ → ℂ) (ha : MDiff a) :
      Continuous (fun x : ℝ => a ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩) := by
    fun_prop
  have hP := (cross_on hh
    ((memLp_two_iff_integrable_sq_norm (cont f hd).aestronglyMeasurable).2
      ((cont f hd).norm.pow 2).integrableOn_Ioc)
    ((memLp_two_iff_integrable_sq_norm (cont g kd).aestronglyMeasurable).2
      ((cont g kd).norm.pow 2).integrableOn_Ioc)).nat_add_neg_add_one
  simp only [sub_zero] at hP
  refine hP.congr_fun (fun n => ?_)
  rw [show (-((n : ℤ) + 1) : ℤ) = -(n + 1 : ℕ) by push_cast; ring,
    fourierCoeffOn_neg_eq_zero hh kp kd kb hy n,mul_zero,add_zero,
    qExpansion_coeff_eq_exp_mul_fourierCoeffOn hh hp hd hb hy n,
    qExpansion_coeff_eq_exp_mul_fourierCoeffOn hh kp kd kb hy n,map_mul,conj_ofReal]
  have he : (Real.exp (2 * π * n * y / h):ℂ)^2 * Real.exp (-(4 * π * n * y / h)) = 1 := by
    rw [← ofReal_pow,← ofReal_mul,sq,← Real.exp_add,← Real.exp_add]
    simp [show 2 * π * n * y / h + 2 * π * n * y / h + -(4 * π * n * y / h) = 0 by ring]
  linear_combination conj (fourierCoeffOn hh _ n) * fourierCoeffOn hh _ n * he

end

end HeckeShadow.Rankin
end

section
-- Follows the strip argument in Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Strip.

/-! Fourier coefficients of the twist and their contribution to the strip integral. -/

namespace HeckeShadow.Rankin

open MeasureTheory Complex DRMeasure MordellHecke
open UpperHalfPlane hiding I
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped ComplexConjugate Real Manifold UpperHalfPlane MatrixGroups ModularForm

noncomputable section
variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

theorem shift_per : Function.Periodic (shifted χ f 1 ∘ ofComplex) ((1:ℝ):ℂ) := by
  intro z
  simp only [Function.comp_apply,shifted]
  refine congrArg ((Q:ℂ)⁻¹ * ·) (Finset.sum_congr rfl (fun j _ => ?_))
  let x := Twist.rat j * (1:ℕ)
  exact congrArg (ZMod.dft χ j * ·)
    (SlashInvariantFormClass.periodic_comp_ofComplex (Twist.translate f x) (Twist.period x) z)

theorem shift_holo : MDiff (shifted χ f 1) := by
  let b := fun j : ZMod Q => fun z : ℍ =>
    ZMod.dft χ j * Twist.translate f (Twist.rat j * (1:ℕ)) z
  have hb (j : ZMod Q) : MDiff (b j) :=
    mdifferentiable_const.mul (ModularFormClass.holo (Twist.translate f _))
  have he : shifted χ f 1 = fun z => (Q:ℂ)⁻¹ * (∑ j, b j) z := by
    funext z
    simp only [shifted,Finset.sum_apply,b]
  rw [he]
  exact mdifferentiable_const.mul (MDifferentiable.sum (fun i _ => hb i))

theorem shift_bdd : IsBoundedAtImInfty (shifted χ f 1) :=
  isBoundedAtImInfty_of_hasSum_qExpansion (c := fun n : ℕ => χ n * (qExpansion 1 f).coeff n)
    one_pos (shift_one χ f)

theorem shift_coeff (n : ℕ) :
    (qExpansion 1 (shifted χ f 1)).coeff n = χ n * (qExpansion 1 f).coeff n :=
  (qExpansion_coeff_unique (⟨shifted χ f 1,(shift_holo χ f).continuous⟩ : C(ℍ,ℂ))
    (c := fun n : ℕ => χ n * (qExpansion 1 f).coeff n) one_pos
    (analyticAt_cuspFunction_zero one_pos (shift_per χ f) (shift_holo χ f) (shift_bdd χ f))
    (shift_one χ f) n).symm

theorem wc (s : ℂ) : Continuous (W χ f s) := by
  have h : Continuous (fun z : ℍ => (z.im:ℂ)) := continuous_ofReal.comp continuous_im
  exact (h.cpow continuous_const (fun z => ofReal_mem_slitPlane.mpr z.im_pos)).mul
    (petersson_continuous _ (ModularFormClass.holo f).continuous (shift_holo χ f).continuous)

theorem wp (s : ℂ) (z : ℍ) : W χ f s ((1:ℝ) +ᵥ z) = W χ f s z := by
  have h (g : ℍ → ℂ) (hg : Function.Periodic (g ∘ ofComplex) ((1:ℝ):ℂ)) :
      g ((1:ℝ) +ᵥ z) = g z := by
    have hh := hg (z:ℂ)
    rw [Function.comp_apply,Function.comp_apply,ofComplex_apply_of_im_pos
      (by simpa using z.im_pos),ofComplex_apply_of_im_pos z.im_pos] at hh
    have he : (⟨(z:ℂ) + ((1:ℝ):ℂ),by simpa using z.im_pos⟩:ℍ) = (1:ℝ) +ᵥ z := by
      ext1
      exact (add_comm _ _).trans (coe_vadd _ _).symm
    rw [he] at hh
    exact hh
  simp only [W,V0,petersson,vadd_im,h _ (shift_per χ f),
    h _ (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)]

def A (z : ℍ) := conj (f z) * shifted χ f 1 z
def avg (y : ℝ) := ∫ x in Set.Ico (0:ℝ) 1, A χ f (upperHalfPlaneAt (x,y))

theorem parse (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => χ n * a n^2 * Real.exp (-π * (4*(n:ℝ)) * y))
      (avg χ CuspForm.discriminant y) := by
  have h := cross_parseval (h := 1) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
    (ModularFormClass.holo CuspForm.discriminant) (ModularFormClass.bdd_at_infty CuspForm.discriminant)
    (shift_per χ CuspForm.discriminant) (shift_holo χ CuspForm.discriminant)
    (shift_bdd χ CuspForm.discriminant) hy
  rw [inv_one,one_smul,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc] at h
  have he (x : ℝ) : upperHalfPlaneAt (x,y) =
      (⟨(x:ℂ) + y * UpperHalfPlane.I,by simpa using hy⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simpa using upperHalfPlaneAt_coe (x := x) hy
  unfold avg A
  simp_rw [he]
  refine h.congr_fun fun n => ?_
  rw [shift_coeff]
  change _ = conj (a n) * (χ n * a n) * _
  rw [mul_left_comm (conj (a n)),← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,DeltaRankin.sq]
  congr 3
  ring

end

end HeckeShadow.Rankin
end

section
/-! Uniform exponential decay of the row kernel, with constants independent of the row. -/

namespace HeckeShadow.Rankin

open Complex Filter Asymptotics Finset Matrix
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

noncomputable section
variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

def mag (g : ℍ → ℂ) (z : ℍ) : ℝ := ‖g z‖ * z.im ^ 6

theorem pet_norm (g h : ℍ → ℂ) (z : ℍ) :
    ‖petersson 12 g h z‖ = mag g z * mag h z := by
  simp only [mag,petersson,norm_mul,norm_conj,norm_zpow,norm_real,Real.norm_of_nonneg z.im_pos.le]
  norm_num
  ring

theorem mag_slash (r : Row) (x : ℝ) (z : ℍ) :
    mag (slash f r x) z = mag f (U r x • z) := by
  have h := congrArg norm (petersson_slash 12 f f (U r x) z)
  rw [det_U,abs_one,ofReal_one,complexUnitZpow,one_mul,norm_σ,pet_norm,pet_norm] at h
  apply (sq_eq_sq₀ (by unfold mag; positivity) (by unfold mag; positivity)).mp
  rw [pow_two,pow_two]
  exact h

theorem mag_decay : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ z : ℍ, mag f z ≤ C * Real.exp (-a*z.im) := by
  obtain ⟨B,hB⟩ := CuspFormClass.exists_bound f
  have hb (z : ℍ) : mag f z ≤ B := by
    have he : ((12:ℤ):ℝ)/2 = (6:ℕ) := by norm_num
    simpa only [he,Real.rpow_natCast,← le_div_iff₀ (by positivity : 0 < z.im^6),mag] using hB z
  obtain ⟨b,hb',hf⟩ := ModularFormClass.exp_decay_atImInfty' f (CuspFormClass.zero_at_infty f)
  obtain ⟨a,ha,hab⟩ := exists_between hb'
  have hm : mag f =O[atImInfty] fun z => Real.exp (-a*z.im) := by
    refine (hf.norm_left.mul (isBigO_refl (fun z : ℍ => z.im^6) _)).trans ?_
    simpa only [Function.comp_def,Real.rpow_natCast] using!
      ((isLittleO_exp_mul_rpow_of_lt (6:ℕ) (neg_lt_neg hab)).isBigO.comp_tendsto
        (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop))
  obtain ⟨D,hD,h⟩ := hm.exists_pos
  rw [isBigOWith_iff,atImInfty,eventually_comap,eventually_atTop] at h
  obtain ⟨T,hT⟩ := h
  refine ⟨a,max D (B / Real.exp (-a*T)),ha,lt_max_of_lt_left hD,fun z => ?_⟩
  rcases le_total T z.im with ht|ht
  · have hh := hT _ ht z rfl
    rw [Real.norm_of_nonneg (by unfold mag; positivity),Real.norm_of_nonneg (by positivity)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (hb z).trans ?_
    have he : B ≤ max D (B / Real.exp (-a*T)) * Real.exp (-a*T) :=
      (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht (by linarith))) (le_max_of_le_left hD.le))

theorem V_decay : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (r : Row) (z : ℍ), ‖V χ f r z‖ ≤ C * Real.exp (-a*z.im) := by
  obtain ⟨a,D,ha,hD,hd⟩ := mag_decay f
  let K := ‖(Q:ℂ)⁻¹‖ * ∑ j, ‖ZMod.dft χ j‖
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨a,K*(D*D)+1,ha,by positivity,fun r z => ?_⟩
  have hp (x : ℝ) : ‖petersson 12 f (slash f r x) z‖ ≤ D * D * Real.exp (-a*z.im) := by
    rw [pet_norm,mag_slash,mul_right_comm]
    refine mul_le_mul (hd z) ?_ (by unfold mag; positivity) (by positivity)
    refine (hd _).trans (mul_le_of_le_one_right hD.le ?_)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (im_pos _).le
  rw [V,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  unfold K
  rw [mul_assoc,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)

theorem V0_decay : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ z : ℍ, ‖V0 χ f z‖ ≤ C * Real.exp (-a*z.im) := by
  obtain ⟨a,C,ha,hC,h⟩ := V_decay χ f
  refine ⟨a,C,ha,hC,fun z => ?_⟩
  have hv := h ((1:ℤ) • bottom (1:SL(2,ℤ))) z
  rw [V_scaled,Int.natAbs_one,Nat.cast_one,map_one,one_pow,one_mul,one_smul] at hv
  exact hv

end

end HeckeShadow.Rankin
end
