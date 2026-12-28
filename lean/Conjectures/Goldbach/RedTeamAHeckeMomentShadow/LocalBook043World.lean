import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook042World
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book043World.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- World.Diamond
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
def fixedField (U : Subgroup DM.SL) : Subfield E := {
  carrier := {a | ∀ A ∈ U, act A a = a}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _
  inv_mem' := by
    intro a ha A h
    rw [map_inv₀,ha A h]
  , add_mem' := by
    intro a b ha hb A h
    rw [map_add,ha A h,hb A h]
  neg_mem' := by
    intro a ha A h
    rw [map_neg,ha A h]
  mul_mem' := by
    intro a b ha hb A h
    rw [map_mul,ha A h,hb A h]
}
abbrev column (N : ℕ) := fixedField (Gamma1 N)
omit [NeZero N] in
lemma column_le (N : ℕ) : column N ≤ principal N := by
  intro a h A hA
  apply h
  have hv : A ∈ Gamma N := Gamma_mem'.mpr (congrArg Subtype.val hA)
  obtain ⟨u,_,v,w⟩ := Gamma_mem.mp hv
  exact (Gamma1_mem N A).mpr ⟨u,w,v⟩
omit [NeZero N] in
lemma trans_in (N : ℕ) (t : ℤ) : trans t ∈ Gamma1 N := by
  simp [Gamma1_mem,DM.trans_eq]
lemma Shift.diamond (hs : Shift N σ a b) (hN : 4 ≤ N)
    (ha : a ∈ column N) (hB : B ∈ Gamma0 N) : Shift N σ (act B a) (act B b) := by
  obtain ⟨d,hd⟩ := multiplier_exists N σ
  obtain ⟨t,ht⟩ := triangle hd.unit hB
  have h := hs.action hN hd ht (column_le N ha)
  have he : act (B * (trans t)⁻¹) a = act B a := by
    rw [map_mul]
    change act B (act _ a) = _
    rw [ha _ ((Gamma1 N).inv_mem (trans_in _ _))]
  rwa [he] at h
lemma Shift.column_mem (hs : Shift N σ a b) (hN : 4 ≤ N) (ha : a ∈ column N) :
    b ∈ column N := by
  intro B hB
  have h := hs.diamond hN ha (Gamma1_in_Gamma0 N hB)
  rw [ha B hB] at h
  exact h.unique hs
theorem column_transport (hN : 4 ≤ N) (σ : ℂ ≃+* ℂ) (ha : a ∈ column N) :
    ∃ b ∈ column N, Shift N σ a b := by
  obtain ⟨b,_,hb⟩ := transport hN σ (column_le _ ha)
  exact ⟨b,hb.column_mem hN ha,hb⟩
end GLPrime.ModularField
end
end

-- Peak.Free
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
lemma low (A : DM.SL) (ζ : ℍ) : lattice ζ (A.val 1) = denom A ζ := by
  rw [lattice,ModularGroup.denom_apply]
lemma high (A : DM.SL) (ζ : ℍ) : lattice ζ (A.val 0) = (↑(A • ζ):ℂ) * denom A ζ := by
  rw [← div_eq_iff (denom_ne_zero _ _),coe_specialLinearGroup_apply,ModularGroup.denom_apply,
    lattice]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Complex.ofReal_intCast]
lemma area (A : DM.SL) (ζ : ℍ) : (A • ζ).im * ‖denom A ζ‖^2 = ζ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (denom_ne_zero _ _)))
lemma fixed_trace (h : A • ζ = ζ) :
    ((A 0 0+A 1 1 : ℤ):ℝ) = 2*(denom A ζ).re := by
  have hi := congrArg Complex.im (high A ζ)
  have hj := congrArg Complex.im (low A ζ)
  have hr := congrArg Complex.re (low A ζ)
  rw [h,mul_comm] at hi
  simp only [lattice,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero,sub_zero] at hi hj hr
  apply mul_right_cancel₀ ζ.im_pos.ne'
  rw [Int.cast_add]
  simp only [coe_im,coe_re] at hi hj hr
  linear_combination hi - ζ.re*hj + ζ.im*hr
lemma fixed_denom (hN : 5 ≤ N) (ha : A ∈ Gamma1 N) (h : A • ζ = ζ) :
    denom A ζ = 1 := by
  let t : ℤ := A 0 0 + A 1 1
  have he : (t:ZMod N) = 2 := by
    obtain ⟨h₁,h₂,_⟩ := (Gamma1_mem _ _).mp ha
    unfold t
    rw [Int.cast_add,h₁,h₂,one_add_one_eq_two]
  have hu := area A ζ
  rw [h] at hu
  have hn : ‖denom A ζ‖^2 = 1 := by
    apply mul_left_cancel₀ ζ.im_pos.ne'
    rw [hu,mul_one]
  have hh : ‖denom A ζ‖ = 1 := by nlinarith [norm_nonneg (denom A ζ)]
  have hb : |(denom A ζ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hh
  rw [abs_le] at hb
  have ht : (t:ℝ) = 2*(denom A ζ).re := fixed_trace h
  have ht₁ : -2 ≤ t := by exact_mod_cast (show (-2:ℝ) ≤ t by linarith)
  have ht₂ : t ≤ 2 := by exact_mod_cast (show (t:ℝ) ≤ 2 by linarith)
  have hc : (N:ℤ) ∣ 2 - t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by
    rw [Int.cast_sub,he,Int.cast_ofNat,sub_self])
  have hd : t = 2 := by
    by_contra h'
    have := Int.le_of_dvd (by omega : 0 < 2-t) hc
    omega
  rw [hd,Int.cast_ofNat] at ht
  have hx : (denom A ζ).re = 1 := by linarith
  have hy := Complex.sq_norm_sub_sq_re (denom A ζ)
  have hz : (denom A ζ).im = 0 := by nlinarith
  exact Complex.ext hx hz
def Free (U : Subgroup DM.SL) : Prop := ∀ A ∈ U, ∀ ζ : ℍ, A • ζ = ζ → A = 1
lemma free_column (hN : 5 ≤ N) : Free (Gamma1 N) := by
  intro A ha ζ h
  have hd := fixed_denom hN ha h
  have he : denom (1:DM.SL) ζ = 1 := by rw [ModularGroup.denom_apply];simp
  apply Subtype.ext
  funext i
  apply lattice_inj ζ
  fin_cases i
  · change lattice ζ (A.val 0) = lattice ζ ((1:DM.SL).val 0)
    rw [high,high,h,hd,he,one_smul]
  change lattice ζ (A.val 1) = lattice ζ ((1:DM.SL).val 1)
  rw [low,low,hd,he]
end GLPrime.ModularField
end
end

-- Peak.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
def offsetD (ζ : ℍ) (A : DM.SL) (τ : ℍ) : ℂ :=
  ((↑(A • τ) : ℂ) - conj (ζ : ℂ)) * denom A τ
def pointKernel (ζ : ℍ) (A : DM.SL) (τ : ℍ) : ℂ :=
  ((ζ:ℂ) - conj (ζ:ℂ)) / offsetD ζ A τ
lemma pos_distance (ξ ζ : ℍ) : ζ.im < ‖(ξ:ℂ) - conj (ζ:ℂ)‖ := by
  refine lt_of_lt_of_le ?_ (Complex.im_le_norm _)
  simp only [Complex.sub_im,Complex.conj_im,coe_im,sub_neg_eq_add]
  exact lt_add_of_pos_left _ ξ.im_pos
lemma distance_ne (ξ ζ : ℍ) : (ξ:ℂ) - conj (ζ:ℂ) ≠ 0 :=
  norm_pos_iff.mp (ζ.im_pos.trans (pos_distance _ _))
lemma offsetD_ne (ζ : ℍ) (A : DM.SL) (τ : ℍ) : offsetD ζ A τ ≠ 0 :=
  mul_ne_zero (distance_ne _ _) (denom_ne_zero _ _)
lemma pointKernel_one (ζ : ℍ) : pointKernel ζ 1 ζ = 1 := by
  rw [pointKernel,offsetD,one_smul,ModularGroup.denom_apply]
  simp only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0),
    Matrix.one_apply_eq,Int.cast_zero,Int.cast_one,zero_mul,zero_add,mul_one]
  exact div_self (distance_ne _ _)
lemma offsetD_rows (ζ : ℍ) (A : DM.SL) (τ : ℍ) :
    offsetD ζ A τ = lattice τ (A.val 0) - conj (ζ:ℂ) * lattice τ (A.val 1) := by
  rw [offsetD,high,low,sub_mul]
lemma offsetD_hol (ζ : ℍ) (A : DM.SL) : MDiff (offsetD ζ A) := by
  have h (r : Fin 2 → ℤ) : MDiff fun τ => lattice τ r :=
    (mdifferentiable_const.mul mdifferentiable_coe).add mdifferentiable_const
  simp only [show offsetD ζ A = _ from funext (offsetD_rows ζ A)]
  exact (h _).sub (mdifferentiable_const.mul (h _))
lemma pointKernel_hol (ζ : ℍ) (A : DM.SL) : MDiff (pointKernel ζ A) :=
  mdifferentiable_const.div (offsetD_hol ζ A) (offsetD_ne ζ A)
lemma offsetD_mul (ζ : ℍ) (A B : DM.SL) (τ : ℍ) :
    offsetD ζ (A*B) τ = offsetD ζ A (B • τ) * denom B τ := by
  rw [offsetD,offsetD,mul_smul,DM.denom_mul,mul_assoc]
lemma pointKernel_mul (ζ : ℍ) (A B : DM.SL) (τ : ℍ) :
    pointKernel ζ A (B • τ) = pointKernel ζ (A*B) τ * denom B τ := by
  rw [pointKernel,pointKernel,offsetD_mul,div_mul_eq_div_div,div_mul_cancel₀ _ (denom_ne_zero _ _)]
end GLPrime.ModularField
end
end

-- Peak.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
lemma distance_sq (ξ ζ : ℍ) :
    ‖(ξ:ℂ) - conj (ζ:ℂ)‖^2 = ‖(ξ:ℂ) - ζ‖^2 + 4 * ξ.im * ζ.im := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.conj_re,
    Complex.sub_im,Complex.conj_im,coe_re,coe_im]
  ring
lemma deep (h : A • ζ ≠ ζ) : ‖pointKernel ζ A ζ‖ < 1 := by
  have hn : 0 < ‖denom A ζ‖ := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hd : 0 < ‖(↑(A • ζ):ℂ) - ζ‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => h (UpperHalfPlane.ext e)))
  rw [pointKernel,norm_div,div_lt_one (norm_pos_iff.mpr (offsetD_ne _ _ _))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [offsetD,norm_mul,mul_pow,distance_sq,distance_sq,sub_self,norm_zero]
  have hp := mul_pos (pow_pos hd 2) (pow_pos hn 2)
  nlinarith [congrArg (fun u => 4 * u * ζ.im) (area A ζ)]
lemma bound_lower (ζ : ℍ) (A : DM.SL) (τ : ℍ) :
    ‖pointKernel ζ A τ‖ * ‖lattice τ (A.val 1)‖ ≤
      ‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im := by
  rw [pointKernel,norm_div,offsetD,norm_mul,low,div_mul_eq_div_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (denom_ne_zero _ _))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ζ.im_pos (pos_distance _ _).le
lemma bound_upper (ζ : ℍ) (A : DM.SL) (τ : ℍ) :
    ‖pointKernel ζ A τ‖ * ‖lattice τ (A.val 0)‖ ≤
      ‖(ζ:ℂ) - conj (ζ:ℂ)‖ + ‖(ζ:ℂ)‖ * (‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im) := by
  have ho : lattice τ (A.val 0) = offsetD ζ A τ + conj (ζ:ℂ) * lattice τ (A.val 1) := by
    rw [offsetD_rows,sub_add_cancel]
  have he : ‖pointKernel ζ A τ‖ * ‖offsetD ζ A τ‖ = ‖(ζ:ℂ) - conj (ζ:ℂ)‖ := by
    rw [← norm_mul,pointKernel,div_mul_cancel₀ _ (offsetD_ne _ _ _)]
  rw [ho]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add,he,norm_mul,Complex.norm_conj,mul_left_comm]
  gcongr
  exact bound_lower _ _ _
end GLPrime.ModularField
end
end

-- Peak.Majorant
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
lemma row_nonzero (A : DM.SL) (i : Fin 2) : A.val i ≠ 0 := by
  intro h
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have ha := congrFun h 0
  have hb := congrFun h 1
  fin_cases i <;> simp_all
def ceilingD (ζ : ℍ) : ℝ := ‖(ζ:ℂ) - conj (ζ:ℂ)‖ +
    ‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im + ‖(ζ:ℂ)‖ * (‖(ζ:ℂ) - conj (ζ:ℂ)‖ / ζ.im)
lemma bound_row (ζ : ℍ) (A : DM.SL) (τ : ℍ) (i : Fin 2) :
    ‖pointKernel ζ A τ‖ * ‖lattice τ (A.val i)‖ ≤ ceilingD ζ := by
  have := ζ.im_pos
  unfold ceilingD
  fin_cases i
  · exact (bound_upper ζ A τ).trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  exact (bound_lower ζ A τ).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
def cost (ζ : ℍ) (J : ℝ) (hB : 0 < B₀) : ℝ :=
  ceilingD ζ / EisensteinSeries.r ⟨⟨J,B₀⟩,hB⟩
def termRow (k : ℕ) (r : Fin 2 → ℤ) := (‖r‖^k)⁻¹
lemma bound_single (ζ : ℍ) (A : DM.SL) (hB : 0 < B₀) (ht : τ ∈ verticalStrip J B₀)
    (i : Fin 2) (k : ℕ) :
    ‖pointKernel ζ A τ‖ ^ k ≤ cost ζ J hB ^ k * termRow k (A.val i) := by
  have hr := r_pos (⟨⟨J,B₀⟩,hB⟩ : ℍ)
  have hp := norm_pos_iff.mpr (row_nonzero A i)
  have h : EisensteinSeries.r ⟨⟨J,B₀⟩,hB⟩ * ‖A.val i‖ ≤ ‖lattice τ (A.val i)‖ :=
    (mul_le_mul_of_nonneg_right (r_lower_bound_on_verticalStrip τ hB ht) hp.le).trans
      (r_mul_max_le τ (row_nonzero A i))
  have hd := (mul_le_mul_of_nonneg_left h (norm_nonneg (pointKernel ζ A τ))).trans
    (bound_row ζ A τ i)
  rw [termRow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hp _),← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [cost,le_div_iff₀ hr, mul_assoc,mul_comm ‖A.val i‖]
  exact hd
lemma row_sum (q : ℕ) : Summable (termRow (6*(q+1))) := by
  have hi : (2:ℝ) < (↑(6*(q+1):ℕ):ℝ) := by exact_mod_cast (show 2 < 6*(q+1) by omega)
  exact (summable_one_div_norm_rpow hi).congr fun r => by
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast];rfl
end GLPrime.ModularField
end
end

-- Peak.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
def feet (A : DM.SL) : (Fin 2 → ℤ) × (Fin 2 → ℤ) := (A.val 0,A.val 1)
lemma feet_injective : Function.Injective feet := by
  intro A B h
  have ha : A.val 0 = B.val 0 := congrArg Prod.fst h
  have hb : A.val 1 = B.val 1 := congrArg Prod.snd h
  apply Subtype.ext
  funext i;fin_cases i <;> assumption
def allowance (ζ : ℍ) (J : ℝ) (hB : 0 < B₀) (q : ℕ) (A : DM.SL) :=
  (cost ζ J hB ^ (6*(q+1)))^2 *
    (termRow (6*(q+1)) (A.val 0) * termRow (6*(q+1)) (A.val 1))
lemma allowance_sum (ζ : ℍ) (J : ℝ) (hB : 0 < B₀) (q : ℕ) :
    Summable (allowance ζ J hB q) := by
  have hn (r : Fin 2 → ℤ) : 0 ≤ termRow (6*(q+1)) r := by unfold termRow; positivity
  exact (((row_sum q).mul_of_nonneg (row_sum q) hn hn).comp_injective feet_injective).mul_left _
lemma dominated (ζ : ℍ) (q : ℕ) (A : DM.SL) (hB : 0 < B₀) (hτ : τ ∈ verticalStrip J B₀) :
    ‖pointKernel ζ A τ ^ (12*(q+1))‖ ≤ allowance ζ J hB q A := by
  have h0 := bound_single ζ A hB hτ 0 (6*(q+1))
  have h1 := bound_single ζ A hB hτ 1 (6*(q+1))
  have h := mul_le_mul h0 h1 (by positivity) (le_trans (by positivity) h0)
  rw [norm_pow,show 12*(q+1) = 6*(q+1)+6*(q+1) by omega,pow_add,allowance,pow_two,
    mul_mul_mul_comm]
  exact h
def loadK (ζ : ℍ) (q : ℕ) (τ : ℍ) (A : DM.SL) := ‖pointKernel ζ A τ ^ (12*(q+1))‖
lemma loadK_sum (ζ : ℍ) (q : ℕ) (τ : ℍ) : Summable (loadK ζ q τ) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun A => dominated ζ q A τ.im_pos
      (show τ ∈ verticalStrip |τ.re| τ.im from ⟨le_rfl,le_rfl⟩))
    (allowance_sum _ _ _ _)
lemma loadK_dominates (ζ : ℍ) (q : ℕ) (τ : ℍ) {ι : Type*} (g : ι → DM.SL)
    (hg : Function.Injective g) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ = 1) :
    Summable (fun i => c i * pointKernel ζ (g i) τ ^ (12*(q+1))) ∧
      ‖∑' i, c i * pointKernel ζ (g i) τ ^ (12*(q+1))‖ ≤ ∑' A, loadK ζ q τ A := by
  have h := (loadK_sum ζ q τ).comp_injective hg
  have hs : Summable fun i => ‖c i * pointKernel ζ (g i) τ ^ (12*(q+1))‖ := by
    simpa only [norm_mul,hc,one_mul] using! h
  exact ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans (by
    simp only [norm_mul,hc,one_mul]
    exact h.tsum_le_tsum_of_inj g hg (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (loadK_sum _ _ _))⟩
end GLPrime.ModularField
end
end

-- Peak.Holomorphic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
def Unitary (χ : U →* ℂ) := ∀ A, ‖χ A‖ = 1
def packet (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (A : U) (τ : ℍ) :=
  χ A * pointKernel ζ A.val τ ^ (12*(q+1))
def pool (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (τ : ℍ) := ∑' A, packet χ ζ q A τ
lemma packet_hol (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (A : U) :
    MDiff (packet χ ζ q A) :=
  mdifferentiable_const.mul ((pointKernel_hol ζ A.val).pow _)
lemma cloud (hc : Unitary χ) (ζ : ℍ) (q : ℕ) :
    TendstoLocallyUniformly (fun s : Finset U => fun τ => ∑ A ∈ s, packet χ ζ q A τ)
      (pool χ ζ q) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨J,B,hB,hj⟩ := subset_verticalStrip_of_isCompact hK
  have hs : Summable fun A : U => allowance ζ J hB q A.val :=
    (allowance_sum ζ J hB q).comp_injective Subtype.val_injective
  exact tendstoUniformlyOn_tsum (hu:=hs) fun A τ hτ => by
    rw [packet,norm_mul,hc A,one_mul]
    exact dominated _ _ _ _ (hj hτ)
lemma local_hol {κ : Type*} {F : κ → ℍ → ℂ} {l : Filter κ} [l.NeBot]
    (h : TendstoLocallyUniformly F f l)
    (hd : ∀ j, MDiff (F j)) : MDiff f := by
  have hu : TendstoLocallyUniformlyOn (fun j => F j ∘ ofComplex)
      (f ∘ ofComplex) l {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← Set.image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ,tendstoLocallyUniformlyOn_univ];exact h
    exact fun _ _ => Set.mem_univ _
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact hu.differentiableOn (Eventually.of_forall fun j =>
    UpperHalfPlane.mdifferentiable_iff.mp (hd j)) isOpen_upperHalfPlaneSet
lemma pool_hol (hc : Unitary χ) (ζ : ℍ) (q : ℕ) : MDiff (pool χ ζ q) :=
  local_hol (cloud hc ζ q) fun _ => Registry.hol_sum (fun _ _ => packet_hol _ _ _ _)
end GLPrime.ModularField
end
end

-- Peak.Concentration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
lemma strict_peak (hu : Free U) (ζ : ℍ) {A : U} (ha : A ≠ 1) :
    ‖pointKernel ζ A.val ζ‖ < 1 :=
  deep fun e => ha (Subtype.ext (hu A.val A.property ζ e))
lemma pool_tendsto (hu : Free U) (hc : Unitary χ) (ζ : ℍ) :
    Tendsto (fun q : ℕ => pool χ ζ q ζ) atTop (𝓝 1) := by
  let f := fun A : U => if A = 1 then (1:ℂ) else 0
  have h (A : U) : Tendsto (fun q => packet χ ζ q A ζ) atTop (𝓝 (f A)) := by
    by_cases ha : A = 1
    · simp [ha,f,packet,pointKernel_one]
    have hm : Tendsto (fun q : ℕ => 12*(q+1)) atTop atTop :=
      tendsto_atTop_mono (f:=id) (fun _ => by dsimp;omega) tendsto_id
    simpa only [f,ite_eq_right ha,mul_zero,packet,Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (strict_peak hu ζ ha)).comp hm).const_mul (χ A)
  have hb (q : ℕ) (A : U) : ‖packet χ ζ q A ζ‖ ≤ loadK ζ 0 ζ A.val := by
    rw [packet,loadK,norm_mul,hc A,one_mul,norm_pow,norm_pow]
    by_cases ha : A = 1
    · simp [ha,pointKernel_one]
    exact pow_le_pow_of_le_one (norm_nonneg _) (strict_peak hu ζ ha).le (by omega)
  have hs : Summable fun A : U => loadK ζ 0 ζ A.val :=
    (loadK_sum ζ 0 ζ).comp_injective Subtype.val_injective
  have hh := tendsto_tsum_of_dominated_convergence hs h (Eventually.of_forall hb)
  simpa [pool,f] using hh
def peak (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (τ : ℍ) :=
  pool χ ζ q τ / discriminant τ ^ (q+1)
lemma peak_hol (hc : Unitary χ) (ζ : ℍ) (q : ℕ) : MDiff (peak χ ζ q) :=
  (pool_hol hc ζ q).div (Registry.Level.delta.hol.pow _) (fun τ => pow_ne_zero _ (discriminant_ne_zero τ))
lemma peak_hits (hu : Free U) (hc : Unitary χ) (ζ : ℍ) : ∃ q, peak χ ζ q ζ ≠ 0 := by
  obtain ⟨q,hq⟩ := ((pool_tendsto hu hc ζ).eventually_ne one_ne_zero).exists
  exact ⟨q,div_ne_zero hq (pow_ne_zero _ (discriminant_ne_zero ζ))⟩
end GLPrime.ModularField
end
end

-- Peak.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
def sides (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : DM.SL) (τ : ℍ) :=
  ∑' A : U, χ A * pointKernel ζ (A.val*B) τ ^ (12*(q+1))
lemma sides_transform (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : DM.SL) (τ : ℍ) :
    peak χ ζ q (B • τ) = sides χ ζ q B τ / discriminant τ ^ (q+1) := by
  have he : pool χ ζ q (B • τ) = sides χ ζ q B τ * (Registry.top 12 B τ)^(q+1) := by
    rw [pool,sides,← tsum_mul_right]
    exact tsum_congr fun A => by
      rw [packet,pointKernel_mul,mul_pow,Registry.top,mul_assoc,pow_mul (denom B τ)]
      norm_num
  rw [peak,he,Registry.slash_val (Registry.Level.delta.law B),mul_pow,
    mul_comm (sides _ _ _ _ _),mul_div_mul_left _ _ (pow_ne_zero _ (Registry.top_ne _ _ _))]
lemma sides_law (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : U) (τ : ℍ) :
    sides χ ζ q B.val⁻¹ τ = χ B * pool χ ζ q τ := by
  rw [sides,pool,← tsum_mul_left,← (Equiv.mulRight B).tsum_eq]
  exact tsum_congr fun A => by
    change χ (A*B) * pointKernel ζ ((A*B).val*B.val⁻¹) τ ^ _ = _
    rw [map_mul,Subgroup.coe_mul,mul_inv_cancel_right,packet]
    ring
lemma peak_law (χ : U →* ℂ) (ζ : ℍ) (q : ℕ) (B : U) (τ : ℍ) :
    changeAt B.val (peak χ ζ q) τ = χ B * peak χ ζ q τ := by
  rw [changeAt,sides_transform,sides_law,peak,mul_div_assoc]
lemma sides_norm (hc : Unitary χ) (ζ : ℍ) (q : ℕ) (B : DM.SL) (τ : ℍ) :
    ‖sides χ ζ q B τ‖ ≤ ∑' A, loadK ζ q τ A :=
  (loadK_dominates ζ q τ (fun A : U => A.val*B)
    (fun _ _ he => Subtype.ext (mul_right_cancel he)) hc).2
end GLPrime.ModularField
end
end

-- Peak.Infinity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
lemma load_trans (ζ : ℍ) (q : ℕ) (τ : ℍ) (n : ℤ) :
    ∑' A, loadK ζ q τ A = ∑' A, loadK ζ q (trans n • τ) A := by
  have hd : denom (trans n) τ = 1 := by
    rw [ModularGroup.denom_apply,DM.trans_eq];simp
  rw [← (Equiv.mulRight (trans n)).tsum_eq]
  exact tsum_congr fun A => by
    rw [loadK,loadK,pointKernel_mul,hd,mul_one];rfl
lemma load_bound (ζ : ℍ) (q : ℕ) (τ : ℍ) (ht : 1 ≤ τ.im) :
    ∑' A, loadK ζ q τ A ≤ ∑' A, allowance ζ 1 (show 0 < (1:ℝ) by norm_num) q A := by
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip τ (show 0 < (1:ℕ) by decide)
  simp only [Nat.cast_one,one_mul] at hn
  have h : trans n • τ ∈ verticalStrip 1 1 := verticalStrip_anti_right 1 ht hn
  rw [load_trans ζ q τ n]
  exact (loadK_sum _ _ _).tsum_le_tsum (fun _ => dominated _ _ _ one_pos h) (allowance_sum _ _ _ _)
lemma growth_of_bounded (g : ℍ → ℂ) {C : ℝ} (h : ∀ τ : ℍ, 1 ≤ τ.im → ‖g τ‖ ≤ C) :
    Growth g := by
  refine ⟨1,?_⟩
  have ht : Tendsto (fun τ => Registry.qt 1 τ * g τ) atImInfty (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun τ => ‖Registry.qt 1 τ‖ * C)
      atImInfty (𝓝 0) from ?_)
    · filter_upwards [show ∀ᶠ τ : ℍ in atImInfty, 1 ≤ τ.im from
        (atImInfty_mem _).mpr ⟨1,fun _ h => h⟩] with τ ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h τ ht) (norm_nonneg _)
    simpa using (Registry.qt_zero (N:=1)).norm.mul_const C
  simpa [Leading] using ht
lemma peak_growth (hc : Unitary χ) (ζ : ℍ) (q : ℕ) (A : DM.SL) :
    Growth (changeAt A (peak χ ζ q)) := by
  have hs : Growth (sides χ ζ q A⁻¹) := growth_of_bounded _
    (fun τ ht => (sides_norm hc ζ q _ τ).trans (load_bound _ _ _ ht))
  have hd : Growth (fun τ => (discriminant τ ^ (q+1))⁻¹) :=
    growth_of (((Registry.Level.delta.pow (q+1)).lead 1).inv one_ne_zero)
  have he : changeAt A (peak χ ζ q) = (sides χ ζ q A⁻¹) *
      (fun τ => (discriminant τ ^ (q+1))⁻¹) := by
    funext τ
    rw [changeAt,sides_transform,Pi.mul_apply,div_eq_mul_inv]
  rw [he];exact hs.mul hd
end GLPrime.ModularField
end
end

-- Peak.Torsion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
def FiniteOrder (d : ℕ) (χ : U →* ℂ) := ∀ A, χ A ^ d = 1
lemma FiniteOrder.range [NeZero d] (h : FiniteOrder d χ) : (Set.range χ).Finite := by
  apply ((Set.finite_Iio d).image (fun j : ℕ => Registry.omegaN d ^ j)).subset
  rintro _ ⟨A,rfl⟩
  obtain ⟨j,hj,he⟩ := (Registry.omega_primitive d).eq_pow_of_pow_eq_one (h A)
  exact ⟨j,hj,he⟩
lemma FiniteOrder.unitary [NeZero d] (h : FiniteOrder d χ) : Unitary χ := by
  intro A
  obtain ⟨j,_,he⟩ := (Registry.omega_primitive d).eq_pow_of_pow_eq_one (h A)
  rw [← he,norm_pow,(Registry.omega_primitive d).norm'_eq_one (NeZero.ne _),one_pow]
lemma from_label {A B : DM.SL} (h : label N A = label N B) : B⁻¹*A ∈ Gamma N := by
  exact Gamma_mem'.mpr (congrArg Subtype.val (show label N (B⁻¹*A) = 1 by
    rw [map_mul,map_inv,h,inv_mul_cancel]))
def HasType (χ : U →* ℂ) (f : ℍ → ℂ) :=
  ∀ A : U, ∀ τ, changeAt A.val f τ = χ A * f τ
lemma HasType.finite [NeZero N] [NeZero d] (hf : HasType χ f)
    (hu : Gamma N ≤ U) (hc : FiniteOrder d χ) :
    (Set.range fun A => changeAt A f).Finite := by
  let F (p : Label N × ℂ) := fun τ => p.2 * changeAt (DM.lift p.1) f τ
  refine ((Set.finite_univ.prod hc.range).image F).subset ?_
  rintro _ ⟨A,rfl⟩
  let B := DM.lift (label N A)
  have he : label N A = label N B := (DM.label_lift _).symm
  let C : U := ⟨B⁻¹*A,hu (from_label he)⟩
  refine ⟨(label N A,χ C),⟨Set.mem_univ _,Set.mem_range_self _⟩,?_⟩
  have h : B*C.val = A := mul_inv_cancel_left _ _
  funext τ
  calc
    _ = changeAt B (changeAt C.val f) τ := (hf C (B⁻¹ • τ)).symm
    _ = _ := by rw [← change_mul,h]
lemma peak_weak [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hc : FiniteOrder d χ)
    (ζ : ℍ) (q : ℕ) : Weak (peak χ ζ q) :=
  ⟨peak_hol hc.unitary _ _, HasType.finite (peak_law χ ζ q) hu hc,peak_growth hc.unitary _ _⟩
def eigen (χ : U →* ℂ) (a : E) := ∀ A : U, act A.val a = algebraMap ℂ E (χ A) * a
lemma hasType_iff : eigen χ (liftR u) ↔ HasType χ u.val := by
  unfold eigen HasType
  apply forall_congr'
  intro A
  rw [act_lift,IsScalarTower.algebraMap_apply ℂ R E,← map_mul, liftR_inj.eq_iff]
  exact ⟨fun he τ => congrArg (fun x : R => x.val τ) he,
    fun h => Subtype.ext (funext h)⟩
theorem unit_at [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) (ζ : ℍ) :
    ∃ u : R, eigen χ (liftR u) ∧ atPoint ζ u ≠ 0 := by
  obtain ⟨q,hq⟩ := peak_hits hg hc.unitary ζ
  exact ⟨⟨_,peak_weak hu hc ζ q⟩,hasType_iff.mpr (peak_law _ _ _),hq⟩
end GLPrime.ModularField
end
end

-- Peak.Avoid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
variable {χ : U →* ℂ}
lemma eigen.add (ha : eigen χ a) (hb : eigen χ b) : eigen χ (a+b) := by
  intro A;rw [map_add,ha A,hb A,mul_add]
lemma eigen.scale (ha : eigen χ a) (z : ℂ) : eigen χ (algebraMap ℂ E z * a) := by
  intro A;rw [map_mul,act_c,ha A,mul_left_comm]
lemma eigen.linear (ha : eigen χ (liftR u)) (hb : eigen χ (liftR v)) (z : ℂ) :
    eigen χ (liftR (u + algebraMap ℂ R z * v)) := by
  rw [map_add,map_mul]
  have h := hb.scale z
  rw [IsScalarTower.algebraMap_apply ℂ R E] at h
  exact ha.add h
lemma eigen.div (ha : eigen χ a) (hb : eigen χ b) : a / b ∈ fixedField U := by
  intro A h
  let B : U := ⟨A,h⟩
  have hc : χ B ≠ 0 := (isUnit_iff_ne_zero.mp (Group.isUnit B |>.map χ))
  rw [map_div₀,ha B,hb B,mul_div_mul_left _ _ ((map_ne_zero _).mpr hc)]
lemma eigen.power (ha : eigen χ a) (hc : FiniteOrder d χ) : a ^ d ∈ fixedField U := by
  intro A h
  let B : U := ⟨A,h⟩
  rw [map_pow,ha B,mul_pow,← map_pow,hc B,map_one,one_mul]
lemma simultaneous [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) (s : Finset ℍ) :
    ∃ u : R, eigen χ (liftR u) ∧ ∀ τ ∈ s, atPoint τ u ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,fun A => ?_,by simp⟩
    simp
  | @insert τ s _ ih =>
    obtain ⟨u,hu₁,hu₂⟩ := ih
    obtain ⟨v,hv₁,hv₂⟩ := unit_at hu hg hc τ
    obtain ⟨z,hz⟩ := ((insert τ s).image (fun t => -(atPoint t u) / atPoint t v)).exists_notMem
    refine ⟨_,hu₁.linear hv₁ z,fun t ht => ?_⟩
    rw [map_add,map_mul,AlgHom.commutes,show algebraMap ℂ ℂ z = z from rfl]
    intro he
    by_cases hv : atPoint t v = 0
    · rw [hv,mul_zero,add_zero] at he
      rcases mem_insert.mp ht with rfl|ht
      · exact hv₂ hv
      exact hu₂ t ht he
    exact hz (mem_image.mpr ⟨t,ht,(div_eq_iff hv).mpr (by linear_combination -he)⟩)
end GLPrime.ModularField
end
end

-- Kummer.Order
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {q : ℕ}
open Registry (lattice lattice_inj)
open EisensteinSeries
variable {J B₀ : ℝ}
def plane (u : R) (z : ℂ) : ℂ := u.val (ofComplex z)
lemma plane_coe (u : R) (ζ : ℍ) : plane u ζ = atPoint ζ u := by
  rw [plane,ofComplex_apply];rfl
lemma plane_analytic (u : R) : AnalyticOnNhd ℂ (plane u) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (weak u).hol).analyticOnNhd isOpen_upperHalfPlaneSet
lemma halfplane_connected : IsPreconnected {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet,← range_coe]
  exact isPreconnected_range continuous_coe
lemma finite_order (hu : u ≠ 0) (ζ : ℍ) : analyticOrderAt (plane u) (ζ:ℂ) ≠ ⊤ := by
  intro h
  have he := (plane_analytic u).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    halfplane_connected ζ.im_pos (analyticOrderAt_eq_top.mp h)
  obtain ⟨τ,hτ⟩ := nonzero hu
  exact hτ ((plane_coe _ _).symm.trans (he τ.im_pos))
def multiplicity (ζ : ℍ) (u : R) : ℤ := analyticOrderNatAt (plane u) (ζ:ℂ)
lemma mult_nn (ζ : ℍ) (u : R) : 0 ≤ multiplicity ζ u := Int.natCast_nonneg _
lemma mult_unit (ζ : ℍ) (h : atPoint ζ u ≠ 0) : multiplicity ζ u = 0 := by
  have ho : analyticOrderAt (plane u) (ζ:ℂ) = 0 := analyticOrderAt_eq_zero.mpr
    (Or.inr (by rw [plane_coe];exact h))
  simp [multiplicity,analyticOrderNatAt,ho]
lemma mult_mul (ζ : ℍ) (hu : u ≠ 0) (hv : v ≠ 0) :
    multiplicity ζ (u*v) = multiplicity ζ u + multiplicity ζ v := by
  have he := analyticOrderNatAt_mul (plane_analytic u ζ ζ.im_pos)
    (plane_analytic v ζ ζ.im_pos) (finite_order hu ζ) (finite_order hv ζ)
  unfold multiplicity
  rw [show plane (u*v) = plane u * plane v from rfl,he,Int.natCast_add]
lemma mult_pow (ζ : ℍ) (u : R) (n : ℕ) :
    multiplicity ζ (u^n) = n * multiplicity ζ u := by
  have hp : plane (u^n) = plane u ^ n := by
    funext z
    change atPoint (ofComplex z) (u^n) = _
    rw [map_pow];rfl
  unfold multiplicity
  rw [hp,analyticOrderNatAt_pow (plane_analytic u ζ ζ.im_pos)]
  simp
end GLPrime.ModularField
end
end

-- Kummer.Fraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
lemma lift_ne (hu : u ≠ 0) : liftR u ≠ 0 := inc_ne hu
lemma ratio (ha : a ≠ 0) : ∃ u v : R, u ≠ 0 ∧ v ≠ 0 ∧ a * liftR v = liftR u := by
  obtain ⟨u,v,hv,_,e⟩ := fraction a
  exact ⟨u,v,fun h => (mul_ne_zero ha (lift_ne hv)) (by rw [e,h,map_zero]),hv,e⟩
lemma order_exists (ζ : ℍ) (a : E) : ∃ n : ℤ, ∀ u v : R, u ≠ 0 → v ≠ 0 →
    a * liftR v = liftR u → n + multiplicity ζ v = multiplicity ζ u := by
  obtain ⟨s,t,ht,_,he⟩ := fraction a
  refine ⟨multiplicity ζ s - multiplicity ζ t,fun u v hu hv h => ?_⟩
  have ha : a ≠ 0 := fun e => lift_ne hu (by rw [← h,e,zero_mul])
  have hs : s ≠ 0 := fun e => mul_ne_zero ha (lift_ne ht) (by rw [he,e,map_zero])
  have eq : u * t = s * v := by
    apply liftR_inj
    rw [map_mul,map_mul,← he,← h,mul_right_comm]
  have hh := congrArg (multiplicity ζ) eq
  rw [mult_mul _ hu ht,mult_mul _ hs hv] at hh
  omega
def ord (ζ : ℍ) (a : E) := (order_exists ζ a).choose
lemma ord_eq (ζ : ℍ) (hu : u ≠ 0) (hv : v ≠ 0) (h : a * liftR v = liftR u) :
    ord ζ a + multiplicity ζ v = multiplicity ζ u :=
  (order_exists ζ a).choose_spec _ _ hu hv h
lemma ord_lift (ζ : ℍ) (hu : u ≠ 0) : ord ζ (liftR u) = multiplicity ζ u := by
  simpa only [mult_unit ζ (show atPoint ζ 1 ≠ 0 by simp),add_zero] using
    ord_eq ζ hu (v:=1) one_ne_zero (a:=liftR u) (by rw [map_one,mul_one])
lemma ord_mul (ζ : ℍ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ord ζ (a*b) = ord ζ a + ord ζ b := by
  obtain ⟨u,v,hu,hv,h⟩ := ratio ha
  obtain ⟨s,t,hs,ht,g⟩ := ratio hb
  have hh := ord_eq ζ (mul_ne_zero hu hs) (mul_ne_zero hv ht) (a:=a*b)
    (by rw [map_mul,mul_mul_mul_comm,h,g,map_mul])
  rw [mult_mul _ hv ht,mult_mul _ hu hs,← ord_eq ζ hu hv h,← ord_eq ζ hs ht g] at hh
  omega
lemma ord_pow (ζ : ℍ) (ha : a ≠ 0) (d : ℕ) : ord ζ (a^d) = d * ord ζ a := by
  obtain ⟨u,v,hu,hv,h⟩ := ratio ha
  have hh := ord_eq ζ (pow_ne_zero d hu) (pow_ne_zero d hv) (a:=a^d)
    (by rw [map_pow,← mul_pow,h,map_pow])
  rw [mult_pow,mult_pow,← ord_eq ζ hu hv h,mul_add] at hh
  exact add_right_cancel hh
end GLPrime.ModularField
end
end

-- Kummer.Bounded
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
def Recurrence (b : E) := ∃ m : ℕ, ∃ f : ℕ → R,
  b^m = ∑ i ∈ range m, liftR (f i) * b^i
lemma Recurrence.clear (h : Recurrence b) :
    ∃ w : R, w ≠ 0 ∧ ∀ n : ℕ, b^n * liftR w ∈ liftR.range := by
  obtain ⟨m,f,hf⟩ := h
  obtain ⟨u,v,hv,_,h⟩ := fraction b
  refine ⟨v^m,pow_ne_zero _ hv,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m
    · refine ⟨u^n * v^(m-n),?_⟩
      rw [map_mul,map_pow,map_pow,map_pow,← h,mul_pow,mul_assoc,← pow_add,
        Nat.add_sub_of_le hn.le]
    have ht : b^n = b^m * b^(n-m) := by rw [← pow_add,Nat.add_sub_of_le (le_of_not_gt hn)]
    rw [ht,hf,sum_mul,sum_mul]
    apply Subring.sum_mem
    intro i hi
    rw [mul_assoc (liftR _),← pow_add,mul_assoc]
    exact liftR.range.mul_mem ⟨_,rfl⟩ (ih _ (by have := mem_range.mp hi;omega))
lemma Recurrence.order (h : Recurrence b) (hb : b ≠ 0) (ζ : ℍ) : 0 ≤ ord ζ b := by
  obtain ⟨w,hw,hh⟩ := h.clear
  let n := (multiplicity ζ w).toNat + 1
  obtain ⟨u,he⟩ := hh n
  have hne := mul_ne_zero (pow_ne_zero n hb) (lift_ne hw)
  have hu : u ≠ 0 := fun e => hne (by rw [← he,e,map_zero])
  have hx := congrArg (ord ζ) he
  rw [ord_lift ζ hu,ord_mul ζ (pow_ne_zero _ hb) (lift_ne hw),ord_lift ζ hw,ord_pow ζ hb] at hx
  have hn : multiplicity ζ w < (n:ℤ) := by unfold n;omega
  have hm := mult_nn ζ u
  by_contra! he
  have hg : ord ζ b ≤ -1 := by omega
  have hy := mul_le_mul_of_nonneg_left hg (show 0 ≤ (n:ℤ) by omega)
  linarith
end GLPrime.ModularField
end
end

-- Kummer.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
open Polynomial
def equation (u : R) : Polynomial R := ∏ v ∈ deck u, (X - C v)
lemma stable_coeff (u : R) (n : ℕ) : Stable ((equation u).coeff n) := by
  intro A
  have h : (equation u).map (move A).toRingHom = equation u := by
    rw [equation,Polynomial.map_prod]
    simpa only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom] using deck_product A u (fun x => X - C x)
  change (move A).toRingHom _ = _
  rw [← Polynomial.coeff_map,h]
lemma equation_zero (u : R) : (equation u).eval u = 0 := by
  rw [equation,eval_prod]
  exact prod_eq_zero (in_deck u) (by simp)
lemma weak_relation (u : R) : ∃ m : ℕ, ∃ f : ℕ → R, (∀ i, Stable (f i)) ∧
    liftR u ^ m = ∑ i ∈ range m, liftR (f i) * liftR u ^ i := by
  let P := equation u
  have hp : Monic P := monic_prod_X_sub_C id _
  have hh : P.eval u = 0 := equation_zero u
  rw [eval_eq_sum_range,sum_range_succ,hp.coeff_natDegree,one_mul] at hh
  refine ⟨P.natDegree,fun i => -P.coeff i,fun i A => ?_,?_⟩
  · rw [map_neg,stable_coeff u i A]
  have he : u^P.natDegree = -(∑ i ∈ range P.natDegree, P.coeff i * u ^ i) :=
    eq_neg_of_add_eq_zero_right hh
  rw [← map_pow,he,map_neg,map_sum]
  simp only [map_mul,map_pow,map_neg,neg_mul,Finset.sum_neg_distrib]
end GLPrime.ModularField
end
end

-- Inertia.Algebraic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
open Polynomial
lemma Stable.full_mem (h : Stable u) : liftR u ∈ full :=
  full_iff.mpr fun A => by rw [act_lift,h A]
lemma algebraic_weak (u : R) : IsAlgebraic full (liftR u) := by
  have hp : Monic (equation u) := monic_prod_X_sub_C id _
  let P := (equation u).map liftR
  have hl : P ∈ lifts (algebraMap full E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨liftR _,(stable_coeff u n).full_mem⟩,?_⟩
    unfold P
    rw [Polynomial.coeff_map]
    rfl
  obtain ⟨Q,hQ⟩ := (mem_lifts _).mp hl
  refine ⟨Q,fun hz => (hp.map liftR).ne_zero (by rw [hz,Polynomial.map_zero] at hQ;exact hQ.symm),?_⟩
  rw [aeval_def,← eval_map,hQ]
  change ((equation u).map liftR).eval _ = _
  rw [eval_map_apply,equation_zero,map_zero]
theorem algebraic (a : E) : IsAlgebraic full a := by
  obtain ⟨u,v,hv,_,h⟩ := fraction a
  rw [(eq_div_iff (lift_ne hv)).mpr h,div_eq_mul_inv]
  exact ((algebraic_weak u).isIntegral.mul (algebraic_weak v).inv.isIntegral).isAlgebraic
lemma value_power (ν : Valuation E Γ) (a : E) :
    ∃ n : ℕ, ∃ b ∈ full, 0 < n ∧ ν a ^ n = ν b := by
  obtain ⟨n,b,hn,_,h⟩ := ν.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (algebraic a)
  exact ⟨n,b.val,b.property,hn,h⟩
end GLPrime.ModularField
end
end

-- Inertia.Selector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def SmallValue (ν : Valuation E Γ) := ∃ b ∈ full, 0 < ν b ∧ ν b < 1
lemma SmallValue.threshold (hv : SmallValue ν) (s : Finset E) :
    ∃ b ∈ full, ∃ m : ℕ, 0 < ν b ∧ ν b < 1 ∧ ∀ x ∈ s, ν x < 1 → ν x ^ m < ν b := by
  let t := s.filter (fun x => 0 < ν x ∧ ν x < 1)
  by_cases ht : t.Nonempty
  · obtain ⟨y,hy,hm⟩ := t.exists_max_image ν ht
    obtain ⟨_,hp,hl⟩ := mem_filter.mp hy
    obtain ⟨n,b,hb,hn,he⟩ := value_power ν y
    refine ⟨b,hb,n+1,he ▸ pow_pos hp n,he ▸ pow_lt_one₀ zero_le hl hn.ne',fun x hx hh => ?_⟩
    by_cases hz : ν x = 0
    · rw [hz,zero_pow (Nat.succ_ne_zero _),← he];exact pow_pos hp _
    have hxy := hm x (mem_filter.mpr ⟨hx,lt_of_le_of_ne zero_le (Ne.symm hz),hh⟩)
    rw [← he,pow_succ]
    exact ((mul_lt_mul_of_pos_left hh (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hz)) n)).trans_eq (mul_one _)).trans_le
      (pow_le_pow_left₀ zero_le hxy _)
  obtain ⟨b,hb,hp,hl⟩ := hv
  refine ⟨b,hb,1,hp,hl,fun x hx hh => ?_⟩
  rw [pow_one]
  exact lt_of_not_ge fun h => ht ⟨x,mem_filter.mpr ⟨hx,hp.trans_le h,hh⟩⟩
lemma selected (hp : 0 < ν b) (hl : ν b < 1) (m : ℕ)
    (ht : ν a < 1 → ν a ^ m < ν b) :
    Reads ν (b/(b+a^m)) (if ν a < 1 then 1 else 0) := by
  split_ifs with ha
  · have he : ν (a^m) < ν b := by rw [map_pow];exact ht ha
    have hx := ν.map_add_eq_of_lt_left he
    have hn : b+a^m ≠ 0 := fun h => hp.ne (by rw [← hx,h,map_zero])
    rw [Reads.at_one,div_sub_one hn,sub_add_cancel_left,map_div₀,ν.map_neg,hx]
    exact (div_lt_one₀ hp).mpr he
  have he : ν b < ν (a^m) := by rw [map_pow];exact hl.trans_le (one_le_pow₀ (le_of_not_gt ha))
  rw [Reads.at_zero,map_div₀,ν.map_add_eq_of_lt_right he]
  exact (div_lt_one₀ (hp.trans he)).mpr he
theorem selector (hv : SmallValue ν) (s : Finset ι) (f : ι → DM.SL) (a : E)
    {L : Subfield E} (hf : full ≤ L) (ha : a ∈ L) :
    ∃ x ∈ L, ∀ i ∈ s, Reads ν (act (f i) x) (if ν (act (f i) a - 1) < 1 then 1 else 0) := by
  obtain ⟨b,hb,m,hp,hl,ht⟩ := hv.threshold (s.image fun i => act (f i) a - 1)
  refine ⟨b/(b+(a-1)^m),L.div_mem (hf hb)
    (L.add_mem (hf hb) (L.pow_mem (L.sub_mem ha L.one_mem) _)),fun i hi => ?_⟩
  rw [map_div₀,map_add,map_pow,map_sub,map_one,full_iff.mp hb]
  exact selected hp hl m (ht _ (mem_image_of_mem _ hi))
end GLPrime.ModularField
end
end

-- Inertia.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def partialTrace (t : G → DM.SL) (s : Finset G) (a : E) := ∑ g ∈ s, act (t g) a
def weakTrace (t : G → DM.SL) (s : Finset G) (u : R) := ∑ g ∈ s, move (t g) u
lemma lift_trace (t : G → DM.SL) (s : Finset G) (u : R) :
    liftR (weakTrace t s u) = partialTrace t s (liftR u) := by
  simp only [weakTrace,partialTrace,map_sum,act_lift]
lemma partial_full (s : Finset G)
    (h : ∀ u : R, liftR u ∈ space ρ → partialTrace t s (liftR u) ∈ full)
    (ha : a ∈ space ρ) : partialTrace t s a ∈ full := by
  obtain ⟨u,v,hv,hs,he⟩ := fraction a
  have hm := (space ρ).mul_mem ha (full_le _ hs.full_mem)
  rw [he] at hm
  have hc : partialTrace t s a * liftR v = partialTrace t s (liftR u) := by
    simp only [partialTrace,← he,map_mul,full_iff.mp hs.full_mem,sum_mul]
  rw [(eq_div_iff (lift_ne hv)).mpr hc]
  exact full.div_mem (h u hm) hs.full_mem
lemma trace_witness (ρ : DM.SL →* G) (t : G → DM.SL) (s : Finset G) :
    ∃ u : R, liftR u ∈ space ρ ∧
      (Stable (weakTrace t s u) → ∀ a ∈ space ρ, partialTrace t s a ∈ full) := by
  by_cases h : ∀ u : R, liftR u ∈ space ρ → partialTrace t s (liftR u) ∈ full
  · exact ⟨0,by rw [map_zero];exact (space ρ).zero_mem,fun _ _ ha => partial_full s h ha⟩
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  exact ⟨u,hu,fun h => (hn (by rw [← lift_trace];exact h.full_mem)).elim⟩
variable [Fintype G]
lemma selector_trace (ht : Function.RightInverse t ρ) (s : Finset G)
    (ha : a ∈ space ρ) (hb : b ∈ space ρ)
    (hx : ∀ g, Reads ν (act (t g) a) (if g ∈ s then 1 else 0))
    (hy : ∀ g, ν (act (t g) b) ≤ 1) :
    ∃ c ∈ full, Reads ν (partialTrace t s b) c := by
  refine ⟨_,trace_full ht ((space ρ).mul_mem ha hb),Reads.symm ?_⟩
  have he := Reads.sum univ (fun g _ => (hx g).mul (Reads.refl (hy g)))
  simp only [map_mul]
  simpa only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,partialTrace]
    using he
end GLPrime.ModularField
end
end

-- Inertia.Count
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def SmallNat (ν : Valuation E Γ) (d : ℕ) := ∀ m : ℕ, 0 < m → m ≤ d → ν (m:E) = 1
lemma SmallNat.cancel (hn : SmallNat ν d) {m n : ℕ} (hm : m ≤ n) (he : n ≤ d)
    (h : Reads ν (n:E) (m:E)) : n = m := by
  by_contra hc
  have hh := hn (n-m) (Nat.sub_pos_of_lt (lt_of_le_of_ne hm (Ne.symm hc)))
    ((Nat.sub_le n m).trans he)
  rw [Nat.cast_sub hm] at hh
  exact h.sub.ne hh
lemma trace_count (ht : Function.RightInverse t ρ) (s : Finset G)
    (ha : a ∈ space ρ) (hx : ∀ g, Reads ν (act (t g) a) (if g ∈ s then 1 else 0))
    (hb : partialTrace t s a ∈ full) (A : DM.SL) :
    Reads ν (partialTrace t s a) ((s.filter (fun g => ρ A * g ∈ s)).card:E) := by
  have he (g : G) : act A (act (t g) a) = act (t (ρ A * g)) a := by
    change (act A * act (t g)) a = _
    rw [← map_mul]
    exact act_equal ha (by rw [map_mul,ht _,ht _])
  rw [← full_iff.mp hb A,partialTrace,map_sum]
  simp only [he]
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] using
    Reads.sum s (fun g _ => hx (ρ A * g))
lemma trace_invariant {d : ℕ} (ht : Function.RightInverse t ρ) (s : Finset G)
    (ha : a ∈ space ρ) (hx : ∀ g, Reads ν (act (t g) a) (if g ∈ s then 1 else 0))
    (hb : partialTrace t s a ∈ full) (hn : SmallNat ν d) (hs : s.card ≤ d) (h1 : 1 ∈ s)
    (A : DM.SL) : ρ A ∈ s := by
  have hf : Reads ν (partialTrace t s a) (s.card:E) := by
    simpa using trace_count ht s ha hx hb 1
  let r := s.filter (fun g => ρ A * g ∈ s)
  have hl : r ⊆ s := filter_subset _ _
  have hc := hn.cancel (card_le_card hl) hs (hf.symm.trans (trace_count ht s ha hx hb A))
  have he : r = s := eq_of_subset_of_card_le hl hc.le
  have hm : (1:G) ∈ r := he.symm ▸ h1
  simpa using (mem_filter.mp hm).2
end GLPrime.ModularField
end
end

-- Inertia.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ}
  {G : Type*} [Group G] {ρ : DM.SL →* G} {t : G → DM.SL} {U : Subgroup DM.SL}
def Test (ν : Valuation E Γ) (w : Finset R) :=
  ∀ u ∈ w, (∀ A : DM.SL, ν (act A (liftR u)) ≤ 1) ∧ ∀ b ∈ full, Reads ν (liftR u) b → Stable u
def Inert (ν : Valuation E Γ) (L : Subfield E) :=
  ∀ a ∈ L, Reads ν a 1 → ∀ A, Reads ν (act A a) 1
theorem fixed_test [Fintype G] (ρ : DM.SL →* G) (t : G → DM.SL)
    (ht : Function.RightInverse t ρ) :
    ∃ w : Finset R, ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : Valuation E Γ), SmallValue ν → SmallNat ν (Fintype.card G) →
      Test ν w → Inert ν (space ρ) := by
  choose u hu hs using trace_witness ρ t
  let v : Finset G → R := fun s => weakTrace t s (u s)
  refine ⟨univ.image u ∪ univ.image v,fun Γ _ ν hv hn hw a ha hp A => ?_⟩
  let s := univ.filter fun g => ν (act (t g) a - 1) < 1
  have hs₁ : 1 ∈ s := mem_filter.mpr ⟨mem_univ _,by rw [ha _ (ht 1)];exact hp.sub⟩
  obtain ⟨x,hx,hx'⟩ := selector hv univ t a (full_le ρ) ha
  have hr (g : G) : Reads ν (act (t g) x) (if g ∈ s then 1 else 0) := by
    simpa only [s,mem_filter,mem_univ,true_and] using hx' g (mem_univ _)
  obtain ⟨c,hc,he⟩ := selector_trace ht s hx (hu s) hr (fun g =>
    (hw (u s) (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))).1 (t g))
  have hj := (hw (v s) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))).2 c hc
  have hz : partialTrace t s x ∈ full := hs s (hj (by unfold v;rw [lift_trace];exact he)) x hx
  have hm := trace_invariant ht s hx hr hz hn (card_le_univ _) hs₁ A
  have hf := (mem_filter.mp hm).2
  rw [act_equal ha (ht (ρ A))] at hf
  exact Reads.at_one.mpr hf
end GLPrime.ModularField
end
end

-- Kummer.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable [NeZero N]
lemma Shift.sum (s : Finset ι) (f g : ι → E) (h : ∀ i, Shift N σ (f i) (g i)) :
    Shift N σ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Shift.zero
  | @insert x s hx ih => rw [sum_insert hx,sum_insert hx];exact (h x).add ih
lemma Stable.shift (h : Stable u) (N : ℕ) [NeZero N]
    (hj : Registry.invariant ζ = σ (Registry.invariant ξ)) :
    ∃ v : R, Shift N σ (liftR u) (liftR v) ∧ atPoint ζ v = σ (atPoint ξ u) := by
  obtain ⟨P,hP⟩ := h.expression
  rw [← hP]
  clear hP
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨v,hv,h⟩ := hp
    obtain ⟨w,hw,g⟩ := hq
    refine ⟨v+w,?_,?_⟩
    · rw [map_add,map_add,map_add];exact hv.add hw
    rw [map_add,h,g,map_add,map_add,map_add]
  | monomial n z =>
    refine ⟨algebraMap ℂ R (σ z) * j^n,?_,?_⟩
    · rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
        Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow]
      have ht := Shift.const N σ z
      rw [IsScalarTower.algebraMap_apply ℂ R E,IsScalarTower.algebraMap_apply ℂ R E] at ht
      exact ht.mul ((Shift.invariant N σ).pow _)
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
      Polynomial.aeval_X]
    simp only [j_at,hj,AlgHom.commutes,show ∀ x : ℂ, algebraMap ℂ ℂ x = x
      from fun _ => rfl]
theorem Shift.recurrence (hs : Shift N σ (liftR u) b) : Recurrence b := by
  obtain ⟨m,f,hf,h₁⟩ := weak_relation u
  obtain ⟨ζ⟩ := (inferInstance : Nonempty ℍ)
  obtain ⟨ξ,hξ⟩ := j_onto (σ.symm (Registry.invariant ζ))
  have hj : Registry.invariant ζ = σ (Registry.invariant ξ) := by rw [hξ,RingEquiv.apply_symm_apply]
  choose g hg _ using fun i => (hf i).shift N hj
  refine ⟨m,g,?_⟩
  have he := hs.pow m
  rw [h₁] at he
  exact he.unique (Shift.sum _ _ _ fun i => (hg i).mul (hs.pow i))
theorem Shift.order (hs : Shift N σ (liftR u) b) (hu : u ≠ 0) (ζ : ℍ) :
    0 ≤ ord ζ b := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact lift_ne hu (hs.symm.unique Shift.zero)
  exact hs.recurrence.order hb ζ
end GLPrime.ModularField
end
end

-- Kummer.Unit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable [NeZero N]
def orbitProduct (u : R) := ∏ v ∈ deck u, v
lemma product_ne (h : ∀ A : DM.SL, atPoint ξ (move A u) ≠ 0) :
    atPoint ξ (orbitProduct u) ≠ 0 := by
  rw [orbitProduct,map_prod]
  apply prod_ne_zero_iff.mpr
  intro v hv
  obtain ⟨A,rfl⟩ := mem_deck.mp hv
  exact h A
lemma Shift.ne (hs : Shift N σ a b) (ha : a ≠ 0) : b ≠ 0 := by
  rintro rfl
  exact ha (hs.symm.unique Shift.zero)
lemma Shift.unit_order (hN : 4 ≤ N) (hs : Shift N σ (liftR u) b)
    (hu : liftR u ∈ principal N) (hj : Registry.invariant ζ = σ (Registry.invariant ξ))
    (h : ∀ A : DM.SL, atPoint ξ (move A u) ≠ 0) : ord ζ b = 0 := by
  have hx := product_ne h
  have hd : u ∣ orbitProduct u := dvd_prod_of_mem id (in_deck u)
  obtain ⟨v,hv⟩ := hd
  have hz : u*v ≠ 0 := fun he => hx (by rw [hv,he,map_zero])
  have hnu := left_ne_zero_of_mul hz
  have hnv := right_ne_zero_of_mul hz
  have hy : liftR (orbitProduct u) ∈ full := full_iff.mpr fun A => by
    rw [act_lift];exact congrArg liftR (norm_fixed u A)
  have hw : liftR v ∈ principal N := by
    have he := full_le (label N) hy
    rw [hv,map_mul] at he
    simpa only [mul_div_cancel_left₀ _ (lift_ne hnu)] using (principal N).div_mem he hu
  obtain ⟨c,_,hc⟩ := transport hN σ hw
  obtain ⟨w,hw₁,hw₂⟩ := (norm_fixed u).shift N hj
  have h₀ : atPoint ζ w ≠ 0 := by rw [hw₂];exact (map_ne_zero _).mpr hx
  have hw₀ : w ≠ 0 := fun ee => h₀ (by rw [ee,map_zero])
  have he : b * c = liftR w := by
    change Shift N σ (liftR (orbitProduct u)) (liftR w) at hw₁
    rw [hv,map_mul] at hw₁
    exact (hs.mul hc).unique hw₁
  have hh := congrArg (ord ζ) he
  rw [ord_mul ζ (hs.ne (lift_ne hnu)) (hc.ne (lift_ne hnv)),ord_lift _ hw₀,mult_unit _ h₀] at hh
  have hb := hs.order hnu ζ
  have hcc := hc.order hnv ζ
  omega
end GLPrime.ModularField
end
end

-- Kummer.Divisible
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
lemma fixed_le {U : Subgroup DM.SL} (hu : Gamma N ≤ U) : fixedField U ≤ principal N :=
  fun a ha A hA => ha _ (hu (Gamma_mem'.mpr (congrArg Subtype.val hA)))
lemma unit_over [NeZero d] [NeZero N] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) (ξ : ℍ) :
    ∃ u : R, eigen χ (liftR u) ∧ ∀ A : DM.SL, atPoint ξ (move A (u^d)) ≠ 0 := by
  let pt := fun l : Label N => (DM.lift l)⁻¹ • ξ
  obtain ⟨u,he,hx⟩ := simultaneous hu hg hc (univ.image pt)
  have hp := fixed_le hu (he.power hc)
  rw [← map_pow] at hp
  refine ⟨u,he,fun A => ?_⟩
  have hl : move A (u^d) = move (DM.lift (label N A)) (u^d) := by
    apply liftR_inj
    rw [← act_lift,← act_lift]
    exact act_equal hp (DM.label_lift _).symm
  rw [hl,move_at,map_pow]
  exact pow_ne_zero _ (hx (pt (label N A)) (mem_image_of_mem _ (mem_univ _)))
lemma order_zero_test (h : ∀ A : DM.SL, atPoint ξ (move A (u^d)) ≠ 0) (hd : d ≠ 0) :
    u ≠ 0 := by
  intro e;exact h 1 (by rw [e,zero_pow hd,map_zero,map_zero])
def DivisibleAt (d : ℕ) (a : E) := ∀ ζ : ℍ, (d:ℤ) ∣ ord ζ a
lemma Shift.divisible [NeZero d] [NeZero N] (hN : 4 ≤ N) (hu : Gamma N ≤ U)
    (hg : Free U) (hc : FiniteOrder d χ) (ha : a ≠ 0) (he : eigen χ a)
    (hs : Shift N σ (a^d) b) : DivisibleAt d b := by
  intro ζ
  obtain ⟨ξ,hξ⟩ := j_onto (σ.symm (Registry.invariant ζ))
  have hj : Registry.invariant ζ = σ (Registry.invariant ξ) := by rw [hξ,RingEquiv.apply_symm_apply]
  obtain ⟨u,ht,hp⟩ := unit_over hu hg hc ξ
  have hn := lift_ne (order_zero_test hp (NeZero.ne d))
  have hy := fixed_le hu (ht.power hc)
  rw [← map_pow] at hy
  obtain ⟨g,_,hx⟩ := transport hN σ hy
  have hz := hx.unit_order hN hy hj hp
  have h0 := fixed_le hu (he.div ht)
  obtain ⟨c,_,hcc⟩ := transport hN σ h0
  have hv : b = c^d * g := by
    have h := (hcc.pow d).mul hx
    rw [map_pow,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hn)] at h
    exact hs.unique h
  have hh := hcc.ne (div_ne_zero ha hn)
  rw [hv,ord_mul ζ (pow_ne_zero d hh) (hx.ne (lift_ne (pow_ne_zero d
    (order_zero_test hp (NeZero.ne d))))),hz,add_zero,ord_pow ζ hh]
  exact dvd_mul_right _ _
end GLPrime.ModularField
end
end

-- Kummer.Continuous
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
lemma root_diff (hd : d ≠ 0) (hz : G z ≠ 0) (hg : ContinuousAt G z)
    (h : DifferentiableAt ℂ (fun w => G w ^ d) z) : DifferentiableAt ℂ G z := by
  have hf := hasStrictDerivAt_pow d (G z)
  have hn : (d:ℂ) * G z ^ (d-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ hz)
  have hv := (hf.to_localInverse hn).hasDerivAt.differentiableAt
  apply (hv.comp z h).congr_of_eventuallyEq
  exact (hg.eventually (hf.eventually_left_inverse hn)).mono (fun _ he => he.symm)
lemma local_equal (hd : d ≠ 0) (hz : G z ≠ 0) (hg : ContinuousAt G z)
    (hl : ContinuousAt L z) (ha : G z = L z)
    (he : ∀ᶠ w in 𝓝 z, G w ^ d = L w ^ d) : G =ᶠ[𝓝 z] L := by
  have hf := hasStrictDerivAt_pow d (G z)
  have hn : (d:ℂ) * G z ^ (d-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ hz)
  have hi := hf.eventually_left_inverse hn
  have ht : Tendsto L (𝓝 z) (𝓝 (G z)) := ha.symm ▸ hl.tendsto
  filter_upwards [he,hg.eventually hi,ht.eventually hi] with w hw h₁ h₂
  rw [hw,h₂] at h₁
  exact h₁.symm
structure Branch (d : ℕ) (F G : ℂ → ℂ) (V : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ G V
  value : ∀ z ∈ V, G z ^ d = F z
lemma Branch.mono (h : Branch d F G V) (hD : D ⊆ V) : Branch d F G D :=
  ⟨h.analytic.mono hD,fun _ hz => h.value _ (hD hz)⟩
lemma Branch.unique (h : Branch d F G V) (k : Branch d F L V) (hd : d ≠ 0)
    (ho : IsOpen V) (hv : IsPreconnected V) (hz : z ∈ V) (hn : F z ≠ 0)
    (he : G z = L z) : Set.EqOn G L V := by
  apply h.analytic.eqOn_of_preconnected_of_eventuallyEq k.analytic hv hz
  have hg : G z ≠ 0 := fun h0 => hn (by rw [← h.value z hz,h0,zero_pow hd])
  apply local_equal hd hg (h.analytic z hz).continuousAt (k.analytic z hz).continuousAt he
  filter_upwards [ho.mem_nhds hz] with w hw using (h.value w hw).trans (k.value w hw).symm
lemma without_zeros (hd : d ≠ 0) (ho : IsOpen V) (hv : Convex ℝ V) (hne : V.Nonempty)
    (hf : AnalyticOnNhd ℂ F V) (hn : ∀ z ∈ V, F z ≠ 0) : ∃ G, Branch d F G V := by
  let _ : ContractibleSpace V := hv.contractibleSpace hne
  have hs : IsSimplyConnected V := by unfold IsSimplyConnected;infer_instance
  obtain ⟨G,hg,he⟩ := Complex.exists_continuousOn_pow_eq hs ho hf.continuousOn
    (by rintro ⟨z,hz,h⟩;exact hn z hz h) hd
  refine ⟨G,DifferentiableOn.analyticOnNhd ?_ ho,fun z _ => he z⟩
  intro z hz
  have hn' : G z ≠ 0 := fun h0 => hn z hz (by rw [← he,h0,zero_pow hd])
  apply DifferentiableAt.differentiableWithinAt
  apply root_diff hd hn' (hg.continuousAt (ho.mem_nhds hz))
  simp_rw [he]
  exact (hf z hz).differentiableAt
end GLPrime.ModularField
end
end

-- Kummer.Remove
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
structure Prepared (d : ℕ) (F : ℂ → ℂ) (V : Set ℂ) : Prop where
  hol : AnalyticOnNhd ℂ F V
  finite : ∀ x ∈ V, analyticOrderAt F x ≠ ⊤
  div : ∀ x ∈ V, d ∣ analyticOrderNatAt F x
lemma Prepared.mono (h : Prepared d F V) (hs : D ⊆ V) : Prepared d F D :=
  ⟨h.hol.mono hs,fun x hx => h.finite x (hs hx),fun x hx => h.div x (hs hx)⟩
lemma remove_zero (hf : Prepared d F V) (hz : z ∈ V) : ∃ n : ℕ, ∃ G : ℂ → ℂ,
    Prepared d G V ∧ G z ≠ 0 ∧ ∀ w, F w = (w-z)^(d*n) * G w := by
  obtain ⟨n,hn⟩ := hf.div z hz
  obtain ⟨g,hg,hg₀,he⟩ := (hf.hol z hz).analyticOrderAt_ne_top.mp (hf.finite z hz)
  simp only [hn,smul_eq_mul] at he
  let L := fun w : ℂ => (w-z)^(d*n)
  let G := fun w : ℂ => if w = z then g z else F w / L w
  have hl : AnalyticOnNhd ℂ L Set.univ := by
    intro w _
    exact (analyticAt_id.sub analyticAt_const).pow _
  have hl₀ {w : ℂ} (hw : w ≠ z) : L w ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
  have eq : F = L * G := by
    funext w
    rw [Pi.mul_apply]
    by_cases hw : w = z
    · subst w
      simpa [L,G] using he.eq_of_nhds
    simp only [G,ite_eq_right hw,mul_div_cancel₀ _ (hl₀ hw)]
  have hh : AnalyticOnNhd ℂ G V := by
    intro w hw
    by_cases hw' : w = z
    · subst w
      apply hg.congr
      filter_upwards [he] with x hx
      by_cases hx' : x = z
      · simp [G,hx']
      have hv : F x = L x * g x := hx
      simp only [G,ite_eq_right hx',hv,mul_div_cancel_left₀ _ (hl₀ hx')]
    apply ((hf.hol w hw).div (hl _ (Set.mem_univ _)) (hl₀ hw')).congr
    filter_upwards [eventually_ne_nhds hw'] with x hx
    simp [G,hx]
  have hnz : G z ≠ 0 := by simpa only [G,ite_eq_left rfl] using hg₀
  have ho {w : ℂ} (hw : w ∈ V) (h' : w ≠ z) :
      analyticOrderAt F w = analyticOrderAt G w := by
    rw [eq,analyticOrderAt_mul (hl w (Set.mem_univ _)) (hh w hw),
      analyticOrderAt_eq_zero.mpr (Or.inr (hl₀ h')),zero_add]
  have hu : analyticOrderAt G z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hnz)
  refine ⟨n,G,⟨hh,fun w hw => ?_,fun w hw => ?_⟩,hnz,fun w => congrFun eq w⟩
  · by_cases h' : w = z
    · simp [h',hu]
    rw [← ho hw h']; exact hf.finite w hw
  by_cases h' : w = z
  · simp [h',analyticOrderNatAt,hu]
  simpa only [analyticOrderNatAt,ho hw h'] using hf.div w hw
end GLPrime.ModularField
end
end

-- Kummer.Branch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
lemma branch_finite (hd : d ≠ 0) (ho : IsOpen V) (hv : Convex ℝ V) (hne : V.Nonempty)
    (hf : Prepared d F V) (s : Finset ℂ) (hs : ∀ w ∈ V, F w = 0 → w ∈ s) :
    ∃ G, Branch d F G V := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    exact without_zeros hd ho hv hne hf.hol fun w hw h => notMem_empty _ (hs w hw h)
  | @insert z s _ ih =>
    by_cases hz : z ∈ V
    · obtain ⟨n,g,hg,hg₀,he⟩ := remove_zero hf hz
      have ht : ∀ w ∈ V, g w = 0 → w ∈ s := by
        intro w hw h
        have ha := hs w hw (by rw [he,h,mul_zero])
        exact (mem_insert.mp ha).resolve_left (fun e => hg₀ (e ▸ h))
      obtain ⟨L,hL⟩ := ih hg ht
      refine ⟨fun w => (w-z)^n * L w,⟨fun w hw =>
        ((analyticAt_id.sub analyticAt_const).pow _).mul (hL.analytic w hw),fun w hw => ?_⟩⟩
      rw [mul_pow,hL.value w hw,← pow_mul,mul_comm n,he]
    apply ih hf
    intro w hw h
    exact (mem_insert.mp (hs w hw h)).resolve_left (fun e => hz (e ▸ hw))
lemma Branch.choose (h : Branch d F G V) (hd : d ≠ 0) (hz : z ∈ V)
    (hn : F z ≠ 0) (ha : x^d = F z) : ∃ L, Branch d F L V ∧ L z = x := by
  have hh : G z ≠ 0 := fun e => hn (by rw [← h.value z hz,e,zero_pow hd])
  refine ⟨fun w => x / G z * G w,⟨fun y hy => analyticAt_const.mul (h.analytic y hy),
    fun w hw => ?_⟩,div_mul_cancel₀ _ hh⟩
  rw [mul_pow,div_pow,ha,h.value z hz,div_self hn,one_mul,h.value w hw]
lemma branch_glue (hd : d ≠ 0) (hoD : IsOpen D) (hn : F z ≠ 0)
    (h : ∀ y ∈ D, ∃ V : Set ℂ, ∃ G : ℂ → ℂ,
      IsOpen V ∧ Convex ℝ V ∧ z ∈ V ∧ y ∈ V ∧ Branch d F G V ∧ G z = x) :
    ∃ G, Branch d F G D := by
  choose V G ho hv h₁ h₂ hb hg using h
  let L := fun y : ℂ => if hy : y ∈ D then G y hy y else 0
  refine ⟨L,fun y hy => ?_,fun y hy => ?_⟩
  · apply ((hb y hy).analytic _ (h₂ y hy)).congr
    filter_upwards [(ho y hy).mem_nhds (h₂ y hy),hoD.mem_nhds hy] with w hw hwD
    simp only [L,dite_eq_left hwD]
    let s := V y hy ∩ V w hwD
    have h₀ : z ∈ s := ⟨h₁ _ _,h₁ _ _⟩
    have hw₀ : w ∈ s := ⟨hw,h₂ _ _⟩
    have hr := ((hb y hy).mono (Set.inter_subset_left (t:=V w hwD))).unique
      ((hb w hwD).mono (Set.inter_subset_right (s:=V y hy))) hd
      ((ho _ _).inter (ho _ _)) ((hv _ _).inter (hv _ _)).isPreconnected h₀ hn
      ((hg y hy).trans (hg w hwD).symm)
    exact hr hw₀
  · simp only [L,dite_eq_left hy]
    exact (hb y hy).value _ (h₂ y hy)
end GLPrime.ModularField
end
end

-- Kummer.Global
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {V D : Set ℂ} {F G L : ℂ → ℂ}
open Metric
lemma two_places (hx : 0 < x.im) (hy : 0 < y.im) :
    ∃ V K : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ x ∈ V ∧ y ∈ V ∧
      V ⊆ K ∧ IsCompact K ∧ K ⊆ {z : ℂ | 0 < z.im} := by
  let r := max ‖x‖ ‖y‖ + 1
  let b := min x.im y.im / 2
  have hb : 0 < b := by unfold b;positivity
  have hb' : b < min x.im y.im := half_lt_self (lt_min hx hy)
  refine ⟨ball (0:ℂ) r ∩ {z : ℂ | b < z.im},closedBall (0:ℂ) r ∩ {z : ℂ | b ≤ z.im},
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im),
    (convex_ball _ _).inter (convex_halfSpace_im_gt _),
    ⟨mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt (lt_add_one _)),
      hb'.trans_le (min_le_left _ _)⟩,
    ⟨mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt (lt_add_one _)),
      hb'.trans_le (min_le_right _ _)⟩,
    fun w h => ⟨ball_subset_closedBall h.1,show b ≤ w.im from (show b < w.im from h.2).le⟩,
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im),
    fun _ h => hb.trans_le h.2⟩
lemma plane_branch (hd : d ≠ 0) (hf : Prepared d F {z | 0 < z.im})
    (hx : 0 < x.im) (hn : F x ≠ 0) : ∃ G, Branch d F G {z | 0 < z.im} := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (F x) (Nat.pos_of_ne_zero hd)
  apply branch_glue (x:=c) hd isOpen_upperHalfPlaneSet hn
  intro y hy
  obtain ⟨V,K,ho,hv,hx',hy',hk,hi,hs⟩ := two_places hx hy
  have hdisk := hf.hol.preimage_zero_mem_codiscreteWithin hn hx
    ⟨⟨x,hx⟩,halfplane_connected⟩
  have ht := hi.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hs hdisk)
  have hzero : ∀ w ∈ V, F w = 0 → w ∈ ht.toFinset := by
    intro w hw he
    rw [Set.Finite.mem_toFinset]
    exact ⟨hk hw,fun h => h he⟩
  obtain ⟨G,hg⟩ := branch_finite hd ho hv ⟨x,hx'⟩ (hf.mono (hk.trans hs)) _ hzero
  obtain ⟨L,hl,hL⟩ := hg.choose hd hx' hn hc
  exact ⟨V,L,ho,hv,hx',hy',hl,hL⟩
lemma hol_root (hd : d ≠ 0) (hu : u ≠ 0) (ho : DivisibleAt d (liftR u)) :
    ∃ f : ℍ → ℂ, MDiff f ∧ f^d = u.val := by
  have hp : Prepared d (plane u) {z | 0 < z.im} := by
    refine ⟨plane_analytic u,fun z hz => finite_order hu ⟨z,hz⟩,fun z hz => ?_⟩
    have he := ho ⟨z,hz⟩
    rw [ord_lift _ hu,multiplicity] at he
    exact_mod_cast he
  obtain ⟨τ,hτ⟩ := nonzero hu
  obtain ⟨G,hg⟩ := plane_branch hd hp τ.im_pos (by rwa [plane_coe])
  refine ⟨fun ζ : ℍ => G ζ,?_,?_⟩
  · intro ζ
    exact (hg.analytic ζ ζ.im_pos).differentiableAt.mdifferentiableAt.comp ζ
      (mdifferentiable_coe ζ)
  funext ζ
  exact (hg.value ζ ζ.im_pos).trans (plane_coe _ _)
end GLPrime.ModularField
end
end

-- Kummer.WeakRoot
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
lemma Growth.root (hd : 0 < d) (hf : Growth (f^d)) : Growth f := by
  obtain ⟨n,hn⟩ := hf
  have h : Leading 1 (-(↑(n+1:ℕ):ℤ)) (f^d) 0 := hn.before (by omega)
  have ht : Leading 1 (-(↑(n+1:ℕ):ℤ)) (fun _ => 1) 0 :=
    (Leading.const 1).before (by omega)
  let D := fun τ => Registry.qt 1 τ ^ (- -(↑(n+1:ℕ):ℤ))
  have hD : Tendsto D atImInfty (𝓝 0) := by simpa only [Leading,D,mul_one] using ht
  have hs : Tendsto (fun τ => D τ * f τ ^ d) atImInfty (𝓝 0) := h
  refine ⟨n+1,?_⟩
  change Tendsto (fun τ => D τ * f τ) _ _
  refine squeeze_zero_norm' ?_ (show Tendsto (fun τ => ‖D τ‖ + ‖D τ * f τ ^ d‖)
    atImInfty (𝓝 0) from ?_)
  · apply Eventually.of_forall
    intro τ
    rw [norm_mul,norm_mul,norm_pow]
    rcases le_total ‖f τ‖ 1 with he|he
    · exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (le_add_of_nonneg_right
        (by positivity))
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ he hd.ne') (norm_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  simpa only [norm_zero,add_zero] using hD.norm.add hs.norm
lemma Weak.root (hd : 0 < d) (hh : MDiff f) (hf : Weak (f^d)) : Weak f where
  hol := hh
  cusp A := Growth.root hd (hf.cusp A)
  orb := by
    apply Set.Finite.of_finite_fibers (fun g : ℍ → ℂ => g^d)
    · apply hf.orb.subset
      rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
      exact ⟨A,rfl⟩
    rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
    let a := keep (change_hol A hh)
    refine (((Polynomial.nthRoots d (a ^ d)).toFinset.finite_toSet).image
      (fun g : H => g.val)).subset ?_
    rintro _ ⟨⟨B,rfl⟩,hb⟩
    refine ⟨keep (change_hol B hh),?_,rfl⟩
    rw [SetLike.mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots hd]
    exact Subtype.ext hb
theorem weak_root (hd : d ≠ 0) (hu : u ≠ 0) (ho : DivisibleAt d (liftR u)) :
    ∃ v : R, v ^ d = u := by
  obtain ⟨f,hf,he⟩ := hol_root hd hu ho
  have hw : Weak (f^d) := he.symm ▸ (weak u)
  exact ⟨⟨f,Weak.root (Nat.pos_of_ne_zero hd) hf hw⟩,Subtype.ext he⟩
end GLPrime.ModularField
end
end

-- Kummer.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
theorem field_root (hd : d ≠ 0) (ha : a ≠ 0) (ho : DivisibleAt d a) :
    ∃ b : E, b ^ d = a := by
  obtain ⟨u,v,hu,hv,h⟩ := ratio ha
  let t := u*v^(d-1)
  have ht : t ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hv)
  have he : a * liftR v ^ d = liftR t := by
    unfold t
    rw [map_mul,map_pow,← h,mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
  have hp : DivisibleAt d (liftR t) := by
    intro ζ
    rw [← he,ord_mul ζ ha (pow_ne_zero _ (lift_ne hv)),ord_pow ζ (lift_ne hv)]
    exact dvd_add (ho _) (dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := weak_root hd ht hp
  refine ⟨liftR b / liftR v,?_⟩
  rw [div_pow,← map_pow,hb,← he,mul_div_cancel_right₀ _ (pow_ne_zero _ (lift_ne hv))]
lemma scalar_root [NeZero d] (h : a^d = 1) :
    ∃ z : ℂ, z^d = 1 ∧ algebraMap ℂ E z = a := by
  have ht := (Registry.omega_primitive d).map_of_injective (algebraMap ℂ E).injective
  obtain ⟨i,_,hi⟩ := ht.eq_pow_of_pow_eq_one h
  refine ⟨Registry.omegaN d ^ i,?_,by rw [map_pow];exact hi⟩
  rw [← pow_mul,mul_comm,pow_mul,(Registry.omega_primitive d).pow_eq_one,one_pow]
lemma eigen_unique {ρ : U →* ℂ} (ha : a ≠ 0) (hc : eigen χ a) (hg : eigen ρ a) :
    χ = ρ := by
  apply MonoidHom.ext
  intro A
  apply (algebraMap ℂ E).injective
  apply mul_right_cancel₀ ha
  rw [← hc,← hg]
theorem eigen_exists [NeZero d] (ha : a ≠ 0) (h : a^d ∈ fixedField U) :
    ∃ χ : U →* ℂ, FiniteOrder d χ ∧ eigen χ a := by
  have he (A : U) : ∃ z : ℂ, z ^ d = 1 ∧ act A.val a = algebraMap ℂ E z * a := by
    obtain ⟨z,hz,hc⟩ := scalar_root (d:=d) (a:=act A.val a / a)
      (by rw [div_pow,← map_pow,h _ A.property,div_self (pow_ne_zero _ ha)])
    exact ⟨z,hz,(div_eq_iff ha).mp hc.symm⟩
  choose f hf hl using he
  let χ : U →* ℂ :=
    { toFun := f
      map_one' := by
        apply (algebraMap ℂ E).injective
        apply mul_right_cancel₀ ha
        rw [← hl,map_one,Subgroup.coe_one,map_one,one_mul]
        rfl
      map_mul' := fun A B => by
        apply (algebraMap ℂ E).injective
        apply mul_right_cancel₀ ha
        rw [← hl,Subgroup.coe_mul,map_mul]
        change act A.val (act B.val a) = _
        rw [hl,map_mul,act_c,hl,map_mul]
        ring }
  exact ⟨χ,hf,hl⟩
end GLPrime.ModularField
end
end

-- Kummer.Transport
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
lemma principal_le_column (N : ℕ) : Gamma N ≤ Gamma1 N := by
  intro A h
  obtain ⟨u,_,v,w⟩ := Gamma_mem.mp h
  exact (Gamma1_mem N A).mpr ⟨u,w,v⟩
theorem FiniteOrder.represent [NeZero N] [NeZero d] (hu : Gamma N ≤ U) (hg : Free U)
    (hc : FiniteOrder d χ) : ∃ a : E, a ≠ 0 ∧ eigen χ a := by
  obtain ⟨u,he,h⟩ := unit_at hu hg hc (default : ℍ)
  exact ⟨_,lift_ne (fun hz => h (by rw [hz,map_zero])),he⟩
lemma eigen.mul (ha : eigen χ a) (hb : eigen ψ b) : eigen (χ*ψ) (a*b) := by
  intro A
  rw [map_mul,ha A,hb A,MonoidHom.mul_apply,map_mul,mul_mul_mul_comm]
lemma eigen.fixed (ha : eigen χ a) (hb : b ∈ fixedField U) : eigen χ (a*b) := by
  intro A
  rw [map_mul,ha A,hb _ A.property,mul_assoc]
lemma eigen.from_power [NeZero d] (ha : eigen χ a) (hn : a ≠ 0)
    (he : b^d = a^d) : eigen χ b := by
  obtain ⟨z,_,hz⟩ := scalar_root (a := b/a) (d := d)
    (by rw [div_pow,he,div_self (pow_ne_zero _ hn)])
  rw [(div_eq_iff hn).mp hz.symm]
  exact ha.scale z
variable [NeZero N] [NeZero d]
def Transport (N d : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (χ ψ : Gamma1 N →* ℂ) :=
  ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧ eigen χ a ∧ eigen ψ b ∧ Shift N σ (a^d) (b^d)
theorem lift_character (hN : 5 ≤ N) (σ : ℂ ≃+* ℂ) (hc : FiniteOrder d θ₁)
    (ha : a ≠ 0) (he : eigen θ₁ a) :
    ∃ b : E, b ≠ 0 ∧ Shift N σ (a^d) (b^d) ∧ ∃ ψ : Gamma1 N →* ℂ, FiniteOrder d ψ ∧ eigen ψ b := by
  have hN' : 4 ≤ N := by omega
  obtain ⟨c,hc₁,hs⟩ := column_transport hN' σ (he.power hc)
  have hn := hs.ne (pow_ne_zero _ ha)
  have hv := hs.divisible hN' (principal_le_column _) (free_column hN) hc ha he
  obtain ⟨b,rfl⟩ := field_root (NeZero.ne d) hn hv
  have hb : b ≠ 0 := by intro hx;exact hn (by rw [hx,zero_pow (NeZero.ne d)])
  exact ⟨b,hb,hs,eigen_exists hb hc₁⟩
theorem transport_character (hN : 5 ≤ N) (σ : ℂ ≃+* ℂ) (hc : FiniteOrder d θ₁) :
    ∃ ψ, FiniteOrder d ψ ∧ Transport N d σ θ₁ ψ := by
  obtain ⟨a,ha,he⟩ := hc.represent (principal_le_column _) (free_column hN)
  obtain ⟨b,hb,hs,ψ,hp,hf⟩ := lift_character hN σ hc ha he
  exact ⟨ψ,hp,a,b,ha,hb,he,hf,hs⟩
namespace Transport
omit [NeZero d] in
lemma apply (h : Transport N d σ θ₁ θ₂) (hN : 4 ≤ N)
    (ha : a ≠ 0) (he : eigen θ₁ a) :
    ∃ b : E, b ≠ 0 ∧ eigen θ₂ b ∧ Shift N σ (a^d) (b^d) := by
  obtain ⟨x,y,hx,hy,h₁,h₂,hs⟩ := h
  obtain ⟨z,hz,ht⟩ := column_transport hN σ (he.div h₁)
  refine ⟨y*z,mul_ne_zero hy (ht.ne (div_ne_zero ha hx)),h₂.fixed hz,?_⟩
  have hr := hs.mul (ht.pow d)
  rwa [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hx),← mul_pow] at hr
lemma unique (h : Transport N d σ θ₁ θ₂) (hN : 4 ≤ N)
    (g : Transport N d σ θ₁ θ₃) : θ₂ = θ₃ := by
  obtain ⟨x,y,hx,hy,h₁,h₂,hs⟩ := h
  obtain ⟨z,hzn,hz,ht⟩ := g.apply hN hx h₁
  exact eigen_unique hy h₂ (hz.from_power hzn (hs.unique ht))
end Transport
end GLPrime.ModularField
end
end

-- Kummer.Laws
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
variable [NeZero N]
lemma Shift.id (hN : 4 ≤ N) (ha : a ∈ principal N) : Shift N 1 a a := by
  obtain ⟨X,hx⟩ := expression hN ha
  exact ⟨X,hx,by rw [qAct_one];exact hx⟩
lemma Transport.comp (h : Transport N d σ θ₁ θ₂) (g : Transport N d ρ θ₂ θ₃)
    (hN : 4 ≤ N) : Transport N d (ρ*σ) θ₁ θ₃ := by
  obtain ⟨a,b,ha,hb,he,hf,hs⟩ := h
  obtain ⟨c,hc,hg,ht⟩ := g.apply hN hb hf
  exact ⟨a,c,ha,hc,he,hg,hs.comp ht⟩
lemma Transport.id [NeZero d] (hN : 5 ≤ N) (hc : FiniteOrder d θ₁) :
    Transport N d 1 θ₁ θ₁ := by
  obtain ⟨a,ha,he⟩ := hc.represent (principal_le_column _) (free_column hN)
  exact ⟨a,a,ha,ha,he,he,Shift.id (by omega) (column_le _ (he.power hc))⟩
end GLPrime.ModularField
end
end

-- Kummer.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {U : Subgroup DM.SL} {ζ ξ : ℍ} {χ : U →* ℂ} {a' b' c' : E} {σ : ℂ ≃+* ℂ}
variable {ψ φ : U →* ℂ} {θ₁ θ₂ θ₃ : Gamma1 N →* ℂ} {ρ : ℂ ≃+* ℂ}
lemma fg_sl : Group.FG DM.SL :=
  Group.fg_iff.mpr ⟨_,SpecialLinearGroup.SL2Z_generators,(Set.finite_singleton _).insert _⟩
lemma fg_sub (U : Subgroup DM.SL) [U.FiniteIndex] : Group.FG U := by
  letI := fg_sl
  infer_instance
lemma char_ext {s : Set U} (hs : Subgroup.closure s = ⊤)
    (h : ∀ A ∈ s, χ A = ψ A) : χ = ψ := by
  apply MonoidHom.ext
  intro A
  have hA : A ∈ Subgroup.closure s := by rw [hs];trivial
  induction hA using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => rw [map_one,map_one]
  | mul x y _ _ h₁ h₂ => rw [map_mul,map_mul,h₁,h₂]
  | inv x _ he =>
    apply mul_left_cancel₀ ((Group.isUnit x).map χ).ne_zero
    rw [← map_mul,he,← map_mul,mul_inv_cancel,map_one,map_one]
abbrev FChar (U : Subgroup DM.SL) (d : ℕ) := {χ : U →* ℂ // FiniteOrder d χ}
theorem finite_char (U : Subgroup DM.SL) [U.FiniteIndex] (d : ℕ) [NeZero d] :
    Finite (FChar U d) := by
  obtain ⟨s,hs,hf⟩ := Group.fg_iff.mp (fg_sub U)
  let t := (Set.Iio d).image (fun j => Registry.omegaN d ^ j)
  have ht : t.Finite := (Set.finite_Iio _).image _
  letI := ht.fintype
  letI := hf.fintype
  let f : FChar U d → s → t := fun χ A =>
    ⟨χ.val A.val,by
      obtain ⟨j,hj,he⟩ := (Registry.omega_primitive d).eq_pow_of_pow_eq_one (χ.property A.val)
      exact ⟨j,hj,he⟩⟩
  exact Finite.of_injective f fun χ ψ h => Subtype.ext (char_ext hs fun A hA =>
    congrArg Subtype.val (congrFun h ⟨A,hA⟩))
end GLPrime.ModularField
end
end

end DeltaShadowAngles
