import Mathlib
import Conjectures.Erdos.P89.UniformMertens

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- InvariantIdeal -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

variable (F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bar : F.K ≃ₐ[ℚ] F.K :=
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective).toRatAlgEquiv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Nonreal := bar F ≠ 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bar_mul : bar F * bar F = 1 := by apply AlgEquiv.ext; intro x; exact F.conjHom_inv x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def group : Subgroup (F.K ≃ₐ[ℚ] F.K) where
  carrier := {1,bar F}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [bar_mul]
  inv_mem' := by
    intro a ha
    have h : (bar F)⁻¹ = bar F := inv_eq_of_mul_eq_one_right (bar_mul F)
    rcases (show a = 1 ∨ a = bar F from ha) with rfl|rfl <;> simp [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev base := IntermediateField.fixedField (group F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_base (z : F.K) : z ∈ base F ↔ F.conjHom z = z := by
  rw [base,IntermediateField.mem_fixedField_iff]
  constructor
  · intro h
    exact h (bar F) (by change bar F ∈ ({1,bar F} : Set _); simp)
  intro h f hf
  rcases (show f = 1 ∨ f = bar F from hf) with rfl|rfl
  · rfl
  exact h

variable {F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem dim (h : Nonreal F) : Module.finrank (base F) F.K = 2 := by
  rw [base,IntermediateField.finrank_fixedField_eq_card,Nat.card_eq_two_iff]
  refine ⟨⟨bar F,show bar F = 1 ∨ bar F = bar F from Or.inr rfl⟩,1,
    fun he => h (congrArg Subtype.val he),Set.eq_univ_of_forall ?_⟩
  intro f
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Subtype.ext_iff]
  exact (show f.val = 1 ∨ f.val = bar F from f.property).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem disc (h : Nonreal F) :
    (NumberField.discr F.K).natAbs =
      Ideal.absNorm (differentIdeal (𝓞 (base F)) (𝓞 F.K)) *
        (NumberField.discr (base F)).natAbs ^ 2 := by
  rw [← dim h]
  exact natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow _ _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem map_norm (h : Nonreal F) (I : Ideal (𝓞 (base F))) :
    Ideal.absNorm (I.map (algebraMap (𝓞 (base F)) (𝓞 F.K))) = Ideal.absNorm I ^ 2 := by
  rw [Ideal.absNorm_algebraMap,
    ← IsFractionRing.finrank_eq (𝓞 (base F)) (base F) _ F.K, dim h]

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Lower (F : StableField) := 𝓞 (base F)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev up (F : StableField) := algebraMap (Lower F) (𝓞 F.K)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev rise (F : StableField) := algebraMap (base F) F.K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def reflection (F : StableField) : F.K ≃ₐ[base F] F.K :=
  AlgEquiv.ofRingEquiv (f := (bar F).toRingEquiv) fun z => (mem_base F _).mp z.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem autos (h : Nonreal F) :
    (univ : Finset (F.K ≃ₐ[base F] F.K)) = {1,reflection F} ∧
      (1 : F.K ≃ₐ[base F] F.K) ≠ reflection F := by
  have hn : (1 : F.K ≃ₐ[base F] F.K) ≠ reflection F := by
    intro he
    apply h
    exact AlgEquiv.ext fun x => DFunLike.congr_fun he.symm x
  let : Algebra.IsQuadraticExtension (base F) F.K := ⟨dim h⟩
  refine ⟨(Finset.eq_of_subset_of_card_le (subset_univ _) ?_).symm, hn⟩
  rw [card_univ, ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,dim h]
  simp [hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trace (h : Nonreal F) (x : F.K) :
    rise F (Algebra.trace (base F) F.K x) = x + F.conjHom x := by
  let : Algebra.IsQuadraticExtension (base F) F.K := ⟨dim h⟩
  rw [rise,trace_eq_sum_automorphisms, (autos h).1,sum_pair (autos h).2]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem up_cast (x : Lower F) : (up F x:F.K) = rise F (x:base F) := by
  change algebraMap (𝓞 F.K) F.K (up F x) = rise F (algebraMap (Lower F) (base F) x)
  rw [up,rise,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trace_int (h : Nonreal F) (x : 𝓞 F.K) :
    up F (Algebra.intTrace (Lower F) (𝓞 F.K) x) = x + F.flip x := by
  apply RingOfIntegers.ext
  rw [up_cast]
  change rise F (algebraMap (Lower F) (base F) _) = _
  rw [Algebra.algebraMap_intTrace (L := F.K),trace h]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def below (I : Ideal (𝓞 F.K)) := I.comap (up F)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev above (A : Ideal (Lower F)) := A.map (up F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem below_ne (hi : I₀ ≠ 0) : below I₀ ≠ 0 := by
  have hn : Ideal.absNorm I₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hm : (Ideal.absNorm I₀:Lower F) ∈ below I₀ := by
    rw [below,Ideal.mem_comap,map_natCast]
    exact Ideal.absNorm_mem _
  intro he
  rw [he,Ideal.zero_eq_bot,Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.mpr hn) hm

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

section Tower

variable {k₀ L : Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L]
    [Algebra k₀ L] {c : 𝓞 k₀} {v₁ w₁ : 𝓞 L}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem int_cast (c : 𝓞 k₀) : ((algebraMap (𝓞 k₀) (𝓞 L)) c:L) = (algebraMap k₀ L) (c:k₀) := by
  change algebraMap (𝓞 L) L ((algebraMap (𝓞 k₀) (𝓞 L)) c) = (algebraMap k₀ L) (algebraMap (𝓞 k₀) k₀ c)
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tau_dual (hc : c ≠ 0) (h : ∀ y : 𝓞 L, c ∣ (Algebra.intTrace (𝓞 k₀) (𝓞 L)) (v₁*y)) :
    (v₁:L)/(algebraMap k₀ L) (c:k₀) ∈ Submodule.traceDual (𝓞 k₀) k₀ (1 : Submodule (𝓞 L) L) := by
  rw [Submodule.mem_traceDual]
  intro z hz
  obtain ⟨y,rfl⟩ := Submodule.mem_one.mp hz
  obtain ⟨w,hw⟩ := h y
  refine ⟨w,?_⟩
  have hn : (c:k₀) ≠ 0 := fun he => hc (RingOfIntegers.ext he)
  rw [Algebra.traceForm_apply,div_mul_eq_mul_div,div_eq_inv_mul,← map_inv₀,
    ← Algebra.smul_def,map_smul,smul_eq_mul,← div_eq_inv_mul,eq_div_iff hn,mul_comm]
  change _ = Algebra.trace k₀ L (algebraMap (𝓞 L) L v₁ * algebraMap (𝓞 L) L y)
  rw [← map_mul (algebraMap (𝓞 L) L),← Algebra.algebraMap_intTrace (A := 𝓞 k₀),hw]
  <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trace_divisibility (hc : c ≠ 0) (h : ∀ y : 𝓞 L, c ∣ (Algebra.intTrace (𝓞 k₀) (𝓞 L)) (v₁*y))
    (he : w₁ ∈ differentIdeal (𝓞 k₀) (𝓞 L)) : (algebraMap (𝓞 k₀) (𝓞 L)) c ∣ w₁ * v₁ := by
  have ht : (w₁:L) ∈ IsLocalization.coeSubmodule L (differentIdeal (𝓞 k₀) (𝓞 L)) :=
    (IsLocalization.mem_coeSubmodule _ _).mpr ⟨w₁,he,rfl⟩
  rw [coeSubmodule_differentIdeal _ k₀,Submodule.mem_div_iff_forall_mul_mem] at ht
  obtain ⟨z,hz⟩ := Submodule.mem_one.mp (ht _ (tau_dual hc h))
  refine ⟨z,RingOfIntegers.ext ?_⟩
  have hn : (c:k₀) ≠ 0 := fun he => hc (RingOfIntegers.ext he)
  rw [← mul_div_assoc,eq_div_iff ((map_ne_zero (algebraMap k₀ L)).mpr hn),mul_comm] at hz
  change algebraMap (𝓞 L) L (w₁*v₁) = algebraMap (𝓞 L) L ((algebraMap (𝓞 k₀) (𝓞 L)) c*z)
  rw [map_mul,map_mul]
  exact hz.symm.trans (congrArg (fun u => u * algebraMap (𝓞 L) L z) (int_cast c).symm)

end Tower

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

section Tower

variable {k₀ L : Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L]
    [Algebra k₀ L] {c : 𝓞 k₀} {v₁ w₁ : 𝓞 L}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem span_cancel {A₀ : Ideal (𝓞 k₀)} (ha : A₀ ≠ 0) :
    ∃ c : 𝓞 k₀, c ≠ 0 ∧ ∃ B₀ : Ideal (𝓞 k₀), B₀ ≠ 0 ∧ A₀ * B₀ = principal c := by
  have hc : (Ideal.absNorm A₀:𝓞 k₀) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ha)
  obtain ⟨B₀,hB⟩ := Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem A₀)
  exact ⟨_,hc,B₀,right_ne_zero_of_mul (show A₀*B₀ ≠ 0 by rw [← hB]; exact principal_ne.mpr hc),hB.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem above_mul {I J : Ideal (𝓞 L)} {B₀ : Ideal (𝓞 k₀)}
    (h : ∀ b ∈ B₀, ∀ y ∈ I, (algebraMap (𝓞 k₀) (𝓞 L)) b * y ∈ J) : B₀.map (algebraMap (𝓞 k₀) (𝓞 L)) * I ≤ J := by
  have ht : B₀.map (algebraMap (𝓞 k₀) (𝓞 L)) ≤ J.colon (I : Set (𝓞 L)) :=
    Ideal.map_le_iff_le_comap.mpr fun b hb => Submodule.mem_colon.mpr (h _ hb)
  exact Ideal.mul_le.mpr fun x hx y hy => Submodule.mem_colon.mp (ht hx) y hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem different_le {I : Ideal (𝓞 L)} {A₀ : Ideal (𝓞 k₀)} (ha : A₀ ≠ 0)
    (ht : ∀ x ∈ I, (Algebra.intTrace (𝓞 k₀) (𝓞 L)) x ∈ A₀) :
    A₀.map (algebraMap (𝓞 k₀) (𝓞 L)) ∣ differentIdeal (𝓞 k₀) (𝓞 L) * I := by
  obtain ⟨c,hc,B₀,hb,he⟩ := span_cancel ha
  have hb' : B₀.map (algebraMap (𝓞 k₀) (𝓞 L)) ≠ 0 := mt
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp hb
  rw [← mul_dvd_mul_iff_left hb', ← Ideal.map_mul, mul_comm B₀ A₀, he,
    Lattice.principal, Ideal.map_span,Set.image_singleton,Ideal.dvd_iff_le,← mul_assoc,
    mul_comm (Ideal.map _ _),mul_assoc]
  apply Ideal.mul_le.mpr
  intro w hw
  have h : B₀.map (algebraMap (𝓞 k₀) (𝓞 L)) * I ≤ (Ideal.span {(algebraMap (𝓞 k₀) (𝓞 L)) c}).colon {w} := by
    apply above_mul
    intro b hb x hx
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,Ideal.mem_span_singleton]
    refine trace_divisibility hc ?_ hw
    intro y
    rw [mul_assoc, ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    rw [← Ideal.mem_span_singleton, ← show A₀*B₀ = Ideal.span {c} from he]
    exact Ideal.mul_mem_mul (ht _ (Ideal.mul_mem_right _ _ hx)) hb
  intro y hy
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp (h hy)

end Tower

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def overlap (z : 𝓞 F.K) := principal z ⊔ principal (F.flip z)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def exceptional (F : StableField) := differentIdeal (Lower F) (𝓞 F.K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exceptional_ne (F : StableField) : exceptional F ≠ 0 := differentIdeal_ne_bot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem norm_nonzero {I : Ideal (𝓞 L₀)} (h : I ≠ 0) : Ideal.absNorm I ≠ 0 :=
  mt Ideal.absNorm_eq_zero_iff.mp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem above_ne {A₀ : Ideal (Lower F)} (ha : A₀ ≠ 0) : above A₀ ≠ 0 :=
  mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_ne (hv : v₀ ≠ 0) : overlap v₀ ≠ 0 := by
  intro h
  apply principal_ne.mpr hv
  exact le_bot_iff.mp ((le_sup_left : principal v₀ ≤ overlap v₀).trans_eq h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_fixed (v₀ : 𝓞 F.K) : Ideal.map F.flip (overlap v₀) = overlap v₀ := by
  simp only [overlap,Ideal.map_sup,Lattice.principal,Ideal.map_span,Set.image_singleton,
    F.flip_inv v₀,sup_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem factor_overlap (h : Nonreal F) (hv : v₀ ≠ 0) :
    ∃ J : Ideal (𝓞 F.K), J ∣ exceptional F ∧ overlap v₀ * J = above (below (overlap v₀)) := by
  have hi := overlap_ne hv
  have hd : above (below (overlap v₀)) ∣ exceptional F * overlap v₀ := by
    apply different_le (below_ne hi)
    intro x hx
    rw [below,Ideal.mem_comap,trace_int h]
    apply Ideal.add_mem _ hx
    exact (overlap_fixed v₀) ▸ Ideal.mem_map_of_mem F.flip hx
  have hd' : overlap v₀ ∣ above (below (overlap v₀)) :=
    Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr le_rfl)
  obtain ⟨J,hJ⟩ := hd'
  rw [hJ,mul_comm (exceptional F),mul_dvd_mul_iff_left hi] at hd
  exact ⟨J,hd,hJ.symm⟩

end Descent
end Erdos89.Rotation

end
end


/- ScaleWeight -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def logN (I : Ideal (𝓞 L₀)) := log (Ideal.absNorm I)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def delta (K : Type) [Field K] [NumberField K] := log |(NumberField.discr K:ℝ)|
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def deg (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exp_logN (hi : I ≠ 0) : exp (logN I) = Ideal.absNorm I :=
  exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem logN_nonneg (hi : I ≠ 0) : 0 ≤ logN I :=
  log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem logN_mul (hi : I ≠ 0) (hj : J' ≠ 0) : logN (I*J') = logN I + logN J' := by
  apply exp_injective
  rw [exp_logN (mul_ne_zero hi hj),exp_add,exp_logN hi,exp_logN hj,map_mul,Nat.cast_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exp_delta (K : Type) [Field K] [NumberField K] : exp (delta K) = |(NumberField.discr K:ℝ)| :=
  exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  unfold deg
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def frac (hi : I ≠ 0) : (FractionalIdeal (𝓞 L₀)⁰ L₀)ˣ :=
  Units.mk0 I (FractionalIdeal.coeIdeal_ne_zero.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem minkowski_log (hi : I ≠ 0) :
    (minkowskiBound L₀ (frac hi)).toReal < exp (logN I + delta L₀ / 2 + 2*deg L₀) := by
  have hv := covolume_idealLattice L₀ (frac hi)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice _ _),
    MeasureTheory.measureReal_def] at hv
  have hf : FractionalIdeal.absNorm (frac hi).val = (Ideal.absNorm I:ℚ) :=
    FractionalIdeal.coeIdeal_absNorm _
  rw [hf,Rat.cast_natCast] at hv
  rw [minkowskiBound, ENNReal.toReal_mul, ENNReal.toReal_pow, mixedEmbedding.finrank,
    ENNReal.toReal_ofNat,hv,exp_add,exp_add,exp_logN hi,exp_half,exp_delta]
  have h1 := Nat.pos_of_ne_zero (norm_nonzero hi)
  have h2 := abs_pos.mpr (Int.cast_ne_zero (α := ℝ) |>.mpr (discr_ne_zero L₀))
  refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hp := deg_pos L₀
  have he : (2:ℝ)^Module.finrank ℚ L₀ ≤ exp (deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1] :
      (2:ℝ) ≤ exp 1) _).trans_eq ?_
    rw [← exp_nat_mul,mul_one]; rfl
  exact he.trans_lt (exp_lt_exp.mpr (by linarith))

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small_point (hi : I ≠ 0) (f : InfinitePlace L₀ → ℝ)
    (hs : logN I + delta L₀/2 + 2*deg L₀ ≤ ∑ w, (w.mult:ℝ) * f w) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ w : InfinitePlace L₀, w (y:L₀) ≤ exp (f w) := by
  let g (w : InfinitePlace L₀) : ℝ≥0 := ⟨exp (f w),(exp_pos _).le⟩
  have hv : minkowskiBound L₀ (frac hi) < MeasureTheory.volume (convexBodyLT L₀ g) := by
    rw [convexBodyLT_volume]
    have he : (1:ℝ≥0∞) ≤ convexBodyLTFactor L₀ := by
      exact_mod_cast one_le_convexBodyLTFactor L₀
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by simp) he)
    rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top _ _).ne ENNReal.coe_ne_top,
      ENNReal.coe_toReal,NNReal.coe_prod]
    refine (minkowski_log hi).trans_le ((exp_le_exp.mpr hs).trans_eq ?_)
    rw [exp_sum]
    exact prod_congr rfl fun w _ => by rw [exp_nat_mul,NNReal.coe_pow]; rfl
  obtain ⟨u,hu,h₀,h⟩ := exists_ne_zero_mem_ideal_lt L₀ (frac hi) hv
  obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L₀)⁰ (I := I)).mp hu
  exact ⟨y,hy,fun e => h₀ (by rw [e,map_zero]),fun w => (h w).le⟩

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ell (σ : L₀ →+* ℂ) (x : 𝓞 L₀) := log ‖emb σ x‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ell_pos (σ : L₀ →+* ℂ) (hv : v₁ ≠ 0) : 0 < ‖emb σ v₁‖ :=
  norm_pos_iff.mpr (fun e => hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
    (e.trans (map_zero (emb σ)).symm)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ell_mul (σ : L₀ →+* ℂ) (hv : v₁ ≠ 0) (hw : w₁ ≠ 0) :
    ell σ (v₁*w₁) = ell σ v₁ + ell σ w₁ := by
  rw [ell, map_mul,norm_mul,log_mul (ell_pos σ hv).ne' (ell_pos σ hw).ne']
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ell_sum (hv : v₁ ≠ 0) : ∑ σ : L₀ →+* ℂ, ell σ v₁ = logN (principal v₁) := by
  rw [logN,integral_norm,log_prod (fun σ _ => (ell_pos σ hv).ne')]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem norm_log (x : L₀) (hx : x ≠ 0) :
    ∑ w : InfinitePlace L₀, (w.mult:ℝ)*log (w x) = log (↑|(Algebra.norm ℚ) x|:ℝ) := by
  rw [← InfinitePlace.prod_eq_abs_norm,log_prod (fun w _ =>
    pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne')]
  simp only [log_pow]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scale_weight (hi : I ≠ 0) (x : L₀) (hx : x ≠ 0)
    (hX : log (↑|(Algebra.norm ℚ) x|:ℝ) = X) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ σ : L₀ →+* ℂ,
      (2*ell σ y + log ‖σ x‖)*deg L₀ ≤ 2*logN I + delta L₀ + 4*deg L₀ + X := by
  let R := 2*logN I + delta L₀ + 4*deg L₀ + X
  let f (w : InfinitePlace L₀) := (R/deg L₀ - log (w x))/2
  have hd := deg_pos L₀
  have hsum : ∑ w : InfinitePlace L₀, (w.mult:ℝ) = deg L₀ := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq]; rfl
  have hs : logN I + delta L₀/2 + 2*deg L₀ ≤ ∑ w, (w.mult:ℝ)*f w := by
    simp only [f,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,
      ← Finset.sum_mul,hsum,norm_log x hx,hX,mul_div_cancel_left₀ _ hd.ne']
    dsimp [R]
    linarith
  obtain ⟨y,hy,h₀,h⟩ := small_point hi f hs
  refine ⟨y,hy,h₀,fun σ => ?_⟩
  have h₁ : ell σ y ≤ (R/deg L₀ - log ‖σ x‖)/2 :=
    (log_le_iff_le_exp (ell_pos σ h₀)).mpr (h (InfinitePlace.mk σ))
  exact (le_div_iff₀ hd).mp (by change _ ≤ R/deg L₀; linarith only [h₁])

end Descent
end Erdos89.Rotation

end
end


/- SpinningRepresentative -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem dim_base (h : Nonreal F) : deg (base F) * 2 = (F.degree:ℝ) := by
  have ht := Module.finrank_mul_finrank ℚ (base F) F.K
  rw [dim h] at ht
  unfold deg StableField.degree
  exact_mod_cast ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_principal (x : 𝓞 L₀) :
    log (↑|(Algebra.norm ℚ) (x:L₀)|:ℝ) = logN (principal x) := by
  rw [← Algebra.coe_norm_int,logN,Lattice.principal,Ideal.absNorm_span_singleton]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem norm_flip (z : 𝓞 F.K) :
    logN (principal (F.flip z)) = logN (principal z) := by
  have h : principal (F.flip z) = Ideal.map F.flip (principal z) := by
    simp only [Lattice.principal,Ideal.map_span,Set.image_singleton]
  rw [h,logN,map_size]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_principal_mul {x y : 𝓞 L₀} (hx : x ≠ 0) (hy : y ≠ 0) :
    logN (principal (x*y)) = logN (principal x) + logN (principal y) := by
  rw [← logN_mul (principal_ne.mpr hx) (principal_ne.mpr hy)]
  simp only [Lattice.principal,Ideal.span_singleton_mul_span_singleton]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem flip_ne (hz : v₀ ≠ 0) : F.flip v₀ ≠ 0 := F.flip.map_ne_zero_iff.mpr hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem up_fixed (y : Lower F) : F.flip (up F y) = up F y := by
  apply RingOfIntegers.ext
  change F.conjHom (up F y:F.K) = _
  rw [up_cast]
  exact (mem_base F _).mp (y:base F).property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem up_nz {y : Lower F} (hy : y ≠ 0) : up F y ≠ 0 :=
  fun e => hy (FaithfulSMul.algebraMap_injective _ _ (e.trans (map_zero (up F)).symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def drift (σ : F.K →+* ℂ) (z : 𝓞 F.K) :=
  (ell σ z + ell σ (F.flip z)) * F.degree / 2 - logN (principal z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drift_mul {x y : 𝓞 F.K} (hx : x ≠ 0) (hy : y ≠ 0) (σ : F.K →+* ℂ) :
    drift σ (x*y) = drift σ x + drift σ y := by
  unfold drift
  rw [ell_mul σ hx hy,map_mul,ell_mul σ (flip_ne hx) (flip_ne hy),log_principal_mul hx hy]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drift_sum (hz : v₀ ≠ 0) : ∑ σ, drift σ v₀ = 0 := by
  unfold drift
  rw [sum_sub_distrib,← sum_div, ← sum_mul,sum_add_distrib,ell_sum hz,
    ell_sum (flip_ne hz),norm_flip,sum_const,nsmul_eq_mul,card_univ,Embeddings.card,
    ← StableField.degree]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drift_nat (F : StableField) (hn : n ≠ 0) (σ : F.K →+* ℂ) :
    drift σ n = 0 := by
  have hh : (n:𝓞 F.K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [drift, map_natCast, ← ell_sum hh]
  simp only [ell,map_natCast,Complex.norm_natCast,sum_const,card_univ,Embeddings.card,
    nsmul_eq_mul, StableField.degree]
  ring

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem logN_above (h : Nonreal F) {A₀ : Ideal (Lower F)} (ha : A₀ ≠ 0) :
    logN (above A₀) = 2*logN A₀ := by
  rw [logN,above,up,map_norm h,Nat.cast_pow,log_pow]
  norm_num [logN]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem logN_up (h : Nonreal F) {y : Lower F} (hy : y ≠ 0) :
    logN (principal (up F y)) = 2*logN (principal y) := by
  rw [← logN_above h (principal_ne.mpr hy)]
  simp only [above,Lattice.principal,Ideal.map_span,Set.image_singleton]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem norm_base (h : Nonreal F) (z : 𝓞 F.K) :
    rise F (Algebra.norm (base F) (z:F.K)) = (z:F.K) * (F.flip z:F.K) := by
  let : Algebra.IsQuadraticExtension (base F) F.K := ⟨dim h⟩
  rw [rise,Algebra.norm_eq_prod_automorphisms,(autos h).1,prod_pair (autos h).2]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lowerEmb (σ : F.K →+* ℂ) := σ.comp (rise F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_rel (h : Nonreal F) (hz : v₀ ≠ 0) (σ : F.K →+* ℂ) :
    log ‖lowerEmb σ (Algebra.norm (base F) (v₀:F.K))‖ =
      ell σ v₀ + ell σ (F.flip v₀) := by
  rw [lowerEmb,RingHom.comp_apply, norm_base h,map_mul,norm_mul]
  exact log_mul (ell_pos σ hz).ne' (ell_pos σ (flip_ne hz)).ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_lift (σ : F.K →+* ℂ) (y : Lower F) :
    ell (lowerEmb σ) y = ell σ (up F y) := by
  change log ‖σ (rise F (y:base F))‖ = log ‖σ (up F y:F.K)‖
  rw [up_cast]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem choose_scale (h : Nonreal F) (hz : v₀ ≠ 0) {B₀ : Ideal (Lower F)} (hb : B₀ ≠ 0) :
    ∃ y : Lower F, y ≠ 0 ∧ ∃ A₀ : Ideal (Lower F), A₀ ≠ 0 ∧ principal y = B₀*A₀ ∧
      ∀ σ, drift σ v₀ + drift σ (up F y) + 2*logN A₀ ≤ delta (base F) + 2*F.degree := by
  have hn : (v₀:F.K) ≠ 0 := fun he => hz (RingOfIntegers.ext he)
  have hnn := (Algebra.norm_ne_zero_iff (R := base F)).mpr hn
  obtain ⟨y,hy,hy₀,hs⟩ := scale_weight hb _ hnn (X := logN (principal v₀))
    (by rw [Algebra.norm_norm, log_principal])
  obtain ⟨A₀,ha⟩ := Ideal.dvd_span_singleton.mpr hy
  change principal y = B₀*A₀ at ha
  have ha₀ := right_ne_zero_of_mul (ha ▸ principal_ne.mpr hy₀ : B₀*A₀ ≠ 0)
  refine ⟨y,hy₀,A₀,ha₀,ha,fun σ => ?_⟩
  specialize hs (lowerEmb σ)
  rw [log_lift,log_rel h hz] at hs
  unfold drift
  rw [up_fixed,logN_up h hy₀,ha, logN_mul hb ha₀, ← dim_base h]
  linarith only [hs]

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pad (J : Ideal (𝓞 L₀)) := Classical.choose (Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem J))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pad_mul (J : Ideal (𝓞 L₀)) : J * pad J = principal (Ideal.absNorm J:𝓞 L₀) :=
  (Classical.choose_spec (Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem J))).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pad_ne {J : Ideal (𝓞 L₀)} (hj : J ≠ 0) : pad J ≠ 0 :=
  right_ne_zero_of_mul (show J * pad J ≠ 0 by
    rw [pad_mul]; exact principal_ne.mpr (Nat.cast_ne_zero.mpr (norm_nonzero hj)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Spins (z : 𝓞 F.K) (u : ℂ) : Prop := F.evalC z = u * F.evalC (F.flip z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Spins.adjust {w : 𝓞 F.K} {y : Lower F} (h : Spins v₀ u) (hn : n ≠ 0)
    (hw : (n:𝓞 F.K)*w = v₀*up F y*m) : Spins w u := by
  unfold Spins at *
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℂ) ≠ 0)
  rw [← map_natCast F.evalC, ← map_mul,hw,mul_left_comm,← map_mul,← map_natCast F.flip n,
    ← map_mul F.flip,hw,map_mul F.flip,map_mul F.flip,up_fixed,map_natCast]
  simp only [map_mul,h,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lower_principal {A₀ : Ideal (Lower F)} :
    above A₀ * above (pad A₀) = principal (Ideal.absNorm A₀:𝓞 F.K) := by
  rw [above,above,← Ideal.map_mul,pad_mul,Lattice.principal,Ideal.map_span,
    Set.image_singleton,map_natCast]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem adjust_equation {y : Lower F} {A₀ : Ideal (Lower F)} {J M₀ : Ideal (𝓞 F.K)}
    (hJ : overlap v₀ * J = above (below (overlap v₀)))
    (hy : principal y = pad (below (overlap v₀))*A₀)
    (hv : principal v₀ = overlap v₀*M₀) :
    principal (v₀ * up F y * (Ideal.absNorm J:𝓞 F.K)) =
      principal (Ideal.absNorm (below (overlap v₀)):𝓞 F.K) * (M₀ * above A₀ * pad J) := by
  have hu : principal (up F y) = above (principal y) := by
    simp only [above,Lattice.principal,Ideal.map_span,Set.image_singleton]
  have hp (x y : 𝓞 F.K) : principal (x*y) = principal x * principal y :=
    (Ideal.span_singleton_mul_span_singleton _ _).symm
  rw [hp,hp,hv,hu,hy,← pad_mul,← lower_principal,← hJ]
  rw [above,Ideal.map_mul]
  unfold above
  ac_rfl

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem extract {v : 𝓞 L₀} {I : Ideal (𝓞 L₀)} (hn : n ≠ 0) (hv : v ≠ 0)
    (he : principal v = principal (n:𝓞 L₀)*I) :
    ∃ w : 𝓞 L₀, w ≠ 0 ∧ (n:𝓞 L₀) * w = v ∧ principal w = I := by
  have h : (n:𝓞 L₀) ∣ v := Ideal.mem_span_singleton.mp (Ideal.dvd_span_singleton.mp ⟨I,he⟩)
  obtain ⟨w,rfl⟩ := h
  refine ⟨w,right_ne_zero_of_mul hv,rfl,?_⟩
  apply mul_left_cancel₀ (principal_ne.mpr (Nat.cast_ne_zero.mpr hn) : principal (n:𝓞 L₀) ≠ 0)
  rw [← he,Lattice.principal,Lattice.principal,Ideal.span_singleton_mul_span_singleton]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def loss (F : StableField) := delta (base F) + 2*F.degree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem loss_bounds (h : Nonreal F) :
    0 ≤ loss F ∧ loss F ≤ delta F.K/2 + 2*F.degree := by
  have he : delta F.K = logN (exceptional F) + 2*delta (base F) := by
    apply exp_injective
    rw [exp_delta, exp_add,exp_logN (exceptional_ne F),two_mul,exp_add,exp_delta,← sq]
    have ht := congrArg (Nat.cast (R := ℝ)) (disc h)
    simpa [exceptional] using ht
  unfold loss
  exact ⟨add_nonneg (PrimeMass.discr_log_nonneg _) (by positivity),
    by linarith only [he,logN_nonneg (exceptional_ne F)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem down (h : Nonreal F) (hz : v₀ ≠ 0) (hs : Spins v₀ u)
    (hm : principal v₀ = overlap v₀ * I₀) :
    ∃ (J : Ideal (𝓞 F.K)) (A₀ : Ideal (Lower F)) (w : 𝓞 F.K),
      J ∣ exceptional F ∧ A₀ ≠ 0 ∧ w ≠ 0 ∧ Spins w u ∧
      principal w = I₀ * above A₀ * pad J ∧
      ∀ σ, drift σ w + 2*logN A₀ ≤ loss F := by
  obtain ⟨J,hJ,he⟩ := factor_overlap h hz
  have hn := norm_nonzero (below_ne (overlap_ne hz))
  have hn' : (Ideal.absNorm (below (overlap v₀)):𝓞 F.K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ht := norm_nonzero (ne_zero_of_dvd_ne_zero (exceptional_ne F) hJ)
  have ht' : (Ideal.absNorm J:𝓞 F.K) ≠ 0 := Nat.cast_ne_zero.mpr ht
  obtain ⟨y,hy,A₀,ha,hy',hb⟩ := choose_scale h hz (pad_ne (below_ne (overlap_ne hz)))
  have huv := mul_ne_zero hz (up_nz hy)
  obtain ⟨w,hw,hw',hwI⟩ := extract hn (mul_ne_zero huv ht') (adjust_equation he hy' hm)
  refine ⟨J,A₀,w,hJ,ha,hw,hs.adjust hn hw',hwI,fun σ => ?_⟩
  have hp := congrArg (drift σ) hw'
  rw [drift_mul hn' hw, drift_nat _ hn, drift_mul huv ht',drift_mul hz (up_nz hy),
    drift_nat _ ht,zero_add,add_zero] at hp
  rw [hp]
  exact hb σ

end Descent
end Erdos89.Rotation

end
end


/- ScaledDifference -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def generated (S₀ : Finset M₀) := Submodule.span ℤ (S₀ : Set M₀)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def toGenerated (S₀ : Finset M₀) (x : S₀) : generated S₀ :=
  ⟨x.val,Submodule.subset_span x.property⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spans (S₀ : Finset M₀) :
    Submodule.span ℤ (Set.range (toGenerated S₀)) = ⊤ := by
  apply Submodule.map_injective_of_injective (generated S₀).subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span,← Set.range_comp]
  change Submodule.span ℤ (Set.range (Subtype.val : S₀ → M₀)) = _
  rw [Subtype.range_val]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exists_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → S₀, b₀.det (fun i => (v i).val) ≠ 0 := by
  by_contra! h
  let N := generated S₀
  have he : Module.finrank ℤ N = Fintype.card ι := hg.trans (Module.finrank_eq_card_basis b₀)
  let bN := (Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
  let c := b₀.det.toMultilinearMap.compLinearMap (M₁ := fun _ => N) (fun _ => N.subtype)
  have hz : c = 0 := MultilinearMap.ext_of_span_eq_top
    (γ := fun _ : ι => S₀) (g := fun {_} => toGenerated S₀) (fun _ => spans S₀) h
  have hf := congrArg (fun f : MultilinearMap (RingHom.id ℤ) (fun _ : ι => N) ℤ => f bN) hz
  change b₀.det (Subtype.val ∘ bN) = 0 at hf
  let := N.finiteQuotientOfFreeOfRankEq hg
  have hn : 0 < Nat.card (M₀ ⧸ N) := Nat.card_pos
  rw [← Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
  exact (lt_irrefl _ hn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem max_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧ b₀.det v ≠ 0 ∧
      ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v i x)| ≤ |b₀.det v| := by
  obtain ⟨v,hv⟩ := exists_tuple b₀ hg
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset (ι → S₀))
    (fun v => |b₀.det (fun i => (v i).val)|) ⟨v,mem_univ _⟩
  refine ⟨fun i => (w i).val,fun i => (w i).property,abs_pos.mp ?_,fun i x hx => ?_⟩
  · exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
  have he : Function.update (fun i => (w i).val) i x =
      fun j => (Function.update w i ⟨x,hx⟩ j).val := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [he]
  exact hw _ (mem_univ _)

end Packing

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coord (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) (a : ι → ℤ) (i : ι) :
    b₀.det (Function.update v i (∑ j, a j • v j)) = a i * b₀.det v := by
  rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
    AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
  intro j _ h
  rw [AlternatingMap.map_update_smul,
    b₀.det.map_eq_zero_of_eq _ (i := j) (j := i) (by simp [h]) h,smul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem independent (hb : b₀.det v₀ ≠ 0) : LinearIndependent ℤ v₀ := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  have he := coord b₀ v₀ a i
  rw [ha,AlternatingMap.map_update_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def triple (v : ι → M₀) (i : ι) := (3:ℤ) • v i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem triple_det (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) :
    b₀.det (triple v) = 3^Fintype.card ι * b₀.det v := by
  unfold triple
  rw [AlternatingMap.map_smul_univ _ (fun _ => (3:ℤ)),
    prod_const,card_univ,smul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem separated (hb : b₀.det v₀ ≠ 0)
    (h : ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v₀ i x)| ≤ |b₀.det v₀|)
    (hx : x₀ ∈ S₀) (hy : y₀ ∈ S₀)
    (hd : x₀-y₀ ∈ Submodule.span ℤ (Set.range (triple v₀))) :
    x₀ = y₀ := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
  simp only [triple,smul_smul] at hc
  have hz (i : ι) : c i = 0 := by
    have he := coord b₀ v₀ (fun j => c j*3) i
    rw [hc,AlternatingMap.map_update_sub] at he
    have hu := (abs_sub _ _).trans (add_le_add (h i x₀ hx) (h i y₀ hy))
    rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 3)] at hu
    by_contra hn
    nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
  apply sub_eq_zero.mp
  simpa [hz] using hc.symm

end Packing

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_rel {N : Submodule ℤ M₀} (hl : N ≤ A₀) (hn : N.toAddSubgroup.index ≠ 0)
    (ha : ∀ x ∈ S₀, x ∈ A₀) (he : ∀ x ∈ S₀, ∀ y ∈ S₀, x-y ∈ N → x = y) :
    S₀.card * A₀.toAddSubgroup.index ≤ N.toAddSubgroup.index := by
  let K := A₀.toAddSubgroup
  let H := N.toAddSubgroup
  have eq := AddSubgroup.relIndex_mul_index (show H ≤ K from hl)
  have ht : H.relIndex K ≠ 0 := left_ne_zero_of_mul (eq.symm ▸ hn : H.relIndex K * K.index ≠ 0)
  let := Nat.finite_of_card_ne_zero (α := K ⧸ H.addSubgroupOf K) ht
  let f (x : S₀) : K := ⟨x.val,ha _ x.property⟩
  have hi : Function.Injective (fun x : S₀ => (↑(f x) : K ⧸ H.addSubgroupOf K)) := by
    intro x y hh
    exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
  have hu : S₀.card ≤ H.relIndex K := by
    have H₁ := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at H₁
    exact H₁
  exact (Nat.mul_le_mul_right _ hu).trans_eq eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem index_value (h : b₀.det v₀ ≠ 0) :
    (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index = (b₀.det v₀).natAbs := by
  have he := Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (independent h))
  have hh : Subtype.val ∘ (Module.Basis.span (independent h)) = v₀ := by
    funext i
    rw [Function.comp_apply,Module.Basis.span_apply]
  rw [hh] at he
  exact he.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pack_full (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧
      S₀.card * A₀.toAddSubgroup.index ≤ 3^Fintype.card ι * (b₀.det v).natAbs := by
  obtain ⟨v,hv,hb,h⟩ := max_tuple b₀ hg
  have : b₀.det (triple v) ≠ 0 := by rw [triple_det]; exact mul_ne_zero (by positivity) hb
  have hn : Submodule.span ℤ (Set.range (triple v)) ≤ A₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact A₀.smul_mem _ (ha _ (hv i))
  have hi := index_value this
  have he := count_rel hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
    (fun _ hx _ hy => separated hb h hx hy)
  rw [hi,triple_det,Int.natAbs_mul,Int.natAbs_pow] at he
  exact ⟨v,hv,he⟩

end Packing

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Packing
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pack_thin (hm : 1 ≤ m) (hg : Module.finrank ℤ (generated S₀) < Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀)
    (he : ∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z ∈ A₀, x-y = m • z → x = y) :
    S₀.card ≤ m^(Module.finrank ℤ M₀-1) := by
  let H := generated S₀
  have hl : H ≤ A₀ := Submodule.span_le.mpr (fun x hx => ha _ hx)
  let K : AddSubgroup H := (nsmulAddMonoidHom m).range
  have hk : K.index = m ^ Module.finrank ℤ H := AddSubgroup.index_range_nsmul _ _
  have hn : K.index ≠ 0 := hk.symm ▸ pow_ne_zero _ (Nat.ne_of_gt hm)
  let := Nat.finite_of_card_ne_zero (α := H ⧸ K) hn
  have hi : Function.Injective (fun x : S₀ => (↑(toGenerated S₀ x) : H ⧸ K)) := by
    intro x y h
    obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    apply Subtype.ext
    apply he _ x.property _ y.property z.val (hl z.property)
    exact congrArg Subtype.val hz.symm
  have he' := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at he'
  exact (show S₀.card ≤ K.index from he').trans (hk.le.trans
    (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))

end Packing

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Id (K : Type) [Field K] := K →+* ℂ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def fullBasis (K : Type) [Field K] [NumberField K] :
    Module.Basis (Id K) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K),
      RingOfIntegers.rank,Embeddings.card]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cols (v : Id L₀ → 𝓞 L₀) : Matrix (Id L₀) (Id L₀) ℂ :=
  Matrix.of fun i σ => emb σ (v i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem discr_cast (v : ι → 𝓞 L₀) :
    (Algebra.discr ℤ v:ℚ) = Algebra.discr ℚ (fun i => (v i:L₀)) := by
  have he : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ (fun i => (v i:L₀)) := by
    ext i j
    change (Algebra.trace ℤ (𝓞 L₀) (v i * v j):ℚ) = _
    have ht (x : 𝓞 L₀) : (Algebra.trace ℤ (𝓞 L₀) x:ℚ) = Algebra.trace ℚ L₀ (x:L₀) :=
      (Algebra.trace_localization (Rₘ := ℚ) (Sₘ := L₀) ℤ ℤ⁰ x).symm
    rw [ht,Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rfl
  rw [Algebra.discr,Algebra.discr,← he,← RingHom.map_det]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem det_eq (v : Id L₀ → 𝓞 L₀) :
    ‖(cols v).det‖ = ((fullBasis L₀).det v).natAbs * exp (delta L₀/2) := by
  have ht := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun i => (v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
  have hc := Algebra.discr_of_matrix_vecMul (fullBasis L₀) ((fullBasis L₀).toMatrix v)
  rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,← Module.Basis.det_apply] at hc
  rw [← discr_cast,hc] at ht
  have hh : (cols v).det^2 = (((fullBasis L₀).det v:ℂ)^2 * (NumberField.discr L₀:ℂ)) := by
    simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
    exact ht.symm
  rw [← sq_eq_sq₀ (by positivity) (by positivity), ← norm_pow,hh,
    norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
    mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le,exp_delta]
  simp

end Packing

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Packing
variable {S₀ : Finset (𝓞 L₀)} {I : Ideal (𝓞 L₀)} {f : Id L₀ → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem det_bound {v : Id L₀ → 𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
    ‖(cols v).det‖ ≤ exp (deg L₀^2 + ∑ σ, f σ) := by
  rw [Matrix.det_apply',exp_add,exp_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Id L₀), ∏ σ, exp (f σ) := by
      refine sum_le_sum fun σ _ => ?_
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Embeddings.card]
      gcongr
      refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
      rw [Nat.cast_pow]
      have hp : deg L₀ ≤ exp (deg L₀) := by linarith [add_one_le_exp (deg L₀)]
      exact (pow_le_pow_left₀ (deg_pos L₀).le hp _).trans_eq (by rw [← exp_nat_mul,sq]; rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Contained (I : Ideal (𝓞 L₀)) (S₀ : Finset (𝓞 L₀)) (f : Id L₀ → ℝ) :=
  ∀ x ∈ S₀, x ∈ I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem box_full (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (h : Module.finrank ℤ (generated S₀) = Module.finrank ℤ (𝓞 L₀)) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  obtain ⟨v,hv,hc⟩ := pack_full (fullBasis L₀) h (A₀ := I.restrictScalars ℤ)
    (fun x hx => (hs _ hx).1)
  rw [Embeddings.card] at hc
  have hp : (S₀.card:ℝ) * Ideal.absNorm I ≤
      3^Module.finrank ℚ L₀ * ((fullBasis L₀).det v).natAbs := by
    rw [Ideal.absNorm_eq_natCard]
    exact_mod_cast hc
  have hb := det_bound (v := v) (fun i σ => (hs _ (hv i)).2 σ)
  have h3 : (3:ℝ)^Module.finrank ℚ L₀ ≤ exp (2*deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ exp 2 by
      linarith [add_one_le_exp 2]) _).trans_eq ?_
    rw [← exp_nat_mul,mul_comm]; rfl
  apply le_of_mul_le_mul_right _ (exp_pos (logN I))
  apply le_of_mul_le_mul_right _ (exp_pos (delta L₀/2))
  calc
    _ ≤ 3^Module.finrank ℚ L₀ * ‖(cols v).det‖ := by
      rw [det_eq,← mul_assoc,exp_logN hi]
      exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ ≤ exp (2*deg L₀) * exp (deg L₀^2 + ∑ σ, f σ) :=
      mul_le_mul h3 hb (norm_nonneg _) (exp_pos _).le
    _ ≤ _ := by simp only [← exp_add,exp_le_exp]; linarith

end Packing

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Packing
variable {S₀ : Finset (𝓞 L₀)} {I : Ideal (𝓞 L₀)} {f : Id L₀ → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem norm_ideal {v : 𝓞 L₀} (hv : v ≠ 0) (hi : v ∈ I) :
    (Ideal.absNorm I:ℝ) ≤ ∏ σ : Id L₀, ‖emb σ v‖ := by
  rw [← integral_norm]
  apply Nat.cast_le.mpr
  exact Nat.le_of_dvd (Rotation.norm_pos hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scaled_diff (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hm : 3*exp (X/deg L₀) ≤ m) (x : 𝓞 L₀) (h₁ : x ∈ S₀) (y : 𝓞 L₀) (h₂ : y ∈ S₀)
    (z : 𝓞 L₀) (hz : z ∈ I) (he : x-y = m • z) : x = y := by
  by_contra hne
  have hz' : z ≠ 0 := by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using he))
  have hu (σ : Id L₀) : exp (X/deg L₀) * ‖emb σ z‖ < exp (f σ) := by
    have ht := (norm_sub_le (emb σ x) (emb σ y)).trans
      (add_le_add ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
    rw [← map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hm (norm_nonneg (emb σ z)),exp_pos (f σ)]
  have ht := prod_lt_prod_of_nonempty₀ (s := univ)
    (fun σ _ => mul_pos (exp_pos (X/deg L₀)) (ell_pos σ hz')) (fun σ _ => hu σ) univ_nonempty
  rw [prod_mul_distrib, prod_const,card_univ,Embeddings.card,← exp_nat_mul,← exp_sum,
    show (Module.finrank ℚ L₀:ℝ) = deg L₀ from rfl,mul_div_cancel₀ _ (deg_pos L₀).ne'] at ht
  have hh := ht.trans_le (exp_le_exp.mpr hx)
  rw [exp_add,exp_logN hi,mul_comm _ (exp X)] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left (norm_ideal hz' hz) (exp_pos _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem box_bound (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hl : deg L₀*delta L₀/2 ≤ X) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  rcases (generated S₀).finrank_le.eq_or_lt with hh|hh
  · exact box_full hi hs hx hh
  have hd := deg_pos L₀
  have hd' : 1 ≤ Module.finrank ℚ L₀ := Module.finrank_pos
  have hx' : delta L₀/2 ≤ X/deg L₀ := (le_div_iff₀ hd).mpr (by linarith)
  have he := one_le_exp (le_trans (div_nonneg (PrimeMass.discr_log_nonneg L₀) (by norm_num)) hx')
  let m := ⌈3*exp (X/deg L₀)⌉₊
  have hm : 3*exp (X/deg L₀) ≤ m := Nat.le_ceil _
  have hm' : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hk : (m:ℝ) ≤ exp (2+X/deg L₀) := by
    have hu : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]; nlinarith [add_one_le_exp 1]
    rw [exp_add]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*exp (X/deg L₀))).le.trans
      (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (X/deg L₀)).le])
  have hb := pack_thin hm' hh (A₀ := I.restrictScalars ℤ) (fun x hx => (hs _ hx).1)
    (scaled_diff hi hs hx hm)
  rw [RingOfIntegers.rank] at hb
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
  rw [← exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
  change (deg L₀-1)*(2+X/deg L₀) ≤ _
  linarith only [mul_div_cancel₀ X hd.ne',hx',sq_nonneg (deg L₀)]

end Packing

end Descent
end Erdos89.Rotation

end
end
