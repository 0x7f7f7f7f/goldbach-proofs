import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M032
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.SectionSpaces in the Goldbach archive (Apache-2.0).

section MoveLength

/-!
Colengths of ideals in the affine chart. The one inequality needed for
specialization follows from a two-generator lemma in a Dedekind domain.
-/

open Module
noncomputable section
namespace CuspMove

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]

theorem quotient_surj {I J : Ideal A} (h : I ≤ J) :
    Function.Surjective (Ideal.Quotient.factorₐ k h).toLinearMap := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I x,rfl⟩

theorem colength_mono {I J : Ideal A} [FiniteDimensional k (A ⧸ I)] (h : I ≤ J) :
    finrank k (A ⧸ J) ≤ finrank k (A ⧸ I) :=
  LinearMap.finrank_le_finrank_of_surjective (quotient_surj k h)

theorem eq_of_colength {I J : Ideal A} [FiniteDimensional k (A ⧸ I)]
    [FiniteDimensional k (A ⧸ J)] (h : I ≤ J)
    (hle : finrank k (A ⧸ I) ≤ finrank k (A ⧸ J)) : I = J := by
  let f := (Ideal.Quotient.factorₐ k h).toLinearMap
  have hf : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm hle (colength_mono k h))).mpr (quotient_surj k h)
  refine h.antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (hf ?_))
  rw [map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hx

theorem colength_mul_le [IsDedekindDomain A] (I J : Ideal A) (hne : I * J ≠ 0)
    [FiniteDimensional k (A ⧸ I)] [FiniteDimensional k (A ⧸ J)]
    [FiniteDimensional k (A ⧸ (I*J))] :
    finrank k (A ⧸ (I*J)) ≤ finrank k (A ⧸ I) + finrank k (A ⧸ J) := by
  have hi : I * J ≤ I := Ideal.mul_le_left
  obtain ⟨a,ha⟩ := IsDedekindDomain.exists_sup_span_eq hi hne
  have hai : a ∈ I := ha ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  let f := (Ideal.Quotient.factorₐ k hi).toLinearMap
  let g := (Ideal.Quotient.mkₐ k (I*J)).toLinearMap.comp (Algebra.lmul k A a)
  have hg : J.restrictScalars k ≤ LinearMap.ker g := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hai hx)
  let v : (A ⧸ J) →ₗ[k] A ⧸ (I*J) := (J.restrictScalars k).liftQ g hg
  have hk : LinearMap.ker f ≤ LinearMap.range v := by
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hy)
    rw [←ha] at hx
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hc
    refine ⟨Ideal.Quotient.mk J z,?_⟩
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,zero_add]
    rfl
  have hker := (Submodule.finrank_mono hk).trans (LinearMap.finrank_range_le v)
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (quotient_surj k hi),finrank_top] at he
  omega

end CuspMove

end
end MoveLength

section MoveFiltration

/-!
Finite pole filtrations on one-point affine coordinate rings. Above the
conductor each degree occurs. Division by a function with leading term of
degree r gives representatives in degree at most c+r for every residue.
-/

open Module
noncomputable section
namespace CuspMove

structure Filtration (k A : Type*) [Field k] [CommRing A] [Algebra k A] (c : ℕ) where
  V : ℕ → Submodule k A
  d : A → ℕ
  mem : ∀ {x : A} {n : ℕ}, x ∈ V n ↔ d x ≤ n
  finite : ∀ n, FiniteDimensional k (V n)
  mult : ∀ {x y : A}, x ≠ 0 → y ≠ 0 → d (x*y) = d x + d y
  growth : ∀ n, c ≤ n → finrank k (V (n+1)) = finrank k (V n) + 1
  positive : 0 < finrank k (V c)

namespace Filtration

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {c : ℕ}
    (D : Filtration k A c)

theorem mono : Monotone D.V := fun _ _ h _ hx => D.mem.mpr ((D.mem.mp hx).trans h)

theorem grow {m n : ℕ} (hm : c ≤ m) (hn : m ≤ n) :
    finrank k (D.V n) + m = finrank k (D.V m) + n := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [D.growth n (hm.trans h)]
    omega

theorem exists_degree {n : ℕ} (h : c < n) : ∃ x : A, x ≠ 0 ∧ D.d x = n := by
  obtain _|n := n
  · omega
  have ht : D.V (n+1) ≠ D.V n := by
    intro e
    have he := D.growth n (by omega)
    rw [e] at he
    omega
  obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne
    (D.mono (Nat.le_succ n)) (Ne.symm ht))
  exact ⟨x,fun e => hx' (e.symm ▸ (D.V n).zero_mem),
    (D.mem.mp hx).antisymm (Nat.succ_le_of_lt (lt_of_not_ge (mt D.mem.mpr hx')))⟩

theorem representative {I : Ideal A} {m : ℕ} {u : A} (hu : u ∈ I) (h0 : u ≠ 0)
    (hm : c + D.d u ≤ m) : D.V m ⊔ I.restrictScalars k = ⊤ := by
  let U := D.V m ⊔ I.restrictScalars k
  have upper (n : ℕ) : D.V n ≤ U := by
    induction n with
    | zero => exact (D.mono (Nat.zero_le m)).trans le_sup_left
    | succ n ih =>
      by_cases hn : n+1 ≤ m
      · exact (D.mono hn).trans le_sup_left
      obtain ⟨z,hz,hd⟩ := D.exists_degree (n := n+1-D.d u) (by omega)
      have he : D.d (u*z) = n+1 := by rw [D.mult h0 hz,hd];omega
      have hx : u*z ∈ D.V (n+1) ⊓ U :=
        ⟨D.mem.mpr he.le,Submodule.mem_sup_right (I.mul_mem_right z hu)⟩
      have ht : D.V n < D.V (n+1) ⊓ U :=
        lt_of_le_not_ge (le_inf (D.mono (Nat.le_succ n)) ih) (fun h => by
          have := D.mem.mp (h hx)
          omega)
      haveI := D.finite (n+1)
      have hfin : FiniteDimensional k (D.V (n+1) ⊓ U : Submodule k A) :=
        Submodule.finiteDimensional_of_le (show D.V (n+1) ⊓ U ≤ D.V (n+1) from inf_le_left)
      have hr := Submodule.finrank_lt_finrank_of_lt ht
      have heq : D.V (n+1) ⊓ U = D.V (n+1) :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [D.growth n (by omega)];omega)
      exact inf_eq_left.mp heq
  apply top_unique
  intro x _
  exact upper (D.d x) (D.mem.mpr le_rfl)

def projection (I : Ideal A) (m : ℕ) : D.V m →ₗ[k] A ⧸ I :=
  (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (D.V m)

theorem projection_surj {I : Ideal A} {m : ℕ} {u : A} (hu : u ∈ I) (h0 : u ≠ 0)
    (hm : c + D.d u ≤ m) : Function.Surjective (D.projection I m) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ D.V m ⊔ I.restrictScalars k := by rw [D.representative hu h0 hm];trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨⟨a,ha⟩,?_⟩
  rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (show b ∈ I from hb),add_zero]
  rfl

include D in
theorem finite_quotient (I : Ideal A) (hi : I ≠ ⊥) : FiniteDimensional k (A ⧸ I) := by
  obtain ⟨u,hu,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  haveI := D.finite (c+D.d u)
  exact Module.Finite.of_surjective _ (D.projection_surj hu h0 le_rfl)

end Filtration
end CuspMove

end
end MoveFiltration

section MoveTensor

/-! Base change detected by all linear functionals on the coefficient field. -/

open Module TensorProduct LaurentSeries PrincipalPart
open scoped TensorProduct Classical
noncomputable section
namespace CuspMove

variable {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra ℚ A]

def contract (g : k →ₗ[ℚ] ℚ) : k ⊗[ℚ] A →ₗ[ℚ] A :=
  (TensorProduct.lid ℚ A).toLinearMap.comp (g.rTensor A)

theorem contract_tmul (g : k →ₗ[ℚ] ℚ) (b : k) (x : A) :
    contract g (b ⊗ₜ[ℚ] x) = g b • x := by simp [contract]

theorem mem_extend {U : Submodule ℚ A} {z : k ⊗[ℚ] A} :
    z ∈ U.baseChange k ↔ ∀ g : k →ₗ[ℚ] ℚ, contract g z ∈ U := by
  constructor
  · intro hz g
    obtain ⟨t,ht⟩ := Submodule.toBaseChange_surjective' k U hz
    rw [←ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      rw [Submodule.coe_toBaseChange_tmul,contract_tmul]
      exact U.smul_mem (g b) x.property
    | add x y ih jh => rw [map_add,Submodule.coe_add,map_add];exact U.add_mem ih jh
  · intro h
    let b := Module.Free.chooseBasis ℚ k
    let u := TensorProduct.equivFinsuppOfBasisLeft (N := A) b z
    have he : u.sum (fun i a => b i ⊗ₜ[ℚ] a) = z := by
      rw [←TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
      exact LinearEquiv.symm_apply_apply _ _
    rw [←he,Finsupp.sum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.tmul_mem_baseChange_of_mem
    unfold u
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
    exact h (b.coord i)

theorem contract_zero {z : k ⊗[ℚ] A} (h : ∀ g : k →ₗ[ℚ] ℚ, contract g z = 0) : z = 0 := by
  have hz : z ∈ (⊥ : Submodule ℚ A).baseChange k := mem_extend.mpr h
  simpa using hz

variable (e : A →ₐ[ℚ] ℚ⸨X⸩)

local instance ratTower (K : Type) [Field K] [CharZero K] :
    @IsScalarTower ℚ K K⸨X⸩ _ Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

def extension (k : Type) [Field k] [CharZero k] : k ⊗[ℚ] A →ₐ[k] k⸨X⸩ :=
  Algebra.TensorProduct.lift (Algebra.ofId k k⸨X⸩)
    ((LaurentSeries.mapRingHom (algebraMap ℚ k)).comp e.toRingHom).toRatAlgHom
    (fun _ _ => Commute.all _ _)

theorem extension_tmul (b : k) (x : A) :
    extension e k (b ⊗ₜ[ℚ] x) = b • (LaurentSeries.mapRingHom (algebraMap ℚ k) (e x)) := by
  rw [extension,Algebra.TensorProduct.lift_tmul,LaurentSeries.smul_eq_algebraMap_mul]
  rfl

theorem coeff_contract (g : k →ₗ[ℚ] ℚ) (z : k ⊗[ℚ] A) (n : ℤ) :
    (e (contract g z)).coeff n = g ((extension e k z).coeff n) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    rw [contract_tmul,Algebra.smul_def,map_mul,e.commutes,LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,extension_tmul,
      HahnSeries.coeff_smul,coeff_mapRingHom]
    have hc (q : ℚ) : b • algebraMap ℚ k q = q • b := by
      rw [smul_eq_mul,Algebra.smul_def,mul_comm]
    rw [hc,map_smul,smul_eq_mul,mul_comm]
  | add x y ih jh =>
    rw [map_add,map_add,HahnSeries.coeff_add,map_add,HahnSeries.coeff_add,map_add,ih,jh]

theorem extension_injective (he : Function.Injective e) :
    Function.Injective (extension e k) := by
  intro z w h
  apply sub_eq_zero.mp
  apply contract_zero
  intro g
  apply he
  ext n
  rw [coeff_contract,map_sub,h,sub_self,map_zero,HahnSeries.coeff_zero,map_zero,HahnSeries.coeff_zero]

theorem extended_degree (U : Submodule ℚ A) :
    finrank k (U.baseChange k) = finrank ℚ U := by
  rw [←(Submodule.toBaseChange.toLinearEquiv k U).finrank_eq,Module.finrank_baseChange]

end CuspMove

end
end MoveTensor
