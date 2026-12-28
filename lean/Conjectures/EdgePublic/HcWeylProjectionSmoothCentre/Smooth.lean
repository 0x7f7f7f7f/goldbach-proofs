import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Weyl

-- Adapted from allezgavin’s HcCentralExtensionsByPermutationTori.Formal and Gen.

private theorem units_surj {B : Type} [CommRing B] (J : Ideal B) (hJ : J ^ 2 = ⊥) :
    Function.Surjective (Units.map (Ideal.Quotient.mk J).toMonoidHom) := by
  intro u
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ J)
  have hu : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff (I := J) ⟨2, hJ⟩).mp
    (hb.symm ▸ u.isUnit)
  exact ⟨hu.unit, Units.ext hb⟩

private theorem rootU (F B : Type) [Field F] [CommRing B] [Algebra F B]
    (J : Ideal B) (hJ : J ^ 2 = ⊥) (d : ℤ) (hd : (d : F) ≠ 0) :
    let q := (Units.map (Ideal.Quotient.mk J).toMonoidHom).toAdditive.toIntLinearMap
    ∀ u, q u = 0 → ∃ b, q b = 0 ∧ d • b = u := by
  intro q u hu
  have hz (x y : J) : (x : B) * (y : B) = 0 := by
    have h := Ideal.mul_mem_mul x.property y.property
    rw [← sq, hJ] at h
    exact h
  let e : J →+ Additive Bˣ := AddMonoidHom.mk' (fun x =>
    Additive.ofMul (⟨1 + (x : B), 1 - (x : B), by
      linear_combination -hz x x, by
      rw [mul_comm]; linear_combination -hz x x⟩ : Bˣ)) (by
        intro x y
        apply Additive.toMul.injective
        apply Units.ext
        change 1 + ((x : B) + (y : B)) = (1 + (x : B)) * (1 + (y : B))
        linear_combination -hz x y)
  have he (x : J) : q (e x) = 0 := by
    apply Additive.toMul.injective
    apply Units.ext
    change Ideal.Quotient.mk J (1 + (x : B)) = 1
    rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr x.property, add_zero]
  have hm : (u.toMul : B) - 1 ∈ J := by
    apply Ideal.Quotient.eq.mp
    rw [map_one]
    exact congrArg (fun y : Additive (B ⧸ J)ˣ => (y.toMul : B ⧸ J)) hu
  let x : J := ⟨_, hm⟩
  refine ⟨e ((d : F)⁻¹ • x), he _, ?_⟩
  rw [← map_zsmul, ← Int.cast_smul_eq_zsmul F, smul_inv_smul₀ hd]
  apply Additive.toMul.injective
  apply Units.ext
  change 1 + ((u.toMul : B) - 1) = (u.toMul : B)
  abel

private theorem liftLinear {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (q : M →ₗ[ℤ] N) (hq : Function.Surjective q)
    (t r : ℕ) (a v : Fin r → Fin t → ℤ)
    (g : ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range a)) →ₗ[ℤ] N) :
    let C : Matrix (Fin r) (Fin r) ℤ := fun i j => ∑ k, a i k * v j k
    (∀ u, q u = 0 → ∃ b, q b = 0 ∧ C.det • b = u) →
    ∃ l : ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range a)) →ₗ[ℤ] M, q.comp l = g := by
  intro C hr
  let S := Submodule.span ℤ (Set.range a)
  obtain ⟨l, hl⟩ := Module.projective_lifting_property q (g.comp S.mkQ) hq
  have h (i : Fin r) : q (l (a i)) = 0 := by
    have hi : S.mkQ (a i) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      (Submodule.subset_span (Set.mem_range_self i))
    change (q.comp l) (a i) = 0
    rw [hl, LinearMap.comp_apply, hi, map_zero]
  choose b hb hd using fun i => hr _ (h i)
  let y (j : Fin r) := ∑ m, C.adjugate j m • b m
  let p : (Fin t → ℤ) →ₗ[ℤ] M := (AddMonoidHom.mk'
    (fun x : Fin t → ℤ => ∑ j, (∑ k, x k * v j k) • y j) (by
      intro x z
      simp only [Pi.add_apply, add_mul, sum_add_distrib, add_smul])).toIntLinearMap
  have hp (i : Fin r) : p (a i) = l (a i) := by
    change ∑ j, C i j • (∑ m, C.adjugate j m • b m) = l (a i)
    simp only [smul_sum, ← mul_smul]
    rw [sum_comm]
    simp only [← sum_smul, ← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.smul_apply,
      Matrix.one_apply]
    simp [ite_smul, hd]
  have hk : S ≤ (l - p).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, hp, sub_self]
  refine ⟨S.liftQ (l - p) hk, ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := S.mkQ_surjective z
  have hpx : q (p x) = 0 := by
    change q (∑ j, (∑ k, x k * v j k) • (∑ m, C.adjugate j m • b m)) = 0
    simp [map_sum, hb]
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.sub_apply, map_sub, hpx, sub_zero]
  exact DFunLike.congr_fun hl x

theorem smooth (F : Type) [Field F] (t r : ℕ) (a v : Fin r → Fin t → ℤ) :
    let C : Matrix (Fin r) (Fin r) ℤ := fun i j => ∑ k, a i k * v j k
    (C.det : F) ≠ 0 →
      Algebra.Smooth F (AddMonoidAlgebra F ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range a))) := by
  intro C hd
  let S := Submodule.span ℤ (Set.range a)
  have : AddMonoid.FG ((Fin t → ℤ) ⧸ S) :=
    AddMonoid.fg_of_surjective S.mkQ.toAddMonoidHom S.mkQ_surjective
  refine Algebra.Smooth.mk ?_ (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  refine Algebra.FormallySmooth.iff_comp_surjective.mpr ?_
  intro B _ _ J hJ f
  let Q := (Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range a)
  let q := (Units.map (Ideal.Quotient.mk J).toMonoidHom).toAdditive.toIntLinearMap
  have hq : Function.Surjective q := fun u => by
    obtain ⟨v, hv⟩ := units_surj J hJ u.toMul
    exact ⟨Additive.ofMul v, congrArg Additive.ofMul hv⟩
  let g := (AddMonoidAlgebra.lift F (B ⧸ J) Q).symm f
  obtain ⟨l, hl⟩ := liftLinear q hq t r a v
    g.toHomUnits.toAdditiveRight.toIntLinearMap (rootU F B J hJ C.det hd)
  let m := (Units.coeHom B).comp l.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨AddMonoidAlgebra.lift F B Q m, ?_⟩
  apply (AddMonoidAlgebra.lift F (B ⧸ J) Q).symm.injective
  apply MonoidHom.ext
  intro x
  change Ideal.Quotient.mk J (AddMonoidAlgebra.lift F B Q m
    (AddMonoidAlgebra.of F Q x)) = g x
  rw [AddMonoidAlgebra.lift_of]
  exact congrArg (fun u : Additive (B ⧸ J)ˣ => (u.toMul : B ⧸ J))
    (DFunLike.congr_fun hl x.toAdd)

end Weyl
