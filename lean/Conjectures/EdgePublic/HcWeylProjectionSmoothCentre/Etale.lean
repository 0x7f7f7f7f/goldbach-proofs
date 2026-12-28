import Mathlib

noncomputable section
open Finset Matrix
open scoped Classical
namespace Weyl

private theorem root {B : Type} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (n : ℕ) (hn : IsUnit (n : B)) (x : B) (hx : x^n = 1)
    (h : Ideal.Quotient.mk I x = 1) : x = 1 := by
  have hmem : x-1 ∈ I := Ideal.Quotient.eq.mp (by simpa using h)
  have hh := Ideal.mul_mem_mul hmem hmem
  rw [← pow_two, hI, Ideal.mem_bot] at hh
  have key (k : ℕ) : x^k = 1 + k*(x-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      linear_combination (k : B) * hh
  have he := key n
  rw [hx] at he
  apply sub_eq_zero.mp
  apply hn.mul_left_cancel
  rw [mul_zero]
  exact (add_left_cancel (he.symm.trans (add_zero 1).symm))

private theorem unram (F D : Type) [Field F] [AddCommGroup D] (n : ℕ) (hn : (n : F) ≠ 0)
    (hd : ∀ d : D, n • d = 0) :
    Algebra.FormallyUnramified F (AddMonoidAlgebra F D) := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro B _ _ I hI f g h
  have hu : IsUnit (n : B) := by
    simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap F B)
  apply AddMonoidAlgebra.algHom_ext
  · intro d
    let X (a : D) : AddMonoidAlgebra F D := AddMonoidAlgebra.single a 1
    have xp (a : D) : (X a)^n = 1 := by
      rw [AddMonoidAlgebra.one_def]
      simp [X, AddMonoidAlgebra.single_pow, hd]
    have inv : g (X d) * g (X (-d)) = 1 := by
      rw [← map_mul]
      simp [X,AddMonoidAlgebra.single_mul_single,← AddMonoidAlgebra.one_def]
    have hinv : IsUnit (g (X (-d))) := isUnit_of_mul_isUnit_right (show IsUnit (g (X d) * g (X (-d))) by rw [inv]; exact isUnit_one)
    apply hinv.mul_right_cancel
    change f (X d) * g (X (-d)) = g (X d) * g (X (-d))
    rw [inv]
    apply root I hI n hu
    · rw [mul_pow, ← map_pow, ← map_pow, xp, xp, map_one, map_one, one_mul]
    · have hh : Ideal.Quotient.mk I (f (X d)) = Ideal.Quotient.mk I (g (X d)) :=
        DFunLike.congr_fun h (X d)
      rw [map_mul, hh, ← map_mul, inv, map_one]
  · exact Subsingleton.elim _ _

-- Adjugate annihilator as in allezgavin’s permutation tori proof.
theorem finiteEtale (F : Type) [Field F] (r : ℕ) (C : Matrix (Fin r) (Fin r) ℤ)
    (hc : (C.det : F) ≠ 0) (D : Type) [AddCommGroup D] (f : (Fin r → ℤ) →+ D)
    (hs : Function.Surjective f) (hk : ∀ i, f (C i) = 0) :
    Module.Finite F (AddMonoidAlgebra F D) ∧ Algebra.Etale F (AddMonoidAlgebra F D) ∧
    ∀ h : D →+ F, h=0 := by
  have killed (d : D) : C.det • d = 0 := by
    obtain ⟨x,rfl⟩ := hs d
    have h : f ((x ᵥ* C.adjugate) ᵥ* C) = 0 := by
      rw [Matrix.vecMul_eq_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_zsmul, hk, smul_zero]
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one, map_zsmul] at h
    exact h
  have hZ : C.det ≠ 0 := fun h => hc (by rw [h,Int.cast_zero])
  have hn : (C.det.natAbs : F) ≠ 0 := by
    rcases Int.natAbs_eq_iff.mp (rfl : C.det.natAbs = C.det.natAbs) with h | h <;>
      rw [h] at hc <;> simpa using hc
  have hnat (d : D) : C.det.natAbs • d = 0 := by
    have h := killed d
    rcases Int.natAbs_eq_iff.mp (rfl : C.det.natAbs = C.det.natAbs) with he | he <;>
      rw [he] at h <;> simpa using h
  have : Module.Finite ℤ D := Module.Finite.of_surjective f.toIntLinearMap hs
  have : Finite D := Module.finite_of_fg_torsion D fun d =>
    ⟨⟨C.det,mem_nonZeroDivisors_of_ne_zero hZ⟩, killed d⟩
  have : Module.Finite F (AddMonoidAlgebra F D) := inferInstance
  refine ⟨inferInstance, ⟨Algebra.FormallyEtale.iff_formallyUnramified_of_field.mpr
    (unram F D _ hn hnat), Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩,?_⟩
  intro h
  ext d
  have he := congrArg h (killed d)
  rw [map_zsmul, map_zero, zsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hc
end Weyl
