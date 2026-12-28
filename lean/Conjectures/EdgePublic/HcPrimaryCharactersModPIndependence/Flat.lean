import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Pim

-- Faithfully flat descent for the central character, by allezgavin.
private theorem liftMatrix (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {a : ℕ} (X : Matrix (Fin a) (Fin a) B)
    (h : X.map (algebraMap B (TensorProduct A B B)) =
      X.map (Algebra.TensorProduct.includeRight : B →ₐ[A] TensorProduct A B B).toRingHom) :
    ∃ Z : Matrix (Fin a) (Fin a) A, Z.map (algebraMap A B) = X := by
  have hentry (i j : Fin a) : ∃ z : A, algebraMap A B z = X i j := by
    apply (Algebra.IsEffective.of_faithfullyFlat A B (X i j)).mp
    rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero]
    exact congrArg (fun M => M i j) h
  choose z hz using hentry
  exact ⟨Matrix.of z, Matrix.ext fun i j => hz i j⟩

theorem descent : (∀ (A B:Type) [CommRing A] [CommRing B] [Algebra A B]
 [Module.FaithfullyFlat A B] (a:ℕ)
 (S T D:Type) [Group S] [CommGroup T] [CommGroup D]
 (i:D →* S) (j:D →* T)
 (ρ:S →* (Matrix (Fin a) (Fin a) (TensorProduct A B B))ˣ)
 (χ:T →* (TensorProduct A B B)ˣ)
 (Y:(Matrix (Fin a) (Fin a) B)ˣ) (s₀ s₁:S) (t₀ t₁:T) (d:D),
 (∀ d,(ρ (i d):Matrix (Fin a) (Fin a) (TensorProduct A B B))=(χ (j d):TensorProduct A B B) • 1) →
 s₁=s₀*i d → t₁=t₀*(j d)⁻¹ →
 (Y:Matrix (Fin a) (Fin a) B).map (algebraMap B (TensorProduct A B B))=
   (χ t₀:TensorProduct A B B) • (ρ s₀:Matrix (Fin a) (Fin a) (TensorProduct A B B)) →
 (Y:Matrix (Fin a) (Fin a) B).map
   (Algebra.TensorProduct.includeRight : B →ₐ[A] TensorProduct A B B).toRingHom=
   (χ t₁:TensorProduct A B B) • (ρ s₁:Matrix (Fin a) (Fin a) (TensorProduct A B B)) →
 ∃! Z:(Matrix (Fin a) (Fin a) A)ˣ,
 (Z:Matrix (Fin a) (Fin a) A).map (algebraMap A B)=(Y:Matrix (Fin a) (Fin a) B)) := by
  intro A B _ _ _ _ a S T D _ _ _ i j ρ χ Y s₀ s₁ t₀ t₁ d hρ hs ht h₀ h₁
  let f : Matrix (Fin a) (Fin a) B →+* Matrix (Fin a) (Fin a) (TensorProduct A B B) :=
    (algebraMap B (TensorProduct A B B)).mapMatrix
  let g : Matrix (Fin a) (Fin a) B →+* Matrix (Fin a) (Fin a) (TensorProduct A B B) :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] TensorProduct A B B).toRingHom.mapMatrix
  have hy : f Y.val = g Y.val := by
    refine h₀.trans (Eq.trans ?_ h₁.symm)
    rw [hs, ht, map_mul, map_mul, map_inv, Units.val_mul (ρ s₀), hρ,
      Matrix.mul_smul, mul_one, smul_smul, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hi : f Y.inv = g Y.inv := by
    apply left_inv_eq_right_inv (a := f Y.val)
    · rw [← map_mul, Y.inv_val, map_one]
    · rw [hy, ← map_mul, Y.val_inv, map_one]
  obtain ⟨Z, hZ⟩ := liftMatrix A B _ hy
  obtain ⟨W, hW⟩ := liftMatrix A B _ hi
  let m : Matrix (Fin a) (Fin a) A →+* Matrix (Fin a) (Fin a) B :=
    (algebraMap A B).mapMatrix
  have hm : Function.Injective m :=
    Matrix.map_injective (FaithfulSMul.algebraMap_injective A B)
  change m Z = Y.val at hZ
  change m W = Y.inv at hW
  have hZW : Z * W = 1 := hm (by rw [map_mul, hZ, hW, Y.val_inv, map_one])
  have hWZ : W * Z = 1 := hm (by rw [map_mul, hZ, hW, Y.inv_val, map_one])
  exact ⟨⟨Z, W, hZW, hWZ⟩, hZ, fun _ h => Units.ext (hm (h.trans hZ.symm))⟩

end Pim
end
