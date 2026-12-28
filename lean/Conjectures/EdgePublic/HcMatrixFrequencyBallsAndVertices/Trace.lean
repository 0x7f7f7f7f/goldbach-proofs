import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace MFreq


theorem trace : ∀ (F : Type*) [Field F] (a : ℕ),
 let M := Matrix (Fin a) (Fin a) F
 let ad := fun X : M => fun ij kl : Fin a × Fin a =>
   X ij.1 kl.1*(if kl.2=ij.2 then 1 else 0)-
   (if ij.1=kl.1 then 1 else 0)*X kl.2 ij.2
 let D := fun X : M => (Matrix.charpoly (ad X)).coeff a
 (∀ X : M, X≠0 → ∃ Y : M, Matrix.trace (X*Y)≠0) ∧
 (a=1 → ∀ X, D X=1) := by
  intro F _ a M ad D
  constructor
  · intro X hX
    by_contra! h
    apply hX
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro Y
    simp [h Y]
  · intro ha X
    subst a
    have hz : (ad X : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) F) = 0 := by
      ext i j
      simp [ad, Subsingleton.elim j.2 i.2, Subsingleton.elim i.1 j.1,
        Subsingleton.elim j.1 i.2]
    dsimp only [D]
    rw [hz]
    change (Matrix.charpoly (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) F)).coeff 1 = 1
    rw [Matrix.charpoly_zero]
    simp

end MFreq
