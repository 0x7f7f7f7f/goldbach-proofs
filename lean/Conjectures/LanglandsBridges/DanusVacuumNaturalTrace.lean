import Mathlib
open Finset CategoryTheory
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusVacuumNaturalTrace : (by
  classical
  exact
    ∀ (k C I : Type) [Field k] [CategoryTheory.Category.{0} C]
      [CategoryTheory.Preadditive C] [CategoryTheory.Linear k C] [Fintype I]
      (O : C) (X : I → C)
      [∀ i, FiniteDimensional k (Quiver.Hom O (X i))]
      (R : ∀ Y : C, (Quiver.Hom O Y) ≃ₗ[k] (Quiver.Hom O Y))
      (T : ∀ i, Module.End k (Quiver.Hom O (X i))) (ε : I → k),
      CategoryTheory.CategoryStruct.id O ≠ 0 →
      (∀ f : Quiver.Hom O O, ∃ a : k, f = a • CategoryTheory.CategoryStruct.id O) →
      (∀ (Y Z : C) (g : Quiver.Hom Y Z) (u : Quiver.Hom O Y),
        R Z (CategoryTheory.CategoryStruct.comp u g) =
          CategoryTheory.CategoryStruct.comp (R Y u) g) →
      ∃ a : k, a ≠ 0 ∧ (∀ Y (f : Quiver.Hom O Y), R Y f = a • f) ∧
        (∑ i, ε i * LinearMap.trace k _ ((R (X i)).toLinearMap * T i)) =
          a * ∑ i, ε i * LinearMap.trace k _ (T i)) := by
  intro k C I _ _ _ _ _ O X _ R T ε hid hs hn
  obtain ⟨a,ha⟩ := hs (R O (𝟙 O))
  have h : ∀ (Y : C) (f : O ⟶ Y), R Y f = a • f := by
    intro Y f
    simpa [ha, Linear.smul_comp] using hn O Y f (𝟙 O)
  refine ⟨a, ?_, h, ?_⟩
  · intro z
    apply hid
    apply (R O).injective
    simp [ha,z]
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have he : (R (X i)).toLinearMap * T i = a • T i := by
      ext u
      exact h _ _
    rw [he, map_smul, smul_eq_mul]
    ring
