import Mathlib

theorem smoLift {A : Type} [Ring A] [Algebra ℂ A] (S T : Submodule ℂ A)
    (n : S) (π : A →ₗ[ℂ] S) (hπ : ∀ x : S, π x.val = x)
    (hs : ∀ x : S, ∃ y ∈ T, y * n.val - n.val * y = x.val) :
    ∃ (Y : S →ₗ[ℂ] A) (L : S →ₗ[ℂ] Module.End ℂ S),
      (∀ y, Y y ∈ T) ∧ L n = LinearMap.id ∧
      ∀ (x y : S), L x y = π (Y y * x.val - x.val * Y y) := by
  let μ := LinearMap.mul ℂ A
  let B : S →ₗ[ℂ] T →ₗ[ℂ] S :=
    ((μ.flip - μ).compl₁₂ S.subtype T.subtype).compr₂ π
  have hB : Function.Surjective (B n) := by
    intro x
    obtain ⟨y, hy, h⟩ := hs x
    refine ⟨⟨y, hy⟩, ?_⟩
    change π (y * n.val - n.val * y) = x
    rw [h, hπ]
  obtain ⟨Y,hY⟩ := (B n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hB)
  exact ⟨T.subtype.comp Y, B.compl₂ Y, fun y => (Y y).property, hY, fun _ _ => rfl⟩
