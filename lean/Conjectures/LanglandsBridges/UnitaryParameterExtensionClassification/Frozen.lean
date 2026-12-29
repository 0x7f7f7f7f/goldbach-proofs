import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {H k : Type} [Group H] [Field k] {n m : ℕ}

omit [Group H] in
theorem frozen_mult (r : H → Mat k n) (a : H → Mat k m) :
    Module.finrank k (Submodule.span k
      {X : RecMat k n m | ∀ h : H, r h * X = X * a h}) = Mult r a := by
  change Module.finrank k (Submodule.span k (HomSpace r a : Set (RecMat k n m))) = _
  rw [Submodule.span_eq]
  rfl

theorem frozen_sign (τ : H →* H) (u : H) (a : H → Mat k m) (c : k) :
    (∃ B : Mat k m, IsUnit B ∧ (∀ h, (a h)ᵀ * B * a (τ h) = B) ∧
      Bᵀ = c • (B * a u)) ↔ Sign τ u a c := by
  constructor
  · rintro ⟨B, hu, hi, hs⟩
    exact ⟨B, hu, hi, hs⟩
  · rintro ⟨B, h⟩
    exact ⟨B, h.unit, h.inv, h.sym⟩

end UPEC
