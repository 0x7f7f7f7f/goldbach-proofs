import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import Conjectures.YesMetaSetTheory.JensenSteelThickHullInitialGapBound.StackCandidateThickHullGap
import Conjectures.YesMetaSetTheory.JensenSteelThickHullInitialGapBound.ThickHullGap

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullInitialGapBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {Ω H Q g μ : M.Domain},
  M.IsOrdinal Ω → M.mem g Ω → M.mem μ Ω →
  (∀ x, M.mem x μ → (M.mem x H ↔ M.mem x Q)) →
  (∀ x, M.mem x Ω → M.mem x Q → M.mem x g) →
  (∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y H) ∧ M.mem x y) →
  ∃ b, M.mem b Ω ∧ M.mem b H ∧ ¬ M.mem b Q ∧ (μ = b ∨ M.mem μ b) ∧
    ∀ x, M.mem x Ω → M.mem x H → ¬ M.mem x Q → (x = b ∨ M.mem b x) := by
  intro M Z Ω H Q g μ ordinal gΩ μΩ trace bounded cofinal
  obtain ⟨b, bΩ, bH, missing, first⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_least_gap_l Z ordinal gΩ bounded cofinal
  refine ⟨b, bΩ, bH, missing, ?_, first⟩
  rcases ordinal.compare_eq_l Z.1 μΩ bΩ with eq | lower | higher
  · exact Or.inl eq
  · exact Or.inr lower
  · exact (missing ((trace b higher).mp bH)).elim
