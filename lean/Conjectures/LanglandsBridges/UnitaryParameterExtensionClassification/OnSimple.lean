import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.PairBase
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Simple

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {k H : Type} [Field k] [Group H] {n m : ℕ}
  {r : H →* Mat k n} {a : H →* Mat k m} {E : Mat k n}
  {i : RecMat k n m} {q : RecMat k m n}

theorem exists_simple_on (hE : Proj r E) (h0 : E ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : H →* Mat k m, Irr a ∧ ∃ i, i ∈ On r E a ∧ i ≠ 0 := by
  have hne : LinearMap.range E.mulVecLin ≠ ⊥ := by
    intro he
    apply h0
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.zero_mulVec]
    exact LinearMap.congr_fun (LinearMap.range_eq_bot.mp he) v
  obtain ⟨d, hd, b, hb, j, hj, hj0, hle⟩ :=
    stable_simple (hom_stable_range hE.hom) hne
  refine ⟨d, hd, b, hb, j, mem_on.mpr ⟨hj, ?_⟩, hj0⟩
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨w, hw⟩ := hle (show j *ᵥ v ∈ LinearMap.range j.mulVecLin from ⟨v, rfl⟩)
  rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hE.sq]

theorem exists_cut (hs : SS r) (hE : Proj r E) (ha : Irr a) (hi : i ∈ On r E a)
    (hi0 : i ≠ 0) : ∃ p, Cut r E a i p := by
  obtain ⟨hihom, hEi⟩ := mem_on.mp hi
  obtain ⟨p, hp, hpi⟩ := simple_retraction hs ha hihom hi0
  refine ⟨p * E, hi, hom_mul hp hE.hom, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hE.sq]
  · rw [Matrix.mul_assoc, hEi, hpi]

theorem exists_section_on (hs : SS r) (hE : Proj r E) (ha : Irr a)
    (hq : q ∈ HomSpace a r) (hqe : q * E = q) (hq0 : q ≠ 0) :
    ∃ j, Cut r E a j q := by
  obtain ⟨j, hj, hqj⟩ := simple_section hs ha hq hq0
  refine ⟨E * j, mem_on.mpr ⟨hom_mul hE.hom hj, ?_⟩, hq, hqe, ?_⟩
  · rw [← Matrix.mul_assoc, hE.sq]
  · rw [← Matrix.mul_assoc, hqe, hqj]

end UPEC
