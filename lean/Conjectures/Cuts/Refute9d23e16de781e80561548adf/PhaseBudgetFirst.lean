import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseBudget
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioUniform

namespace P61.Base.PhaseBudget
noncomputable section

open Seed Seed.First

structure FourierData (B : Base) (j : ℕ) : Prop where
  two_le : 2 ≤ j
  valid : First.Valid B j
  prepared : Prepared B (corrected B j)
  density : realGevrey errorScale (corrected B j) seedCost
  prob : ∀ a, realGevrey errorScale (kernel B (corrected B j) a) (probCost seedCost)
  error : realGevrey errorScale (twoError B (corrected B j)) (errorCost * (B.α⁻¹)^2)

theorem fourierData (B : Base) (hB : threshold ≤ B.α) : ∃ j, FourierData B j := by
  obtain ⟨j, hj, hv, hp, hd, hk, he⟩ := uniform_fourier B hB
  exact ⟨j, hj, hv, hp, hd, hk, he⟩

namespace Params

variable (P : Params) {B : Base} {j : ℕ}

abbrev correctedMoments (B : Base) (j : ℕ) : Prop :=
  P.Moments B (corrected B j) (kernel B (corrected B j))

abbrev correctedResponses (B : Base) (j : ℕ) : Prop :=
  P.Responses B (corrected B j) (kernel B (corrected B j)) margin 0.0001

theorem of_corrected (hB : P.cutoff ≤ B.α) (hp : Prepared B (corrected B j))
    (hm : P.correctedMoments B j) (hr : P.correctedResponses B j) : B.DensityLaws :=
  P.densityLaws hB hp.initial hm hr

theorem exists_corrected (A₀ : ℝ) :
    ∃ B : Base, A₀ ≤ B.α ∧ P.cutoff ≤ B.α ∧ threshold ≤ B.α ∧
      ∃ j, FourierData B j ∧
        (P.correctedMoments B j → P.correctedResponses B j → B.DensityLaws) := by
  obtain ⟨B, ha, hB⟩ := P.exists_large (max A₀ threshold)
  obtain ⟨h₀, ht⟩ := max_le_iff.mp ha
  obtain ⟨j, hf⟩ := fourierData B ht
  exact ⟨B, h₀, hB, ht, j, hf, P.of_corrected hB hf.prepared⟩

theorem exists_laws_of_joint (A₀ : ℝ)
    (h : ∀ B : Base, A₀ ≤ B.α → P.cutoff ≤ B.α →
      ∃ j, Prepared B (corrected B j) ∧
        P.correctedMoments B j ∧ P.correctedResponses B j) :
    ∃ B : Base, B.DensityLaws := by
  obtain ⟨B, ha, hB⟩ := P.exists_large A₀
  obtain ⟨j, hp, hm, hr⟩ := h B ha hB
  exact ⟨B, P.of_corrected hB hp hm hr⟩

theorem exists_laws (A₀ : ℝ)
    (hm : ∀ B : Base, A₀ ≤ B.α → P.cutoff ≤ B.α → threshold ≤ B.α →
      ∀ j, FourierData B j → P.correctedMoments B j)
    (hr : ∀ B : Base, A₀ ≤ B.α → P.cutoff ≤ B.α → threshold ≤ B.α →
      ∀ j, FourierData B j → P.correctedResponses B j) :
    ∃ B : Base, B.DensityLaws := by
  obtain ⟨B, ha, hB, ht, j, hf, h⟩ := P.exists_corrected A₀
  exact ⟨B, h (hm B ha hB ht j hf) (hr B ha hB ht j hf)⟩

end Params
end
end P61.Base.PhaseBudget
