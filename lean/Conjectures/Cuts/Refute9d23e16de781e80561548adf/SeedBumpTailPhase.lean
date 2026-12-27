import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpTailUniform
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseBudgetResponse

namespace P61.Base.Seed.First
noncomputable section

open PhaseBudget

def phaseBudget {τ β D : ℝ} (ht : 0 < τ) (ht' : τ ≤ (Real.sqrt errorScale)⁻¹ / 2)
    (hb : 0 < β) (hd : 0 ≤ D) : Params :=
  ⟨errorScale, momentCost, τ, β, D, errorScale_pos, momentCost_nonneg, ht, ht', hb, hd⟩

variable (P : Params) {B : Base} {j L : ℕ} {E : Finset (ℕ × ℤ)}

theorem phase_estimate (hH : errorScale ≤ P.H) (hC : momentCost ≤ P.C)
    (h : Valid B j) (hB : waveThreshold ≤ B.α) (hb : P.cutoff ≤ B.α)
    (hL : 2 ≤ L) (hv : ∀ i ∈ E, B.Valid i)
    (hr : P.ResponseAt B (corrected B j) (kernel B (corrected B j)) margin 0.0001 E L) :
    B.PhaseBlockEstimate (corrected B j) (kernel B (corrected B j)) margin 0.0001 E
      (P.weight B) (P.radius B) L :=
  P.estimate hb hv (fun i hi => phase_moments P hH hC h hB L hL i (hv i hi)) hr

theorem phase_laws (hH : errorScale ≤ P.H) (hC : momentCost ≤ P.C)
    (h : Valid B j) (hB : waveThreshold ≤ B.α) (hb : P.cutoff ≤ B.α)
    (hr : P.correctedResponses B j) : B.DensityLaws :=
  P.of_corrected hb (wave_input h hB).1 (phase_moments P hH hC h hB) hr

theorem exists_phase (hH : errorScale ≤ P.H) (hC : momentCost ≤ P.C) (A₀ : ℝ) :
    ∃ B : Base, A₀ ≤ B.α ∧ waveThreshold ≤ B.α ∧ P.cutoff ≤ B.α ∧
      ∃ j, FourierData B j ∧ P.correctedMoments B j ∧
        (P.correctedResponses B j → B.DensityLaws) := by
  obtain ⟨B, ha, hb⟩ := P.exists_large (max A₀ waveThreshold)
  obtain ⟨h₀, hB⟩ := max_le_iff.mp ha
  obtain ⟨j, hf⟩ := fourierData B ((le_max_left _ _).trans hB)
  have hm := phase_moments P hH hC hf.valid hB
  exact ⟨B, h₀, hB, hb, j, hf, hm, P.of_corrected hb hf.prepared hm⟩

theorem laws_of_responses (hH : errorScale ≤ P.H) (hC : momentCost ≤ P.C) (A₀ : ℝ)
    (hr : ∀ B : Base, A₀ ≤ B.α → waveThreshold ≤ B.α → P.cutoff ≤ B.α →
      ∀ j, FourierData B j → P.correctedResponses B j) :
    ∃ B : Base, B.DensityLaws := by
  obtain ⟨B, ha, hB, hb, j, hf, _, h⟩ := exists_phase P hH hC A₀
  exact ⟨B, h (hr B ha hB hb j hf)⟩

theorem laws_of_balls (hH : errorScale ≤ P.H) (hC : momentCost ≤ P.C)
    (h : Valid B j) (hB : waveThreshold ≤ B.α) (hb : P.cutoff ≤ B.α)
    (hr : ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) →
      (∀ i ∈ E, barFreq i ∈ E) → ∃ L₁, ∀ L ≥ L₁,
        P.BallAt B (corrected B j) (kernel B (corrected B j)) margin 0.0001 E L) :
    B.DensityLaws :=
  phase_laws P hH hC h hB hb (P.responses_of_balls hr)

end
end P61.Base.Seed.First
