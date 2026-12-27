import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpTailParams
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedTail27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseBudgetFirst

namespace P61.Base.Seed.First
noncomputable section

open PhaseBudget

def momentCost : ℝ := SeedDecay.budget waveCost errorCost

theorem momentCost_nonneg : 0 ≤ momentCost :=
  SeedDecay.budget_nonneg waveCost_pos.le errorCost_pos.le

variable {B : Base} {j L : ℕ} {i : ℕ × ℤ}

theorem actual_moments (h : Valid B j) (hB : waveThreshold ≤ B.α)
    (hL : 2 ≤ L) (hi : i.2 ≠ 0) :
    SeedDecay.Moments B errorScale momentCost 2 i
      ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ := by
  obtain ⟨p, hv, hp, hg, hr⟩ := wave_input h hB
  exact SeedDecay.moments_of_prepared p waveCost_ge errorCost_pos.le hv hp hg hr hL hi

theorem uniform_moments (B : Base) (hB : waveThreshold ≤ B.α) :
    ∃ j, FourierData B j ∧ ∀ L : ℕ, 2 ≤ L → ∀ i : ℕ × ℤ, i.2 ≠ 0 →
      SeedDecay.Moments B errorScale momentCost 2 i
        ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ := by
  obtain ⟨j, hf⟩ := fourierData B ((le_max_left _ _).trans hB)
  exact ⟨j, hf, fun _ hL _ hi => actual_moments hf.valid hB hL hi⟩

theorem actual_decay (h : Valid B j) (hB : waveThreshold ≤ B.α)
    (hL : 2 ≤ L) (hi : i.2 ≠ 0) {τ : ℝ} (ht : τ ≤ (Real.sqrt errorScale)⁻¹ / 2) :
    ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ *
      SeedDecay.weight B τ i ≤ SeedDecay.constant momentCost errorScale 2 * B.α⁻¹^2 :=
  SeedDecay.weighted
    (mul_nonneg (SeedDecay.constant_nonneg momentCost_nonneg errorScale_pos 2) (sq_nonneg _))
    ht (SeedDecay.decay errorScale_pos momentCost_nonneg hi (actual_moments h hB hL hi))

variable (P : Params)

theorem phase_moments (hH : errorScale ≤ P.H) (hC : momentCost ≤ P.C)
    (h : Valid B j) (hB : waveThreshold ≤ B.α) : P.correctedMoments B j :=
  fun _ hL _ hi =>
    (actual_moments h hB hL hi.1).enlarge errorScale_pos.le momentCost_nonneg hH hC

theorem phase_initial (hH : errorScale ≤ P.H) (hC : momentCost ≤ P.C)
    (h : Valid B j) (hB : waveThreshold ≤ B.α) (hb : P.cutoff ≤ B.α)
    (hL : 2 ≤ L) (hi : B.Valid i) :
    ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ *
      P.weight B i ≤ P.radius B / 3 :=
  P.initial hb hi (phase_moments P hH hC h hB L hL i hi)

end
end P61.Base.Seed.First
