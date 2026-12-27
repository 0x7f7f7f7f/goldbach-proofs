import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseCostResponse
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpTailPhase

open Real

namespace P61.Base.PhaseCost
noncomputable section

open PhaseBudget Seed Seed.First

theorem first_rate :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ (√errorScale)⁻¹ / 2 ∧ 24 ≤ 7 * π / τ ^ 2 ∧
      errorScale ≤ 7 * π / τ ^ 2 ∧ (errorScale / (7 * π / τ ^ 2)) * waveCost ≤ margin / 2 := by
  let M := max 24 (ratioScale errorScale waveCost)
  have hm : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hh := errorScale_pos
  have hc := waveCost_pos
  let τ := min ((√errorScale)⁻¹ / 2) (√(7 * π / M))
  have ht : 0 < τ := by unfold τ; positivity
  have hu : τ ^ 2 ≤ 7 * π / M := by
    refine ((sq_le_sq₀ ht.le (sqrt_nonneg _)).mpr (min_le_right _ _)).trans_eq ?_
    exact sq_sqrt (by positivity)
  have hM : M ≤ 7 * π / τ ^ 2 := (le_div_iff₀ (by positivity)).mpr
    ((mul_comm _ _).le.trans ((le_div_iff₀ hm).mp hu))
  obtain ⟨hw, hq⟩ := max_le_iff.mp hM
  obtain ⟨hH, hs⟩ := scale_spec hh hc.le
  refine ⟨τ, ht, min_le_left _ _, hw, hH.trans hq, ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hh.le (hh.trans_le hH) hq) hc.le).trans hs

theorem exists_first_plan :
    ∃ P : Params, P.H = errorScale ∧ P.C = momentCost ∧
      errorScale ≤ 7 * π / P.τ ^ 2 ∧
      (errorScale / (7 * π / P.τ ^ 2)) * waveCost ≤ margin / 2 ∧
      ∃ T : ℝ, 1 ≤ T ∧ waveCost ≤ T ∧ 2 / margin ≤ T ∧
        Nonempty (Plan P margin 0.0001 T (4 * (8 * π * T) * (1 + 7 * π / P.τ ^ 2))
          ((2 * π + 2 * (8 * π * T)) * T ^ 2)) := by
  obtain ⟨τ, ht, hr, hw, hH, hs⟩ := first_rate
  let T := max waveCost (2 / margin)
  have hM : waveCost ≤ T := le_max_left _ _
  have hT := waveCost_ge.trans hM
  have htp := zero_lt_one.trans_le hT
  obtain ⟨P, h₁, h₂, hτ, hq⟩ := Plan.exists_plan errorScale_pos momentCost_nonneg ht hr hw
    margin_pos (by norm_num : (0:ℝ) < 0.0001) htp.le
    (by positivity : 0 ≤ 4 * (8 * π * T) * (1 + 7 * π / τ ^ 2))
    (by positivity : 0 ≤ (2 * π + 2 * (8 * π * T)) * T ^ 2)
  refine ⟨P, h₁, h₂, ?_, ?_, T, hT, hM, le_max_right _ _, ?_⟩ <;> rwa [hτ]

theorem laws_of_products (A₀ : ℝ)
    (hp : ∀ (P : Params) (T : ℝ) (B : Base) (j : ℕ), FourierData B j →
      0 < P.τ → errorScale ≤ 7 * π / P.τ ^ 2 →
      (errorScale / (7 * π / P.τ ^ 2)) * waveCost ≤ margin / 2 →
      1 ≤ T → waveCost ≤ T → 2 / margin ≤ T → 8 * T ≤ B.α →
      Products P B (corrected B j) (kernel B (corrected B j)) margin 0.0001 T
        (4 * (8 * π * T) * (1 + 7 * π / P.τ ^ 2)) ((2 * π + 2 * (8 * π * T)) * T ^ 2)) :
    ∃ B : Base, A₀ ≤ B.α ∧ B.DensityLaws := by
  obtain ⟨P, h₁, h₂, hH, hs, T, hT, hM, hd, ⟨Q⟩⟩ := exists_first_plan
  obtain ⟨B, hb, _, _, j, hf, _, h⟩ :=
    exists_phase P h₁.ge h₂.ge (max A₀ Q.threshold)
  obtain ⟨h₀, hB⟩ := max_le_iff.mp hb
  exact ⟨B, h₀, h (Q.responses hB hf.prepared.initial
    (hp P T B j hf P.τpos hH hs hT hM hd (Q.thresholds hB).2.2))⟩

end
end P61.Base.PhaseCost
