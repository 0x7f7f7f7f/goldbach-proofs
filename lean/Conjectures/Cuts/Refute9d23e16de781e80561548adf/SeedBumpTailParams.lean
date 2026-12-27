import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioUniform
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseBudget

namespace P61.Base
noncomputable section

theorem SeedDecay.Moments.enlarge {B : Base} {H H' C C' : ℝ} {K : ℕ} {i : ℕ × ℤ} {X : ℝ}
    (hm : SeedDecay.Moments B H C K i X)
    (hp : 0 ≤ H) (hc : 0 ≤ C) (hH : H ≤ H') (hC : C ≤ C') :
    SeedDecay.Moments B H' C' K i X := by
  intro n
  have hr := B.r_pos
  have hi : 0 ≤ B.mass i := abs_nonneg _
  have hw : 0 ≤ (if i.1 = 0 then B.α⁻¹ ^ K else 1) * (1 + B.mass i) := by
    split <;> positivity
  refine (hm n).trans ?_
  gcongr
  exact mul_nonneg (hc.trans hC) hw

namespace Seed.First

def waveCost : ℝ := max seedCost (probCost seedCost)

theorem waveCost_pos : 0 < waveCost := seedCost_pos.trans_le (le_max_left _ _)

theorem waveCost_ge : 1 ≤ waveCost := by
  have hp := raw_integral (by norm_num : (0:ℝ) < 0.04)
  exact le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ (4 / ∫ t, raw 0.04 t)))
    (le_max_left _ _)

def waveThreshold : ℝ := max threshold (4 * waveCost)

variable {B : Base} {j : ℕ}

theorem wave_input (h : Valid B j) (hB : waveThreshold ≤ B.α) :
    Prepared B (corrected B j) ∧
    realGevrey errorScale (corrected B j) waveCost ∧
    (∀ a, realGevrey errorScale (kernel B (corrected B j) a) waveCost) ∧
    realGevrey errorScale (twoError B (corrected B j)) (errorCost * B.α⁻¹^2) ∧
    2 * waveCost * B.α⁻¹ ≤ 1 / 2 := by
  obtain ⟨hb, hr⟩ := max_le_iff.mp hB
  have hv := corrected_ratio h hb
  have hs : pairScale ≤ errorScale := by unfold errorScale; linarith [pairScale_pos]
  refine ⟨hv.prepared, ?_, ?_, corrected_error_gevrey h hb, ?_⟩
  · exact gevrey.mono (gevrey.mono_parameter hv.size (pairScale_ge.trans hs)) (le_max_left _ _)
  · intro a
    exact gevrey.mono (gevrey.mono_parameter (hv.branch a) hs) (le_max_right _ _)
  · rw [mul_inv_le_iff₀ B.alpha_pos]
    linarith only [hr]

theorem exists_wave (B : Base) (hB : waveThreshold ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j :=
  exists_valid B ((le_max_left _ _).trans ((le_max_left _ _).trans hB))

end Seed.First
end
end P61.Base
