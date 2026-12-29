import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.AnalysisConvolution

noncomputable section
open scoped Classical
namespace ATQ

open Series

theorem final_growth (R M : ℝ) (hR : 40 ≤ R) (_hM : 0 < M)
    (a b : ℕ → ℕ) (mass l w : ℝ → ℕ → ℝ)
    (ha : ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (a n : ℝ) ≤ C * T ^ n)
    (hb : ∀ n : ℕ, 0 < n → b n ≤ a n)
    (hm : ∀ s n, 0 ≤ mass s n)
    (boost : ∀ t : ℝ, 0 < t → ∃ s r : ℝ, |s| = t ∧ R < r ∧
      ¬ Summable (fun n => mass s n * r⁻¹ ^ n))
    (hl : ∀ s n, l s (n+1) ≤ ∑ j ∈ Finset.range (n+1),
      (a (n-j) : ℝ) * b (j+1) * Real.exp (M * |s|) ^ (j+1))
    (hw : ∀ s, Real.exp (M * |s|) ≤ 2 → ∀ n,
      w s n ≤ ((n+1 : ℕ) : ℝ) * l s (n+1) + ((n+1 : ℕ) : ℝ)^2 * 32^(n+1))
    (hc : ∀ s n, ∑ k ∈ Finset.range n, w s k * mass s (n-1-k) = (n:ℝ) * mass s n) :
    Filter.limsup (fun n : ℕ => (b n : ℝ) ^ (n : ℝ)⁻¹) Filter.atTop = R := by
  have hR' : 0 < R := by linarith
  apply root_eq hR' ha hb
  intro B D hB hBR hD hbound
  obtain ⟨t,ht,ht2,hbt⟩ := small_tilt hBR M
  obtain ⟨s,r,hs,hr,hnot⟩ := boost t ht
  rw [← hs] at ht2 hbt
  obtain ⟨T,hRT,hTr⟩ := exists_between hr
  obtain ⟨U,hTU,hUr⟩ := exists_between hTr
  obtain ⟨C,hC,hA⟩ := ha T hRT
  have h32 : 32 ≤ T := by linarith
  obtain ⟨F,hF,hW⟩ := log_bound hC hD h32 hTU hB (Real.exp_pos _)
    (hbt.le.trans hRT.le) hA hbound (hl s) (hw s ht2)
  exact hnot (recurrence_sum (hR'.trans (hRT.trans hTU)) hUr hF (hm s) hW (hc s))

end ATQ
