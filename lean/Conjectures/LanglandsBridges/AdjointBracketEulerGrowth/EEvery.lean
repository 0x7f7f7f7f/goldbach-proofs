import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EPeak
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.ETrace
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Count

/-! The tilt may depend on c. One primitive core works uniformly for all
positive tilts, so no subsequence is needed for the lower estimate. -/
noncomputable section
open Filter Topology ACG
namespace ABEG.Passage

theorem every (δ : Direction) (a b : ℕ → ℕ) (l w : ℝ → ℕ → ℝ)
    (ha : ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (a n : ℝ) ≤ C * T ^ n)
    (hm : ∀ s n, 0 ≤ mass δ s n)
    (hl : ∀ s n, l s (n+1) ≤ ∑ j ∈ Finset.range (n+1), (a (n-j) : ℝ) *
      min ((b (j+1):ℝ) * Real.exp (width δ * |s|) ^ (j+1)) (mass δ s (j+1)))
    (hw : ∀ s, Real.exp (width δ * |s|) ≤ 2 → ∀ n,
      w s n ≤ ((n+1 : ℕ) : ℝ) * l s (n+1) + ((n+1 : ℕ) : ℝ)^2 * 32^(n+1))
    (hc : ∀ s n, ∑ k ∈ Finset.range n, w s k * mass δ s (n-1-k) = (n:ℝ) * mass δ s n) :
    ∀ c : ℝ, 1 < c → c < R →
      ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ c^n ≤ (b k : ℝ) := by
  intro c hc' hcR
  obtain ⟨t,ht,ht₂,htR⟩ := Series.small_tilt hcR (width δ)
  obtain ⟨s,ρ,hs,hρ,htr⟩ := trace_rate δ t ht
  rw [← hs] at ht₂ htR
  have ht' (j : Letter) : tilt δ s (wtL j) ≤ 2 := by
    have h := word_bound δ s [j]
    rw [weight_cons,weight_nil,add_zero,List.length_singleton,pow_one] at h
    exact h.trans ht₂
  have hr := log_rate δ hρ ht' htr (hc s)
  obtain ⟨S,hS,hS'⟩ := exists_between hρ
  have hR : 40 ≤ R := (rate_positive_eigen growth_data).1
  exact peak (by linarith : 32 < S) hS' hc' (Real.exp_pos _) (htR.trans hρ)
    (ha S hS) hr (hm s) (hl s) (hw s ht₂) (hc s)

end ABEG.Passage
