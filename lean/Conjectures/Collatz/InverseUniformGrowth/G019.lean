import Conjectures.Collatz.InverseUniformGrowth.G015
import Conjectures.Collatz.InverseUniformGrowth.G017
section
 
noncomputable section
namespace MathFind.Bridge

open ApplegateLagarias

theorem data_of_visible {d H₀ : ℕ} {ε σ F C : ℝ}
    (hd : 0 < d) (hs : 0 < σ) (hc : 0 < C) (he : 4*ε ≤ c₀/4)
    (hv : VisibleBound d H₀ ε σ F C) : Nonempty (SegmentInputs d) := by
  obtain ⟨M,hm⟩ := high_sections_threshold
  exact segment_data hd hs hc he hv ⟨M,fun J hj => hm J hj d⟩

theorem counts_of_visible {d H₀ : ℕ} {ε σ F C : ℝ}
    (hd : 0 < d) (hs : 0 < σ) (hc : 0 < C) (he : 4*ε ≤ c₀/4)
    (hv : VisibleBound d H₀ ε σ F C) :
    ∃ c C' : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
       c*(4/3:ℝ)^k ≤ (countStar k x : ℝ) ∧
       (countStar k x : ℝ) ≤ C'*(4/3:ℝ)^k := by
  obtain ⟨I⟩ := data_of_visible hd hs hc he hv
  exact counts_of_segments hd I

theorem conjecture_prime_of_visible {d H₀ : ℕ} {ε σ F C : ℝ}
    (hd : 0 < d) (hs : 0 < σ) (hc : 0 < C) (he : 4*ε ≤ c₀/4)
    (hv : VisibleBound d H₀ ε σ F C) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ k : ℕ, 0 < k →
      c*(4/3:ℝ)^k ≤ ((sInf (totals k) : ℕ) : ℝ) ∧
      sInf (totals k) < sSup (totals k) ∧
      ((sSup (totals k) : ℕ) : ℝ) ≤ C'*(4/3:ℝ)^k := by
  obtain ⟨I⟩ := data_of_visible hd hs hc he hv
  exact conjecture_prime_of_segments hd I

end MathFind.Bridge
end
end
