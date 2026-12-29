import Conjectures.Collatz.InverseUniformGrowth.G012
import Conjectures.Collatz.InverseUniformGrowth.G031
import Conjectures.Collatz.InverseUniformGrowth.G040
section
 
noncomputable section
namespace MathFind.Bridge

open Real ApplegateLagarias

theorem gaps_of_visible {d H₀ : ℕ} {ε σ F C A : ℝ}
    (hd : 0 < d) (hc : 0 < C) (ha : 0 < A) (hF : F+1 ≤ A*σ)
    (hv : VisibleBound d H₀ ε σ F C) :
    ∃ K : ℕ → ℝ, (∀ H, 0 < K H) ∧ ∀ H ≥ H₀, GapSections d H ε A (K H) := by
  have he (H : ℕ) : ∃ K : ℝ, 0 < K ∧ (H₀ ≤ H → GapSections d H ε A K) := by
    by_cases hh : H₀ ≤ H
    · obtain ⟨K,hk,ht⟩ := local_gap hd hc ha.le hF hv hh
      exact ⟨K,hk,fun _ => gapSections_local ht⟩
    · exact ⟨1,zero_lt_one,fun h => False.elim (hh h)⟩
  exact ⟨fun i => (he i).choose,fun i => (he i).choose_spec.1,
    fun i => (he i).choose_spec.2⟩

 
theorem segment_data {d H₀ : ℕ} {ε σ F C : ℝ}
    (hd : 0 < d) (hs : 0 < σ) (hc : 0 < C) (he : 4*ε ≤ c₀/4)
    (hv : VisibleBound d H₀ ε σ F C)
    (ht : ∃ J : ℕ, ∀ T ≥ J, HighSections d T) : Nonempty (SegmentInputs d) := by
  obtain ⟨J,hJ⟩ := ht
  let A := (|F|+1)/σ
  have ha : 0 < A := by unfold A; positivity
  have hF : F+1 ≤ A*σ := by
    unfold A
    rw [div_mul_cancel₀ _ hs.ne']
    linarith only [le_abs_self F]
  obtain ⟨K,hpos,hgap⟩ := gaps_of_visible hd hc ha hF hv
  exact ⟨{
    ε := ε, σ := σ, F := F, C := C, A := A, H₀ := max H₀ J, K := K
    small := he
    sigma_pos := hs
    clock_pos := hc
    tilt_pos := ha
    cost_pos := hpos
    signed := visible_to_signed (le_max_left H₀ J) hv
    high := fun T hT => hJ T ((le_max_right H₀ J).trans hT)
    gap := fun T hT => hgap T ((le_max_left H₀ J).trans hT)
  }⟩

end MathFind.Bridge
end
end
