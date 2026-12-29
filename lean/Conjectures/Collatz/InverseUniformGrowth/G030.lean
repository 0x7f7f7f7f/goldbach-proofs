import Conjectures.Collatz.InverseUniformGrowth.G019
import Conjectures.Collatz.InverseUniformGrowth.G021
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Collision Finset Real
open scoped Classical

variable {d k : ℕ} {ε σ : ℝ}

theorem visible_of_recovery (hd : Settings d k) (hr : Recovery d ε) :
    ∃ H₀ : ℕ, ∃ σ : ℝ, 0 < σ ∧ VisibleBound d H₀ ε σ (multiplier d) (coefficient d) := by
  obtain ⟨g,hg,hp⟩ := phase_gap hd.pos
  obtain ⟨H₀,σ,hs,hH⟩ := hr (rebate d g/2) (div_pos (rebate_pos hd.pos hg) (by norm_num))
  refine ⟨H₀,σ/2,by positivity,?_⟩
  intro H h₀
  obtain ⟨M,K,hM,hB⟩ := hH H h₀
  let U := fun p : ℕ × ℕ => netPrice d M K * MathFind.Bridge.decay d (rateIndex d g) p
  have hU : Summable U := (decay_summable hd.pos (rateIndex_pos hd.pos hg)).mul_left _
  have hn (p) : 0 ≤ U p := by unfold U netPrice MathFind.Bridge.decay; positivity
  refine ⟨U,hU,hn,?_⟩
  intro j h x z hz hv
  obtain ⟨P,hP,hh⟩ := hB (j+1)
  let f := fun c => |z (representative d c)|
  have hf (c) (hc : c ∈ book d (h+1)) : f c ≤ 1 :=
    hz _ ((group_data (representative_mem (book_fits hc))).1.trans (book_width hc))
  obtain ⟨bins,hb,he⟩ := bin_selection hd.pos (twoCases_bound (K:=K) hd hP)
    f (fun _ => abs_nonneg _) hf (fun p ha => sample_bin hd hg hp hs hh ha)
  refine ⟨bins,hb,(sample_estimate d j h x z hv).trans ?_⟩
  simp_rw [view_average _ _ _ _ _ _ hv]
  unfold U MathFind.Bridge.decay
  rw [neg_mul]
  exact he

def allowance : ℝ := 1/640000

theorem allowance_pos : 0 < allowance := by norm_num [allowance]
theorem allowance_small : 4*allowance ≤ c₀/4 := by norm_num [allowance,c₀]

theorem inputs_of_recovery (hd : Settings d k) (hr : Recovery d allowance) :
    Nonempty (SegmentInputs d) := by
  obtain ⟨H₀,σ,hs,hv⟩ := visible_of_recovery hd hr
  exact data_of_visible hd.pos hs (coefficient_pos _) allowance_small hv

end MathFind.Raw
end
end
