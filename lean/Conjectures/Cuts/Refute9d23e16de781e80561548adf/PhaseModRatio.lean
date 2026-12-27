import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioReal

open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.gevrey
noncomputable section

variable {H J A C δ : ℝ} {f g : ℝ → ℂ} {S : Set ℝ} {x : ℝ}

theorem zero_sum_of_zero_near (hH : 0 < H) (h : g =ᶠ[𝓝 x] fun _ => 0) (n : ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm H g x i) ≤ 0 := by
  have hz := (const hH 0).bound x n
  rw [norm_zero] at hz
  apply le_trans _ hz
  exact le_of_eq (sum_congr rfl fun i _ => by unfold gevreyTerm; rw [h.iteratedDeriv_eq i])

theorem zero_off (hS : IsClosed S) (hs : ∀ y, g y ≠ 0 → y ∈ S) (hx : x ∉ S) :
    g =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
  exact Classical.byContradiction fun h => hy (hs y h)

theorem div_supported (hg : gevrey J g C) (hf : gevrey H f A)
    (hJ : H ≤ J) (hδ : 0 < δ) (hs : (H/J)*A ≤ δ/2)
    (hS : IsClosed S) (hr : ∀ y, g y ≠ 0 → y ∈ S) (hl : ∀ y ∈ S, δ ≤ ‖f y‖) :
    gevrey J (fun y => g y / f y) (2*C/δ) := by
  have hn (y : ℝ) (hy : y ∈ S) : f y ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hl y hy))
  have hz (y : ℝ) (hy : y ∉ S) :
      (fun z => g z / f z) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [zero_off hS hr hy] with z he
    exact by rw [he, zero_div]
  have hc : ContDiff ℝ ∞ (fun y => g y / f y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ S
    · simp only [div_eq_mul_inv]
      exact hg.smooth.contDiffAt.mul (hf.smooth.contDiffAt.inv (hn y hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (hz y hy)
  have he (y : ℝ) : f y * (g y / f y) = g y := by
    by_cases hy : g y = 0
    · rw [hy, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ (hn y (hr y hy))
  refine ⟨hg.pos, hc, fun y n => ?_⟩
  by_cases hy : y ∈ S
  · exact Seed.ratio_sum_le hf hc hg hJ hδ (hl y hy) hs (Eventually.of_forall he) n
  · exact (zero_sum_of_zero_near hg.pos (hz y hy) n).trans
      (div_nonneg (mul_nonneg (by norm_num) hg.nonneg) hδ.le)

end
end P61.Base.gevrey
