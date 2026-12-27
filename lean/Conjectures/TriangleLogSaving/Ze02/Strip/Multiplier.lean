import Conjectures.TriangleLogSaving.Ze02.Strip.Blaschke

noncomputable section
open Metric

namespace GridStability.Strip

/-- Extend the boundary estimate from the outer circle to its closed disk. -/
private lemma disk_max {f : ℂ → ℂ} {R M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) R))
    (hb : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖f z‖ ≤ M := by
  have hd : DiffContOnCl ℂ f (closedBall (0 : ℂ) R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_closedBall]
    exact hf.differentiableOn
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hd ?_
    (subset_closure hz)
  intro w hw
  exact hb w (by simpa [mem_sphere] using frontier_closedBall_subset_sphere hw)

/-- Maximize at a reference point up to a fixed relative error. Any
remaining inner zero would allow a larger value than the supremum. -/
theorem multiplier {G Q : ℂ → ℂ} {p : ℂ} {M : ℝ}
    (hG : Differentiable ℂ G)
    (hQ : AnalyticOnNhd ℂ Q (closedBall (0 : ℂ) (19/20)))
    (hp : ‖p‖ ≤ 3/4) (hGp : G p ≠ 0)
    (hb : ∀ w ∈ closedBall (0 : ℂ) (19/20), ‖G w‖ ≤ M ∧ ‖Q w * G w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ‖G p‖ ≤ ‖g p‖ ∧
      ∀ w ∈ closedBall (0 : ℂ) (17/20), g w ≠ 0 ∧ ‖g w‖ ≤ M ∧ ‖Q w * g w‖ ≤ M := by
  let S : Set ℝ := {x | ∃ g : ℂ → ℂ, x = ‖g p‖ ∧ Differentiable ℂ g ∧ ‖G p‖ ≤ ‖g p‖ ∧
    ∀ w ∈ closedBall (0 : ℂ) (19/20), ‖g w‖ ≤ M ∧ ‖Q w * g w‖ ≤ M}
  have hmem : ‖G p‖ ∈ S := ⟨G, rfl, hG, le_rfl, hb⟩
  have hbd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨g, rfl, _, _, hbg⟩
    exact (hbg p (by rw [mem_closedBall, dist_zero_right]; linarith)).1
  have hpos : 0 < sSup S := lt_of_lt_of_le (norm_pos_iff.mpr hGp) (le_csSup hbd hmem)
  have hlt : 100/101 * sSup S < sSup S := by linarith
  obtain ⟨_, ⟨g, rfl, hg, hgp, hbg⟩, hmax⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩ hlt
  refine ⟨g, hg, hgp, ?_⟩
  intro w hw
  refine ⟨?_, hbg w (closedBall_subset_closedBall (by norm_num : (17:ℝ)/20 ≤ 19/20) hw)⟩
  intro hgw
  have hw' : ‖w‖ ≤ 17/20 := by simpa [mem_closedBall] using hw
  obtain ⟨k, hk, hkp, hkb⟩ := erase_zero hg hw' hp hgw
  have hb' (z : ℂ) (hz : ‖z‖ = 19/20) : ‖k z‖ ≤ M ∧ ‖Q z * k z‖ ≤ M := by
    have hz' : z ∈ closedBall (0 : ℂ) (19/20) := by simpa [mem_closedBall] using hz.le
    obtain ⟨hgz, hQgz⟩ := hbg z hz'
    rw [norm_mul, hkb z hz]
    rw [norm_mul] at hQgz
    exact ⟨hgz, hQgz⟩
  have hak : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (19/20)) := fun x _ => hk.analyticAt x
  have hkmem : ‖k p‖ ∈ S := by
    refine ⟨k, rfl, hk, by linarith [norm_nonneg (g p)], ?_⟩
    intro z hz
    exact ⟨disk_max hak (fun y hy => (hb' y hy).1) hz,
      disk_max (hQ.mul hak) (fun y hy => (hb' y hy).2) hz⟩
  linarith [le_csSup hbd hkmem]

end GridStability.Strip
