import Conjectures.TriangleLogSaving.Za01.Basic

noncomputable section
open Metric

namespace ZetaWindow.Division

private lemma bounds_inside {g f : ℂ → ℂ} {R M : ℝ}
    (hg : Differentiable ℂ g) (hf : Differentiable ℂ f)
    (hb : ∀ w : ℂ, ‖w‖ = R → ‖g w‖ ≤ M ∧ ‖f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) : ‖g z‖ ≤ M ∧ ‖f z‖ ≤ M := by
  have hfront (w : ℂ) (hw : w ∈ frontier (closedBall (0 : ℂ) R)) :=
    hb w (by simpa [mem_sphere] using frontier_closedBall_subset_sphere hw)
  exact ⟨Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hg.diffContOnCl
      (fun w hw => (hfront w hw).1) (subset_closure hz),
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hf.diffContOnCl
      (fun w hw => (hfront w hw).2) (subset_closure hz)⟩

/-- Removing an inner zero at least doubles the norm at the center
and preserves the upper bound on the outer circle. -/
private lemma remove_zero {g : ℂ → ℂ} {R : ℝ} {a : ℂ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (ha : ‖a‖ ≤ R) (hga : g a = 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ 2 * ‖g 0‖ ≤ ‖k 0‖ ∧
      ∀ w : ℂ, ‖w‖ = 3 * R → ‖k w‖ ≤ ‖g w‖ := by
  have hd : Differentiable ℂ (dslope g a) :=
    fun w => ((hg.analyticAt w).dslope a).differentiableAt
  let k := fun w => ((2 * R : ℝ) : ℂ) * dslope g a w
  have hk (w : ℂ) : ‖k w‖ = 2 * R * ‖dslope g a w‖ := by
    unfold k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * R)]
  have he (w : ℂ) : ‖g w‖ = ‖w - a‖ * ‖dslope g a w‖ := by
    simpa [norm_smul, hga] using (congrArg norm (sub_smul_dslope g a w)).symm
  refine ⟨k, hd.const_mul _, ?_, ?_⟩
  · rw [hk, he, zero_sub, norm_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro w hw
    rw [hk, he]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_norm_le w a]) (norm_nonneg _)

/-- Maximize the value in norm at the center up to a factor of two under
bounds on the multiplier and its product with the quotient. An inner zero
would permit a further doubling. -/
theorem exists_zeroFree_multiplier {F G Q : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hQ : Differentiable ℂ Q)
    (h : ∀ z, F z = Q z * G z) (h0 : G 0 ≠ 0)
    (hb : ∀ w : ℂ, ‖w‖ = 3 * R → ‖G w‖ ≤ M ∧ ‖F w‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ‖G 0‖ ≤ ‖g 0‖ ∧
      ∀ w ∈ closedBall (0 : ℂ) R, g w ≠ 0 ∧ ‖g w‖ ≤ M ∧ ‖Q w * g w‖ ≤ M := by
  let S : Set ℝ := {x | ∃ g : ℂ → ℂ, x = ‖g 0‖ ∧ Differentiable ℂ g ∧ ‖G 0‖ ≤ ‖g 0‖ ∧
    ∀ w ∈ closedBall (0 : ℂ) (3 * R), ‖g w‖ ≤ M ∧ ‖Q w * g w‖ ≤ M}
  have hmem : ‖G 0‖ ∈ S := by
    refine ⟨G, rfl, hG, le_rfl, ?_⟩
    intro w hw
    rw [← h w]
    exact bounds_inside hG hF hb hw
  have hbd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨g, rfl, _, _, hbg⟩
    exact (hbg 0 (mem_closedBall_self (by positivity))).1
  have hpos := lt_of_lt_of_le (norm_pos_iff.mpr h0) (le_csSup hbd hmem)
  obtain ⟨_, ⟨g, rfl, hg, hg0, hbg⟩, hmax⟩ :=
    exists_lt_of_lt_csSup ⟨_, hmem⟩ (half_lt_self hpos)
  refine ⟨g, hg, hg0, ?_⟩
  intro w hw
  refine ⟨?_, hbg w (closedBall_subset_closedBall (by linarith : R ≤ 3 * R) hw)⟩
  intro hgw
  have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall] using hw
  obtain ⟨k, hk, hk0, hkb⟩ := remove_zero hR hg hw' hgw
  have hkb' : ∀ z : ℂ, ‖z‖ = 3 * R → ‖k z‖ ≤ M ∧ ‖Q z * k z‖ ≤ M := by
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) (3 * R) := by simpa [mem_closedBall] using hz.le
    obtain ⟨hgz, hQgz⟩ := hbg z hz'
    refine ⟨(hkb z hz).trans hgz, le_trans ?_ hQgz⟩
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hkb z hz) (norm_nonneg _)
  have hkmem : ‖k 0‖ ∈ S := by
    refine ⟨k, rfl, hk, by linarith [norm_nonneg (g 0)], ?_⟩
    exact fun _ hz => bounds_inside hk (hQ.mul hk) hkb' hz
  linarith [le_csSup hbd hkmem]

end ZetaWindow.Division
