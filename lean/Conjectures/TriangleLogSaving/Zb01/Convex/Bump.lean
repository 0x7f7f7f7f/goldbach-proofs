import Conjectures.TriangleLogSaving.Zb01.Basic

open MeasureTheory
open scoped NNReal

noncomputable section
namespace ZeroWindow.Atoms

private def seed : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

def bump : ℝ → ℝ := seed.normed volume

theorem bump_cont : Continuous bump := seed.continuous_normed

theorem bump_zero {x : ℝ} (hx : 1 ≤ |x|) : bump x = 0 := by
  have h : seed.rOut ≤ dist x 0 := by simpa only [seed, dist_zero_right, Real.norm_eq_abs] using hx
  rw [bump, ContDiffBump.normed_def, seed.zero_of_le_dist h, zero_div]

private theorem bump_even (x : ℝ) : bump (-x) = bump x := seed.normed_neg x

private theorem bump_integrable : Integrable bump := seed.integrable_normed

private theorem pair_mass (u : ℝ) :
    (∫ x, bump (x - u) + bump (x - -u)) = 2 := by
  have hm : (∫ x, bump x) = 1 := seed.integral_normed
  rw [integral_add (bump_integrable.comp_sub_right u) (bump_integrable.comp_sub_right (-u)),
    integral_sub_right_eq_self, integral_sub_right_eq_self, hm]
  norm_num

private theorem pair_even (u x : ℝ) :
    bump (-x - u) + bump (-x - -u) = bump (x - u) + bump (x - -u) := by
  rw [show -x - u = -(x - -u) by ring, show -x - -u = -(x - u) by ring,
    bump_even, bump_even, add_comm]

private theorem shifted_zero {R x u : ℝ} (hx : 2 * (R + 1) < 2 * |x|)
    (hu : |u| ≤ R) : bump (x - u) = 0 := by
  apply bump_zero
  have h := abs_add_le (x - u) u
  rw [sub_add_cancel] at h
  linarith

variable {ι : Type} [Fintype ι]

/-- Convolution with the two equally weighted reflections of each atom. -/
def window (a t : ι → ℝ) (x : ℝ) : ℝ :=
  (∑ i, a i * (bump (x - t i) + bump (x - -t i))) / 2

theorem window_win {a t : ι → ℝ} {R : ℝ≥0}
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (ht : ∀ i, |t i| ≤ (R : ℝ)) :
    win (window a t) (2 * ((R : ℝ) + 1)) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x ↦ a i * (bump (x - t i) + bump (x - -t i))) :=
    ((bump_integrable.comp_sub_right (t i)).add
      (bump_integrable.comp_sub_right (-t i))).const_mul (a i)
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro l
    have hb : ContDiff ℝ l bump := seed.contDiff_normed (n := l)
    have hshift (u : ℝ) : ContDiff ℝ l (fun x ↦ bump (x - u)) :=
      hb.comp (contDiff_id.sub contDiff_const)
    unfold window
    apply ContDiff.div_const
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((hshift (t i)).add (hshift (-t i)))
  · intro x
    simp only [window, pair_even]
  · intro x
    have hb (u : ℝ) : 0 ≤ bump u := seed.nonneg_normed u
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i)
      (add_nonneg (hb _) (hb _))) (by norm_num)
  · exact (integrable_finsetSum _ hi).div_const 2
  · unfold window
    rw [integral_div, integral_finsetSum _ hi]
    simp_rw [integral_const_mul, pair_mass]
    rw [← Finset.sum_mul, hs]
    norm_num
  · intro x hx
    unfold window
    suffices (∑ i, a i * (bump (x - t i) + bump (x - -t i))) = 0 by rw [this, zero_div]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [shifted_zero hx (ht i), shifted_zero hx (u := -t i) (by simpa using ht i),
      mul_zero, zero_add]

end ZeroWindow.Atoms
