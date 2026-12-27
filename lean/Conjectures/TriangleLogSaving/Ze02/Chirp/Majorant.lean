import Conjectures.TriangleLogSaving.Ze02.Basic

/- A single integrable majorant works for both the closed half-plane
   and the translated real profiles. -/
noncomputable section
open MeasureTheory Set
open scoped Real
namespace GridStability.Chirp

structure Control (W : ℝ → ℝ) (C : ℝ) : Prop where
  cont : Continuous W
  bound : ∀ r : ℝ, |W r| ≤ C * Real.exp (-r)

lemma control {W : ℝ → ℝ} {C : ℝ} (hw : envelope W C) : Control W C := by
  exact ⟨hw.1.continuous, by simpa using hw.2 0 (by norm_num)⟩

def osc (z : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (π * Complex.I * z * Real.exp (2*r)) - 1

def piece (W : ℝ → ℝ) (t : ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  (Real.exp ((r-t/2)/2) : ℂ) * W (r-t/2) * osc z r

def tail (r : ℝ) : ℝ := Real.exp ((-1/2) * |r|)

lemma tail_mass : (∫ r : ℝ, tail r) = 4 := by
  unfold tail
  rw [integral_comp_abs (f := fun x : ℝ => Real.exp ((-1/2)*x)),
    integral_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0)]
  norm_num

lemma tail_int : Integrable tail := by
  apply Integrable.of_integral_ne_zero
  rw [tail_mass]
  norm_num

lemma piece_cont {W : ℝ → ℝ} (hw : Continuous W) (t : ℝ) (z : ℂ) :
    Continuous (piece W t z) := by
  unfold piece osc
  fun_prop

private lemma osc_bounds {z : ℂ} (hz : 0 ≤ z.im) (r : ℝ) :
    ‖osc z r‖ ≤ 2 ∧ ‖osc z r‖ ≤ 2 * π * ‖z‖ * Real.exp (2*r) := by
  let v : ℂ := π * Complex.I * z * Real.exp (2*r)
  have hr : v.re ≤ 0 := by
    simp only [v, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero,
      zero_sub, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg Real.pi_pos.le hz) (Real.exp_pos _).le)
  have he : ‖Complex.exp v‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hr
  have h2 : ‖Complex.exp v - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  refine ⟨h2, ?_⟩
  have hv : 2 * ‖v‖ = 2 * π * ‖z‖ * Real.exp (2*r) := by
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _)]
    ring
  rw [← hv]
  rcases le_total ‖v‖ 1 with h | h
  · exact Complex.norm_exp_sub_one_le h
  · exact h2.trans (by linarith)

private lemma osc_tail {z : ℂ} {R : ℝ} (hz : 0 ≤ z.im) (hR : ‖z‖ ≤ R) (r : ℝ) :
    Real.exp (-r/2) * ‖osc z r‖ ≤ (2 + 2 * π * R) * tail r := by
  obtain ⟨h2, hsmall⟩ := osc_bounds hz r
  have hR0 := (norm_nonneg z).trans hR
  unfold tail
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, show -1/2*r = -r/2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right (h2.trans (le_add_of_nonneg_right (by positivity)))
      (Real.exp_pos _).le
  · rw [abs_of_nonpos hr]
    calc
      _ ≤ Real.exp (-r/2) * (2 * π * ‖z‖ * Real.exp (2*r)) :=
        mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
      _ = 2 * π * ‖z‖ * Real.exp (-r/2 + 2*r) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul
        ((mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * π)).trans
          (le_add_of_nonneg_left (by norm_num)))
        (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

lemma piece_bound {W : ℝ → ℝ} {C R : ℝ} (hC : 0 < C) (hw : Control W C)
    (t : ℝ) {z : ℂ} (hz : 0 ≤ z.im) (hR : ‖z‖ ≤ R) (r : ℝ) :
    ‖piece W t z r‖ ≤ C * Real.exp (t/4) * (2 + 2 * π * R) * tail r := by
  simp only [piece, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp ((r-t/2)/2) * (C * Real.exp (-(r-t/2))) * ‖osc z r‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw.bound _) (Real.exp_pos _).le) (norm_nonneg _)
    _ = C * Real.exp (t/4) * (Real.exp (-r/2) * ‖osc z r‖) := by
      rw [mul_left_comm _ C, ← Real.exp_add, show (r-t/2)/2 + -(r-t/2) = t/4 + -r/2 by ring,
        Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (C * Real.exp (t/4)) (2 + 2 * π * R)]
      exact mul_le_mul_of_nonneg_left (osc_tail hz hR r) (by positivity)

lemma piece_int {W : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hw : Control W C)
    (t : ℝ) {z : ℂ} (hz : 0 ≤ z.im) : Integrable (piece W t z) :=
  (tail_int.const_mul _).mono' (piece_cont hw.cont t z).aestronglyMeasurable
    (ae_of_all _ (piece_bound hC hw t hz le_rfl))

end GridStability.Chirp
