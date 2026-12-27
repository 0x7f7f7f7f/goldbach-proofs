import Conjectures.TriangleLogSaving.Za01.Basic

/- A logarithmic barrier for sectors strictly inside the right half-plane. -/
noncomputable section
namespace ZetaWindow.Sector

theorem translated_norm {z : ℂ} (hz : 0 ≤ z.re) {M : ℝ} (hM : 0 ≤ M) :
    M ≤ ‖(M : ℂ) + z‖ ∧ ‖z‖ ≤ ‖(M : ℂ) + z‖ := by
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    simpa using hz
  · have h : ‖z‖^2 ≤ ‖(M : ℂ) + z‖^2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
      nlinarith [mul_nonneg hM hz]
    nlinarith [norm_nonneg ((M : ℂ) + z)]

private theorem barrier_aux {r x y L t δ : ℝ}
    (hr : 0 ≤ r) (hx : δ*r ≤ x) (hy : |y| ≤ r)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hL : 64 / δ ≤ L) (ht : |t| ≤ 4) :
    δ/2*r*L^2 ≤ x*(L*L-t*t) - y*(L*t+t*L) := by
  have hdL := (div_le_iff₀ hd).mp hL
  have hp : 0 ≤ L := le_trans (by positivity) hL
  have hl : 64 ≤ L := by nlinarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have ht2 : t^2 ≤ 16 := by
    obtain ⟨h1, h2⟩ := abs_le.mp ht
    nlinarith
  have hz : y*t ≤ 4*r := by
    calc
      y*t ≤ |y*t| := le_abs_self _
      _ = |y| * |t| := abs_mul _ _
      _ ≤ r * 4 := mul_le_mul hy ht (abs_nonneg _) hr
      _ = _ := mul_comm _ _
  have p : 3/4*L^2 ≤ L*L-t*t := by nlinarith
  have p' : 8*L ≤ δ/4*L^2 := by nlinarith [mul_le_mul_of_nonneg_right hdL hp]
  calc
    δ/2*r*L^2 ≤ δ*r*(3/4*L^2) - 2*L*(4*r) := by
      nlinarith [mul_le_mul_of_nonneg_right p' hr]
    _ ≤ x*(L*L-t*t) - 2*L*(y*t) := by
      exact sub_le_sub (mul_le_mul hx p (by positivity) hx0)
        (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = _ := by ring

def barrier (δ : ℝ) (z : ℂ) : ℂ :=
  z * Complex.log ((Real.exp (64 / δ) : ℂ) + z)^2

theorem barrier_diff (δ : ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (barrier δ) z := by
  have hsl : (Real.exp (64 / δ) : ℂ) + z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (Real.exp_pos (64 / δ)) hz
  exact differentiableAt_id.mul
    (((differentiableAt_const _).add differentiableAt_id).clog hsl |>.pow 2)

theorem barrier_bound {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) {z : ℂ}
    (hz : δ*‖z‖ ≤ z.re) :
    δ/2 * ‖z‖ * Real.log ‖(Real.exp (64 / δ) : ℂ) + z‖ ^ 2 ≤ (barrier δ z).re := by
  have hz' : 0 ≤ z.re := le_trans (by positivity) hz
  set u := (Real.exp (64 / δ) : ℂ) + z
  have hL : 64 / δ ≤ (Complex.log u).re := by
    rw [Complex.log_re]
    exact (Real.log_exp _).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) (translated_norm hz' (Real.exp_pos _).le).1)
  have ht : |(Complex.log u).im| ≤ 4 := abs_le.mpr
    ⟨by linarith [Complex.neg_pi_lt_log_im u, Real.pi_lt_four],
     by linarith [Complex.log_im_le_pi u, Real.pi_lt_four]⟩
  have h := barrier_aux (norm_nonneg z) hz (Complex.abs_im_le_norm z) hd hd' hL ht
  unfold barrier
  rw [pow_two (Complex.log _), Complex.mul_re, Complex.mul_re, Complex.mul_im]
  simpa only [Complex.log_re, u] using h

theorem barrier_nonneg {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) {z : ℂ}
    (hz : δ*‖z‖ ≤ z.re) : 0 ≤ (barrier δ z).re :=
  le_trans (by positivity) (barrier_bound hd hd' hz)

end ZetaWindow.Sector
