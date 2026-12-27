import Conjectures.TriangleLogSaving.Za01.Gamma.Vertical

noncomputable section
namespace ZetaWindow
namespace Gamma

private def majorant : ℝ := ∑' n : ℕ, ‖LSeries.term 1 2 n‖

private theorem majorant_nonneg : 0 ≤ majorant :=
  tsum_nonneg fun _ => norm_nonneg _

private theorem dirichlet_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (s : ℂ) (hs : 4 ≤ s.re) : ‖LSeries f s‖ ≤ majorant := by
  have hsum : Summable (LSeries.term 1 2) := LSeriesSummable_one_iff.mpr (by norm_num)
  have hterm (n : ℕ) : ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 2 n‖ := by
    refine (LSeries.norm_term_le_of_re_le_re f (s := 2) (s' := s) ?_ n).trans ?_
    · norm_num
      linarith
    · exact LSeries.norm_term_le 2 (by simpa using hf n)
  have hnorm := (Summable.of_norm_bounded hsum.norm hterm).norm
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hterm hsum.norm)

private theorem zeta_bound (s : ℂ) (hs : 4 ≤ s.re) : ‖riemannZeta s‖ ≤ majorant := by
  rw [← LSeries_one_eq_riemannZeta (by linarith : 1 < s.re)]
  exact dirichlet_bound 1 (by simp) s hs

private theorem zeta_lower (s : ℂ) (hs : 4 ≤ s.re) :
    1 ≤ ‖riemannZeta s‖ * majorant := by
  have h := LSeries_one_mul_Lseries_moebius (s := s) (by linarith)
  rw [LSeries_one_eq_riemannZeta (by linarith : 1 < s.re)] at h
  have hm := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul, norm_one] at hm
  refine hm.symm.trans_le (mul_le_mul_of_nonneg_left (dirichlet_bound _ ?_ s hs) (norm_nonneg _))
  intro n
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

private theorem majorant_pos : 0 < majorant := by
  have h := zeta_lower 4 (by norm_num)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) (norm_nonneg _)

private theorem zeta_ratio (w s : ℂ) (hw : 4 ≤ w.re) (hs : 4 ≤ s.re) :
    ‖riemannZeta w‖ ≤ majorant ^ 2 * ‖riemannZeta s‖ := by
  calc
    _ ≤ majorant := zeta_bound w hw
    _ = majorant * 1 := (mul_one _).symm
    _ ≤ majorant * (‖riemannZeta s‖ * majorant) :=
      mul_le_mul_of_nonneg_left (zeta_lower s hs) majorant_nonneg
    _ = _ := by ring

theorem xi_norm (s : ℂ) (hs : 4 ≤ s.re) :
    ‖xi s‖ = ‖s‖ * ‖s - 1‖ * (‖Complex.Gammaℝ s‖ * ‖riemannZeta s‖) / 2 := by
  have hs' : 1 < s.re := by linarith
  have hzero := Complex.ne_zero_of_one_lt_re hs'
  have hone : 1 - s ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, Complex.one_re] at hs'
    exact lt_irrefl _ hs')
  have hcomp := completedZeta_eq_tsum_of_one_lt_re hs'
  rw [← Complex.Gammaℝ_def, ← zeta_eq_tsum_one_div_nat_cpow hs'] at hcomp
  have heq : xi s = s * (s - 1) * (Complex.Gammaℝ s * riemannZeta s) / 2 := by
    rw [xi, ← hcomp, completedRiemannZeta_eq]
    field_simp
    ring
  simp only [heq, norm_div, norm_mul, Complex.norm_two]

private theorem shifted_norm (s : ℂ) (hs : 1 ≤ s.re) (u : ℝ) (hu : 0 ≤ u) :
    ‖((s.re + u : ℝ) : ℂ)‖ ≤ (1 + u) * ‖s‖ := by
  rw [Complex.norm_of_nonneg (by linarith)]
  have h := Complex.re_le_norm s
  nlinarith [mul_nonneg hu (sub_nonneg.mpr (hs.trans h))]

private theorem factor_step (z : ℂ) (hz : 1 < z.re) :
    ‖Complex.Gammaℝ (z + 2)‖ ≤ ‖Complex.Gammaℝ z‖ * ‖z‖ := by
  rw [Complex.Gammaℝ_add_two (Complex.ne_zero_of_one_lt_re hz), norm_div, norm_div,
    norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
    (div_le_self (by positivity) (by norm_num))

theorem shifted_factor (s : ℂ) (hs : 4 ≤ s.re) (k : ℕ) :
    ‖Complex.Gammaℝ ((s.re + 2 * (k : ℝ) : ℝ) : ℂ)‖ ≤
      ((1 + 2 * (k : ℝ)) * (1 + ‖s‖)) ^ k *
        (Real.exp (4 * s.im ^ 2 / s.re) * ‖Complex.Gammaℝ s‖) := by
  let D := (1 + 2 * (k : ℝ)) * (1 + ‖s‖)
  let E := Real.exp (4 * s.im ^ 2 / s.re) * ‖Complex.Gammaℝ s‖
  have hD : 0 ≤ D := by unfold D; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  suffices ∀ j : ℕ, j ≤ k →
      ‖Complex.Gammaℝ ((s.re + 2 * (j : ℝ) : ℝ) : ℂ)‖ ≤ D ^ j * E from this k le_rfl
  intro j hj
  induction j with
  | zero => simpa [E] using vertical_factor s hs
  | succ j ih =>
    let z : ℂ := ((s.re + 2 * (j : ℝ) : ℝ) : ℂ)
    have hz : 1 < z.re := by
      rw [show z.re = s.re + 2 * j from Complex.ofReal_re _]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hstep : ((s.re + 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) = z + 2 := by
      unfold z
      push_cast
      ring
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    have hnorm : ‖z‖ ≤ D := by
      refine (shifted_norm s (by linarith) (2 * j) (by positivity)).trans ?_
      unfold D
      exact mul_le_mul (by gcongr) (by linarith) (norm_nonneg _) (by positivity)
    rw [hstep]
    refine (factor_step z hz).trans ?_
    calc
      _ ≤ D ^ j * E * D := mul_le_mul (ih hj') hnorm (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem even_shift (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 4 ≤ s.re →
      ‖xi ((s.re + 2 * (k : ℝ) : ℝ) : ℂ)‖ ≤
        C * (1 + ‖s‖) ^ k * Real.exp (4 * s.im ^ 2 / s.re) * ‖xi s‖ := by
  let D := 1 + 2 * (k : ℝ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D ^ 2 * D ^ k * majorant ^ 2, by have := majorant_pos; positivity, ?_⟩
  intro s hs
  let w : ℂ := ((s.re + 2 * (k : ℝ) : ℝ) : ℂ)
  have hw : 4 ≤ w.re := by
    rw [show w.re = s.re + 2 * k from Complex.ofReal_re _]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn : ‖w‖ ≤ D * ‖s‖ := shifted_norm s (by linarith) _ (by positivity)
  have hm : ‖w - 1‖ ≤ D * ‖s - 1‖ := by
    have h : w - 1 = (((s - 1).re + 2 * (k : ℝ) : ℝ) : ℂ) := by
      unfold w
      simp only [Complex.sub_re, Complex.one_re]
      push_cast
      ring
    rw [h]
    exact shifted_norm (s - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith) _
      (by positivity)
  rw [xi_norm w hw, xi_norm s hs]
  calc
    _ ≤ D * ‖s‖ * (D * ‖s - 1‖) *
        (((D * (1 + ‖s‖)) ^ k * (Real.exp (4 * s.im ^ 2 / s.re) * ‖Complex.Gammaℝ s‖)) *
          (majorant ^ 2 * ‖riemannZeta s‖)) / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul hn hm (norm_nonneg _) (by positivity))
          (mul_le_mul (shifted_factor s hs k) (zeta_ratio w s hw hs) (norm_nonneg _)
            (by positivity)) (by positivity) (by positivity)) (by norm_num)
    _ = _ := by rw [mul_pow]; ring

end Gamma

theorem xi_ratio (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 4 ≤ s.re →
    ‖xi ((s.re : ℂ) + 4 * (m : ℂ))‖ ≤
      C * (1 + ‖s‖) ^ (2 * m) * Real.exp (4 * s.im ^ 2 / s.re) * ‖xi s‖ := by
  obtain ⟨C, hC, h⟩ := Gamma.even_shift (2 * m)
  refine ⟨C, hC, fun s hs => ?_⟩
  rw [show (s.re : ℂ) + 4 * (m : ℂ) =
    ((s.re + 2 * ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring]
  exact h s hs

end ZetaWindow
