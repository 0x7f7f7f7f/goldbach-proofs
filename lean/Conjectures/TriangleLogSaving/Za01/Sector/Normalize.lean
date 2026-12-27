import Conjectures.TriangleLogSaving.Za01.Sector.Maximum

/- Rotate about 1/2 so that the two almost real rays become the sides of a sector. -/
noncomputable section
namespace ZetaWindow.Sector

def rotate (z : ℂ) : ℂ := 1/2 + Complex.I*z

def normalized (d : ℕ) (Q : ℂ → ℂ) (z : ℂ) : ℂ := Q (rotate z) / (1+z)^d

theorem norm_rotate (z : ℂ) : ‖rotate z‖ ≤ 1 + ‖z‖ := by
  unfold rotate
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, one_mul]
  norm_num

theorem rotate_neg (z : ℂ) : rotate (-z) = 1 - rotate z := by
  unfold rotate
  ring

theorem choose_right {Q : ℂ → ℂ} (hs : ∀ s, Q (1-s) = Q s) (z : ℂ) :
    ∃ s : ℂ, Q (rotate z) = Q s ∧ s.re = 1/2 + |z.im| ∧
      s.im^2 = z.re^2 ∧ ‖s‖ ≤ 1+‖z‖ := by
  have e (w : ℂ) : (rotate w).re = 1/2 - w.im ∧ (rotate w).im = w.re := by
    simp [rotate, sub_eq_add_neg]
  rcases le_total z.im 0 with hi | hi
  · refine ⟨rotate z, rfl, ?_, by rw [(e z).2], norm_rotate z⟩
    rw [(e z).1, abs_of_nonpos hi, sub_eq_add_neg]
  · refine ⟨rotate (-z), ?_, ?_, ?_, by simpa using norm_rotate (-z)⟩
    · rw [rotate_neg, hs]
    · rw [(e (-z)).1, Complex.neg_im, abs_of_nonneg hi, sub_neg_eq_add]
    · rw [(e (-z)).2, Complex.neg_re, neg_sq]

theorem denominator {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1+z‖ ∧ ‖z‖ ≤ ‖1+z‖ := by
  simpa only [Complex.ofReal_one] using translated_norm hz (show (0:ℝ) ≤ 1 by norm_num)

theorem normalized_diff {Q : ℂ → ℂ} (d : ℕ) (hd : Differentiable ℂ Q) (z : ℂ)
    (hz : 0 ≤ z.re) : DifferentiableAt ℂ (normalized d Q) z := by
  have h : (1:ℂ)+z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (denominator hz).1)
  unfold normalized rotate
  fun_prop (disch := exact pow_ne_zero _ h)

theorem normalized_le {Q : ℂ → ℂ} (d : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖normalized d Q z‖ ≤ ‖Q (rotate z)‖ := by
  rw [normalized, norm_div, norm_pow]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (denominator hz).1)

theorem normalized_growth {Q : ℂ → ℂ} (d : ℕ) (hg : growth Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 0 ≤ z.re → 4 ≤ ‖z‖ →
      ‖normalized d Q z‖ ≤ Real.exp (B*‖z‖*Real.log ‖z‖) := by
  obtain ⟨A, ha, h⟩ := hg
  refine ⟨4*A, by positivity, fun z hz hr => ?_⟩
  refine (normalized_le d hz).trans ((h (rotate z)).trans (Real.exp_le_exp.mpr ?_))
  have hr0 : 0 < ‖z‖ := by linarith
  have hl : Real.log (2+‖rotate z‖) ≤ 2*Real.log ‖z‖ := by
    have hle : 2+‖rotate z‖ ≤ ‖z‖^2 := by nlinarith [norm_rotate z]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hle
  have hn : 1 + ‖rotate z‖ ≤ 2*‖z‖ := by linarith [norm_rotate z]
  calc
    _ ≤ A * ((2*‖z‖) * (2*Real.log ‖z‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hn hl
        (Real.log_nonneg (by linarith [norm_nonneg (rotate z)])) (by positivity)) ha.le
    _ = _ := by ring

theorem normalized_small {Q : ℂ → ℂ} (d : ℕ) (hg : growth Q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ 8 → ‖normalized d Q z‖ ≤ B := by
  obtain ⟨A, ha, h⟩ := hg
  refine ⟨Real.exp (A * (10 * Real.log 11)),
    Real.one_le_exp_iff.mpr (by positivity), fun z hz hr => ?_⟩
  refine (normalized_le d hz).trans ((h (rotate z)).trans (Real.exp_le_exp.mpr ?_))
  have h' : ‖rotate z‖ ≤ 9 := by linarith [norm_rotate z]
  apply mul_le_mul_of_nonneg_left _ ha.le
  exact mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith))
    (Real.log_nonneg (by linarith [norm_nonneg (rotate z)])) (by norm_num)

end ZetaWindow.Sector
