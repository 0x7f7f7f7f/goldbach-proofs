import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
namespace GridStability

private def zetaMajor : ℝ := ∑' n : ℕ, ‖LSeries.term 1 (5/4) n‖

private theorem zetaMajor_lower (s : ℂ) (hs : line s) :
    1 ≤ ‖riemannZeta s‖ * zetaMajor := by
  have hr : 1 < s.re := by rw [show s.re = 5/4 from hs]; norm_num
  have h := LSeries_one_mul_Lseries_moebius (s := s) hr
  rw [LSeries_one_eq_riemannZeta hr] at h
  have hm := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul, norm_one] at hm
  refine hm.symm.trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hsum : Summable (LSeries.term 1 (5/4)) := LSeriesSummable_one_iff.mpr (by norm_num)
  have bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
      ‖LSeries f s‖ ≤ zetaMajor := by
    have hterm (n : ℕ) : ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 (5/4) n‖ := by
      refine (LSeries.norm_term_le_of_re_le_re f (s := 5/4) (s' := s) ?_ n).trans ?_
      · rw [show s.re = 5/4 from hs]
        norm_num
      · exact LSeries.norm_term_le (5/4) (by simpa using hf n)
    have hnorm := (Summable.of_norm_bounded hsum.norm hterm).norm
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hterm hsum.norm)
  apply bound
  intro n
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

theorem zeta_floor : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, line s → c ≤ ‖riemannZeta s‖ := by
  have hm : 0 < zetaMajor :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (zetaMajor_lower (5/4) (by
      unfold line
      norm_num))) (norm_nonneg _)
  exact ⟨1 / zetaMajor, by positivity, fun s hs => (div_le_iff₀ hm).mpr (zetaMajor_lower s hs)⟩

end GridStability

