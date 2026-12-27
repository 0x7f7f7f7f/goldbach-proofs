import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.ZeroBands.Spectrum

/- Compare the two full intervals with their difference. All multiplicities
are retained, including at the right endpoints. -/

namespace ZeroWindows
open MeasureTheory AM110Seed Finset
open scoped Classical
noncomputable section

def band (hRH : RiemannHypothesis) (T : ℝ) :=
  (positiveOrdinates hRH (2*T)).filter fun y => T < y

def complete (T : ℝ) (G : Finset ℝ) :=
  (∀ y : ℝ, y ∈ G ↔ T < y ∧ y ≤ T+T ∧ riemannZeta (critPt y) = 0) ∧
    ∀ y ∈ G, 0 < ord y

lemma band_iff (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (y : ℝ) :
    y ∈ band hRH T ↔ T < y ∧ y ≤ 2*T ∧ 0 < ord y := by
  rw [band,mem_filter,positiveOrdinates_spec,Set.mem_Ioc]
  exact ⟨fun h => ⟨h.2,h.1.1.2,h.1.2⟩,
    fun h => ⟨⟨⟨hT.trans_lt h.1,h.2.1⟩,h.2.2⟩,h.1⟩⟩

theorem band_complete (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    complete T (band hRH T) := by
  refine ⟨fun y => ?_,fun y hy => ((band_iff hRH hT y).mp hy).2.2⟩
  rw [band_iff hRH hT, two_mul,ord_pos_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h => h.1,fun h => ⟨h, by rw [critPt_re]; norm_num,by rw [critPt_re]; norm_num⟩⟩

theorem complete_unique {T : ℝ} {G H : Finset ℝ} (hg : complete T G) (hh : complete T H) :
    G = H := by
  ext y
  exact (hg.1 y).trans (hh.1 y).symm

lemma signal_difference (hRH : RiemannHypothesis) {T : ℝ} (_hT : 0 ≤ T) (u : ℝ) :
    signal (band hRH T) u =
      signal (positiveOrdinates hRH (2*T)) u - signal (positiveOrdinates hRH T) u := by
  have he : (positiveOrdinates hRH (2*T)).filter (fun y => ¬ T < y) =
      positiveOrdinates hRH T := by
    ext y
    rw [mem_filter,positiveOrdinates_spec,positiveOrdinates_spec,not_lt,Set.mem_Ioc,Set.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1,by linarith [h.1.2]⟩,h.2⟩,h.1.2⟩⟩
  rw [eq_sub_iff_add_eq]
  unfold signal band
  conv_lhs => rhs; rw [← he]
  exact sum_filter_add_sum_filter_not _ _ _

lemma band_energy (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    energy (band hRH T) u ≤ 2 * (energy (positiveOrdinates hRH (2*T)) u +
      energy (positiveOrdinates hRH T) u) := by
  simp only [energy,signal_difference hRH hT,Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖signal (positiveOrdinates hRH (2*T)) u‖ -
      ‖signal (positiveOrdinates hRH T) u‖)])

theorem band_poisson (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    poisson (band hRH T) u ≤ 2 * (poisson (positiveOrdinates hRH (2*T)) u +
      poisson (positiveOrdinates hRH T) u) := by
  let A := positiveOrdinates hRH (2*T)
  let B := positiveOrdinates hRH T
  have h (t : ℝ) : symmetric (band hRH T) u t ≤ 2 * (symmetric A u t + symmetric B u t) := by
    unfold symmetric A B
    rw [← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith [band_energy hRH hT (u+t),band_energy hRH hT (u-t)]) (Real.exp_pos _).le
  have hi := integral_mono (symmetric_integrable (band hRH T) u)
    (((symmetric_integrable A u).add (symmetric_integrable B u)).const_mul 2)
    (show symmetric (band hRH T) u ≤ fun t => 2 * (symmetric A u t + symmetric B u t) from h)
  rw [integral_const_mul] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add (symmetric_integrable A u) (symmetric_integrable B u),
    poisson_eq,poisson_eq,poisson_eq] at hi
  unfold A B at hi
  linarith

end
end ZeroWindows
